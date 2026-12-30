/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/*
 * Waveshare ESP32-S3-Touch-LCD-3.49 V2 (and the 3.49B, the same board in a
 * case with a LiPo): ESP32-S3R8 with 16 MB flash and 8 MB octal PSRAM, a
 * 3.49" 172x640 IPS bar on an AXS15231B over QSPI with the controller's own
 * capacitive touch, an ES8311 codec into an NS4150B amp for the speaker, an
 * ES7210 ADC for two mics, a TCA9554 expander, BOOT and PWR keys and a battery
 * on a divider. Native USB Serial/JTAG.
 *
 * Only V2 ("Rev1.1" on the PCB, "V2" on the case, every unit shipped from
 * 2026-06-08): V1 has the backlight on GPIO8 and the panel's reset on GPIO21,
 * which V2 swapped for the expander's INT and the panel's TE.
 *
 * Pins, the expander's lines, the panel's two-command init and its reset, the
 * backlight's inverted PWM and the touch read come from Waveshare's V2
 * schematic and factory firmware, waveshareteam/ESP32-S3-Touch-LCD-3.49-V2
 * (schematic/, ESP-IDF/11_FactoryProgram/main/main.cpp and user_config.h,
 * components/codec_board/board_cfg.txt for the codecs' I2S pins).
 *
 * As on the Guition JC3248W535, in QSPI mode the AXS15231B ignores the row
 * address, so LVGL renders in direct mode into one full-screen buffer and every
 * frame goes out whole, top to bottom.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "driver/gpio.h"
#include "driver/i2c_master.h"
#include "driver/i2s_std.h"
#include "driver/ledc.h"
#include "driver/rtc_io.h"
#include "driver/spi_master.h"
#include "driver/usb_serial_jtag.h"
#include "esp_adc/adc_cali.h"
#include "esp_adc/adc_cali_scheme.h"
#include "esp_adc/adc_oneshot.h"
#include "esp_check.h"
#include "esp_codec_dev_defaults.h"
#include "esp_crt_bundle.h"
#include "esp_heap_caps.h"
#include "esp_http_client.h"
#include "esp_lcd_axs15231b.h"
#include "esp_lcd_panel_io.h"
#include "esp_lcd_panel_ops.h"
#include "esp_log.h"
#include "esp_netif.h"
#include "esp_sleep.h"
#include "esp_sntp.h"
#include "esp_timer.h"
#include "freertos/FreeRTOS.h"
#include "freertos/semphr.h"
#include "freertos/task.h"

#include "muse_audio.h"
#include "muse_board.h"
#include "muse_press_order.h"
#include "muse_mem.h"
#include "waveshare_s3_lcd349_bg.h"

static const char *TAG = "board";

#define LCD_W 172
#define LCD_H 640
#define DISP_W 640                 /* landscape width */
#define DISP_H 172                 /* landscape height */
#define LCD_HOST SPI2_HOST
#define LCD_CS GPIO_NUM_9
#define LCD_SCLK GPIO_NUM_10
#define LCD_D0 GPIO_NUM_11
#define LCD_D1 GPIO_NUM_12
#define LCD_D2 GPIO_NUM_13
#define LCD_D3 GPIO_NUM_14
#define LCD_BL GPIO_NUM_42         /* PWM into the backlight boost's feedback: more duty, less light */
#define CHUNK_ROWS 16              /* rows per QSPI transfer, out of internal RAM */
#define CHUNK_BYTES (LCD_W * CHUNK_ROWS * 2)

#define I2C_SDA GPIO_NUM_47        /* TCA9554, ES8311, ES7210, QMI8658 */
#define I2C_SCL GPIO_NUM_48
#define EXIO_ADDR 0x20
#define IMU_ADDR 0x6B              /* QMI8658 6-axis IMU */
#define TP_SDA GPIO_NUM_17         /* the touch controller has a bus of its own */
#define TP_SCL GPIO_NUM_18
#define TP_ADDR 0x3B

/* TCA9554 lines; the rest (touch, IMU and RTC interrupts) are inputs. */
#define EXIO_BL_EN 1
#define EXIO_LCD_RST 5             /* the panel's reset, its touch included */
#define EXIO_SYS_EN 6              /* high holds the battery switch on */
#define EXIO_PA_EN 7               /* NS4150B */
#define EXIO_OUTPUTS (1u << EXIO_BL_EN | 1u << EXIO_LCD_RST | 1u << EXIO_SYS_EN | 1u << EXIO_PA_EN)

#define I2S_MCLK GPIO_NUM_7
#define I2S_BCLK GPIO_NUM_15
#define I2S_WS GPIO_NUM_46
#define I2S_DOUT GPIO_NUM_45
#define I2S_DIN GPIO_NUM_6

#define TALK_GPIO GPIO_NUM_0       /* BOOT */
#define PWR_GPIO GPIO_NUM_16       /* PWR, through a diode; it also turns the board on from the battery */
#define BATT_ADC ADC_CHANNEL_3     /* GPIO4: VBAT through 200k / 100k */

/* The factory firmware's: the controller's defaults suit this glass. */
static const axs15231b_lcd_init_cmd_t s_lcd_init[] = {
    {0x11, (uint8_t[]){0x00}, 0, 100},
    {0x29, (uint8_t[]){0x00}, 0, 100},
};

static i2c_master_bus_handle_t s_i2c;
static i2c_master_dev_handle_t s_exio;
static i2c_master_dev_handle_t s_imu;
static volatile bool s_flipped;        /* 180° landscape flip controlled by QMI8658 */
static SemaphoreHandle_t s_exio_lock;
static uint8_t s_exio_out;
static esp_lcd_panel_handle_t s_panel;
static i2c_master_dev_handle_t s_tp;
static lv_display_t *s_disp;
static lv_indev_t *s_indev;
static uint8_t *s_fb;                  /* the whole screen, in PSRAM */
static uint8_t *s_chunk[2];            /* DMA-capable copies on their way out */
static SemaphoreHandle_t s_chunk_free;
static SemaphoreHandle_t s_lv_lock;
static SemaphoreHandle_t s_started;
static esp_err_t s_start_err;
static bool s_bl_ready;
static muse_gpio_button_t s_talk, s_pwr;
static adc_oneshot_unit_handle_t s_adc;
static adc_cali_handle_t s_cali;

static esp_err_t exio_write(uint8_t reg, uint8_t val)
{
    const uint8_t buf[2] = { reg, val };
    return i2c_master_transmit(s_exio, buf, sizeof(buf), 50);
}

static esp_err_t exio_set(int line, bool on)
{
    xSemaphoreTake(s_exio_lock, portMAX_DELAY);
    s_exio_out = on ? s_exio_out | 1u << line : s_exio_out & ~(1u << line);
    esp_err_t err = exio_write(0x01, s_exio_out);
    xSemaphoreGive(s_exio_lock);
    return err;
}

/* The codec driver switches the amp through this as the speaker opens and closes. */
static int exio_gpio_setup(int16_t gpio, audio_gpio_dir_t dir, audio_gpio_mode_t mode)
{
    (void)gpio;
    (void)dir;
    (void)mode;
    return ESP_CODEC_DEV_OK;
}

static int exio_gpio_set(int16_t gpio, bool high)
{
    return exio_set(gpio, high) == ESP_OK ? ESP_CODEC_DEV_OK : ESP_CODEC_DEV_WRITE_FAIL;
}

static bool exio_gpio_get(int16_t gpio)
{
    return s_exio_out >> gpio & 1;
}

static const audio_codec_gpio_if_t s_exio_gpio = {
    .setup = exio_gpio_setup,
    .set = exio_gpio_set,
    .get = exio_gpio_get,
};

static void imu_init(void)
{
    uint8_t addr = IMU_ADDR;
    if (i2c_master_probe(s_i2c, addr, 50) != ESP_OK) {
        addr = 0x6A;
        if (i2c_master_probe(s_i2c, addr, 50) != ESP_OK) {
            ESP_LOGW(TAG, "QMI8658 not found; auto-rotation disabled");
            return;
        }
    }
    const i2c_device_config_t imu_cfg = {
        .dev_addr_length = I2C_ADDR_BIT_LEN_7,
        .device_address = addr,
        .scl_speed_hz = 400000,
    };
    if (i2c_master_bus_add_device(s_i2c, &imu_cfg, &s_imu) != ESP_OK) {
        s_imu = NULL;
        return;
    }
    const uint8_t sw_rst[2] = { 0x60, 0xB0 }; /* QMI8658 software reset */
    i2c_master_transmit(s_imu, sw_rst, sizeof(sw_rst), 50);
    vTaskDelay(pdMS_TO_TICKS(20));

    const uint8_t ctrl1[2] = { 0x02, 0x60 }; /* ADDR_AI=1, BE=0 (little-endian) */
    const uint8_t ctrl2[2] = { 0x03, 0x05 }; /* accel +/-2g, 250Hz */
    const uint8_t ctrl7[2] = { 0x08, 0x01 }; /* enable accel */
    i2c_master_transmit(s_imu, ctrl1, sizeof(ctrl1), 50);
    i2c_master_transmit(s_imu, ctrl2, sizeof(ctrl2), 50);
    i2c_master_transmit(s_imu, ctrl7, sizeof(ctrl7), 50);
    vTaskDelay(pdMS_TO_TICKS(10));

    const uint8_t who_reg = 0x00;
    uint8_t who = 0;
    i2c_master_transmit_receive(s_imu, &who_reg, 1, &who, 1, 20);
    ESP_LOGI(TAG, "QMI8658 initialized at 0x%02x (WHO_AM_I=0x%02x)", addr, who);
}

/* Poll QMI8658 accelerometer and update s_flipped with debounce. */
static bool imu_poll_flip(void)
{
    if (!s_imu) {
        return false;
    }
    static int64_t last_us;
    static int8_t votes;
    int64_t now = esp_timer_get_time();
    if (now - last_us < 200000) {
        return false;
    }
    last_us = now;

    const uint8_t reg = 0x35; /* AX_L */
    uint8_t raw[6];
    if (i2c_master_transmit_receive(s_imu, &reg, 1, raw, sizeof(raw), 20) != ESP_OK) {
        return false;
    }
    int16_t ax = (int16_t)((raw[1] << 8) | raw[0]);
    int16_t ay = (int16_t)((raw[3] << 8) | raw[2]);

    /* Pick the dominant in-plane axis (short edge of the bar is vertical in landscape). */
    int16_t dom = (abs(ax) >= abs(ay)) ? ax : ay;
    if (abs(dom) < 4500) { /* < ~0.27g (e.g. lying flat): keep current orientation */
        votes = 0;
        return false;
    }
    bool want_flip = (dom > 0);
    if (want_flip == s_flipped) {
        votes = 0;
        return false;
    }
    if (++votes >= 2) { /* ~400ms stable */
        s_flipped = want_flip;
        votes = 0;
        ESP_LOGI(TAG, "Auto-rotated landscape 180 deg: flipped=%d (ax=%d ay=%d)", (int)s_flipped, ax, ay);
        return true;
    }
    return false;
}

static esp_err_t init(void)
{
    /* Low before anything else: the boost would light the glass white meanwhile. */
    const gpio_config_t bl = {
        .pin_bit_mask = 1ULL << LCD_BL,
        .mode = GPIO_MODE_OUTPUT,
        .pull_down_en = GPIO_PULLDOWN_ENABLE,
    };
    ESP_RETURN_ON_ERROR(gpio_config(&bl), TAG, "backlight pin");
    gpio_set_level(LCD_BL, 0);

    const i2c_master_bus_config_t i2c_cfg = {
        .i2c_port = I2C_NUM_0,
        .sda_io_num = I2C_SDA,
        .scl_io_num = I2C_SCL,
        .clk_source = I2C_CLK_SRC_DEFAULT,
        .glitch_ignore_cnt = 7,
        .flags.enable_internal_pullup = true,
    };
    ESP_RETURN_ON_ERROR(i2c_new_master_bus(&i2c_cfg, &s_i2c), TAG, "i2c");
    const i2c_device_config_t exio_cfg = {
        .dev_addr_length = I2C_ADDR_BIT_LEN_7,
        .device_address = EXIO_ADDR,
        .scl_speed_hz = 400000,
    };
    ESP_RETURN_ON_ERROR(i2c_master_bus_add_device(s_i2c, &exio_cfg, &s_exio), TAG, "expander");
    s_exio_lock = xSemaphoreCreateMutex();
    ESP_RETURN_ON_FALSE(s_exio_lock, ESP_ERR_NO_MEM, TAG, "expander lock");
    /* On battery the board stays on only while PWR is held until SYS_EN is,
     * so it comes first. Levels before directions: an output takes its level
     * the moment it becomes one. Amp and backlight off, the panel out of reset. */
    s_exio_out = (uint8_t)(~EXIO_OUTPUTS | 1u << EXIO_SYS_EN | 1u << EXIO_LCD_RST);
    ESP_RETURN_ON_ERROR(exio_write(0x01, s_exio_out), TAG, "expander levels");
    ESP_RETURN_ON_ERROR(exio_write(0x03, (uint8_t)~EXIO_OUTPUTS), TAG, "expander directions");

    imu_init();

    ESP_RETURN_ON_ERROR(muse_gpio_button_init(&s_talk, TALK_GPIO), TAG, "talk button");
    ESP_RETURN_ON_ERROR(muse_gpio_button_init(&s_pwr, PWR_GPIO), TAG, "power button");

    const adc_oneshot_unit_init_cfg_t adc_cfg = { .unit_id = ADC_UNIT_1 };
    ESP_RETURN_ON_ERROR(adc_oneshot_new_unit(&adc_cfg, &s_adc), TAG, "adc");
    const adc_oneshot_chan_cfg_t ch_cfg = { .atten = ADC_ATTEN_DB_12, .bitwidth = ADC_BITWIDTH_12 };
    ESP_RETURN_ON_ERROR(adc_oneshot_config_channel(s_adc, BATT_ADC, &ch_cfg), TAG, "battery adc");
    const adc_cali_curve_fitting_config_t cali_cfg = {
        .unit_id = ADC_UNIT_1,
        .chan = BATT_ADC,
        .atten = ADC_ATTEN_DB_12,
        .bitwidth = ADC_BITWIDTH_12,
    };
    /* Without the calibration eFuses the battery reads as unknown rather than
     * stopping the board at boot. */
    if (adc_cali_create_scheme_curve_fitting(&cali_cfg, &s_cali) != ESP_OK) {
        s_cali = NULL;
        ESP_LOGW(TAG, "adc calibration unavailable; battery unknown");
    }
    return ESP_OK;
}

static bool IRAM_ATTR on_chunk_sent(esp_lcd_panel_io_handle_t io, esp_lcd_panel_io_event_data_t *edata, void *ctx)
{
    (void)io;
    (void)edata;
    (void)ctx;
    BaseType_t woken = pdFALSE;
    xSemaphoreGiveFromISR(s_chunk_free, &woken);
    /* esp_lcd's SPI IO ignores the return value: without this the woken
     * flush can wait for the next tick, once a piece. */
    if (woken == pdTRUE) {
        portYIELD_FROM_ISR();
    }
    return woken == pdTRUE;
}

/*
 * Direct mode: LVGL redraws only what changed, in place in s_fb, and calls
 * this once per area. After the last one the whole frame goes out from row 0,
 * since the panel can't be sent a window lower down. Each piece is copied
 * into internal RAM while the one before is on the wire (the SPI DMA can't
 * keep up reading PSRAM while both cores draw).
 */
extern lv_obj_t *muse_ui_get_face_tile(void);
extern lv_obj_t *muse_ui_get_settings_tile(void);
extern int muse_ui_get_scroll_dim_pct(void);
static volatile int s_bg_dim_pct;

static inline uint16_t dim_rgb565_swapped(uint16_t sw, int scale256)
{
    if (scale256 >= 254) return sw;
    uint16_t v = (uint16_t)((sw >> 8) | (sw << 8));
    uint32_t r = ((v >> 11) & 0x1F) * (uint32_t)scale256 >> 8;
    uint32_t g = ((v >> 5)  & 0x3F) * (uint32_t)scale256 >> 8;
    uint32_t b = ( v        & 0x1F) * (uint32_t)scale256 >> 8;
    uint16_t out = (uint16_t)((r << 11) | (g << 5) | b);
    return (uint16_t)((out >> 8) | (out << 8));
}

static void flush(lv_display_t *disp, const lv_area_t *area, uint8_t *px)
{
    (void)area;
    (void)px;
    if (lv_display_flush_is_last(disp)) {
        const bool flipped = s_flipped;
        const int scale256 = 256 - (s_bg_dim_pct * 158) / 100; /* 100% on Home -> 38% on Settings */
        const uint16_t *src = (const uint16_t *)s_fb;
        int k = 0;
        for (int y = 0; y < LCD_H; y += CHUNK_ROWS) {
            xSemaphoreTake(s_chunk_free, portMAX_DELAY);
            uint16_t *dst = (uint16_t *)s_chunk[k];
            for (int row = 0; row < CHUNK_ROWS; row++) {
                int py = y + row;
                uint16_t *dst_row = dst + row * LCD_W;
                if (!flipped) {
                    int lx = py;
                    for (int px_i = 0; px_i < LCD_W; px_i++) {
                        int ly = (LCD_W - 1) - px_i;
                        int idx = ly * DISP_W + lx;
                        uint16_t c = src[idx];
                        dst_row[px_i] = (c == 0x0000) ? dim_rgb565_swapped(s_bg_waterfall[idx], scale256) : c;
                    }
                } else {
                    int lx = (LCD_H - 1) - py;
                    for (int px_i = 0; px_i < LCD_W; px_i++) {
                        int ly = px_i;
                        int idx = ly * DISP_W + lx;
                        uint16_t c = src[idx];
                        dst_row[px_i] = (c == 0x0000) ? dim_rgb565_swapped(s_bg_waterfall[idx], scale256) : c;
                    }
                }
            }
            if (esp_lcd_panel_draw_bitmap(s_panel, 0, y, LCD_W, y + CHUNK_ROWS, s_chunk[k]) != ESP_OK) {
                xSemaphoreGive(s_chunk_free);
                muse_display_fault();   /* that piece isn't on the panel */
            }
            k ^= 1;
        }
        /* Both pieces back: the frame is on the panel and s_fb is LVGL's again. */
        xSemaphoreTake(s_chunk_free, portMAX_DELAY);
        xSemaphoreTake(s_chunk_free, portMAX_DELAY);
        xSemaphoreGive(s_chunk_free);
        xSemaphoreGive(s_chunk_free);
    }
    lv_display_flush_ready(disp);
}

#define TOUCH_GAP_US 80000   /* past the reports' gap with nothing new, the finger is up */

/*
 * The factory firmware's read, as one transaction: this glass answered a
 * separate write and read with nothing. A record is a header, the point count,
 * then X and Y in 12 bits each, X's top two bits the event (1: lifted). 0xD3
 * in every byte means nothing new; the controller reports about every 30 ms,
 * so the last point stands that long. It reports along the glass's long side
 * first, from the bottom.
 */
static void touch_read(lv_indev_t *indev, lv_indev_data_t *data)
{
    static const uint8_t cmd[11] = { 0xB5, 0xAB, 0xA5, 0x5A, 0x00, 0x00, 0x00, 0x0E, 0x00, 0x00, 0x00 };
    static bool down, gone;   /* gone: a press ended as lost, its finger not yet read up */
    static int16_t last_x, last_y;
    static int64_t last_us;
    /* A read failed since the last report (it may have missed one), and the first read that worked after it. Before
     * the first report, as after a failed read: the controller reports a finger only every so often, so nothing new
     * is no lift until a gap of it. */
    static bool missed = true;
    static int64_t ok_since;
    uint8_t d[32];
    bool ok = i2c_master_transmit_receive(s_tp, cmd, sizeof(cmd), d, sizeof(d), 20) == ESP_OK;
    bool fresh = false;
    for (int i = 0; ok && i < 14; i++) {
        fresh = fresh || d[i] != 0xD3;
    }
    if (fresh && d[1] >= 5) {
        ok = fresh = false;   /* an impossible point count: a corrupt frame, a read that failed */
    }
    int64_t now = esp_timer_get_time();
    if (!ok) {
        missed = true;
        ok_since = 0;
    } else if (missed && !ok_since) {
        ok_since = now;
    }
    if (fresh) {
        missed = false;
        bool finger = d[1] > 0 && (d[2] >> 6) != 1;
        if (finger && gone) {
            muse_input_touch_unread();   /* the lost press's finger: neither a lift nor a touch, and no new press */
        } else {
            down = finger;
            gone = false;
        }
        if (down) {
            int along = (d[2] & 0x0F) << 8 | d[3];
            int across = (d[4] & 0x0F) << 8 | d[5];
            int phys_x = across < LCD_W ? across : LCD_W - 1;
            int phys_y = along < LCD_H ? LCD_H - 1 - along : 0;
            if (!s_flipped) {
                last_x = phys_y;
                last_y = (LCD_W - 1) - phys_x;
            } else {
                last_x = (LCD_H - 1) - phys_y;
                last_y = phys_x;
            }
        }
        last_us = now;
    } else if (missed && !(ok && now - ok_since > TOUCH_GAP_US)) {
        /* Not read, or nothing new only since a read that failed: no lift yet. A press it can't read any more still
         * ends past the reports' gap, as lost (no click). */
        muse_input_touch_unread();
        if (down && now - last_us > TOUCH_GAP_US) {
            if (lv_indev_active() == indev) lv_indev_wait_release(indev);
            down = false;
            gone = true;
        }
    } else if (now - last_us > TOUCH_GAP_US) {
        missed = false;   /* nothing new on reads that worked for the whole gap */
        down = gone = false;
    } else if (gone) {
        muse_input_touch_unread();   /* nothing new since the lost press's finger was read: no lift yet */
    }
    data->point.x = last_x;
    data->point.y = last_y;
    data->state = down ? LV_INDEV_STATE_PRESSED : LV_INDEV_STATE_RELEASED;
}

static uint32_t tick_ms(void)
{
    return (uint32_t)(esp_timer_get_time() / 1000);
}

/* Before the panel's reset, which resets the touch controller too, as the
 * factory firmware has it. */
static esp_err_t touch_bus_start(i2c_master_bus_handle_t *bus)
{
    const i2c_master_bus_config_t bus_cfg = {
        .i2c_port = I2C_NUM_1,
        .sda_io_num = TP_SDA,
        .scl_io_num = TP_SCL,
        .clk_source = I2C_CLK_SRC_DEFAULT,
        .glitch_ignore_cnt = 7,
        .flags.enable_internal_pullup = true,
    };
    return i2c_new_master_bus(&bus_cfg, bus);
}

static esp_err_t touch_start(i2c_master_bus_handle_t bus)
{
    /* The controller stretches SCL while it composes an answer. */
    const i2c_device_config_t dev_cfg = {
        .dev_addr_length = I2C_ADDR_BIT_LEN_7,
        .device_address = TP_ADDR,
        .scl_speed_hz = 300000,
        .scl_wait_us = 200000,
    };
    ESP_RETURN_ON_ERROR(i2c_master_bus_add_device(bus, &dev_cfg, &s_tp), TAG, "touch device");
    return i2c_master_probe(bus, TP_ADDR, 50);
}

/* Runs on the LVGL task, so the panel's SPI interrupt lands on its core
 * (see muse_lcd_bands.h for why that matters). */
static esp_err_t lcd_start(void)
{
    const ledc_timer_config_t bl_timer = {
        .speed_mode = LEDC_LOW_SPEED_MODE,
        .duty_resolution = LEDC_TIMER_8_BIT,
        .timer_num = LEDC_TIMER_0,
        .freq_hz = 50000,
        .clk_cfg = LEDC_AUTO_CLK,
    };
    const ledc_channel_config_t bl_ch = {
        .gpio_num = LCD_BL,
        .speed_mode = LEDC_LOW_SPEED_MODE,
        .channel = LEDC_CHANNEL_0,
        .timer_sel = LEDC_TIMER_0,
        .duty = 255,               /* dimmest; BL_EN keeps it dark until the UI sets a level */
    };
    ESP_RETURN_ON_ERROR(ledc_timer_config(&bl_timer), TAG, "backlight timer");
    ESP_RETURN_ON_ERROR(ledc_channel_config(&bl_ch), TAG, "backlight");
    s_bl_ready = true;

    s_fb = heap_caps_malloc(LCD_W * LCD_H * 2, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT);
    s_chunk[0] = heap_caps_malloc(CHUNK_BYTES, MALLOC_CAP_DMA | MALLOC_CAP_INTERNAL);
    s_chunk[1] = heap_caps_malloc(CHUNK_BYTES, MALLOC_CAP_DMA | MALLOC_CAP_INTERNAL);
    s_chunk_free = xSemaphoreCreateCounting(2, 2);
    ESP_RETURN_ON_FALSE(s_fb && s_chunk[0] && s_chunk[1] && s_chunk_free, ESP_ERR_NO_MEM, TAG, "frame buffers");
    memset(s_fb, 0, LCD_W * LCD_H * 2);

    i2c_master_bus_handle_t tp_bus;
    esp_err_t tp_err = touch_bus_start(&tp_bus);

    const spi_bus_config_t bus = AXS15231B_PANEL_BUS_QSPI_CONFIG(LCD_SCLK, LCD_D0, LCD_D1, LCD_D2, LCD_D3, CHUNK_BYTES);
    ESP_RETURN_ON_ERROR(spi_bus_initialize(LCD_HOST, &bus, SPI_DMA_CH_AUTO), TAG, "lcd bus");
    esp_lcd_panel_io_handle_t io;
    const esp_lcd_panel_io_spi_config_t io_cfg = AXS15231B_PANEL_IO_QSPI_CONFIG(LCD_CS, on_chunk_sent, NULL);
    ESP_RETURN_ON_ERROR(esp_lcd_new_panel_io_spi(LCD_HOST, &io_cfg, &io), TAG, "lcd io");
    axs15231b_vendor_config_t vendor_cfg = {
        .init_cmds = s_lcd_init,
        .init_cmds_size = sizeof(s_lcd_init) / sizeof(s_lcd_init[0]),
        .flags.use_qspi_interface = 1,
    };
    const esp_lcd_panel_dev_config_t panel_cfg = {
        .reset_gpio_num = GPIO_NUM_NC,
        .rgb_ele_order = LCD_RGB_ELEMENT_ORDER_RGB,
        .bits_per_pixel = 16,
        .vendor_config = &vendor_cfg,
    };
    ESP_RETURN_ON_ERROR(esp_lcd_new_panel_axs15231b(io, &panel_cfg, &s_panel), TAG, "lcd panel");
    ESP_RETURN_ON_ERROR(exio_set(EXIO_LCD_RST, true), TAG, "lcd reset");
    vTaskDelay(pdMS_TO_TICKS(30));
    ESP_RETURN_ON_ERROR(exio_set(EXIO_LCD_RST, false), TAG, "lcd reset");
    vTaskDelay(pdMS_TO_TICKS(250));
    ESP_RETURN_ON_ERROR(exio_set(EXIO_LCD_RST, true), TAG, "lcd reset");
    vTaskDelay(pdMS_TO_TICKS(30));
    /* No esp_lcd_panel_disp_on_off(), here or later: the component sends 0x28
     * for "on", and on this in-cell glass that stops the touch scan. The init
     * list ends in 0x29. */
    ESP_RETURN_ON_ERROR(esp_lcd_panel_init(s_panel), TAG, "lcd init");

    lv_init();
    lv_tick_set_cb(tick_ms);
    s_disp = lv_display_create(DISP_W, DISP_H);
    ESP_RETURN_ON_FALSE(s_disp, ESP_ERR_NO_MEM, TAG, "lv display");
    /* The panel takes RGB565 big-endian over SPI. */
    lv_display_set_color_format(s_disp, LV_COLOR_FORMAT_RGB565_SWAPPED);
    lv_display_set_buffers(s_disp, s_fb, NULL, DISP_W * DISP_H * 2, LV_DISPLAY_RENDER_MODE_DIRECT);
    lv_display_set_flush_cb(s_disp, flush);

    if (tp_err == ESP_OK && touch_start(tp_bus) == ESP_OK) {
        s_indev = lv_indev_create();
        lv_indev_set_type(s_indev, LV_INDEV_TYPE_POINTER);
        lv_indev_set_read_cb(s_indev, touch_read);
        lv_indev_set_display(s_indev, s_disp);
    } else {
        ESP_LOGW(TAG, "touch controller not answering at 0x%02x", TP_ADDR);
    }
    return ESP_OK;
}

#if CONFIG_MUSE_CJK_FONT_NOTO
extern const lv_font_t muse_font_cjk_noto_16;
#define UI_ZH_FONT (&muse_font_cjk_noto_16)
#else
#define UI_ZH_FONT (&lv_font_montserrat_16)
#endif

typedef struct {
    lv_obj_t *cur;
    lv_obj_t *nxt;
    int h;
    char val[32];
} wheel_slot_t;

static wheel_slot_t s_digits[6]; /* H1, H2, M1, M2, S1, S2 */
static wheel_slot_t s_date_wheel;
static lv_obj_t *s_lbl_weather;
static lv_obj_t *s_btn_en;
static lv_obj_t *s_btn_zh;
static bool s_overlay_attached;
static bool s_lang_bar_attached;
static volatile bool s_lang_zh;
static float s_weather_temp = -999.0f;
static int s_weather_code = -1;
static volatile bool s_weather_dirty;

static void anim_y_cb(void *var, int32_t v)
{
    lv_obj_set_y((lv_obj_t *)var, v);
}

static void wheel_create(wheel_slot_t *w, lv_obj_t *parent, int x, int y, int width, int height,
                         const lv_font_t *font, uint32_t color_hex, const char *init_txt, bool center)
{
    lv_obj_t *clip = lv_obj_create(parent);
    lv_obj_remove_flag(clip, LV_OBJ_FLAG_CLICKABLE | LV_OBJ_FLAG_SCROLLABLE);
    lv_obj_set_pos(clip, x, y);
    lv_obj_set_size(clip, width, height);
    lv_obj_set_style_bg_opa(clip, LV_OPA_TRANSP, 0);
    lv_obj_set_style_border_width(clip, 0, 0);
    lv_obj_set_style_pad_all(clip, 0, 0);

    w->h = height;
    strncpy(w->val, init_txt, sizeof(w->val) - 1);
    w->val[sizeof(w->val) - 1] = '\0';

    w->cur = lv_label_create(clip);
    lv_obj_set_style_text_font(w->cur, font, 0);
    lv_obj_set_style_text_color(w->cur, lv_color_hex(color_hex), 0);
    lv_label_set_text(w->cur, init_txt);
    lv_obj_set_width(w->cur, width);
    lv_obj_set_style_text_align(w->cur, center ? LV_TEXT_ALIGN_CENTER : LV_TEXT_ALIGN_LEFT, 0);
    lv_obj_set_pos(w->cur, 0, 0);

    w->nxt = lv_label_create(clip);
    lv_obj_set_style_text_font(w->nxt, font, 0);
    lv_obj_set_style_text_color(w->nxt, lv_color_hex(color_hex), 0);
    lv_label_set_text(w->nxt, init_txt);
    lv_obj_set_width(w->nxt, width);
    lv_obj_set_style_text_align(w->nxt, center ? LV_TEXT_ALIGN_CENTER : LV_TEXT_ALIGN_LEFT, 0);
    lv_obj_set_pos(w->nxt, 0, height);
}

static void wheel_set(wheel_slot_t *w, const char *txt)
{
    if (!w->cur || !w->nxt || strcmp(w->val, txt) == 0) {
        return;
    }
    strncpy(w->val, txt, sizeof(w->val) - 1);
    w->val[sizeof(w->val) - 1] = '\0';

    lv_label_set_text(w->nxt, txt);
    lv_obj_set_y(w->nxt, w->h);

    lv_anim_t a_out;
    lv_anim_init(&a_out);
    lv_anim_set_var(&a_out, w->cur);
    lv_anim_set_values(&a_out, 0, -w->h);
    lv_anim_set_duration(&a_out, 280);
    lv_anim_set_path_cb(&a_out, lv_anim_path_ease_out);
    lv_anim_set_exec_cb(&a_out, anim_y_cb);
    lv_anim_start(&a_out);

    lv_anim_t a_in;
    lv_anim_init(&a_in);
    lv_anim_set_var(&a_in, w->nxt);
    lv_anim_set_values(&a_in, w->h, 0);
    lv_anim_set_duration(&a_in, 280);
    lv_anim_set_path_cb(&a_in, lv_anim_path_ease_out);
    lv_anim_set_exec_cb(&a_in, anim_y_cb);
    lv_anim_start(&a_in);

    lv_obj_t *tmp = w->cur;
    w->cur = w->nxt;
    w->nxt = tmp;
}

static const char *wmo_to_str(int code, bool zh)
{
    if (zh) {
        if (code == 0) return "晴";
        if (code <= 3) return "多云";
        if (code == 45 || code == 48) return "雾";
        if (code >= 51 && code <= 67) return "雨";
        if (code >= 71 && code <= 77) return "雪";
        if (code >= 80 && code <= 82) return "阵雨";
        if (code >= 95) return "雷雨";
        return "晴";
    }
    if (code == 0) return "Sunny";
    if (code <= 3) return "Cloudy";
    if (code == 45 || code == 48) return "Fog";
    if (code >= 51 && code <= 67) return "Rain";
    if (code >= 71 && code <= 77) return "Snow";
    if (code >= 80 && code <= 82) return "Showers";
    if (code >= 95) return "Storm";
    return "Clear";
}

static bool wifi_has_ip(void)
{
    esp_netif_t *netif = esp_netif_get_handle_from_ifkey("WIFI_STA_DEF");
    if (!netif) return false;
    esp_netif_ip_info_t info;
    return esp_netif_get_ip_info(netif, &info) == ESP_OK && info.ip.addr != 0;
}

static void weather_fetch_once(void)
{
    static const char *url =
        "https://api.open-meteo.com/v1/forecast?latitude=-36.85&longitude=174.76"
        "&current=temperature_2m,weather_code&timezone=Pacific%2FAuckland";
    esp_http_client_config_t cfg = {
        .url = url,
        .timeout_ms = 8000,
        .crt_bundle_attach = esp_crt_bundle_attach,
    };
    esp_http_client_handle_t client = esp_http_client_init(&cfg);
    if (!client) return;

    if (esp_http_client_open(client, 0) == ESP_OK) {
        esp_http_client_fetch_headers(client);
        char buf[1024];
        int n = esp_http_client_read(client, buf, sizeof(buf) - 1);
        if (n > 0) {
            buf[n] = '\0';
            const char *cur = strstr(buf, "\"current\":");
            if (cur) {
                const char *tp = strstr(cur, "\"temperature_2m\":");
                const char *wc = strstr(cur, "\"weather_code\":");
                if (tp && wc) {
                    s_weather_temp = strtof(tp + 17, NULL);
                    s_weather_code = atoi(wc + 15);
                    s_weather_dirty = true;
                    ESP_LOGI(TAG, "Weather updated: %.1fC (%d)", s_weather_temp, s_weather_code);
                }
            }
        }
    }
    esp_http_client_close(client);
    esp_http_client_cleanup(client);
}

static void weather_sntp_task(void *arg)
{
    (void)arg;
    setenv("TZ", "NZST-12NZDT,M9.5.0,M4.1.0/3", 1);
    tzset();
    while (!wifi_has_ip()) {
        vTaskDelay(pdMS_TO_TICKS(1000));
    }
    if (!esp_sntp_enabled()) {
        esp_sntp_setoperatingmode(ESP_SNTP_OPMODE_POLL);
        esp_sntp_setservername(0, "pool.ntp.org");
        esp_sntp_init();
    }
    for (;;) {
        if (wifi_has_ip()) {
            weather_fetch_once();
        }
        vTaskDelay(pdMS_TO_TICKS(s_weather_code < 0 ? 15000 : 900000));
    }
}

static void update_weather_label(void)
{
    if (!s_lbl_weather) return;
    char buf[64];
    if (s_lang_zh) {
        lv_obj_set_style_text_font(s_lbl_weather, UI_ZH_FONT, 0);
        if (s_weather_code >= 0) {
            snprintf(buf, sizeof(buf), "奥克兰  %.1f°C  %s", s_weather_temp, wmo_to_str(s_weather_code, true));
        } else {
            snprintf(buf, sizeof(buf), "奥克兰  天气加载中...");
        }
    } else {
        lv_obj_set_style_text_font(s_lbl_weather, &lv_font_montserrat_16, 0);
        if (s_weather_code >= 0) {
            snprintf(buf, sizeof(buf), "Auckland  %.1fC  %s", s_weather_temp, wmo_to_str(s_weather_code, false));
        } else {
            snprintf(buf, sizeof(buf), "Auckland  Loading...");
        }
    }
    lv_label_set_text(s_lbl_weather, buf);
}

static void update_lang_buttons(void)
{
    if (!s_btn_en || !s_btn_zh) return;
    lv_obj_set_style_bg_color(s_btn_en, lv_color_hex(s_lang_zh ? 0x1A2D40 : 0x4FC3F7), 0);
    lv_obj_set_style_bg_color(s_btn_zh, lv_color_hex(s_lang_zh ? 0x4FC3F7 : 0x1A2D40), 0);
}

static void lang_en_cb(lv_event_t *e)
{
    (void)e;
    s_lang_zh = false;
    update_lang_buttons();
    s_weather_dirty = true;
}

static void lang_zh_cb(lv_event_t *e)
{
    (void)e;
    s_lang_zh = true;
    update_lang_buttons();
    s_weather_dirty = true;
}

static void attach_home_overlay(lv_obj_t *face)
{
    /* Sleek frosted-dark card attached directly to s_face so it slides off with Muse! */
    lv_obj_t *card = lv_obj_create(face);
    lv_obj_remove_flag(card, LV_OBJ_FLAG_CLICKABLE | LV_OBJ_FLAG_SCROLLABLE);
    lv_obj_set_pos(card, 12, 12);
    lv_obj_set_size(card, 232, 148);
    lv_obj_set_style_bg_color(card, lv_color_hex(0x0B1928), 0);
    lv_obj_set_style_bg_opa(card, LV_OPA_50, 0);
    lv_obj_set_style_border_color(card, lv_color_hex(0xB3E5FC), 0);
    lv_obj_set_style_border_opa(card, LV_OPA_30, 0);
    lv_obj_set_style_border_width(card, 1, 0);
    lv_obj_set_style_radius(card, 16, 0);
    lv_obj_set_style_pad_all(card, 12, 0);

    /* Evenly spaced, centered HH:MM:SS rolling wheels (36px Montserrat) */
    const int dw = 26, cw = 12, dh = 42;
    int x = 14;
    wheel_create(&s_digits[0], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xFFFFFF, "-", true); x += dw;
    wheel_create(&s_digits[1], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xFFFFFF, "-", true); x += dw;

    lv_obj_t *c1 = lv_label_create(card);
    lv_obj_set_style_text_font(c1, &lv_font_montserrat_36, 0);
    lv_obj_set_style_text_color(c1, lv_color_hex(0x81D4FA), 0);
    lv_label_set_text(c1, ":");
    lv_obj_set_width(c1, cw);
    lv_obj_set_style_text_align(c1, LV_TEXT_ALIGN_CENTER, 0);
    lv_obj_set_pos(c1, x, -1);
    x += cw;

    wheel_create(&s_digits[2], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xFFFFFF, "-", true); x += dw;
    wheel_create(&s_digits[3], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xFFFFFF, "-", true); x += dw;

    lv_obj_t *c2 = lv_label_create(card);
    lv_obj_set_style_text_font(c2, &lv_font_montserrat_36, 0);
    lv_obj_set_style_text_color(c2, lv_color_hex(0x81D4FA), 0);
    lv_label_set_text(c2, ":");
    lv_obj_set_width(c2, cw);
    lv_obj_set_style_text_align(c2, LV_TEXT_ALIGN_CENTER, 0);
    lv_obj_set_pos(c2, x, -1);
    x += cw;

    wheel_create(&s_digits[4], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xB3E5FC, "-", true); x += dw;
    wheel_create(&s_digits[5], card, x, 2, dw, dh, &lv_font_montserrat_36, 0xB3E5FC, "-", true);

    /* Rolling Date (20px) */
    wheel_create(&s_date_wheel, card, 0, 56, 206, 26, &lv_font_montserrat_20, 0xE1F5FE, "NZ Time", true);

    /* Weather (16px) */
    s_lbl_weather = lv_label_create(card);
    lv_obj_set_width(s_lbl_weather, 206);
    lv_obj_set_style_text_align(s_lbl_weather, LV_TEXT_ALIGN_CENTER, 0);
    lv_obj_set_style_text_color(s_lbl_weather, lv_color_hex(0xFFE082), 0);
    lv_obj_set_pos(s_lbl_weather, 0, 94);
    update_weather_label();

    s_overlay_attached = true;
}

static void attach_settings_lang_bar(lv_obj_t *settings)
{
    /* Clean English / 中文 language bar at top-right of the Settings page */
    lv_obj_t *bar = lv_obj_create(settings);
    lv_obj_remove_flag(bar, LV_OBJ_FLAG_SCROLLABLE);
    lv_obj_set_size(bar, 176, 40);
    lv_obj_align(bar, LV_ALIGN_TOP_RIGHT, -12, 8);
    lv_obj_set_style_bg_color(bar, lv_color_hex(0x0E1C2A), 0);
    lv_obj_set_style_bg_opa(bar, LV_OPA_80, 0);
    lv_obj_set_style_border_color(bar, lv_color_hex(0x4FC3F7), 0);
    lv_obj_set_style_border_opa(bar, LV_OPA_40, 0);
    lv_obj_set_style_border_width(bar, 1, 0);
    lv_obj_set_style_radius(bar, 12, 0);
    lv_obj_set_style_pad_all(bar, 4, 0);

    s_btn_en = lv_button_create(bar);
    lv_obj_set_size(s_btn_en, 80, 30);
    lv_obj_align(s_btn_en, LV_ALIGN_LEFT_MID, 0, 0);
    lv_obj_set_style_radius(s_btn_en, 8, 0);
    lv_obj_add_event_cb(s_btn_en, lang_en_cb, LV_EVENT_CLICKED, NULL);
    lv_obj_t *len = lv_label_create(s_btn_en);
    lv_obj_set_style_text_font(len, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(len, lv_color_hex(0xFFFFFF), 0);
    lv_label_set_text(len, "English");
    lv_obj_center(len);

    s_btn_zh = lv_button_create(bar);
    lv_obj_set_size(s_btn_zh, 80, 30);
    lv_obj_align(s_btn_zh, LV_ALIGN_RIGHT_MID, 0, 0);
    lv_obj_set_style_radius(s_btn_zh, 8, 0);
    lv_obj_add_event_cb(s_btn_zh, lang_zh_cb, LV_EVENT_CLICKED, NULL);
    lv_obj_t *lzh = lv_label_create(s_btn_zh);
    lv_obj_set_style_text_font(lzh, UI_ZH_FONT, 0);
    lv_obj_set_style_text_color(lzh, lv_color_hex(0xFFFFFF), 0);
    lv_label_set_text(lzh, "中文");
    lv_obj_center(lzh);

    update_lang_buttons();
    s_lang_bar_attached = true;
}

static void overlay_tick(void)
{
    if (!s_overlay_attached) {
        lv_obj_t *face = muse_ui_get_face_tile();
        if (face) {
            attach_home_overlay(face);
        }
    }
    if (!s_lang_bar_attached) {
        lv_obj_t *settings = muse_ui_get_settings_tile();
        if (settings) {
            attach_settings_lang_bar(settings);
        }
    }

    int dim = muse_ui_get_scroll_dim_pct();
    if (dim != s_bg_dim_pct) {
        s_bg_dim_pct = dim;
        lv_obj_t *scr = lv_display_get_screen_active(s_disp);
        if (scr) {
            lv_obj_invalidate(scr);
        }
    }

    if (!s_overlay_attached) {
        return;
    }

    static int64_t last_clock_us;
    int64_t now_us = esp_timer_get_time();
    if (now_us - last_clock_us >= 500000) {
        last_clock_us = now_us;
        time_t now;
        struct tm tm_now;
        time(&now);
        localtime_r(&now, &tm_now);
        if (tm_now.tm_year >= 120) {
            char d0[2] = { (char)('0' + tm_now.tm_hour / 10), 0 };
            char d1[2] = { (char)('0' + tm_now.tm_hour % 10), 0 };
            char d2[2] = { (char)('0' + tm_now.tm_min / 10), 0 };
            char d3[2] = { (char)('0' + tm_now.tm_min % 10), 0 };
            char d4[2] = { (char)('0' + tm_now.tm_sec / 10), 0 };
            char d5[2] = { (char)('0' + tm_now.tm_sec % 10), 0 };
            wheel_set(&s_digits[0], d0);
            wheel_set(&s_digits[1], d1);
            wheel_set(&s_digits[2], d2);
            wheel_set(&s_digits[3], d3);
            wheel_set(&s_digits[4], d4);
            wheel_set(&s_digits[5], d5);

            char dbuf[32];
            if (s_lang_zh) {
                static const char *wd_zh[] = { "周日", "周一", "周二", "周三", "周四", "周五", "周六" };
                lv_obj_set_style_text_font(s_date_wheel.cur, UI_ZH_FONT, 0);
                lv_obj_set_style_text_font(s_date_wheel.nxt, UI_ZH_FONT, 0);
                snprintf(dbuf, sizeof(dbuf), "%d月%d日  %s", tm_now.tm_mon + 1, tm_now.tm_mday, wd_zh[tm_now.tm_wday % 7]);
            } else {
                static const char *wd_en[] = { "Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat" };
                static const char *mo_en[] = { "Jan", "Feb", "Mar", "Apr", "May", "Jun",
                                               "Jul", "Aug", "Sep", "Oct", "Nov", "Dec" };
                lv_obj_set_style_text_font(s_date_wheel.cur, &lv_font_montserrat_20, 0);
                lv_obj_set_style_text_font(s_date_wheel.nxt, &lv_font_montserrat_20, 0);
                snprintf(dbuf, sizeof(dbuf), "%s %d  %s", mo_en[tm_now.tm_mon % 12], tm_now.tm_mday, wd_en[tm_now.tm_wday % 7]);
            }
            wheel_set(&s_date_wheel, dbuf);
        }
    }
    if (s_weather_dirty) {
        s_weather_dirty = false;
        update_weather_label();
    }
}

static void lvgl_task(void *arg)
{
    (void)arg;
    s_start_err = lcd_start();
    if (s_start_err == ESP_OK) {
        xTaskCreatePinnedToCoreWithCaps(weather_sntp_task, "weather", 6144, NULL, 2, NULL, 0, MUSE_BIG_CAPS);
    }
    xSemaphoreGive(s_started);
    if (s_start_err != ESP_OK) {
        vTaskDelete(NULL);
    }
    for (;;) {
        xSemaphoreTakeRecursive(s_lv_lock, portMAX_DELAY);
        overlay_tick();
        if (imu_poll_flip()) {
            lv_obj_t *scr = lv_display_get_screen_active(s_disp);
            if (scr) {
                lv_obj_invalidate(scr);
            }
        }
        uint32_t ms = lv_timer_handler();
        xSemaphoreGiveRecursive(s_lv_lock);
        ms = ms < 5 ? 5 : ms > 50 ? 50 : ms;
        vTaskDelay(pdMS_TO_TICKS(ms) ? pdMS_TO_TICKS(ms) : 1);
    }
}

static lv_display_t *display_start(lv_indev_t **touch)
{
    s_lv_lock = xSemaphoreCreateRecursiveMutex();
    s_started = xSemaphoreCreateBinary();
    if (!s_lv_lock || !s_started ||
        xTaskCreatePinnedToCoreWithCaps(lvgl_task, "lvgl", 8192, NULL, MUSE_UI_PRIORITY, NULL, MUSE_UI_CORE,
                                        MUSE_BIG_CAPS) != pdPASS) {
        return NULL;
    }
    xSemaphoreTake(s_started, portMAX_DELAY);
    if (s_start_err != ESP_OK) {
        return NULL;
    }
    *touch = s_indev;
    return s_disp;
}

static bool display_lock(int timeout_ms)
{
    return xSemaphoreTakeRecursive(s_lv_lock, timeout_ms < 0 ? portMAX_DELAY : pdMS_TO_TICKS(timeout_ms)) == pdTRUE;
}

static void display_unlock(void)
{
    xSemaphoreGiveRecursive(s_lv_lock);
}

/* The factory firmware writes 255 - brightness; BL_EN gates the boost. */
static void set_brightness(int pct)
{
    if (!s_bl_ready) {
        return;
    }
    ledc_set_duty(LEDC_LOW_SPEED_MODE, LEDC_CHANNEL_0, (100 - pct) * 255 / 100);
    ledc_update_duty(LEDC_LOW_SPEED_MODE, LEDC_CHANNEL_0);
    exio_set(EXIO_BL_EN, pct > 0);
}

/* ES8311 out and ES7210 in on one duplex I2S bus with MCLK. The amp's enable
 * is on the expander, which the ES8311 driver drives as its PA pin. */
static esp_err_t audio_init(esp_codec_dev_handle_t *spk, esp_codec_dev_handle_t *mic)
{
    i2s_chan_handle_t tx, rx;
    i2s_chan_config_t chan_cfg = I2S_CHANNEL_DEFAULT_CONFIG(I2S_NUM_0, I2S_ROLE_MASTER);
    chan_cfg.auto_clear = true;
    ESP_RETURN_ON_ERROR(i2s_new_channel(&chan_cfg, &tx, &rx), TAG, "i2s channel");
    const i2s_std_config_t std_cfg = {
        .clk_cfg = I2S_STD_CLK_DEFAULT_CONFIG(MUSE_AUDIO_RATE),
        .slot_cfg = I2S_STD_PHILIPS_SLOT_DEFAULT_CONFIG(I2S_DATA_BIT_WIDTH_16BIT, I2S_SLOT_MODE_STEREO),
        .gpio_cfg = {
            .mclk = I2S_MCLK,
            .bclk = I2S_BCLK,
            .ws = I2S_WS,
            .dout = I2S_DOUT,
            .din = I2S_DIN,
        },
    };
    ESP_RETURN_ON_ERROR(i2s_channel_init_std_mode(tx, &std_cfg), TAG, "i2s tx");
    ESP_RETURN_ON_ERROR(i2s_channel_init_std_mode(rx, &std_cfg), TAG, "i2s rx");
    ESP_RETURN_ON_ERROR(i2s_channel_enable(tx), TAG, "i2s tx on");
    ESP_RETURN_ON_ERROR(i2s_channel_enable(rx), TAG, "i2s rx on");

    audio_codec_i2s_cfg_t i2s_cfg = { .port = I2S_NUM_0, .rx_handle = rx, .tx_handle = tx };
    const audio_codec_data_if_t *data_if = audio_codec_new_i2s_data(&i2s_cfg);
    audio_codec_i2c_cfg_t dac_i2c = { .port = I2C_NUM_0, .addr = ES8311_CODEC_DEFAULT_ADDR, .bus_handle = s_i2c };
    audio_codec_i2c_cfg_t adc_i2c = { .port = I2C_NUM_0, .addr = ES7210_CODEC_DEFAULT_ADDR, .bus_handle = s_i2c };
    const audio_codec_ctrl_if_t *dac_ctrl = audio_codec_new_i2c_ctrl(&dac_i2c);
    const audio_codec_ctrl_if_t *adc_ctrl = audio_codec_new_i2c_ctrl(&adc_i2c);
    ESP_RETURN_ON_FALSE(data_if && dac_ctrl && adc_ctrl, ESP_ERR_NO_MEM, TAG, "codec interfaces");

    es8311_codec_cfg_t dac_cfg = {
        .ctrl_if = dac_ctrl,
        .gpio_if = &s_exio_gpio,
        .codec_mode = ESP_CODEC_DEV_WORK_MODE_DAC,
        .pa_pin = EXIO_PA_EN,
        .use_mclk = true,
        .hw_gain = { .pa_voltage = 5.0, .codec_dac_voltage = 3.3 },
    };
    const audio_codec_if_t *dac = es8311_codec_new(&dac_cfg);
    ESP_RETURN_ON_FALSE(dac, ESP_FAIL, TAG, "ES8311 not responding");
    es7210_codec_cfg_t adc_cfg = {
        .ctrl_if = adc_ctrl,
        .mic_selected = ES7210_SEL_MIC1 | ES7210_SEL_MIC2,
    };
    const audio_codec_if_t *adc = es7210_codec_new(&adc_cfg);
    ESP_RETURN_ON_FALSE(adc, ESP_FAIL, TAG, "ES7210 not responding");

    esp_codec_dev_cfg_t out_cfg = { .dev_type = ESP_CODEC_DEV_TYPE_OUT, .codec_if = dac, .data_if = data_if };
    esp_codec_dev_cfg_t in_cfg = { .dev_type = ESP_CODEC_DEV_TYPE_IN, .codec_if = adc, .data_if = data_if };
    *spk = esp_codec_dev_new(&out_cfg);
    *mic = esp_codec_dev_new(&in_cfg);
    return *spk && *mic ? ESP_OK : ESP_FAIL;
}

static void set_mic_gain(esp_codec_dev_handle_t mic, int db)
{
    /* ES7210 PGA steps are 3 dB; snap so the UI shows what's applied. */
    db = (db / 3) * 3;
    /* esp_codec_dev rounds 33 dB down to 30; the next real step up is 34.5. */
    esp_codec_dev_set_in_gain(mic, db == 33 ? 34.5f : (float)db);
}

static unsigned poll_buttons(void)
{
    unsigned talk = muse_input_press_seen_for(muse_gpio_button_poll(&s_talk));   /* each key's press its own */
    return talk | muse_input_press_seen_for(muse_gpio_button_poll(&s_pwr) << 2);
}

/* VBAT x 3. No charger status or VBUS sense reaches the ESP32; USB counts
 * only with a host on the other end. */
static esp_err_t read_power(muse_power_t *out)
{
    out->usb = usb_serial_jtag_is_connected();
    out->charging = false;
    if (!s_cali) {
        out->battery_mv = 0;
        out->battery_pct = -1;
        return ESP_OK;
    }
    int sum = 0;
    for (int i = 0; i < 8; i++) {
        int raw;
        ESP_RETURN_ON_ERROR(adc_oneshot_read(s_adc, BATT_ADC, &raw), TAG, "adc read");
        sum += raw;
    }
    int mv;
    ESP_RETURN_ON_ERROR(adc_cali_raw_to_voltage(s_cali, sum / 8, &mv), TAG, "adc calibration");
    int v = mv * 3;
    out->battery_mv = v;
    if (v < 2500) {
        out->battery_pct = -1;     /* no cell: the divider reads near zero */
        return ESP_OK;
    }
    /* The Watcher's LiPo curve, as on the StickS3. */
    int pct = (-v * v + 9016 * v - 19189000) / 10000;
    out->battery_pct = pct < 0 ? 0 : pct > 100 ? 100 : pct;
    return ESP_OK;
}

/*
 * Screen and amp off, the battery switch let go: on battery the board goes
 * dark once PWR is released. On USB it stays powered, so it deep-sleeps until
 * PWR is pressed.
 */
static esp_err_t power_off(void)
{
    set_brightness(0);
    exio_set(EXIO_PA_EN, false);
    exio_set(EXIO_SYS_EN, false);
    while (gpio_get_level(PWR_GPIO) == 0 || gpio_get_level(TALK_GPIO) == 0) {
        vTaskDelay(pdMS_TO_TICKS(20));
    }
    vTaskDelay(pdMS_TO_TICKS(50));
    ESP_RETURN_ON_ERROR(esp_sleep_enable_ext0_wakeup(PWR_GPIO, 0), TAG, "power button wake");
    /* Keep PWR's pull-up through deep sleep, as while awake (muse_gpio_button_init). */
    rtc_gpio_pullup_en(PWR_GPIO);
    rtc_gpio_pulldown_dis(PWR_GPIO);
    esp_deep_sleep_start();
    return ESP_FAIL;
}

static const muse_board_t s_board = {
    .name = "Waveshare ESP32-S3-Touch-LCD-3.49",
    .width = DISP_W,
    .height = DISP_H,
    .round = false,
    .touch = true,
    .diagonal_in = 3.49f,
    .talk_button = "boot",
    .aux_button = "pwr",
    .talk_hint = { LV_ALIGN_TOP_MID, 600 - DISP_W / 2, 8 },
    .aux_hint = { LV_ALIGN_TOP_MID, 530 - DISP_W / 2, 8 },
    .frame_ms = 40,
    .avatar_px = 116,
    .init = init,
    .display_start = display_start,
    .display_lock = display_lock,
    .display_unlock = display_unlock,
    .set_brightness = set_brightness,
    .audio_init = audio_init,
    .mic_slot = -1,             /* two mics, one on each slot */
    .set_mic_gain = set_mic_gain,
    .poll_buttons = poll_buttons,
    .read_power = read_power,
    .power_off = power_off,
};

/* Home Link's app_main starts Muse with this board (main/main.c). */
const muse_board_t *muse_board_get(void)
{
    return &s_board;
}

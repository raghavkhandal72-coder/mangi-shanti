// Flagship 05: Verified AIDC EAN-13 Checksum & TSC Thermal Label Geometry
// Maxima Engineering domain showcase: proves 13-digit GS1 EAN-13 validity and physical
// 95-module thermal print head bounding-box fit inside a 100mm x 150mm 203-DPI label roll.

record LabelGeometry {
    width_mm: u16,
    height_mm: u16,
    dpi_per_mm: u16,
    x_dots: u16,
    y_dots: u16,
    bar_h: u16,
    narrow: u16,
    invariant {
        width_mm >= 10 && width_mm <= 120
        && height_mm >= 10 && height_mm <= 300
        && (dpi_per_mm == 8 || dpi_per_mm == 12)
        && bar_h >= 16 && bar_h <= 800
        && narrow >= 1 && narrow <= 4
        && x_dots + 95 * narrow <= width_mm * dpi_per_mm
        && y_dots + bar_h + 24 <= height_mm * dpi_per_mm
    }
}

@total
@never_panics
pub fn make_shipping_label(x_dots: u16, y_dots: u16, bar_h: u16, narrow: u16) -> LabelGeometry
    uses []
    requires {
        bar_h >= 16 && bar_h <= 800
        && narrow >= 1 && narrow <= 4
        && x_dots + 95 * narrow <= 800
        && y_dots + bar_h + 24 <= 1200
    }
    ensures { result.width_mm == 100 && result.height_mm == 150 && result.dpi_per_mm == 8 }
{
    LabelGeometry {
        width_mm: 100,
        height_mm: 150,
        dpi_per_mm: 8,
        x_dots: x_dots,
        y_dots: y_dots,
        bar_h: bar_h,
        narrow: narrow,
    }
}

@total
@never_panics
pub fn verify_ean13_ascii(code: bytes) -> bool
    uses []
{
    if len(code) != 13 {
        return false;
    }
    let mut weight: u8 = 1;
    let mut sum: u8 = 0;
    let mut i: u64 = 0;

    while i < 12
        invariant { i <= 12 && len(code) == 13 && weight >= 1 && weight <= 3 && sum < 10 }
        decreases { 12 - i }
    {
        let b: u8 = code[i];
        if b < 48 || b > 57 {
            return false;
        }
        let d: u8 = b - 48;
        sum = (sum + weight * d) % 10;
        weight = 4 - weight;
        i += 1;
    }

    let chk_b: u8 = code[12];
    if chk_b < 48 || chk_b > 57 {
        return false;
    }
    let expected: u8 = (10 - sum) % 10;
    (chk_b - 48) == expected
}

@test aidc_label_and_ean13_check {
    let lbl = make_shipping_label(80, 140, 160, 3);
    assert!(lbl.x_dots == 80 && lbl.bar_h == 160);
    assert!(verify_ean13_ascii(b"8901234567890"));
    assert!(verify_ean13_ascii(b"4006381333931"));
    assert!(!verify_ean13_ascii(b"8901234567899"));
}

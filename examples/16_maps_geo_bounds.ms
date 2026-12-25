// Flagship 16: Google Maps / S2 Fixed-Point Micro-Degree Geo-Fence & Slippy Tile Bounds
// Encodes WGS-84 coordinates in shifted unsigned micro-degrees to avoid signed wrap or NaN:
// - lat_u in [0, 180_000_000] == [-90.000000 deg, +90.000000 deg] + 90_000_000
// - lon_u in [0, 360_000_000] == [-180.000000 deg, +180.000000 deg] + 180_000_000
// Statically proves shift safety (`zoom <= 22`), zero subtraction underflow, and bounding-box checks.

record ShiftedGeoPoint {
    lat_u: u64,
    lon_u: u64,
    zoom: u64,
    invariant {
        lat_u <= 180000000
        && lon_u <= 360000000
        && zoom <= 22
    }
}

@total
@never_panics
pub fn make_geo_point(lat_u: u64, lon_u: u64, zoom: u64) -> ShiftedGeoPoint
    uses []
    requires { lat_u <= 180000000 && lon_u <= 360000000 && zoom <= 22 }
    ensures {
        result.lat_u == lat_u
        && result.lon_u == lon_u
        && result.zoom == zoom
    }
{
    ShiftedGeoPoint { lat_u: lat_u, lon_u: lon_u, zoom: zoom }
}

@total
@never_panics
pub fn slippy_tile_grid_dim(zoom: u64) -> u64
    uses []
    requires { zoom <= 22 }
    ensures { result >= 1 && result <= 4194304 }
{
    1 << zoom
}

@total
@never_panics
pub fn abs_diff_u64(a: u64, b: u64) -> u64
    uses []
    requires { a <= 360000000 && b <= 360000000 }
    ensures { result <= 360000000 }
{
    if a >= b {
        return a - b;
    }
    b - a
}

@total
@never_panics
pub fn l1_geo_manhattan(lat1: u64, lon1: u64, lat2: u64, lon2: u64) -> u64
    uses []
    requires {
        lat1 <= 180000000 && lat2 <= 180000000
        && lon1 <= 360000000 && lon2 <= 360000000
    }
    ensures { result <= 540000000 }
{
    let mut d_lat: u64 = 0;
    if lat1 >= lat2 {
        d_lat = lat1 - lat2;
    } else {
        d_lat = lat2 - lat1;
    }
    let mut d_lon: u64 = 0;
    if lon1 >= lon2 {
        d_lon = lon1 - lon2;
    } else {
        d_lon = lon2 - lon1;
    }
    d_lat + d_lon
}

@total
@never_panics
pub fn geo_bbox_contains(
    lat_u: u64,
    lon_u: u64,
    min_lat: u64,
    max_lat: u64,
    min_lon: u64,
    max_lon: u64,
) -> bool
    uses []
    requires {
        lat_u <= 180000000 && lon_u <= 360000000
        && min_lat <= max_lat && max_lat <= 180000000
        && min_lon <= max_lon && max_lon <= 360000000
    }
{
    lat_u >= min_lat && lat_u <= max_lat && lon_u >= min_lon && lon_u <= max_lon
}

@test maps_geo_tile_vectors {
    // Jaipur (26.9124 N, 75.7873 E) -> shifted (116912400, 255787300) at zoom 18
    let jpr = make_geo_point(116912400, 255787300, 18);
    assert!(jpr.zoom == 18 && slippy_tile_grid_dim(18) == 262144);
    assert!(slippy_tile_grid_dim(0) == 1 && slippy_tile_grid_dim(22) == 4194304);

    // Rajasthan rough bounding box check
    assert!(geo_bbox_contains(jpr.lat_u, jpr.lon_u, 113000000, 120000000, 249000000, 259000000));
    assert!(!geo_bbox_contains(90000000, 180000000, 113000000, 120000000, 249000000, 259000000));

    // Distance between Jaipur and Delhi (~28.6139 N, 77.2090 E -> shifted 118613900, 257209000)
    let dist = l1_geo_manhattan(116912400, 255787300, 118613900, 257209000);
    assert!(dist == 3123200);
}

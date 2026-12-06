# Positive widths for generic integers

The [positive program](positive/main.omg) declares `keep<const N: u64>` over `u<N>` and requires `N > 0`. It returns 17 unchanged at width 13.

The [unproved-width twin](invalid_unproved_width/main.omg) makes the same call at width 13 but removes the declaration’s requirement. The checker must reject the generic declaration because `N` could be zero.

The [zero-width twin](invalid_width/main.omg) keeps the proven declaration and the width-13 call. It changes only the type of the local variable `v` to `u<0>`. The compiler must reject that concrete width. [Width-indexed integers](../../../../wiki/spec/language/numeric_values.md#width-indexed-integers)

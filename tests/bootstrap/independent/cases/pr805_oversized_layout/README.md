# pr805_oversized_layout

Positive and fail-closed negative twins for `OmegaDataLayoutStatus::Oversized`: affine records and nested/array fields exceeding the `i32` Alpha VM layout limit (`omega_layout_limit() = 2,147,483,640`) validate structure and duplicate field names while failing closed for `[copy]`, `[linear]`, and value use.

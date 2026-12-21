# pr807_sum_run_live_layout

Positive and fail-closed negative twins for domain-qualified `[linear]` sum case payloads (including applied generic linear records such as `Run<P, T> in Run::Live<P, T>`): affine sums mark the container `BorrowOnly` while leaving `field_types[65536 + slot] == 0` so construction/projection cannot strip the domain, `check_public_interfaces::plain_payload_type` validates carrier and type-argument visibility, and `[copy]` sums, non-linear bases, mismatched carriers, wrong arities, duplicate payload fields, private arguments, and construction attempts fail closed.

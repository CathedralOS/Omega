# Boolean representation loan

The [positive sample](local/main.omg) borrows a byte containing `2u8` as `@bool`. The read proves membership in `TrueOnly`. The program exits 0 when the value is true and the backing byte still holds `2u8`.

The [value-domain twin](invalid_local/main.omg) tries to prove the same read belongs to `FalseOnly`. The [reference-domain twin](invalid_recast/main.omg) tries to establish `FalseOnly` directly on the borrowed storage. The [binding twin](invalid_binding/main.omg) puts the same restriction on the destination alone. A [shared recast](../../../../wiki/spec/layouts/recasts.md#shared-and-mutable-views) cannot grant that domain.

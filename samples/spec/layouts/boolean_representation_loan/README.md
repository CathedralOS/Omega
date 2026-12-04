# Boolean representation loan

Both programs borrow a local byte as `@bool` and branch on the value read through that reference. The positive stores `1u8`, reads `true`, and exits 0. Its twin stores `2u8`. Forming the loan requires proof that the stored byte represents a Boolean.

[Positive](local/main.omg) · [Intended-invalid twin](invalid_local/main.omg) · [Representation-compatible recasts](../../../../wiki/spec/layouts/recasts.md)

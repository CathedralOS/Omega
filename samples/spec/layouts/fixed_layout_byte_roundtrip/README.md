# Guarded fixed-layout byte roundtrip

The programs copy a 40-byte payload between the five interior words of two
seven-word arrays. The payload has fields at byte offsets 0, 16 and 32.
Each decoder reads the middle field while it holds exclusive access. It can
lend the whole payload once that field is at least 42. The caller checks the
three field values and the words on either side of both regions.
[Exclusive storage recasts](../../../../wiki/spec/layouts/recasts.md#deferred-establishment-on-exclusive-storage-casts)

| Source | What it exercises |
| --- | --- |
| [Local decoder](local/main.omg) | Keeps the decoded result in a local whose lifetime is tied to the destination. |
| [Unchecked local decoder](invalid_local/main.omg) | Replaces the field guard with `true` before returning the view. |
| [Selected decoder](target_body/main.omg) | Keeps the result in a record field. The selected provider must return a view for 42 and no view for 41. |
| [Unchecked selected decoder](invalid_target_body/main.omg) | Removes the same field guard in the selected implementation. |

Run all four projects with `./target/release/xtask sample-gate --target linux_x86_64 --filter samples/spec/layouts/fixed_layout_byte_roundtrip`.
The two unchecked decoders must be refused when they return the unestablished view.

[Historical host runs and the earlier sample set](https://github.com/CathedralOS/Omega/blob/80e97c97d721a48a756fddef33b2a03c7308c3ff/samples/spec/layouts/fixed_layout_byte_roundtrip/README.md)

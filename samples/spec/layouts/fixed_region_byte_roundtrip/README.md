# Copying a fixed array window through a byte view

The positive copies five interior 64-bit words between arrays through two 40-byte references. It checks every word in both arrays, including the distinct values on either side of the destination. The negative changes the source endpoint from 6 to 5. Its 32-byte region cannot supply the requested 40-byte reference. [Positive](local/main.omg) · [Negative](invalid_local/main.omg) · [Representation-compatible recasts](../../../../wiki/spec/layouts/recasts.md)

The earlier macOS ARM64 runs used additional programs for fields, parameters, returned references, and other placements. Their reports and compiler revisions are preserved in the [historical sample record](https://github.com/CathedralOS/Omega/blob/b5098d532017f5d57cf570aa932eb016b2669dbd/samples/spec/layouts/fixed_region_byte_roundtrip/README.md).

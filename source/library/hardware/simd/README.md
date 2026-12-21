# Fixed-width vectors

Start with [lanes and rows](simd.omg). A filename such as [`u8x16.omg`](u8x16.omg)
means sixteen unsigned eight-bit lanes. The filename is also the import path
under `{hardware}/simd/`. Lane zero corresponds to the first element in memory.

- For arithmetic, choose the element type and lane count. For instance,
  compare [four 32-bit floats](f32x4.omg) with [eight](f32x8.omg).
- For predicates or rearranging lanes, see [masks](mask.omg) and
  [matrix transposition](transpose.omg).
- For specialized operations, follow [bit manipulation](bit_manipulation.omg),
  [CRC32C](crc32c.omg), [AES](aes.omg) or [SHA-256](sha256.omg).

## Standard integer widths

| Lanes | 256 bits | 512 bits |
| --- | --- | --- |
| Signed bytes | [i8x32](i8x32.omg) | [i8x64](i8x64.omg) |
| Unsigned words | [u16x16](u16x16.omg) | [u16x32](u16x32.omg) |
| Signed 64-bit integers | [i64x4](i64x4.omg) | [i64x8](i64x8.omg) |

Import the width file for operations or use a [shared constructor](simd.omg)
such as `|simd|::u16x32(65535u16)` to fill every lane. `from_halves` places
the low half first. Comparisons produce unsigned masks of the same lane
width. True sets every bit. Byte and word saturation clamps to the element
range. Signed 64-bit addition and subtraction wrap, and min/max use signed
comparison followed by bitwise selection.

Packed arithmetic requires AVX2 on x86-64. With a deployment guarantee,
512-bit arithmetic uses AVX-512BW for bytes and words or AVX-512F for
qword addition, subtraction and bitwise operations. Without that guarantee
the same operations use two AVX2 halves. Comparisons use packed halves.
AArch64 uses two or four NEON registers.

## 32-byte signed vectors

Use [i8x32](i8x32.omg) for signed byte arithmetic. Saturating operations
clip each lane to -128 through 127. `wrapping_abs` leaves -128 unchanged.
Comparisons return [byte masks](mask.omg) with 255 for true and 0 for false.
`to_u8x32` and `from_u8x32` preserve all bits, including the sign bit.

On x86-64 the packed operations require AVX2, as in [u8x32](u8x32.omg).
AArch64 processes the low and high halves independently with NEON.

## 64-byte integer vectors

Use [u8x64](u8x64.omg), [i16x32](i16x32.omg) and [i32x16](i32x16.omg)
for byte pixels, signed intermediate values and dword accumulators. The byte
operations with an `_into` suffix take a separate mutable destination array.
For example, `|u8x64|::saturating_add_into(@mutable output, @pixels, @bias)`
clips each result to 255. The original value-returning byte operations keep
their two 32-byte halves.

On x86-64, enable `Optimization::AutoVectorize` for independent integer maps
and `Optimization::SelectedPackedVectorPromotion` for register operations.
A deployment guarantee or a successful `cpu_supports(Feature::Avx512bw)`
test establishes AVX-512BW and AVX-512F. A private helper inherits the proof
only when all its callers establish it. A join with an unguarded path loses
the proof. Existing 256-bit primitives still require AVX2 on x86-64.

When the inputs are available together in a basic block, the compiler can
join halves to select ZMM min/max, absolute value, immediate shifts, pair
products, widening and saturating packs. The `in_lanes` packs preserve each
128-bit lane. The other packs restore linear order with the left input first.
Rounded signed Q15 multiplication saturates the product of two minimum words
to 32767. Comparisons and blends keep their existing implementations until
the allocator models mask registers k1 through k7, including call clobbers
and spills.

[Hardware package](../README.md) · [SIMD specification](../../../../wiki/spec/language/simd.md)

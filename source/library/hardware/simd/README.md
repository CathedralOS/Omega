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

## 64-byte integer vectors

Use [u8x64](u8x64.omg), [i16x32](i16x32.omg) and [i32x16](i32x16.omg)
for byte pixels, signed intermediate values and dword accumulators. The byte
operations with an `_into` suffix take a separate mutable destination array.
For example, `|u8x64|::saturating_add_into(@mutable output, @pixels, @bias)`
clips each result to 255. The original value-returning byte operations keep
their two 32-byte halves.

Enable `Optimization::AutoVectorize` and guarantee `Avx512bw` (which includes
`Avx512f`) in the build plan for an appropriate x86-64 deployment. This allows
64-byte transfers, broadcasts, wrapping arithmetic, byte and signed word
saturation, bitwise operations and supported absolute differences in proven
independent maps. Short tails use the scalar body. A runtime feature probe
alone does not enable this lowering. Existing 256-bit primitives still require
AVX2 on x86-64.

A 64-byte result can use several instructions. Comparisons, explicit shifts,
pair products, widening and packing compose narrower operations. The
`in_lanes` packs concatenate the corresponding parts of each input within
each 128-bit lane. The other packs place all left results before all right
results. Rounded signed Q15 multiplication saturates the product of two
minimum words to 32767.

[Hardware package](../README.md) · [SIMD specification](../../../../wiki/spec/language/simd.md)

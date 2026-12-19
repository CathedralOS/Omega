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

[Hardware package](../README.md) · [SIMD specification](../../../../wiki/spec/language/simd.md)

# Fixed-width SIMD lane operations (wiki/spec/language/simd.md)

Valid runs checked asm vpaddw (wrapping i16x8 add) and vpsraw (arithmetic right shift < 16); invalid shifts by count 16 >= width.

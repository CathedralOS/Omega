# One-bit integers

The [valid program](valid/main.omg) checks both unsigned values, `0u1` and `1u1`, and both signed values, `-1i1` and `0i1`. The [invalid program](invalid/main.omg) changes the signed zero initializer to `1i1`. Its diagnostic must identify the value 1 and the signed one-bit type. [Width-indexed integers](../../../../wiki/spec/language/numeric_values.md#width-indexed-integers)

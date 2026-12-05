# Prefix case identities

`Reading` has a common field numbered `#1` and two cases. The first declared case, `#90 Sample`, has its own payload field `#1` and a retired field `#2`. The second case is `#7 Empty`. A zero-initialized `Reading` selects `Sample` by declaration order. [Construction and case identity](../../../../wiki/spec/language/data_and_literals.md#construction-and-case-identity) · [Layout plans](../../../../wiki/spec/layouts/plans.md)

The positive program checks the common field, both neighboring fields and four results. A sample payload of 32 returns 42, the maximum payload of 50 returns 60, an empty case returns 3, and a zero-initialized reading returns 10. The nested `inspect` machine publishes `ensures result <= 60` so its caller, `evaluate`, can offer the same guarantee. [Positive program](local/main.omg)

The negative program widens the payload bound from 50 to 80. A payload of 51 would return 61, so the compiler must reject the guarantee in `inspect` even though every concrete call in `main` uses a smaller payload. [Negative program](invalid_local/main.omg)

Earlier versions exercised the same numbered data through nine storage and call sites. The original fixtures and their historical macOS ARM64 results are [preserved here](https://github.com/CathedralOS/Omega/tree/86090d7/samples/cli/facts/core/prefix_case_identity).

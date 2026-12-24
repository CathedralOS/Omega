# Match-selected runtime view extent

The [positive program](local/main.omg) selects either `@mutable chosen[..]` or `@mutable other[..]` in a match. Both arms produce an `@mutable [i64]`, and each carries its own backing and length. The arrays contain four and six elements respectively. [Element-typed slice views](../../../../wiki/spec/terminal-psi/byte_views.md#element-typed-slice-views)

The consumer stores 41 at `selected.length - 1`. The program exercises both choices, checks the selected array’s last element and verifies that the other array and the neighboring elements retain their values. A counter in the match subject starts at zero and records one evaluation. A successful run exits zero.

The [negative program](invalid_local/main.omg) selects a zero-length view in one arm. Computing the last index can then underflow. The checker rejects the subtraction that initializes `last` in `store`.

```sh
./target/release/xtask sample-gate --filter samples/spec/resources/match_runtime_view_extent
```

The pre-consolidation nine-place family records the original join failure, macOS ARM64 execution and the negative controls. A related maintained program checks selection between subranges of equal length. [Archived family](https://github.com/CathedralOS/Omega/tree/d4ff115f7cab0d96fad8fe6db0b0799553863ff2/samples/cli/facts/core/match_runtime_view_extent) · [Exclusive subrange loan](../descriptor_range_exclusive_loan/README.md)

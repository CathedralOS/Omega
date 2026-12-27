# Bubble-sort visualizer

The visualizer draws the initial array, then redraws it after each of seven bubble-sort passes. Each pass compares adjacent bars while `left_index < comparison_limit` and leaves the longest remaining bar in place.

The `SortVisualizer` data predicate preserves the five inclusive intervals from `7a9a7b8287e6` covered by `CANONICALIZE-SCALAR-RANGE-CONTRACTS`. The fields `pass_index` and `left_index` stay in `0..=7`. The fields `right_index`, `render_row` and `render_column` stay in `0..=8`. Eight marks the end of a row or frame. Out-of-range stores must fail even if a later guard would prevent a read.

All 34 transition calls use `blocks?` because the exit prompt reads from standard input. The expected frames were derived independently from the initial array and the seven passes. `input.txt` supplies one newline and then EOF. Both native and Psi execution must exit zero and match all 754 bytes of `expected_stdout.txt`, including cursor movement, row padding and the final prompt. The last frame shows bars of lengths one through eight.

From this folder on an ARM64 Mac, run the animation through Psi with the fixture input.

```sh
omega run --target macos_arm64 --build-input build.omg --build-input product.omg --build-input main.omg --input input.txt --outputs build/acceptance build.omg
```

The first Build makes the bundled system library available to the second Build. The second selects the application, grants its clock, console and exit services, and binds the entry for each supported target.

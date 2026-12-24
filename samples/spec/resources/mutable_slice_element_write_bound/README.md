# Mutable slice writes preserve their extent

`storage_view` lends the three elements of `backing.items` with `@mutable backing.items[..]`. Its result carries the original storage and a length of three. A helper that requires at least two elements can write index 1 and compute `view.length - 2` after the write. [Element-typed slice views](../../../../wiki/spec/terminal-psi/byte_views.md#element-typed-slice-views)

The [direct program](main.omg) uses the returned view. The [local program](local/main.omg) forwards it through another mutable view binding. Both check the new value 45 in the original array, the two neighboring elements, the guard field, and the returned difference of one. They exit zero when all observations agree.

The [negative program](invalid_local/main.omg) changes the store to index 2. The helper must work for a caller supplying exactly two elements, so its contract cannot prove that index is in bounds. The checker points to the store in `mutate_local`.

```sh
./target/release/xtask sample-gate --filter samples/spec/resources/mutable_slice_element_write_bound
```

The pre-consolidation family also exercised fields, parameters, call results, joins, constants, nested machines, forwarding machines, and target-selected implementations. Its original README records the macOS ARM64 execution and the historical controls. [Archived family](https://github.com/CathedralOS/Omega/tree/d4ff115f7cab0d96fad8fe6db0b0799553863ff2/samples/cli/facts/core/mutable_slice_element_write_bound)

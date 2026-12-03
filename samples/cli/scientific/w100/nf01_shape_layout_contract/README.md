# NF01 shape/layout contract

The sample's [matrix_layout package](matrix_layout/main.omg) provides rank-two
strided layouts over caller-owned slices. All three consumers use the same path
dependency. The [expected results](EXPECTED.txt) give the checked coordinates,
stored values, and bounds refusal.

Run these commands from `readonly_consumer/` or `mutable_consumer/` on Linux
x86-64:

```sh
omega build build.omg
omega run --outputs observed build.omg
```

Run the executable printed by the build and compare its exit status with
`observed/termination.tsv`. The read-only consumer exits 41 and the mutable
consumer exits 73. From `invalid_control/`, `omega --check build.omg` must reject
the call to `read_checked` because its offset is 6 for a six-element slice.

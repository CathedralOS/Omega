# Automatic discharge floor (`--floor-only`)

The [valid program](valid/main.omg) exercises order reasoning, single-pass
integer range propagation, transitivity chains, and small case splits that
every conforming checker must discharge under `omega --check --floor-only`.

The [invalid twin](invalid/main.omg) proves `(a + b) - b == a` by linear
cancellation, which passes default checking but exceeds the required floor and
must be rejected under `--floor-only`.

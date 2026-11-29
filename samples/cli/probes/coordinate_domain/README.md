# Coordinate domain

The `Coordinate<Axis>` domain distinguishes coordinates that share the `i64` carrier. Its `+` operator requires two coordinates on the same axis. Its `*` operator accepts a plain scale factor. Each body removes the coordinate domain for wrapping arithmetic and attaches the original axis to the result.

On axis 7 the sample computes `(40 + 2) * 2 == 84`. On axis 3 it computes `20 + 1 == 21`. The entry returns normally. Run `mbx xtask sample-gate --filter probes/coordinate_domain` to compare native and Psi execution.

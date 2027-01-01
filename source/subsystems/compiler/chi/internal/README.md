# Chi Internal (`compiler_chi_internal`)

Wire-free internal handoff primitives shared between `source-to-chi` and
`chi-to-psi` (wave sizing in `wave_limits.omg` and sorted reach/closure graph
helpers in `reach.omg`).

This package deliberately has zero dependency on `{wire}` or public
`compiler_chi` so `source/application/alpha_main.omg` never pulls the public
Chi wire codec or admission packages into the Lean Pass-1 closure.

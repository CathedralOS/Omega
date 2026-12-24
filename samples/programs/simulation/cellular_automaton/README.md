# Cellular automaton

Rule 90 starts with the centre cell alive and renders 32 generations of a 64-cell grid. Each new cell is the XOR of its left and right neighbours. Cells outside the grid count as dead.

The [program](main.omg) checks that each selected cell is 0 or 1 before passing it to the machines that render it or advance the sliding window. A live cell prints as `#` and a dead cell as a space.

Run `./target/release/xtask sample-gate --exact --filter samples/programs/simulation/cellular_automaton` from the repository root. The gate supplies Enter from [input.txt](input.txt) and requires native and Psi execution to exit 0, match the [complete output](expected_stdout.txt), and produce empty stderr.

# Heat grid

This program walks a 3×4 grid using `cells[y * 4 + x]`, with dependent state
contracts bounding both coordinates. It adds each cell's coordinates to its
heat. The seeded cell in row 2, column 3 goes from 40 to 45. The required process exit
is **45**. The source uses ordinary initialization, indexed reads/writes,
conversion calls and state transfers—none needs a sample-specific compiler path.

The static entry owns a local `Grid`. Walking states receive an explicit borrow;
coordinates and the running maximum travel as state parameters, while per-cell
calculations are locals. `Grid` contains only the cells and grid dimensions.
The final state takes only the maximum, not the grid borrow.

## Run the sample

From the repository root, set the path to the Build file and run the interpreter
on the host target. The program exits 45 and writes no output.

```sh
sample=samples/programs/collections/heat_grid
omega run "$sample/build.omg"
```

To publish and run the Linux x86-64 executable on a matching host:

```sh
omega --target linux_x86_64 --build-dir build/heat-grid "$sample/build.omg"
build/heat-grid/omega-program
```

For the full package review and native/Psi comparison, run
`./target/release/xtask sample-gate --filter samples/programs/collections/heat_grid` on the
target host.

## Qualification

With compiler revision `4545fd4ccd4`, the published Linux x86-64 executable
and Linux-target Psi both exited 45. On the same Linux host, the compiler also
published a Windows x86-64 PE executable, and Windows-target Psi exited 45.
Execution of that PE on a Windows host remains open.

At revision `c252be7fa2d1`, Windows native publication had stopped at the
65,536-unit integer-certificate search limit. The earlier receiver-based
sample produced native and interpreted exit 45 on macOS ARM64.

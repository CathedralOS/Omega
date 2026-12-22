# Advisory Complexity Comparison Runner (`tools/complexity/`)

`tools/complexity/` is a pure-Omega advisory comparison runner executed via
`omega run` locally or on the LAN VMs through `./target/release/xtask vm` (under
`~/omega-agent/bin/vm-heavy`). It replaces the retired self-hosted GitHub
Actions workflows so heavy advisory reports and qualification runs stay off
GitHub runners ([AGENTS.md](../../AGENTS.md#heavy-checks-run-on-the-lan-vms)).

All results are strictly advisory. No report authorizes a program, discharges a
proof obligation, or blocks merge admission. See
[the complexity guide](../../source-rust/subsystems/source/complexity/README.md)
and [#14752](https://github.com/CathedralOS/Omega/issues/14752) for the criteria
to consider before proposing any enforcement.

## Commands

- `list`: prints the five fixed traversal fixture entries (`pairs`, `repeated`,
  `escape_lines`, `runner`, `main`).
- `compare [options]`: invokes the granted baseline `omega` executable
  (`/tools/omega`) on each fixed traversal entry plus up to three optional
  changed baseline sample projects (`--extra samples/programs/<group>/<project>`),
  prints a Markdown summary table to stdout, and optionally saves per-entry
  `.txt`, `.err`, `.exit`, `revisions`, and `summary.md` evidence files under
  `--out <dir>`.
  - `--target <name>`: target profile (default `linux_x86_64`).
  - `--analysis-limit <steps>`: post-publication exploration step bound
    (`1..=2000000`, default `250000`).
  - `--baseline-rev <rev>` / `--candidate-rev <rev>`: optional revision labels
    recorded in the summary header and `<out>/revisions`.
  - `--extra <samples/programs/group/project>`: optional changed sample project
    (repeatable, max 3; mounted as `baseline_extra_1..3` / `candidate_extra_1..3`).
  - `--out <dir>`: optional writable mount directory (for example `/out`) for
    saved evidence files.

Exit status is `0` for completed advisory runs (even when ceilings change or
evidence is incomplete), `2` for invalid CLI arguments, and `1` if writing to
`--out` fails. Arbitrary compiler diagnostics and stderr text are saved to the
`.err` files and never interpolated into the Markdown table.

## Running locally

Build the baseline `omega` executable once in the baseline tree, then compare
baseline and candidate trees using least-privilege read-only mounts (never
mounting the full repository root or symlinked `target/` directories):

```bash
# In the baseline tree:
mbx build --release --locked -p omega </dev/null

# From the parent directory holding `baseline/` and `candidate/`:
mkdir -p complexity-report
OMEGA_LIBRARY_ROOT="$PWD/baseline/source/library" \
  baseline/target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly "$PWD/baseline/source-rust/application/tests/fixtures/complexity/valid/traversal"::/baseline_traversal \
  --run-directories-readonly "$PWD/candidate/source-rust/application/tests/fixtures/complexity/valid/traversal"::/candidate_traversal \
  --run-directories-readwrite "$PWD/complexity-report"::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega "$PWD/baseline/target/release/omega" \
  --run-program-read baseline_traversal \
  --run-program-read candidate_traversal \
  --run-program-timeout 90000 \
  baseline/tools/complexity/build.omg -- compare \
    --target linux_x86_64 \
    --analysis-limit 250000 \
    --baseline-rev "$(git -C baseline rev-parse --short HEAD)" \
    --candidate-rev "$(git -C candidate rev-parse --short HEAD)" \
    --out /out
```

To include up to three changed baseline sample projects
(`samples/programs/<group>/<project>`), add paired mounts
`baseline_extra_1..3` and `candidate_extra_1..3` along with matching
`--run-program-read` grants and `--extra` flags:

```bash
  --run-directories-readonly "$PWD/baseline/samples/programs/basics/standalone"::/baseline_extra_1 \
  --run-directories-readonly "$PWD/candidate/samples/programs/basics/standalone"::/candidate_extra_1 \
  --run-program-read baseline_extra_1 \
  --run-program-read candidate_extra_1 \
  ... -- --extra samples/programs/basics/standalone
```

## Running on a LAN VM (`./target/release/xtask vm`)

Use `./target/release/xtask vm complexity` (which prepares commit-pinned baseline and
candidate worktrees on `omega-linux`, runs the comparison inside a single
`~/omega-agent/bin/vm-heavy` lock hold, fetches `summary.md` and per-entry
artifacts locally, and optionally comments on a pull request) or launch the
pure-Omega runner directly via `./target/release/xtask vm start`:

```bash
# Single-command LAN VM orchestration (see `./target/release/xtask vm complexity --help`):
./target/release/xtask vm complexity --pr <N>
./target/release/xtask vm complexity --base origin/main --head HEAD --out complexity-report

# Or run the pure-Omega runner directly on omega-linux under vm-heavy:
./target/release/xtask vm start omega-linux complexity-advisory -- \
  env OMEGA_LIBRARY_ROOT="$HOME/omega-baseline/source/library" \
  "$HOME/omega-baseline/target/release/omega" run --psi-work-budget 100000000 \
    --run-directories-readonly "$HOME/omega-baseline/source-rust/application/tests/fixtures/complexity/valid/traversal"::/baseline_traversal \
    --run-directories-readonly "$HOME/omega-candidate/source-rust/application/tests/fixtures/complexity/valid/traversal"::/candidate_traversal \
    --run-directories-readwrite "$HOME/omega-agent/jobs/complexity-advisory/out"::/out \
    --run-allow ProgramLaunch \
    --run-program /tools/omega "$HOME/omega-baseline/target/release/omega" \
    --run-program-read baseline_traversal \
    --run-program-read candidate_traversal \
    --run-program-timeout 90000 \
    "$HOME/omega-baseline/tools/complexity/build.omg" -- compare \
      --target linux_x86_64 \
      --analysis-limit 250000 \
      --out /out

./target/release/xtask vm follow omega-linux complexity-advisory
```

## Wasm qualification on a LAN VM

Wasm/Psi differential qualification runs on `omega-linux` through
`./target/release/xtask vm qualify` instead of a self-hosted GitHub Actions workflow:

```bash
./target/release/xtask vm qualify --host omega-linux --target wasm32_wasi
```

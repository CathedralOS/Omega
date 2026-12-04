# Python outside `tools/`, 2026-11-13

The owner wants every Python file outside `tools/` listed so we can delete it
or replace it with `mbx xtask`. This inventory is that list; it changes nothing
in the compiler and proposes no new Python tools.

`git ls-files '*.py'` (excluding `tools/`, `wiki/drafts/`, and `.git`) finds
**431** files at `68ac8495009d576f7086e502ab776adbfe62602b`: 277 under
`samples/`, 142 under `tests/`, 9 under `bootstrap/`, and 1 each under
`source/`, `omega-rust/`, and `.agents/`. Full rows live in
[`python_inventory_2026-11-13.tsv`](python_inventory_2026-11-13.tsv) (`path`,
`class`, `evidence`, `group`).

No `.github/workflows/` job invokes any of them. Admission, post-merge, Pages,
and warm builds run `mbx` (`check-rules`, `fmt`, `check-boundary`, Clippy, two
lowered-route tests, `sample-gate` on `samples/cli/facts/length/local`, and
`mbx build`). The optional full post-merge test job runs `mbx test --workspace`,
compiling `package_review.rs`, which invokes `python3` on the old deleted path
`tests/omega/pass/layouts/private_callback_inherited_policy_exit/fixture/prepare.py`
(`omega-rust/omega/compilation/compiler/tests/package_review.rs:752` and `:789`);
nothing runs the kept file at
`tests/fixtures/pass/layouts/private_callback_inherited_policy_exit/fixture/prepare.py`.

## Counts

| Class | Files | What the class means here |
| --- | ---: | --- |
| LIVE-CI | 0 | Executed or read by a workflow step or a script it runs. |
| LIVE-XTASK | 1 | Read or run by Rust in this repo (an example, not an `xtask` command or `#[test]`). |
| LIVE-OTHER | 149 | Run by a current `tests/` or `bootstrap/` command or shell script, including transitive imports. |
| UNCERTAIN | 233 | Named in a current doc, with no workflow, Rust code, or live shell script executing its current path. |
| DEAD | 48 | Unreferenced by any other tracked file except comments or other dead files. |

`LIVE-CI` has 0 rows. All 149 live commands are manual gates:
`tools/docs/testing.md:430` notes that bootstrap gates are `sh` scripts that
skip when `python3` is missing (`tools/docs/testing.md:438`:
`sh tests/bootstrap/alpha-beta-edge.sh --edge`). No `mbx xtask` subcommand runs
any file here; `mbx xtask sample-gate` reads only `// Expected exit:` /
`// Expected output contains:` headers (`tools/xtask/src/samples.rs:516`,
`tools/docs/testing.md:347`), never `.py` files.

Only an actual execution path (`python3`, a `gate.sh` decoder arg, a heredoc
import, or an import from one of those) put a file in `LIVE-OTHER`. Prose
mentions without a live command stayed `UNCERTAIN`, and sample READMEs were not
counted as official repo commands because `samples/README.md` and
`mbx xtask sample-gate` own sample verification.

## What the live files do

| Group | Files | Lines | Role | Evidence (one chain for the group) | `mbx xtask` today |
| --- | ---: | ---: | --- | --- | --- |
| `gamma-proof-gates` | 79 | 6,658 | Fixture vectors and diagnostic checks for Gamma proof and Beta-encoding gates. `run.sh` builds the evaluator and runs `gate.py` or a sibling, which imports the rest. | `tests/gamma/derivation-checking/run.sh:21` | none |
| `delta-boundary-gates` | 22 | 1,485 | Delta boundary fixtures imported under `PYTHONPATH=$GATE_DIR` by `run.sh` or run via `gate.py`. | `tests/delta/frontend-boundary/run.sh:16` | none |
| `omega-customer-gates` | 10 | 1,511 | D customer gates (parser, outcome, request, executable), closure check, and parser benchmarks. | `tests/bootstrap/omega-parser/run.sh:38` | none |
| `epsilon-evaluator-gates` | 10 | 3,879 | Epsilon checking, storage, refinement, and composition drivers (`model.py` alone is 2,282 lines). | `tests/epsilon/refinement/run.sh:30` | none |
| `product-psi-decoders` | 10 | 13,308 | Check native artifacts after `tests/product/gate.sh` builds them; four Psi decoders account for 12,085 lines. | `tests/psi/parser/test-parser.sh:5` then `tests/product/gate.sh:75` | none |
| `bootstrap-accelerators` | 9 | 2,030 | Host accelerators and successor checks under `bootstrap/compiled_vm/` and `bootstrap/independent/`. | `bootstrap/compiled_vm/README.md:48` and `:627`; flag-only loads below | none |
| `alpha-seed-gates` | 4 | 871 | Independent Alpha VM (`alpha_ref.py`), bounds cases, native-exit normalization, and container checks (`alpha-beta-edge.sh` runs container, conformance, and root-audit). | `tests/bootstrap/alpha-beta-edge.sh:163` runs `tests/alpha/container.sh:75` | none |
| `beta-assembler-gates` | 3 | 334 | Independent Beta assembler (`beta_ref.py`), finite root audit, and word-prefix grammar. | `tests/bootstrap/alpha-beta-edge.sh:193` and `tests/beta/compiler/compiler-diamond.sh:39` | none |
| `construction-input` | 1 | 147 | `source/omega/construct.py` packs the construction app's real source closure and can pass it to a constructor. | `source/omega/README.md:35` | none |
| `citation-claim-checks` | 1 | 89 | Offline citation check for the typesafe-experiments skill. | `.agents/skills/typesafe-experiments/SKILL.md:143` names it; `:148` runs it with Python 3 | none |
| `rust-example-git-proxy` | 1 | 34 | `executed_git_source` puts this on `PATH` as `git` to watch a local repo (Cargo example, not a test or CI job). | `omega-rust/omega/compilation/compiler/examples/executed_git_source.rs:110` | none |

Two accelerator modules load only under flags: `successor_test.py:110` imports
`literal_controls.py` on `successor_test.py --literals`
(`bootstrap/independent/README.md:204`), and `successor_test.py:126` imports
`compile_test.py` on `successor_test.py --compile-epsilon --literals --omega`
(`bootstrap/independent/README.md:236`), which in turn imports `composition.py`
and `enum_test.py` (`compile_test.py:16`, `:250`). The
`python3 ... --omega-utf8` command at `bootstrap/compiled_vm/README.md:627`
passes none of those flags.

At the census commit, shell gates also called Python helpers under
`tools/bootstrap/` (excluded from this count); those packing, forge, and invoke
helpers are now `mbx xtask` commands.

## Uncertain

| Group | Files | Why it is not live, and why it is not dead |
| --- | ---: | --- |
| `sample-readme-oracle` | 230 | Named in a sample README or imported by a file it names (72 lines still point to removed `samples/cli/independent/...`; files moved to `samples/cli/scientific/` plus `probes/`, `facts/`, `audio/`, `gui/`). `mbx xtask sample-gate` ignores them. Mostly `reference.py` (79), `validate.py` (75), plus oracles, freeze scripts, and checkers. |
| `delta-pair-study` | 1 | `tests/delta/resource-boundary/README.md:309` mentions `pair_study.py` running an instrumented Alpha reference over Delta, but no command or `run.sh` invokes or imports it. |
| `encoding-gamma-emitter` | 1 | `bootstrap/proofs/beta_encoding/README.md:258` notes `emit_gamma.py` generated `definitions/encoding/` from `encoding.py`, with no current command running it (`encoding.py` stays in `gamma-proof-gates`). |
| `stale-callback-prepare` | 1 | `tests/fixtures/pass/layouts/private_callback_inherited_policy_exit/README.md:44` says the corpus skips `fixture/prepare.py`, and `:50` sets `fixture=tests/omega/pass/layouts/private_callback_inherited_policy_exit` (the same deleted path in `package_review.rs:789`). |

## Dead

| Group | Files | Lines | Evidence |
| --- | ---: | ---: | --- |
| `unreferenced-sample-helper` | 45 | 2,230 | Unreferenced in any tracked file (TSV: `no-reference`). |
| `dead-sibling` | 2 | 176 | `samples/cli/scientific/clearance_route_planner/validate.py:32` and `:36` import `validation/build_runtime.py` and `reference.py`, and `validate.py` itself is unreferenced. |
| `comment-only` | 1 | 193 | `tests/gamma/beta-encoding-theory/encoder.py:574` mentions `python3 worksim.py` in a comment; nothing runs or imports `worksim.py`. |

All 48 dead files live under `samples/` except `worksim.py`.

## What to delete first

Delete the 48 dead files first (**2,599 lines**: 47 sample helpers plus
`worksim.py`); nothing live references them.

Next, decide explicitly on the **230 sample README oracles** (16,495 lines of
`reference.py`, `validate.py`, and helpers): `mbx xtask sample-gate` checks
program headers, so deleting them drops the extra frozen-output and
invalid-input checks described in sample READMEs, whereas keeping them means
porting each checker to `xtask` and fixing stale `samples/cli/independent/`
paths.

Keep the 149 `LIVE-OTHER` files, `construct.py`, and `git_source_proxy.py`
until Rust `mbx xtask` commands replace them.

Outside `samples/`, the three uncertain files are `emit_gamma.py` (generator
for checked-in Beta-encoding definitions), `pair_study.py` (allocation study),
and `fixture/prepare.py` (callback fixture C builder still pointing at
`tests/omega/`).

## What a Rust port of the live files takes

Porting means adding Rust under `tools/xtask` (or a Rust test for the example),
never new Python entry points.

- **Smallest ports:** Alpha/Beta references (7 files, 1,205 lines:
  `alpha_ref.py`, `beta_ref.py` compared against the audited seed and Beta
  compiler) and `construct.py` (147 lines, packs a closure and optionally runs
  a constructor) — one `xtask` command each. Note `tests/bootstrap/alpha-beta-edge.sh`
  and identity scripts also called `tools/bootstrap/` Python outside this count.
- **Gamma, Delta, and Epsilon gates (111 files, ~12,000 lines):** fixture
  tables and expected diagnostics (`tests/epsilon/refinement/model.py` is 2,282
  lines alone). Shell builds tapes; Python checks cases. Move vectors and checks
  into Rust, then point `run.sh` at `xtask` (or delete `run.sh` once `xtask`
  builds tapes too).
- **Product and Psi decoders (10 files, 13,308 lines):** the largest port.
  `gate.sh` builds with `omega`, then Python checks the output —
  `tests/psi/{parser,checking,resolver,typing}/test_*.py` alone is 12,085 lines.
  Replace with a Rust test or `xtask` command checking the same bytes.
- **Bootstrap accelerators (9 files):** host VMs and successor drivers
  (`gamma.py`, `test.py`, `source_test.py`, `successor_test.py`, plus four
  Epsilon controls) — a bootstrap change under `bootstrap/MINIMIZATION.md`, not
  a plain fixture port. `claim_checks.py` (89 lines) is only the skill's
  citation check, and `git_source_proxy.py` (34 lines) can become a tiny Rust
  helper binary for the example.

Porting the 230 sample oracles (16,495 lines of per-sample frozen-output logic)
is a separate choice and is not needed to keep `mbx xtask sample-gate` passing.

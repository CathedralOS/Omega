# Portable bootstrap checks

Copy this directory with the winning chain. Run the checks from any working directory with `omega` and the executable under test. The fixtures, expected results and request framing travel together.

Build the conformance runner once (`omega build --build-dir build/bootstrap-tools/check tests/bootstrap/conformance/check/build.omg`), then invoke `build/bootstrap-tools/check/omega-program`:

| Check | Command | Observations |
| --- | --- | --- |
| Gamma evaluator | `build/bootstrap-tools/check/omega-program gamma /path/to/evaluator` | Framed source and stdin, exit status, output bytes, traps and malformed-source refusals. |
| Epsilon evaluator | `build/bootstrap-tools/check/omega-program epsilon /path/to/evaluator /path/to/packed-evaluator.delta` | Exit, stdin, trap, refusal and malformed-envelope bytes. The request includes the digest of the supplied closure. |
| Epsilon input views | `build/bootstrap-tools/check/omega-program epsilon --profile input-view /path/to/evaluator /path/to/packed-evaluator.delta` | Cursor snapshots, EOF, bounds, immutability and ordinary field lookup. |
| Epsilon syntax controls | `build/bootstrap-tools/check/omega-program epsilon --profile syntax-controls /path/to/evaluator /path/to/packed-evaluator.delta` | Retired spellings, operators, literals and duplicate selectors, including exact rejection locations. |
| Omega program | `build/bootstrap-tools/check/omega-program omega /path/to/compile-and-run` | The command receives the source path as its last argument and executes it. The program must exit 42 with empty stdout and stderr. |

A route supplies the adapter for the interface it implements. The compiled routes also use these vectors in their differential checks. The sources in `omega/` exercise the bootstrap compiler through its existing entries. The Epsilon evaluator entry binds its packed source digest. The executable-gate controls use comma-separated Omega transition arms.

The portable [program](omega/program.omg) calls `helper()` twice. It [explicitly discards](../../../wiki/spec/language/effects.md) the first result and returns the second. The [negative case](omega/values/implicit_discard.omg) preserves the original 180-byte source. The checker must reject the implicit discard at byte 143 and leave the tape empty. The diagnostic entry reports rejection as guest exit 1. OCREQ V1 has no [assigned refusal code](../../../wiki/spec/build/compiler_request.md) for this violation.

From the repository root, run the positive case through the whole successor chain and check the original source through the diagnostic entry.

```sh
omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && timeout 1250 build/successor-cli/omega-program --seconds 360 --omega < /dev/null
timeout 16200 sh tests/bootstrap/interpreted/omega-executable/run.sh --diagnostic --source tests/bootstrap/conformance/omega/values/implicit_discard.omg --expect-compile 1 < /dev/null
```

The checks wait for each observation to finish. Supply `--timeout N` after the rung name to limit each observation to N seconds.

Construction, seed audits, rebuild equality and route-specific limits live with the candidate. The portable checks exercise observable behavior.

The Epsilon language profile uses `@[u8]` for a view and `@mutable self` for a receiver. The programs in `epsilon/` exercise input views, literal escapes, operator precedence and quoted selectors. The syntax controls also try the retired spellings `&[u8]` and `&mut self` and check the rejection at each `&`.

Run `epsilon --profile historical-at` to replay the five originally published requests and expectations. On the current evaluator, the empty source and malformed envelope match. The exit, stdin and trap programs use `@mut self`, which the evaluator rejects at byte 229. [Original portable vectors](https://github.com/CathedralOS/Omega/commit/3507de61f2b8)

## Pure Omega conformance vectors (`vectors/`)

The pure `BuildProduct::Package` at [`vectors/build.omg`](vectors/build.omg) ports the shared conformance vector corpus into Omega so bootstrap test packages can import vectors directly without Python (`vectors.py` remains in place until remaining Python gates retire):

- `vectors.omg`: unified facade re-exporting constants, helpers, `GAMMA_CASES` / `INVALID_GAMMA` (`gamma.omg`), Epsilon evaluator, input-view, historical-`@`, and syntax-control cases (`epsilon.omg`, `epsilon_syntax.omg`), OCREQ V1 request/digest/frame builders (`ocreq.omg`), and provenance, lineage, phase3 lineage, service, and multifile OCREQ suites (`ocreq_cases.omg`, `ocreq_multifile.omg`).
- `byte_arena.omg` & `case_table.omg`: `OsPageMemory`-backed dynamic byte arenas and indexed case tables with explicit capacity growth.
- `tests.omg`: registered vector self-tests (`omega run --tests --target wasm64_wasi tests/bootstrap/conformance/vectors/build.omg`).

# Portable bootstrap checks

Copy this directory with the winning chain. Run the checks from any working directory with Python 3 and the executable under test. The fixtures, expected results and request framing travel together.

| Check | Command | Observations |
| --- | --- | --- |
| Gamma evaluator | `python3 check.py gamma /path/to/evaluator` | Framed source and stdin, exit status, output bytes, traps and malformed-source refusals. |
| Epsilon evaluator | `python3 check.py epsilon /path/to/evaluator /path/to/packed-evaluator.delta` | Exit, stdin, trap, refusal and malformed-envelope bytes. The request includes the digest of the supplied closure. |
| Epsilon input views | `python3 check.py epsilon --profile input-view /path/to/evaluator /path/to/packed-evaluator.delta` | Cursor snapshots, EOF, bounds, immutability and ordinary field lookup. |
| Epsilon syntax controls | `python3 check.py epsilon --profile syntax-controls /path/to/evaluator /path/to/packed-evaluator.delta` | Retired spellings, operators, literals and duplicate selectors, including exact rejection locations. |
| Omega program | `python3 check.py omega /path/to/compile-and-run` | The command receives the source path as its last argument and executes it. The program must exit 42 with empty stdout and stderr. |

A route supplies the adapter for the interface it implements. The compiled routes also use these vectors in their differential checks. The sources in `omega/` exercise the bootstrap compiler through its existing entries. The Epsilon evaluator entry binds its packed source digest. The portable Omega `program.omg` retains its published bytes. The executable-gate controls use comma-separated Omega transition arms.

The checks wait for each observation to finish. Supply `--timeout N` after the rung name to limit each observation to N seconds.

Construction, seed audits, rebuild equality and route-specific limits live with the candidate. The portable checks exercise observable behavior.

The Epsilon language profile uses `@[u8]` for a view and `@mutable self` for a receiver. The programs in `epsilon/` exercise input views, literal escapes, operator precedence and quoted selectors. The syntax controls also try the retired spellings `&[u8]` and `&mut self` and check the rejection at each `&`.

Run `epsilon --profile historical-at` to replay the five originally published requests and expectations. On the current evaluator, the empty source and malformed envelope match. The exit, stdin and trap programs use `@mut self`, which the evaluator rejects at byte 229. [Original portable vectors](https://github.com/CathedralOS/Omega/commit/3507de61f2b8)

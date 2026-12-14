# Omega Hosted Applications

This directory holds the Omega-written `omega` CLI package at its root, along
with two standalone companion applications (`construction/` and `ocreq/`).

## Layout

| Path | Role |
| --- | --- |
| `build.omg`, `product.omg`, `main.omg` | Root package Build configuration and `entry_start` dispatch for the `omega` CLI. |
| `cli/` | Hosted CLI implementation: `command_spec.omg` (argv/subcommand contract), `standalone.omg` (in-memory CLI and `build.omg` parser), `live_runner.omg` (OS argv/stdin/filesystem runner), `diagnostics.omg`, `project_loader.omg`, `executable_output.omg`, and `stream_code.omg`. |
| `self_tests/` | Application requirement-based test modules registered via `builder.tests.group` in `product.omg` (run with `omega build --compare-tests source/application/build.omg`), grouped by topic prefix (`backend_*`, `psi_*`, `lang_*`, `pkg_*`, `scaling_*`, `system_*`) plus `e2e_helpers.omg`. |
| `tests/` | Host-side Python verification harnesses, Omega fixture projects (`tests/fixtures/`), and harness unit tests (`tests/unit/`). See [tests/README.md](tests/README.md). |
| [construction/](construction/README.md) | Standalone closed-source-set Alpha compiler constructor (`omega_construction`). Stays within the [self-host Omega subset](../../bootstrap/omega/SUBSET.md). |
| [ocreq/](ocreq/tests/README.md) | Standalone OCREQ V1 compiler request entry (`omega_compiler_request`). |

## Psi inspection

```sh
omega psi inspect --machine identity --output identity.psi main.omg
omega psi inspect --artifact identity.psi
```

Named inspection selects an exact authored machine path in the product. It uses
the checked publication path shared with `--emit-psi`, including direct calls
and independent bodies. The hosted command accepts the scalar graphs described
below on projects that fit the in-memory loader. It validates the portable
artifact before writing the requested file and printing its summary. Omit
`--output` to inspect without saving. Missing or ambiguous names, unsupported
shapes and output failures return an error without printing a summary.
Reopening a saved file labels the selection `artifact` and preserves the entry,
body listing and fingerprint.

`omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>]` reads
portable PSIART v3/v4 envelopes through EOF. The current Omega inspector supports
a selected scalar machine and acyclic graphs of direct calls. It also reads
ordinary Package and SharedLibrary products containing scalar machines and no
process entry, including empty packages. The reader checks effect-free
scalar control flow with typed block arguments, jumps, branches and returns.
Parameters and results may be
booleans or unqualified signed and unsigned integers with fixed widths from 1 to
64 bits. Integer equality compares operands across widths and signs and returns
a boolean. Wrapping addition preserves the common integer type of its operands.
The inspector also reads signed and unsigned integer constants. The reader binds each call's arguments and result to its callee's
checked declaration. It compares every executable call with its authored
formation, scope call summary and unoptimized behavior record. A selected
machine must exist. The reader validates every call graph component, including
bodies outside the selected machine's call tree and independent library exports.
Each body's blocks must be reachable from its own entry. The reader checks the
optimization record, publication declaration owners, semantic fingerprint
and empty operation evidence roster before printing the program. Other semantic
shapes, debug companions and nonempty evidence rosters currently return a refusal.

For a saved scalar program with a machine entry, choose one profile action.

```sh
omega psi inspect --artifact app.psi --emit-observation-profile app.profile
omega psi inspect --artifact app.psi --verify-observation-profile app.profile
```

Both actions derive the [canonical observation profile](../../wiki/spec/terminal-psi/observations.md)
from the validated module. The profile binds the vocabulary, program fingerprint
and selected entry's ordered inputs and result. The five site groups are empty
for this effect-free subset. Emission requires a new file. Verification reads
the supplied file through EOF and requires exact canonical bytes. The input
limit applies independently to the artifact and supplied profile. A failed
action prints no program summary. The private interpreter format still supports
ordinary inspection and rejects profile actions.

The scalar reader provides workspace for 4,096 interned identities, 128
machines, 1,024 direct call sites, 1,024 total parameters, 1,024 total call
arguments and 2,048 total operations. The v4 publication provenance reader
holds 64 machine names and 64 caller edges, so a named v4 chain reaches that
separate limit before its scalar graph workspace fills. An explicit input
byte limit applies to the complete file. Cross-implementation coverage generates portable programs with
Rust and compares the Omega summaries and refusal cases.

```sh
python3 source/application/tests/saved_psi_inspection.py /path/to/rust/omega /path/to/omega/omega
```

## Imports and Testing

Relative `use` paths inside the `omega` package resolve from `source/application/`
regardless of subdirectory (for example `use cli/diagnostics.omg as diag;`), per
[modules.md](../../wiki/spec/language/modules.md#names-and-imports).

Omega-written tests use requirement-based test groups
(`builder.tests.group::<...>()` with `omega build --compare-tests build.omg`) per
[testing.md](../../wiki/spec/build/testing.md). The application test modules under
`self_tests/` satisfy the `App*Tests` requirements registered in `product.omg`.

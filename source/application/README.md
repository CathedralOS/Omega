# Omega Hosted Applications

This directory holds the Omega-written `omega` CLI package at its root, along
with two standalone companion applications (`construction/` and `ocreq/`).

## Layout

| Path | Role |
| --- | --- |
| `build.omg`, `product.omg`, `main.omg` | Root package Build configuration and `entry_start` dispatch for the `omega` CLI. |
| `cli/` | Hosted CLI implementation: `command_spec.omg` (argv/subcommand contract), `standalone.omg` (in-memory CLI and `build.omg` parser), `live_runner.omg` (OS argv/stdin/filesystem runner), `diagnostics.omg`, `project_loader.omg`, `executable_output.omg`, and `stream_code.omg`. |
| `self_tests/` | Legacy in-binary self-test modules (`--self-test`), grouped by topic prefix (`backend_*`, `psi_*`, `lang_*`, `pkg_*`, `scaling_*`, `system_*`) plus `e2e_helpers.omg`. |
| `tests/` | Host-side Python verification harnesses, Omega fixture projects (`tests/fixtures/`), and harness unit tests (`tests/unit/`). See [tests/README.md](tests/README.md). |
| [construction/](construction/README.md) | Standalone closed-source-set Alpha compiler constructor (`omega_construction`). Stays within the [self-host Omega subset](../../bootstrap/omega/SUBSET.md). |
| [ocreq/](ocreq/tests/README.md) | Standalone OCREQ V1 compiler request entry (`omega_compiler_request`). |

## Imports and Testing

Relative `use` paths inside the `omega` package resolve from `source/application/`
regardless of subdirectory (for example `use cli/diagnostics.omg as diag;`), per
[modules.md](../../wiki/spec/language/modules.md#names-and-imports).

New Omega-written tests should use requirement-based test groups
(`builder.tests.group::<...>()` with `omega build --compare-tests build.omg`) per
[testing.md](../../wiki/spec/build/testing.md) rather than adding modules to the
legacy `--self-test` dispatcher in `self_tests/`.

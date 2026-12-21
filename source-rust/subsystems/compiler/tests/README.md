# Where compiler tests go

Exercise the public compiler API here. Cargo discovers the Rust test files at this directory's root. Tests for individual stages live with their stage. Project planning and Build execution tests live in [build/tests](../build/tests/). The archived orchestration tests still list cases to port to these owners.

Keep compiler-owned programs in [fixtures/](fixtures/), grouped by feature, then `pass`, `fail` or `run`, then case name. A failing case pins its diagnostic in `expected.txt`. A runtime case pins the exit or output read by its test. Keep a program used by several crates in the [shared fixtures](../../../../tests/fixtures/). Resolve package locations from the authored `build.omg`.

Nothing runs every fixture and nothing records outcomes. The owner's ruling
of 2026-11-13 removed the fixture corpus in `tests/omega/`, its runner
(`corpus_runner.rs`) and its ledger;
[tests/README.md](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/README.md) says how to read a deleted
fixture from history. A file in a kept fixture that only the runner read (for
example `expected_terminal_inspections.txt`) is now a note about the program,
not a checked expected result.

## Running a fixture

From the repository root, run the Rust test which names the fixture, for example `mbx test -p compiler --test final_stage_validators`. This harness opens a saved Psi artifact and checks target-specific validation through the compiler API. A direct CLI invocation follows the [CLI package review workflow](../../../application/README.md).

## Provider choice programs

The [source driver test](../source-to-psi/driver/provider_publication_tests.rs)
publishes six small programs through the current source pipeline. The
[native planner](../psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/tests/source_provider_choices.rs)
and [synchronization checks](../source-to-psi/tests/saved_sync_coverage.rs)
read the same [saved programs](../../../../tests/fixtures/providers/pass/source_provider_choices/).

```sh
mbx test --release -p source-compiler --lib provider_publication_tests </dev/null
mbx test --release -p source-compiler --test saved_sync_coverage </dev/null
mbx test --release -p admitted-native-inputs-to-abstract-operations --test source_provider_choices </dev/null
```

After an intentional wire change, publish to a fresh directory first.

```sh
scratch=$(mktemp -d)
OMEGA_PROVIDER_TEST_OUTPUT="$scratch" mbx test --release -p source-compiler --lib provider_publication_tests </dev/null
```

The test writes all six `.new.psi` files before checking the committed
publications. A stale file will still fail the check. Review the new files,
replace their `.psi` counterparts, then run all three checks again.

# Hosted compiler comparisons

Run these checks with a Rust-built Omega CLI and an Omega-written CLI for the current host:

```sh
python3 source/application/tests/domain_carriers.py /path/to/rust-cli /path/to/omega-written-cli
python3 source/application/tests/private_atomic_retry.py /path/to/rust-cli /path/to/omega-written-cli
python3 source/application/tests/spec_parity.py /path/to/rust-cli /path/to/omega-written-cli --mode full --json-out parity.json --md-out parity.md
```

`spec_parity.py` compares the Rust CLI and the Omega-written CLI across the `samples/spec/` corpus, checking verdict agreement, oracle expectations, native vs. Psi agreement, and failure clusters ranked by sample yield. Pass `--mode check` for fast front-end iteration, `--track {A,B,C,D}` or `--filter <pattern>` to focus on a subset, `--rust-only` to run only the Rust reference baseline, or `--build-omega` to compile `source/application/build.omg` into a temporary build directory automatically. Compiler construction waits for completion. To cap that step, use `--build-timeout SECONDS`. Use `--timeout SECONDS` to limit each sample invocation.

The scorecard's `oracle_agree` count uses the executed samples as its denominator. It counts positive checks and runs when both CLIs meet the expectations for the selected mode. For intended rejections, both compilers must reject with the required diagnostic and any required source location. Runs without an oracle and rejections with a different diagnostic contribute only to the broader verdict count. The JSON report records compiler SHA-256 digests and the missed expectation on each semantic-only rejection.

To check whether publication changes a program's behavior, run the sample gate with its current-source Rust compiler.

```sh
mbx xtask sample-gate --saved-psi --filter samples/spec/language/trapping_probe/result_contracts --no-cache
```

Omit the filter to cover the full sample inventory for the selected target. For each sample that reaches execution, the gate compares native execution and source Psi, publishes `program.psi`, then runs that artifact with the same stdin and runtime grants in a fresh directory. The saved program must meet the sample expectations and reproduce the source Psi termination, stdout, stderr and declared files. The gate retains commands and observations under `build/sample-gate-runs/`. A fixture host that accepts only source reports a failure for saved execution. Check-only, rejection and no-oracle samples retain their usual checks.

### Compare the two production compilers

Use the same checkout and library for the Rust and hosted CLIs. The following commands check the full inventory for the current host. Add `--filter <path>` for a focused run.

```sh
mbx xtask sample-gate --compare-hosted --source-only --jobs 1 --out build/hosted-checks.json
mbx xtask sample-gate --compare-hosted --saved-psi --jobs 1 --out build/hosted-execution.json
```

The gate builds the hosted CLI from `source/application/build.omg` with the current Rust compiler and `--no-opt` for that bootstrap build. It checks the executable path in the build report, records its digest and verifies both producers after the run. Paired runs bypass the sample cache. Evidence for each sample lives under `rust/` and `hosted/` in its run directory.

Each compiler must meet the sample's own expectations. Two refusals alone cannot pass an intended rejection. For runnable programs the gate compares each compiler's native and Psi behavior, then compares exact Psi termination, streams and declared files across compilers. With `--saved-psi`, each compiler publishes once and both interpreters read that file. A missing native build report or unsupported fixture host is a failure. Samples without oracles and targets that cannot run here keep their separate statuses.

The domain checks combine the shared facts samples with the authored scalar, record and array programs in `tests/fixtures/domains/`. The atomic checks use the shared synchronization samples, the observable cell reads in `tests/fixtures/synchronization/run/observed_private_atomic_cells/`, and the Omega project in `tests/fixtures/synchronization/authoring/private_atomic_retry/`. That project writes the programs with repeated borrows, nested calls and different release sites in one Psi batch. The host runs each resulting source file through both compilers and checks their diagnostics and execution outcomes.

Run the borrowed-record fixtures from source and from emitted Psi artifacts. The projected case checks the fields on both sides of the replacement and traps when its expected neighbor changes.

```sh
python3 source/application/tests/borrowed_record_store.py /path/to/omega-written-cli
```

Run the runtime byte-observation checks with both CLIs. This verifies the UTF-8 witness fixture (`source/application/tests/fixtures/byte_observation`), all four core primitives (`valid_utf8`, `no_nul`, `ascii_only`, `non_empty`) across Psi, `.psi` replay and native host execution, non-core module isolation, and compile-time rejection of unknown names or wrong arguments.

```sh
python3 source/application/tests/byte_observation.py /path/to/rust-cli /path/to/omega-written-cli
python3 source/application/tests/byte_observation_imports.py /path/to/rust-cli /path/to/omega-written-cli
```

Python `unittest` suites for the harness scripts themselves live in `unit/`:

```sh
python3 -m unittest discover -s source/application/tests/unit -v
```

The import check runs the same file-local aliases in Psi and in a native program whose source exceeds the streaming window. Rebinding an alias later in the same file must report the duplicate.

Run the Linux x86-64 publication checks from the repository root with a Rust CLI built from the same checkout.

```sh
/path/to/rust-cli build --target linux_x86_64 source/application/build.omg
python3 source/application/tests/executable_output.py source/application/build/omega-program
python3 source/application/tests/stream_capacity.py /path/to/rust-cli --selfhost source/application/build/omega-program
```

The publisher check launches a fresh Linux executable. The capacity check compares every byte of a 10 MiB image, exercises the full relocation table and checks relocations that cross a file window. The Omega-written CLI builds and launches a near-limit project and preserves its executable when an additional module exceeds the limit.

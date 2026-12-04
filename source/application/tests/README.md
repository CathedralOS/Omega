# Hosted compiler comparisons

Run these checks with a Rust-built Omega CLI and an Omega-written CLI for the current host:

```sh
python3 source/application/tests/domain_carriers.py /path/to/rust-cli /path/to/omega-written-cli
python3 source/application/tests/private_atomic_retry.py /path/to/rust-cli /path/to/omega-written-cli
```

The domain checks combine the shared facts samples with the authored scalar, record and array programs in `tests/fixtures/domains/`. The atomic checks use the shared synchronization samples, the observable cell reads in `tests/fixtures/synchronization/run/observed_private_atomic_cells/`, and the Omega project in `tests/fixtures/synchronization/authoring/private_atomic_retry/`. That project writes the programs with repeated borrows, nested calls and different release sites in one Psi batch. The host runs each resulting source file through both compilers and checks their diagnostics and execution outcomes.

On Linux x86-64, `python3 source/application/tests/stream_capacity.py /path/to/rust-cli --selfhost /path/to/omega-written-cli` builds a driver against the compiler’s streaming writer. It checks every byte of a 10 MiB image, relocations that cross a file window, and refusal past the code limit. The Omega-written CLI also builds and launches a near-limit project and preserves its executable when an additional module exceeds the limit.

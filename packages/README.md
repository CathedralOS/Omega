# Opt-in packages

These packages use ordinary path dependencies. Each directory contains its
own Build and can be copied into a project independently. They are outside
the toolchain's [bundled catalog](../source/library/packages.tsv).

| Package | Imports | Example |
| --- | --- | --- |
| [units](units) | `{units}/units.omg` | [Convert kilometers to meters](../source-rust/application/tests/fixtures/domains/run/quantity_conversion/main.omg) |
| [collections](collections/README.md) | `{collections}/dense.omg`, `{collections}/growing.omg`, `{collections}/interner.omg` | [Intern byte keys and replay IDs](../tests/fixtures/collections/run/interner/replay.omg) |
| [cryptography](cryptography/README.md) | `{cryptography}/ed25519.omg`, `sha512.omg`, `sha3.omg`, `ml_dsa.omg`, `ml_kem.omg` | [Check published test vectors](../source-rust/application/tests/fixtures/library/run/pqc_vectors/main.omg) |
| [base64](base64) | `{base64}/base64.omg` | [Encode test vectors](../source-rust/application/tests/fixtures/library/run/crypto_vectors/main.omg) |
| [wav](wav/README.md) | `{wav}/playback.omg` | [Play a PCM WAV](../samples/programs/audio/sine_tone/main.omg) |
| [scientific](scientific) | `{scientific}/complex.omg`, `{scientific}/linear_algebra.omg` | [Compute phasor power](../samples/programs/scientific/w100/nf03_complex_carrier_ops/phasor_power/main.omg) |
| [task_scheduler](task-scheduler) | `{task_scheduler}/task_scheduler.omg` | [Select the fixed runtime and lifecycle providers](../samples/spec/build/task_runtime_start/valid/build.omg) |

The compiler and interpreter share a [page run pool](../source/foundation/page-run-pool/README.md)
that applications can also import by path.

For example, an application next to the `packages` directory can import
`{omega}/build/dependency.omg` in its `build.omg` and register the units package
inside its Build.

```omega
_ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../packages/units" }));
```

Product files can then import `{units}/units.omg`. Paths are relative to the
Build that declares the dependency.

## Base64 and Base64url

Base64 `encode` accepts up to 1,024 bytes, a 2,048-byte output buffer, and independent URL alphabet and padding flags. It returns the byte count. For `b64_encode` at an offset, reserve four bytes per three input bytes rounded up, including for an unpadded final group.

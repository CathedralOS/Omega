# Native Proof-Carrying Code (`native_pcc_verifier`)

Standalone linear-time (`O(instructions)`) Proof-Carrying Code verifier (TCB #2) for hosted `x86_64` and `aarch64` native images emitted by `source/subsystems/compiler/psi-to-code/`.

Mirrors [`source-rust/subsystems/compiler/psi-to-code/verification/native-pcc-verifier/`](../../../../../../source-rust/subsystems/compiler/psi-to-code/verification/native-pcc-verifier/) with 1:1 wire, decoder, and verification-invariant parity.

## Trust boundary (TCB #2 firewall)

- [`witness/`](witness/) (`native_pcc_witness`) defines the flat POD `PSINWIT\0` wire schema and BLAKE3 commitment codec. It depends only on `wire` and `system`.
- `emit_pipeline` depends only on `native_pcc_witness` (never on `native_pcc_verifier`) to stream witness records during code emission and seal the `PSINWIT\0` blob over the final patched `.text` bytes.
- `native_pcc_verifier` depends only on `native_pcc_witness`, `wire`, `psi_artifact_codec`, `psi_artifact_wire`, and `system` — zero backend lowering, instruction selection, optimization, register allocation, or ISA encoding dependencies.
- `canonical_native_pipeline` invokes `native_pcc_verifier` fail-closed before publishing any hosted `x86_64` or `aarch64` image (`linux_x86_64`, `macos_x86_64`, `windows_x86_64`, `linux_arm64`, `macos_arm64`, `windows_arm64`).

## Modules

| File | Responsibility |
| --- | --- |
| [`witness/native_pcc_witness.omg`](witness/native_pcc_witness.omg) | Flat POD `PSINWIT\0` v1 header, `FunctionWitnessHeader`, `OpSpan`, `HomeEntry`, `ObligationEntry`, zero-copy decoder, and domain-separated BLAKE3 text digest + trailing commitment. |
| [`x86_64_decode.omg`](x86_64_decode.omg) | Self-contained, fail-closed single-pass `x86_64` decoder returning exact register/stack/flag/branch/trap effects (`X86DecodedInsn`). |
| [`aarch64_decode.omg`](aarch64_decode.omg) | Self-contained, fail-closed single-pass `aarch64` decoder returning exact register/stack/branch/trap/probe effects (`Aarch64DecodedInsn`). |
| [`psi_extract.omg`](psi_extract.omg) | Extracts `PsiVerificationIndex` directly from checked `PSIART\0\0` wire bytes, re-verifying the raw envelope, semantic identity, and Section 4/6 seals (standalone entry requires Section 6 `PSIALN\0\0` rev 4 proof ledger and fails closed with `MissingProofLedger`). |
| [`verify.omg`](verify.omg) | Single-pass `O(instructions)` verifier checking cryptographic text/witness seals, function ordering and NOP-only padding, complete contiguous `OpSpan` coverage, prologue/epilogue/SP/red-zone/stack-probe/callee-save invariants, value-home agreement, and Section 6 + hardware-trap obligation backing. |
| [`native_pcc_verifier.omg`](native_pcc_verifier.omg) | Package entry point re-exporting standalone verification entry points. |
| [`native_pcc_verifier_test.omg`](native_pcc_verifier_test.omg) | Decoder and positive/negative verifier unit tests. |
| [`red_team_native_pcc_test.omg`](red_team_native_pcc_test.omg) | Adversarial outer-rehashed tamper suite across `x86_64` and `aarch64` (including `MissingProofLedger`, large stack probes, inlined obligations, Linux `exit_group`, and intra-span callee-save probe stubs). |

[Verification map](../README.md) · [Native pipeline](../../README.md)

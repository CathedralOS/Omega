# Portable Psi

[Source publication](../source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg)
hands a program to the [interpreter](../../interpreter/README.md) or
[native compiler](../psi-to-code/README.md). A saved artifact crosses the
[wire boundary](artifact/wire/README.md) before a receiving host can use it.

| If you have… | Start here |
| --- | --- |
| A machine or operation | [Machine records](machines/core) or [calls](machines/calls) |
| A required call before normal return | [Invocation analysis](required_invocation.omg) over ordered direct calls and successors |
| A prior proof artifact | [Admission and machine reuse](proof_reuse.omg), then [Stage 06 discharge](../source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/discharge/ledger.omg) |
| A block argument changing qualification | [Receipt lookup](qualification_changes.omg) on the published edge |
| A saved supplier | [Host inspection](../../../application/inspection/psi/README.md) |
| An entry point | [Execution roots](execution/reach/roots.omg), [reachability](execution/reach/static_reach_and_activation.omg) and [execution inputs](execution-inputs) |
| A value or reference | [Types](types), [layouts](layouts) and [access](access) |
| A question about legality | [Semantic checks](semantics/README.md) and the [verifiers](semantics/verifiers) |
| Publishing an artifact | [Public inputs and entry points](artifact/codec/publication/canonical_publish.omg), [identity tables](artifact/codec/publication/identities/input_identities.omg), [machine validation](artifact/codec/publication/machines/machine_checks.omg) and [section order](artifact/codec/publication/sections/semantic_sections.omg) |
| Encoding a machine | [Bodies](artifact/codec/publication/machines/machine_bodies.omg), [block traversal](artifact/codec/publication/machines/block_encoding.omg) and [operations](artifact/codec/publication/machines/operation_encoding.omg) |
| An artifact rejection | [Verification](verify/verify.omg) and [refusal reasons](verify/refusals.omg) |
| A new wire format marker | [Semantic header](artifact/wire/codecs/values/semantic_prefix.omg) and [republishing the saved Linux program](../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.md) |

[Compiler](../README.md) · [Rust Psi](../../../../source-rust/subsystems/compiler/psi/README.md)

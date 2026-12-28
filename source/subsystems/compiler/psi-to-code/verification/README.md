# Native verification

The [verification driver](psi_to_native_verification.omg) groups checks by
the evidence the caller needs to supply.

| Question | Start here | Follow the evidence |
| --- | --- | --- |
| Do emitted bytes match the plan? | [Object and ISA checks](checks/published_object_and_isa_verifier.omg) | [Published objects](published-objects), [instruction encodings](isa-conformance) and [runtime publication](runtime-publication) |
| Is the selected provider installed and callable? | [Provider and installation checks](checks/provider_and_installation_verifier.omg) | [Installation](installation-admission), [provider admission](provider-admission), [correspondence](provider-correspondence), [bindings](native-bindings) and [target providers](target-providers) |
| Which stage or policy failed? | [Stage and policy checks](checks/stage_and_policy_verifier.omg) | [Stage validators](stage-validators), [numeric intrinsics](numeric-intrinsics), [component description](component-description) and [behavior exclusions](behavior-exclusions) |
| Does emitted native `.text` satisfy checked `.psi` in linear time? | [Native PCC verifier](native-pcc-verifier/README.md) | [Witness codec (`PSINWIT\0`)](native-pcc-verifier/witness/native_pcc_witness.omg), [x86-64/AArch64 decoders](native-pcc-verifier/x86_64_decode.omg) and [linear verifier](native-pcc-verifier/verify.omg) |

[Driver tests](psi_to_native_verification_test.omg) · [Rust verification](../../../../../source-rust/subsystems/compiler/psi-to-code/verification/README.md) · [Native pipeline](../README.md)

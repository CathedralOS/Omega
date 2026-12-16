# Target selection and calling conventions

Start with the [target profile](target/target_profile.omg) and its
[feature set](target/features). Follow the [ABI driver](target_abi_driver)
for the decisions a target supplies to the [native pipeline](../README.md).

| Decision | Shared rules | Machine-specific rules |
| --- | --- | --- |
| How are values passed? | [Layout](layout), [calling conventions](calling-conventions/plans.omg) and [runtime ABI](runtime-abi) | [AArch64 entry](target-aarch64/entry) or [x86-64 entry](target-x86_64/entry) |
| Which registers are available? | [Register model](register-model) and [environment](register-environment) | [AArch64 model](target-aarch64/model) or [x86-64 model](target-x86_64/model) |
| Which instructions encode an operation? | [Intrinsics](intrinsics) | [AArch64 ISA](isa-aarch64), [x86-64 ISA](isa-x86_64) and [x86-64 encodings](x86_64-encoding) |

For the separate saved-Psi route, see [WebAssembly](wasm/saved_psi_to_wasm.omg).
The [Rust target packages](../../../../../source-rust/subsystems/compiler/psi-to-code/targets)
use the same names for the two native architectures.

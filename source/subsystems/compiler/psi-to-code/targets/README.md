# Target selection and calling conventions

Start with the [target profile](target/target_profile.omg) and its
[feature set](target/features). Follow the [ABI driver](target_abi_driver)
for the decisions a target supplies to the [native pipeline](../README.md).

| Decision | Shared rules | Machine-specific rules |
| --- | --- | --- |
| How are values passed? | [Layout](layout), [calling conventions](calling-conventions/plans.omg) and [runtime ABI](runtime-abi) | [AArch64 entry](target-aarch64/entry) or [x86-64 entry](target-x86_64/entry) |
| Which registers are available? | [Register model](register-model) and [environment](register-environment) | [AArch64 model](target-aarch64/model), [x86-64 model](target-x86_64/model) or [Alpha registers](register-environment/alpha.omg) |
| Which instructions encode an operation? | [Intrinsics](intrinsics) | [AArch64](isa-aarch64), [x86-64](isa-x86_64) with its [encodings](x86_64-encoding), and [Alpha tape](isa-alpha/README.md) |

For a stack target, follow the [stack driver](../driver/canonical_native_pipeline/stack.omg)
from Stage 00 into the [WebAssembly emitter](wasm/emit.omg).
Integer and floating-point operations share the [SIMD sequence emitters](wasm/simd/sequence_emitters.omg).
The [Rust target packages](../../../../../source-rust/subsystems/compiler/psi-to-code/targets/README.md)
cover the same decisions.

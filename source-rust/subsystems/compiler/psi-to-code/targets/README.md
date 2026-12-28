# Native targets

Start at the [target profile](target/src/target_profile.rs). Its
[machine model](target/src/machine_model.rs) and [semantics](target/src/target_semantics.rs)
describe the constraints the compiler must honor.

| Decision | Shared rules | Target details |
| --- | --- | --- |
| Pass arguments | [Calling conventions](calling-conventions/README.md) and [entry contracts](target/src/entry_contract.rs) | [Runtime ABI](runtime-abi) |
| Assign registers | [Register model](register-model) and [environment](register-environment/src/register_environment.rs) | [AArch64](target-aarch64), [x86-64](target-x86_64) and [Alpha](register-environment/src/alpha.rs) |
| Encode instructions | [Layout](layout) and [intrinsics](intrinsics) | [AArch64](isa-aarch64), [x86-64](isa-x86_64) and [Alpha tape](isa-alpha/README.md) |

[WebAssembly](wasm/src/lib.rs) has its own lowering and validation path. Its integer and floating-point operations share the [SIMD sequence emitters](wasm/src/simd/sequence_emitters.rs).
[Native compiler](../README.md) · [Hosted targets](../../../../../source/subsystems/compiler/psi-to-code/targets/README.md)

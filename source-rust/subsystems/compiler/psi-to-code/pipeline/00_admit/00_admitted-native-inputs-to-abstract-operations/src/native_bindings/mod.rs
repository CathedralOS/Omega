// Normalizes a completed Build `NativeBindingMaterialization` into an
// `EvaluatedNativeBinding` with its target-specific locator and retained receipt.
// We verify that the materialization matches the caller's canonical requirement
// identity and service declaration digest, validate the Build evaluation record,
// check that the locator mechanism is valid for its authored target (for example,
// raw syscalls are only accepted on Linux targets), and seal the producer closure,
// evaluation, and materialization digests into an `EvaluatedBindingReceipt`.
//
// Scope boundary: this module only normalizes and seals an already-completed Build
// binding value. It does not select providers, admit service schemas, check
// package authority, or grant execution admission; those decisions stay in the
// canonical provider-admission stages downstream.
//
// Provenance: unit tests for target-locator validation and requirement/service
// contract matching live in `plans_tests.rs`.

mod plans;
pub use plans::normalize_native_binding;

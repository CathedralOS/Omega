// Anchor for in-process WebAssembly binary validation before artifact publication.
//
// Every emitted core `.wasm` module (`validator.rs`) and Component Model binary
// (`component_validator.rs`) passes through this module so malformed encodings,
// stack-type bugs, address-width mismatches, or ambient imports fail inside the
// compiler rather than at runtime.
//
// `validator.rs` checks canonical core section ordering, LEB128/UTF-8 decoding,
// index-space bounds, structured-control and polymorphic operand-stack typing
// (including SIMD `0xFD`, bulk-memory `0xFC`, and atomics `0xFE`), `wasm32` vs
// `memory64` agreement, and exact import equality against `AdmittedNativeProviders`.
//
// `component_validator.rs` checks component headers, section framing, core and
// component index spaces, exact component import contracts, and recursively
// invokes `validate_wasm_binary` on every embedded core module (distinguishing
// generated shim/fixup helper modules from the main compiled core module).

pub mod component_validator;
pub mod validator;

pub use component_validator::{ComponentValidationContract, validate_wasm_component_binary};
pub use validator::{
    ExpectedWasmImport, ValidationContract, ValidationError, validate_wasm_binary,
};

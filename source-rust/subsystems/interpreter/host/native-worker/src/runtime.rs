// We own the host-side runtime machinery for isolated native providers:
// OS-backed W^X code placements (`code_placement`), zero-`dlopen` in-memory
// native container decoding & execution (`native_image`), fixed-frame
// shared-library loading (`native_code`), quarantined worker sessions
// (`native_provider_runtime`), cross-process pointer links (`pointer_links`),
// and bounded provider reference handles (`provider_references`).

pub mod code_placement;
pub(crate) mod native_code;
pub mod native_image;
#[path = "runtime/native_provider_runtime/native_provider_runtime.rs"]
pub(crate) mod native_provider_runtime;
pub(crate) mod pointer_links;
pub(crate) mod provider_references;

// We own the host-side runtime machinery for isolated native providers:
// fixed-frame shared-library loading (`native_code`), quarantined worker
// sessions (`native_provider_runtime`), cross-process pointer links
// (`pointer_links`), and bounded provider reference handles
// (`provider_references`).

pub(crate) mod code_placement;
pub(crate) mod native_code;
#[path = "runtime/native_provider_runtime/native_provider_runtime.rs"]
pub(crate) mod native_provider_runtime;
pub(crate) mod pointer_links;
pub(crate) mod provider_references;

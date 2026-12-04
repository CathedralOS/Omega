//! Native shared-library loading, quarantined worker sessions, pointer links,
//! and provider reference handles for `native-provider-runtime`.

pub(crate) mod native_code;
#[path = "runtime/native_provider_runtime/native_provider_runtime.rs"]
pub(crate) mod native_provider_runtime;
pub(crate) mod pointer_links;
pub(crate) mod provider_references;

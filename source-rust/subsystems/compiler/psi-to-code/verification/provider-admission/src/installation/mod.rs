// Installation-time provider custody, adapter call-graph construction, and
// native access lifecycle settlement.
//
// `provider_installation` joins canonical provider candidates and reached
// boundary calls into an `AdmittedProviderInstallation`; `adapters` retains
// selected provider adapters and constructs synchronous call graphs bound to
// those selections; `access_lifecycles` settles compiler-primitive access
// lifecycles, run-custody operations, and placed scalar accessors against the
// admitted installation and authority policy.

pub(crate) mod access_lifecycles;
pub(crate) mod adapters;
#[path = "provider_installation/provider_installation.rs"]
pub mod provider_installation;

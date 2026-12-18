// We hold the published service contracts carried by a Psi module:
// - `services`: `ServiceDeclaration` entries and root concrete/installation-bound
//   service reach summaries.
// - `service_schemas`: `TerminalServiceSchema` joining and validation, provider
//   exports and selections, program entry contracts, and receiver-side authentication
//   of toolchain-bundled Core services (filesystem, unsafe atoms, operand-bounded
//   host services) using exact `OwnerForm::ToolchainSource` source-file digests.
// - `reach_applications`: closed generic specialization telescopes, effect/crash/
//   termination/write-frame dependency terms, forwarded calls, and template
//   commitments.
// - `non_observation`: structural type graph reachability to decide whether a
//   boundary parameter exposes a write-only borrow requiring checked non-observation.
//
// We intentionally stop at contract representation, structural validation, and
// bundled-service authentication. Granting host capabilities, resolving build-time
// provider precedence, and source-level effect checking live outside this module.

pub(crate) mod non_observation;
pub(crate) mod reach_applications;
pub mod service_schemas;
pub(crate) mod services;

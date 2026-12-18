// We own independent physical evidence derivation (`derive_physical_evidence`):
// given a canonical Terminal Psi artifact, an emitted object, and the final
// image `.text` bytes, we walk every surviving boundary and operator occurrence
// in the optimization projection and re-derive its physical byte spans,
// relocation disposition, and provider/builtin/foreign/internal-call custody.
//
// `evidence` drives the top-level walk, enforces that every retained privileged
// port effect is claimed by a settlement, verifies a 1:1 bijection between
// derived `NativePhysicalChild` records and surviving occurrences, and recurses
// into composed private functions. Specialized submodules own each realization
// lane: `hosted_builtins`, `provider_settlements`, `foreign_calls` (with
// `fragment_custody` and `foreign_calls/floating_control`), `internal_calls`,
// `provider_custody`, `settlement_identity`, and canonical `hashing`.

// We never run this derivation during ordinary image emission; artifact
// identity excludes derived physical evidence so normal builds pay a single
// pass. Receivers call `derive_physical_evidence(..., seal_digests = false)`
// during `validate()` to verify spans and custody without computing throwaway
// child/composition digests, while explicit audits pass `seal_digests = true`.

// Unit tests live in `tests.rs`, `hashing/tag_tests.rs`,
// `hashing/width_tests.rs`, and `hosted_builtins/width_tests.rs`.

pub(crate) mod evidence;
pub(super) mod foreign_calls;
pub(super) mod fragment_custody;
pub(crate) mod hashing;
pub(super) mod hosted_builtins;
pub(super) mod internal_calls;
pub(super) mod provider_custody;
pub(super) mod provider_settlements;
pub(super) mod settlement_identity;
#[cfg(test)]
mod tests;

pub use evidence::NativePhysicalEvidenceDerivation;
pub(crate) use evidence::derive_physical_evidence;

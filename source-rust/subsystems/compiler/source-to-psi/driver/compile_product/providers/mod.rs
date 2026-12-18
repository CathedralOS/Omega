// We admit and normalize Build-selected provider records here over frozen
// `SyntaxTrees` + Stage 02 `ResolvedSideTable`. `provider_declarations`
// resolves each slot and named conformance to its Stage 02 `SymbolId` and
// classifies the subject; `provider_choices` merges explicit Build overrides,
// dependency defaults, and authored `Type::provider_defaults` machines per
// target while failing closed on conflicting slot bindings; `provider_requests`
// and `provider_settlement` handle request admission and worklist settlement.

// Scope boundary: this module settles source-level provider records only. We
// never fabricate native/ABI `ProviderPlan`s or prove that a provider's
// machine bodies satisfy its boundary trait — those belong to the lowered-form
// checker and native backend.

#[path = "provider_choices/provider_choices.rs"]
pub mod provider_choices;
#[path = "provider_declarations/provider_declarations.rs"]
pub mod provider_declarations;
pub(super) mod provider_requests;
pub(crate) mod provider_settlement;

// We admit and normalize Build-selected provider records here over frozen
// `SyntaxTrees` + Stage 02 `ResolvedSideTable`. `provider_declarations`
// resolves each slot and named conformance to its Stage 02 `SymbolId` and
// classifies the subject; `provider_choices` merges explicit Build overrides,
// dependency defaults, and authored `Type::provider_defaults` machines per
// target and refuses conflicting slot bindings. `provider_requests` admits
// Build requests before lowering.

// Scope boundary: this module settles source-level provider records only. We
// never fabricate native/ABI `ProviderPlan`s or prove that a provider's
// machine bodies satisfy its boundary trait — those belong to the lowered-form
// checker and native backend.

pub(super) mod native_supplies;
pub(super) mod provider_binding;
#[path = "provider_choices/provider_choices.rs"]
pub mod provider_choices;
#[path = "provider_declarations/provider_declarations.rs"]
pub mod provider_declarations;
pub(super) mod provider_requests;

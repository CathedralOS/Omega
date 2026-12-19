#![deny(clippy::wildcard_enum_match_arm)]
// We record and check scalar application observations against an already-published
// Psi artifact, an optional deployment target (`TerminalTargetContext` +
// `AdmittedTargetLayouts`), and admitted provider selections. Each declared
// `ScalarApplicationId` gets a 1-based slot in `applications` holding its return
// value and any captured intermediate `EntryResult` values; range and predicate
// conditions are then discharged against those recorded observations under the
// active `ScalarConditionScope` (`Source`, `SourceRoots`, `Invocation`, or
// `AbiStorage`).
//
// When a Product completion extends an earlier completed scope via
// `with_completed_scope`, we share the prior `Arena<ApplicationObservations>`
// behind an `Arc` and copy-on-write only when new results are recorded. Already
// discharged condition indices stay in `CompletedScalarConditions` (sorted for
// binary search) so expanding the root set does not re-evaluate proved facts,
// while any re-executed application must still reproduce its inherited value.

// Scope boundary: this crate validates and stores observations against a
// published Psi artifact and admitted execution inputs. It does not execute
// machines, choose provider bindings, or compute target layouts from scratch.
#![forbid(unsafe_code)]
mod abi_storage;
pub use abi_storage::CallingAbiStorageDemand;

mod observations;
pub use observations::ScalarLayoutObservationError;

mod conditions;
pub use conditions::ScalarConditionSelection;
mod entry_checks;
pub use entry_checks::{AdmittedScalarEntry, ScalarEntryChecks, ScalarEntryPrerequisites};
mod completion;
pub use completion::{AdmittedScalarApplications, ScalarApplicationClosure, ScalarScopeInputs};
#[cfg(test)]
mod completion_tests;
use arena::Arena;
use psi_provider_selections::AdmittedProviderSelections;
use psi_target_layouts::{AdmittedTargetLayouts, TerminalTargetContext};
use semantic_vocabulary::{ScalarApplicationId, ValueId};
use terminal_semantics::entry_values::TerminalScalarValue;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) enum ScalarConditionScope {
    #[default]
    Source,
    SourceRoots(Vec<terminal_psi::ProofDeclarationId>),
    Invocation(Vec<terminal_psi::ProofDeclarationId>),
    AbiStorage(AbiStorageScope),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AbiStorageScope {
    declaration: semantic_vocabulary::CallingAbiIdentity,
    applications: Vec<ScalarApplicationId>,
}

impl From<&CallingAbiStorageDemand> for AbiStorageScope {
    fn from(demand: &CallingAbiStorageDemand) -> Self {
        Self {
            declaration: demand.declaration().clone(),
            applications: demand.applications().to_vec(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct ApplicationObservations {
    value: Option<TerminalScalarValue>,
    results: Arena<EntryResult>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) enum EntryResult {
    #[default]
    Missing,
    Observed {
        result: ValueId,
        value: TerminalScalarValue,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct CompletedScalarConditions {
    ranges: Vec<usize>,      // Sorted ascending for binary-search membership checks.
    predicates: Vec<usize>,  // Sorted ascending for binary-search membership checks.
    completions: Vec<usize>, // Sorted ascending for binary-search membership checks.
}

impl CompletedScalarConditions {
    fn new(conditions: &ScalarConditionSelection<'_>) -> Self {
        fn sorted(positions: &[usize]) -> Vec<usize> {
            let mut positions = positions.to_vec();
            if !positions.is_sorted() {
                positions.sort_unstable();
            }
            positions
        }
        Self {
            ranges: sorted(conditions.ranges()),
            predicates: sorted(conditions.predicates()),
            completions: sorted(conditions.completions()),
        }
    }
}

pub struct ScalarApplicationObservations<'artifact> {
    // Fixed execution inputs bound at construction.
    artifact: terminal_codec::TerminalExecutionView<'artifact>,
    targets: Option<&'artifact TerminalTargetContext>,
    providers: &'artifact AdmittedProviderSelections,
    layouts: Option<AdmittedTargetLayouts>, // Present iff both `targets` and `layout_target` were supplied.
    layout_target: Option<psi_target_layouts::LayoutTargetFacts>,
    carrier_layout: Option<semantic_vocabulary::TargetCarrierLayout>, // Requires `targets.is_some()`.

    // Mutable observation state and optional inherited completion baseline.
    applications: std::sync::Arc<Arena<ApplicationObservations>>, // 1-based `ScalarApplicationId` maps to slot `id - 1`.
    condition_scope: ScalarConditionScope,
    inherited: Option<completion::CompletedScalarScope>,
    reexecuted: Vec<bool>, // Parallel to `applications` when `inherited` is `Some`; tracks re-run slots.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarApplicationValues(std::sync::Arc<Arena<ApplicationObservations>>);

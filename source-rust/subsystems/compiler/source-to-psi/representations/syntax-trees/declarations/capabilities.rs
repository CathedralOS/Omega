// Syntax nodes for capability declarations, their fields and states, and
// contract clauses (`requires`, `ensures`, `crashes`).

use crate::item::*;

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct CapabilityDefinition {
    pub name: Identifier,
    pub members: HandleSpan<CapabilityMember>,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum CapabilityMember {
    Field(CapabilityField),
    State(CapabilityState),
}

impl Default for CapabilityMember {
    fn default() -> Self {
        Self::Field(CapabilityField::default())
    }
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct CapabilityField {
    pub name: Identifier,
    pub type_reference: crate::types::TypeReferenceHandle,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct CapabilityState {
    pub signature: StateSignature,
    pub contracts: HandleSpan<CapabilityContract>,
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct CapabilityContract {
    pub kind: CapabilityContractKind,
    pub keyword_source_span: Option<source_text::SourceSpan>, // Span of the `requires`/`ensures`/`crashes` keyword for diagnostics.
    pub binding: Option<Identifier>, // Optional result binder on `ensures` clauses.
    pub facts: HandleSpan<ProofFact>,
}

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum BoundaryDelegatedAxis {
    Suspends,
    Blocks,
    Terminates,
    Crashes(CrashCause),
}

impl BoundaryDelegatedAxis {
    /// Canonical operational dependency axis index matching `ClosedReachApplication`:
    /// `0 = suspends`, `1 = blocks`, `2 = Trap`, `3 = Abort`, `4 = terminates`.
    pub const fn operational_index(self) -> usize {
        match self {
            Self::Suspends => 0,
            Self::Blocks => 1,
            Self::Crashes(CrashCause::Trap) => 2,
            Self::Crashes(CrashCause::Abort) => 3,
            Self::Terminates => 4,
        }
    }
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Default,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum CapabilityContractKind {
    Ensures,
    EnsuresForResultCase {
        result_case: HandleSpan<Identifier>,
    },
    #[default]
    Requires,
    Crashes {
        cause: CrashCause,
        modality: language_core::OperationalModality,
    },
    /// Explicit static-callback operational delegation on a bodyless boundary
    /// declaration (`suspends? from B`, `blocks? from B`, `terminates? from B`,
    /// `crashes? Cause from B`, or `crashes? Cause from B(arg1, ...)`).
    /// `CapabilityContract::binding` stores the callback binder identifier and
    /// `CapabilityContract::facts` stores any mapped argument expressions.
    CallbackDelegation {
        axis: BoundaryDelegatedAxis,
        mapped: bool,
    },
}

pub use semantic_vocabulary::CrashCause;

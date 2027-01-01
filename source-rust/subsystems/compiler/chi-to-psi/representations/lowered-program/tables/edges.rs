// Support module for `tables`: defines CFG edge rows (`EdgeRow`) carrying
// per-resource `Disposition`s and the shared `InvocationRow` used by both
// ordinary and terminal calls.

use semantic_vocabulary::{BlockId, InvocationSite, ObligationId, ValueId};

use crate::ExactPlaceId;

/// One edge of the lowered CFG, indexed by `EdgeId`.
///
/// Per `wiki/spec/terminal-psi/control_flow.md`: "An edge performs only its
/// authored transfers and discards. Closing a cycle does not itself dispose
/// anything."
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EdgeRow {
    pub source: BlockId,
    pub destination: Destination,
    pub dispositions: terminal_psi::SlabRange<Disposition>, // Every live conserved obligation on `source` appears exactly once.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Destination {
    /// Successor block (jump, conditional, or case arm).
    Block(BlockId),
    /// Normal machine return.
    Return,
    /// Terminal transfer with no normal return (process exit or no-normal call;
    /// calls_and_outcomes.md: no normal successor, return postconditions, or
    /// implicit cleanup).
    NoNormal,
}

/// Fate of one conserved resource or check crossing an edge.
///
/// Invariant (enforced by the checker): every live resource on `source` appears
/// exactly once (`wiki/spec/terminal-psi/ownership.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Disposition {
    pub obligation: ObligationId,
    pub fate: Fate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Fate {
    /// Same resource continues under a destination place (ownership.md:
    /// binding continues an arriving resource rather than creating a new claim).
    Continues { home: ExactPlaceId },
    /// Explicitly consumed by the edge's terminal transfer.
    Consumed,
    /// Disposed by automatic cleanup on this edge.
    CleanedUp,
    /// Validated no-code affine discard.
    Discarded,
    /// Abandoned by process exit (calls_and_outcomes.md: abandons outstanding
    /// linear resources without disposal receipts).
    Abandoned,
}

/// One call entry (`wiki/spec/language/state_contracts.md`: ordinary and
/// terminal calls invoke the selected machine with explicit parameters).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InvocationRow {
    /// Where the lowered form performs the call.
    pub site: InvocationSite,
    pub callee: Callee,
    /// Public contract this call uses (one body can implement several contracts).
    pub required_contract: Option<semantic_vocabulary::ContractId>,
    /// Arguments in parameter order (calls_and_outcomes.md: scalar and
    /// structural arguments share one ordered list).
    pub actuals: terminal_psi::SlabRange<Actual>,
    /// One `CallRequirement` check per callee `requires` clause in clause order
    /// (calls_and_outcomes.md).
    pub requirements: terminal_psi::SlabRange<ObligationId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Callee {
    /// Direct call to a machine or boundary declaration (a boundary call never
    /// resolves to a machine body here).
    Declared(semantic_vocabulary::TargetMachineCallable),
    /// Indirect call through a callable value (calls_and_outcomes.md: keeps the
    /// same argument, result, proof, and ownership rules).
    Selected { callable: ValueId },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Actual {
    Value(ValueId),
    Place(ExactPlaceId),
}

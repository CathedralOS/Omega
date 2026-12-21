// Affine discard records, nominal cleanup selections, and owned cleanup invocations for death edges.

use crate::{ClaimTransfer, NominalDeclarationIdentity, StructuralArgument, StructuralPathSegment};
use semantic_vocabulary::{MachineId, ObligationId, PlaceId, StructuralTypeId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralAffineDiscard {
    pub place: PlaceId,
    pub path: Vec<StructuralPathSegment>,
    pub structural_type: StructuralTypeId,
}

/// The carrier's access policy restricts who may dismantle the nominal wrapper
/// (`allow_consumers`) and may select a single automatic scope-exit cleanup
/// machine (`auto_cleanup`). Keep the original declaration separate from a
/// closed type application: instantiation does not widen who may end the
/// nominal wrapper.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NominalCleanupSelection {
    pub declaration: NominalDeclarationIdentity,
    /// Optional automatic scope-exit cleanup machine. When `Some(machine)`,
    /// `authorized_consumers` must contain `machine`.
    pub cleanup_machine: Option<MachineId>,
    /// Exact authorized consumer machines (from `AccessPlan::allow_consumers`).
    /// Empty denies all dismantling.
    pub authorized_consumers: Vec<MachineId>,
}

/// A death edge transfers its subject to an ordinary owned parameter.
/// Component and independent claims follow the same correspondence as a
/// source call; invoking cleanup does not itself settle those claims.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OwnedCleanupInvocation {
    pub subject: StructuralArgument,
    pub structural_type: StructuralTypeId,
    pub cleanup_machine: MachineId,
    pub claim_transfers: Vec<ClaimTransfer>,
    pub requirement_obligations: Vec<ObligationId>,
}

impl OwnedCleanupInvocation {
    // Packages owned cleanup into the standard call input view so downstream passes validate
    // and lower it through the same path as ordinary calls (one owned subject, no erased args
    // or crash continuations).
    pub const fn module_invocation(&self) -> crate::ModuleInvocationInputs<'_> {
        crate::ModuleInvocationInputs {
            callee: self.cleanup_machine,
            required_contract: None,
            arguments: &[],
            erased_arguments: &[],
            erased_proof_arguments: &[],
            structural_arguments: std::slice::from_ref(&self.subject),
            claim_transfers: self.claim_transfers.as_slice(),
            completion_receipts: &[],
            requirement_obligations: self.requirement_obligations.as_slice(),
            crash_continuations: &[],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalAffineCleanupAction {
    DiscardRoot(PlaceId),
    DiscardResidual(StructuralAffineDiscard),
    InvokeOwned(OwnedCleanupInvocation),
    RetireHome(PlaceId),
}

impl TerminalAffineCleanupAction {
    pub const fn path(&self) -> &[StructuralPathSegment] {
        match self {
            Self::DiscardRoot(_) | Self::RetireHome(_) => &[],
            Self::DiscardResidual(discard) => discard.path.as_slice(),
            Self::InvokeOwned(cleanup) => cleanup.subject.path.as_slice(),
        }
    }

    pub const fn invoked_machine(&self) -> Option<MachineId> {
        match self {
            Self::InvokeOwned(cleanup) => Some(cleanup.cleanup_machine),
            Self::DiscardRoot(_) | Self::DiscardResidual(_) | Self::RetireHome(_) => None,
        }
    }

    pub const fn place(&self) -> PlaceId {
        match self {
            Self::DiscardRoot(place) | Self::RetireHome(place) => *place,
            Self::DiscardResidual(discard) => discard.place,
            Self::InvokeOwned(cleanup) => cleanup.subject.place,
        }
    }
}

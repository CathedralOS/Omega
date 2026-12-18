// Portable Terminal Psi vocabulary for structural ownership, access capabilities, borrow
// tracking, claim transfers, affine cleanup, and placed access views and lifecycles.
//
// `AccessDeclarations` collects the module-level tables (`access_view_inputs`,
// `access_view_plans`, `access_lifecycle_plans`, `reborrow_restored_call_uses`). The
// submodules split the vocabulary by responsibility:
// - `capabilities`: `StructuralMultiplicity` and `StructuralAccess` lattices and loan attenuation.
// - `borrows`: call-boundary reborrow restoration records and retained borrow custody.
// - `claims`: loan completions, entry claims, call-site transfers, and completion receipts.
// - `cleanup`: affine discards, nominal cleanup selections, and owned cleanup invocations.
// - `placement`: access view inputs/plans, lifecycle storage custody, and RAM correspondence.
//
// These types carry lowered, checked facts and plans inside `TerminalModule`. They do not
// perform borrow checking, admission validation, or native lowering; policy and placement
// validation live in the sibling `access/policies` and `access/validated-placements` crates.

mod capabilities;
mod declarations;
pub use declarations::AccessDeclarations;
pub(crate) mod borrows;
pub(crate) mod claims;
pub(crate) mod cleanup;
pub(crate) mod placement;

pub use borrows::{
    RetainedBorrowContentProjection, RetainedBorrowCustody, RetainedBorrowPlace,
    RetainedBorrowPlaceRoot, TerminalBorrowBoundarySource, TerminalBorrowOwnerSegment,
    TerminalBorrowPlace, TerminalBorrowPlaceSegment, TerminalReborrowRestorationClass,
    TerminalReborrowRestoredCallUse, TerminalReborrowSharedCohortMember,
};
pub use capabilities::{StructuralAccess, StructuralMultiplicity, structural_access_covers};
pub use claims::{ClaimTransfer, CompletionReceipt, EntryClaim, LoanCompletion};
pub use cleanup::{
    NominalCleanupSelection, OwnedCleanupInvocation, StructuralAffineDiscard,
    TerminalAffineCleanupAction,
};
pub use placement::{
    AccessRamCorrespondence, AccessRamFieldCodec, AccessRamFieldCorrespondence,
    AccessViewInputError, AccessViewPlanError, AccessorScalarBoundaryDemand, AccessorValue,
    ResidentReferenceSource, TerminalAccessFieldPlan, TerminalAccessLifecycleExecution,
    TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalAccessOwner,
    TerminalAccessProfileOperand, TerminalAccessProfileRequirement, TerminalAccessStorage,
    TerminalAccessViewInput, TerminalAccessViewPlan, TerminalAccessor, TerminalAccessorKind,
    canonical_access_view_identity,
};

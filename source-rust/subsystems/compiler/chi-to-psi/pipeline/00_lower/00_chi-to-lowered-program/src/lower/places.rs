// Lowers structural storage for a single machine: roots, interned projections,
// the lowering-only forward write log, record/sum construction, field reads,
// stores, whole copies, affine transfers, loans, and local storage homes.
//
// We populate `MachineTables::places`, `MachineTables::roots`, and `Lowering::writes`
// in lockstep with the Terminal Psi operations that create or mutate storage:
// - Roots: we mint one `PlaceId` and one `PlaceRow { origin: Root }` per record
//   formal, storage-producing operation (literal, whole copy, record-returning
//   call, uninitialized local home), and record machine result (`ownership.md`).
//   An affine named local reserves its own home and receives its initializer via
//   a checked whole store; a copy local can reuse its initializer's unrestricted root.
// - Projections: `r.a` is the row `(r, Segment::Field(a))`, located by binary
//   search in the parent's sorted `children` and pushed only when absent, so the
//   same path always names one `ExactPlaceId`.
// - Write log (`Lowering::writes`): each `WriteRow` records what one operation
//   stored and where without asking what the place previously held:
//   * Scalar stores and scalar literal fields write `Content::Value(operand)`.
//   * Whole copies, moved record fields, case literals, and record call results
//     write `Content::Overwritten` on the affected place; the checker resolves
//     exact copied leaves or active cases from the operation at that program point.
//   * Uninitialized locals write `Content::Overwritten` on the root plus zero
//     constants on each scalar leaf.
//   * Entry formals are not writes; their demanded scalar leaves get
//     `ValueOrigin::StorageContent { place, after: None }`, while calls returning
//     results or exclusive loans supply `after: Some(call)` snapshots.

// Scope boundary: `Lowering::writes` is strictly lowering scratch — `join_reads`
// and call-overwritten content naming read it while lowering this machine, and it
// is discarded when lowering finishes. It is never stored in `MachineTables`;
// Stage 06 derives its own write log independently from the emitted operations.

pub(crate) mod contents;

use crate::body::Qualification;
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, DomainSemanticId, IntegerValue, MachineId, OperationId, PlaceId, ScalarType,
    StructuralCaseId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_check_tables::bindings::{Content, PlaceOrigin, PlaceRow, Segment};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::obligations::{ExecutionSite, Lender, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, NumericId, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    NativeLayoutCatalog, NativeLayoutFieldIdentity, Operation, OperationKind, OperationResult,
    RecordFieldInitializer, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralCaseDeclaration, StructuralCaseSuccessorEdge, StructuralDomainDeclaration,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralOperationResult, StructuralPathSegment, StructuralRecordStorage,
    StructuralStoreDisposition, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalAffineCleanupAction, TerminalIdentityIndex, TerminalIdentityTable,
    TerminalIdentityTableBuilder, Terminator,
};
use terminal_semantics::CollectionExtent;

use super::{Evaluation, Lowering, Reached, Value};
use crate::body::{
    Body, Expression, ExpressionKind, RecordField, RecordType, Signature, Statement, StorageShape,
    Target, ValueType,
};
use crate::{SourceOrigin, Unpositioned, Unserved, refuse};

/// One row of lowering's write log, in program order: within a block, rows
/// are pushed in operation order.
///
/// `wiki/spec/language/dependent_values.md`: "Invalidate flow refinements atom
/// by atom on overlapping written places". Knowledge about the old value stays
/// true; the write changes which value `place` and every overlapping place
/// holds from `at` on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct WriteRow {
    pub place: ExactPlaceId,
    pub at: ProgramPoint,
    pub content: Content,
}

/// Lowering records owner changes separately from scalar refinements.
/// Decomposition ends the wrapper while preserving its fields' contents.
#[derive(Clone, Copy)]
pub(super) enum OwnerChange {
    Returned(ExactPlaceId),
    Consumed(PlaceId),
}

mod declaration;
mod establishment;
mod lending;
mod locate;
mod paths;
mod reads;
#[cfg(test)]
pub(crate) use reads::require_access;
#[cfg(test)]
mod tests;
mod writes;

pub(crate) use declaration::{Records, borrowed_access, declare};
use declaration::{ZeroEligibilityError, is_stored_view};

/// What a slot holds: a scalar slot the value bound to it, a record slot the
/// root place of the value its formal, initializer or last whole assignment
/// established, and a scalar local declared without an initializer the root
/// place that is its home.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Bound {
    UninitializedRegister,
    Scalar(ValueId),
    Record(PlaceId),
    Observed(usize),
    Home(PlaceId),
    /// An `[erased]` formal or local: the term it names. Nothing evaluates
    /// it and no runtime expression may read it.
    Erased(Witness),
    /// The first scalar observation of a proof-only record in declaration order.
    ErasedRecord(ValueId),
    ErasedFormal(u32),
}

/// The term an erased binding names, with its operands already formed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Witness {
    Application(usize),
    Value(ValueId, ScalarType),
    Integer(
        semantic_vocabulary::IntegerType,
        semantic_vocabulary::IntegerValue,
    ),
    Boolean(bool),
}

impl Witness {
    pub(super) fn term(
        self,
        applications: &[semantic_vocabulary::ScalarTerm],
    ) -> semantic_vocabulary::ScalarTerm {
        use semantic_vocabulary::ScalarTerm;
        match self {
            Self::Application(index) => applications[index].clone(),
            Self::Value(id, scalar_type) => ScalarTerm::Value { id, scalar_type },
            Self::Integer(scalar_type, value) => ScalarTerm::Integer { scalar_type, value },
            Self::Boolean(value) => ScalarTerm::Boolean(value),
        }
    }
}

/// One step of a path beneath a root: a field of the record `owner`, or the
/// payload field of one case of the sum `owner`. A payload step is two
/// segments of the place, `Case` then `Field`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Step {
    Referent {
        owner: StructuralTypeId,
    },
    Index {
        owner: StructuralTypeId,
        element: StructuralTypeId,
        selector: ValueId,
        fixed: Option<u64>,
        collection_place: ExactPlaceId,
        contract: usize,
    },
    Field {
        owner: StructuralTypeId,
        field: usize,
    },
    Payload {
        owner: StructuralTypeId,
        case: usize,
        field: usize,
    },
}

/// One dispatch arm the open block lies in. For a case arm: the sum place
/// the dispatch selected on, the case, and for each payload field in
/// declaration order the block parameter it arrived as, `None` for a data
/// payload field, which has no value identity. The wildcard arm has no case.
/// The parameters are cleared once a write or exclusive loan in the arm may
/// change the subject, since they hold its payload at dispatch time.
/// control_flow.md: "Selected payload fields become scalar parameters on
/// that case's edge before cleanup."
#[derive(Debug, Clone)]
pub(super) struct Chosen {
    capture: Option<(arena::Handle<crate::body::CompletedValueCapture>, Located)>,
    place: ExactPlaceId,
    case: Option<usize>,
    parameters: Vec<Option<ValueId>>,
}

impl Chosen {
    /// A join must reload any selected payload whose cached parameters were
    /// invalidated on an incoming path. Keep disjoint selections unchanged.
    pub(super) fn retain_invalidation(&mut self, incoming: &Self) {
        debug_assert_eq!(self.place, incoming.place);
        if incoming.parameters.is_empty() {
            self.parameters.clear();
        }
    }

    /// Fallthrough retains the saved subject's storage and lifetime, without
    /// granting any particular case or carrying a case's payload parameters.
    pub(super) fn without_case(&self) -> Self {
        Self {
            capture: self.capture.clone(),
            place: self.place,
            case: None,
            parameters: Vec::new(),
        }
    }

    /// A computed subject owns its complete temporary root, including any
    /// sibling fields outside the projected sum selected by this match.
    pub(super) fn temporary(&self) -> Option<PlaceId> {
        self.capture
            .as_ref()
            .and_then(|(_, at)| at.fresh.then_some(at.root))
    }
}

/// A captured call loan and the staging home, if evaluating the argument
/// created a descriptor value that its normal continuation must retire.
pub(super) struct Lent {
    pub argument: (PlaceId, Vec<Step>, StructuralAccess),
    pub place: ExactPlaceId,
    pub lender: Lender,
    pub temporary: Option<PlaceId>,
}

// Storage a record-typed expression names before any copy is emitted.
#[derive(Debug, Clone)]
pub(super) struct Located {
    root: PlaceId,
    place: ExactPlaceId,
    path: Vec<Step>,          // Steps from `root` to `place`.
    record: StructuralTypeId, // Record type of `place` itself.
    fresh: bool, // True when produced by this expression alone (no slot names it, so no copy needed).
}

/// A captured storage location held by a `Statement::Observe` slot, covering
/// both record places and scalar places (homes, fields, or array elements).
#[derive(Debug, Clone)]
pub(super) enum Observed {
    Record(Located),
    Scalar {
        root: PlaceId,
        place: ExactPlaceId,
        path: Vec<Step>,
    },
}

impl Observed {
    pub(super) fn root(&self) -> PlaceId {
        match self {
            Self::Record(located) => located.root,
            Self::Scalar { root, .. } => *root,
        }
    }

    pub(super) fn place(&self) -> ExactPlaceId {
        match self {
            Self::Record(located) => located.place,
            Self::Scalar { place, .. } => *place,
        }
    }

    pub(super) fn path(&self) -> &[Step] {
        match self {
            Self::Record(located) => &located.path,
            Self::Scalar { path, .. } => path,
        }
    }
}

type CaseSelection = (Vec<(BlockId, Chosen)>, Option<(BlockId, Chosen)>);

/// A structural root's whole-value domains and the projected domains of the
/// fields beneath it.
pub(super) type Memberships = (
    Vec<semantic_vocabulary::StructuralDomainId>,
    Vec<terminal_psi::StructuralPathQualification>,
);

/// An evaluated operand of a record literal.
#[derive(Clone, Copy)]
enum Operand {
    Scalar(ValueId),
    Record(PlaceId),
}

fn owned_result(
    place: PlaceId,
    record: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    (qualifications, projected_qualifications): Memberships,
) -> StructuralOperationResult {
    StructuralOperationResult {
        place,
        structural_type: record,
        multiplicity,
        qualifications: qualifications.into(),
        projected_qualifications: projected_qualifications.into(),
        additional_input_qualifications: terminal_psi::ThinList::new(),
        qualification_establishments: terminal_psi::ThinList::new(),
        claims: terminal_psi::ThinList::new(),
    }
}

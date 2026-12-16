/*
The place family of lowering: structural roots, projections interned on first
use, the forward write log, record construction, field reads, stores, whole
copies, affine transfers and local storage homes. This is where
`MachineTables::places` and `roots` and lowering's own write log
(`Lowering::writes`) are filled, in lockstep with the Terminal Psi operations
that create or change the storage.

Roots. One Terminal `PlaceId` and one `PlaceRow { origin: Root }` per record
formal, per operation that produces storage (a literal, a whole copy, a call
with a record result, the home of a local declared without an initializer)
and for a record machine's result place; `roots` maps the `PlaceId` to its
row. An affine named local reserves a distinct home and receives its
initializer through a checked whole store. A continuing transfer retains
an explicit continuation even when whole transport consumed its source home.
Projected moves leave a home whose residuals and retirement belong to its
normal continuation. A copy local can
retain its initializer's unrestricted root. ownership.md: "Parameter,
named-local, and call-result roots retain distinct establishment identities."

Projections. `r.a` is the row `(r, Segment::Field(a))`, found by binary
search of the parent's sorted `children` and pushed only when absent, so a
path names one `ExactPlaceId` however often it is used. ownership.md:
"Resolve every segment against the type reached by the previous segment".

The write log. Each row says what one operation stored and where, and
nothing else: lowering never asks what a place holds. The log is lowering
scratch: join reads and the naming of call-overwritten contents read it while
this machine is lowered, and it ends with the machine. It is not part of
`MachineTables`; the checker derives its own log from the operations.

- A literal writes `Content::Value(operand)` on each scalar field of its
  fresh root, and a scalar store writes it on the exact leaf it names.
- A whole copy writes one `Content::Overwritten` on its fresh root, and a
  record moved into a field (a record operand of a literal, a record stored
  into a field) writes one on that field's place. `Content` has no way to
  say "what that other place held", so the row states only that the place
  has new contents; the operation at the row's point names the source, and
  the checker resolves each leaf through it with the same walk it uses for
  a read (`terminal-psi-to-terminal-psi`, `places`).
- A case literal writes one `Content::Overwritten` on its fresh root, then
  `Content::Value(operand)` on each scalar payload leaf and one
  `Content::Overwritten` on each data payload field. No row can say which
  case the root was established as: `Content` has no such form, so the
  checker reads it from the establishing operation at the root's row, as it
  reads a copy's source.
- A call's record result is one `Content::Overwritten` on its root. Scalar
  leaves receive initial logical identities, not computed values: only the
  checked callee contract can state what those exact returned leaves hold.
- A data local declared without an initializer writes one
  `Content::Overwritten` on its fresh root and a constant zero on each
  scalar leaf of the zero value. A scalar local declared that way writes
  the zero constant its home is established with on that home
  (`local-without-initializer`: a builtin scalar admits zero, so the zero is
  an established value).
- What a formal holds at entry is not a write. It is one value per scalar
  leaf with `ValueOrigin::StorageContent { place, after: None }`. Clauses
  and operations request the leaves; final lowering names them in place order.
  A block formal binds a new snapshot on each arrival. A call that returns a
  result or an exclusive argument supplies a distinct `after: Some(call)`
  version. Later writes do not change a captured snapshot.
*/

pub(crate) mod contents;

use crate::body::Qualification;
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, DomainSemanticId, IntegerValue, MachineId, OperationId, PlaceId, ScalarType,
    StructuralCaseId, StructuralDomainId, StructuralPlaceKind, StructuralTypeId, ValueId,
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
    StructuralDomainPredicate, StructuralFieldDeclaration, StructuralFieldType,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
    StructuralRecordStorage, StructuralStoreDisposition, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalAffineCleanupAction, TerminalIdentityIndex, TerminalIdentityTable,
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

mod declaration;
mod establishment;
mod lending;
mod locate;
mod paths;
mod reads;
#[cfg(test)]
mod tests;
mod writes;

#[cfg(test)]
use declaration::zero_eligibility;
pub(crate) use declaration::{
    Records, borrowed_access, byte_domain_identity, declare, natural_record,
};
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
    capture: Option<(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        Located,
    )>,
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

/// The storage a record-typed expression names, before anything is copied.
#[derive(Debug, Clone)]
pub(super) struct Located {
    root: PlaceId,
    place: ExactPlaceId,
    /// The steps from the root to the place.
    path: Vec<Step>,
    /// The record type of the place itself.
    record: StructuralTypeId,
    /// The root was produced by this expression's own operation, so no slot
    /// names it and it can be used as the value without a copy.
    fresh: bool,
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
        qualifications,
        projected_qualifications,
        additional_input_qualifications: Vec::new(),
        qualification_establishments: Vec::new(),
        claims: Vec::new(),
    }
}

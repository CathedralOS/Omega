//! Expression, atomic/packed/descriptor-control operation, call target, and
//! match-selector IR types for Stage 05 machine bodies.

use super::{ArmGuard, DomainInstance, Policy, Statement, Strict, ValueType};
use crate::SourceOrigin;
use semantic_vocabulary::{
    IntegerValue, MachineId, Proposition, StructuralFieldId, StructuralTypeId, ValueId,
};

#[derive(Debug, Clone, PartialEq)]
pub struct Expression {
    /// Source acknowledgements survive primitive folding until position checking.
    pub call_context: Option<terminal_psi::CallAcknowledgement>,
    pub kind: ExpressionKind,
    /// `None` for a Unit result: a call of a Unit machine, or a `match` whose
    /// arms complete with Unit.
    pub result: Option<ValueType>,
    pub source: SourceOrigin,
}

impl Expression {
    pub(crate) fn mutable_omission(&self) -> bool {
        match &self.kind {
            ExpressionKind::Record {
                mutable_omission, ..
            }
            | ExpressionKind::Case {
                mutable_omission, ..
            } => mutable_omission.is_some(),
            ExpressionKind::RequireValueIndices { operand, .. } => operand.mutable_omission(),
            _ => false,
        }
    }

    pub(crate) fn with_membership_tests(
        mut self,
        tests: impl DoubleEndedIterator<Item = (Expression, DomainInstance)>,
    ) -> Self {
        for (subject, domain) in tests.rev() {
            self = Self {
                call_context: None,
                result: self.result,
                source: self.source,
                kind: ExpressionKind::TestMembership {
                    subject: Box::new(subject),
                    domain,
                    predicate: Box::new(self),
                },
            };
        }
        self
    }

    /// Whether every path through this expression leaves the enclosing
    /// machine via a `crash` or `transition` statement rather than delivering
    /// a value to its enclosing context.
    pub(crate) fn diverges(&self) -> bool {
        match &self.kind {
            ExpressionKind::Block { statements, value } => {
                value.as_deref().is_some_and(Self::diverges)
                    || (value.is_none()
                        && statements.last().is_some_and(|statement| {
                            matches!(
                                statement,
                                Statement::Dispatch { .. }
                                    | Statement::Arm {
                                        guard: ArmGuard::Always | ArmGuard::Final(_),
                                        ..
                                    }
                            )
                        }))
            }
            ExpressionKind::Match { arms, default, .. } => {
                (!arms.is_empty() || default.is_some())
                    && arms.iter().all(|(_, arm)| arm.diverges())
                    && default.as_deref().is_none_or(Self::diverges)
            }
            _ => false,
        }
    }
}

/// Convert a checked clause value into the scalar lane, retaining the
/// declaration and ordered application operands at every node.
pub(crate) fn scalar_clause_value(
    values: Vec<semantic_vocabulary::ClauseValue>,
) -> Option<semantic_vocabulary::ScalarTerm> {
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand, ScalarTerm};
    let mut terms = Vec::<ScalarTerm>::with_capacity(values.len());
    for value in values {
        let ClauseCarrier::Scalar(scalar_type) = value.carrier else {
            return None;
        };
        let term = match value.operand {
            ClauseOperand::Scalar(term) => term,
            ClauseOperand::Application {
                declaration,
                arguments,
            } => {
                let arguments = arguments
                    .into_iter()
                    .map(|position| terms.get(position as usize).cloned())
                    .collect::<Option<Vec<_>>>()?;
                ScalarTerm::DeclarationApplication {
                    declaration,
                    arguments,
                    scalar_type,
                }
            }
            ClauseOperand::Input(_)
            | ClauseOperand::ProjectedInput(_)
            | ClauseOperand::Formal(_)
            | ClauseOperand::MathematicalApplication { .. }
            | ClauseOperand::FloatMeaning(_) => {
                return None;
            }
        };
        terms.push(term);
    }
    terms.pop()
}

#[derive(Debug, Clone, PartialEq)]
pub enum AtomicOperation {
    Access(AtomicAccess),
    Fence(terminal_psi::FenceOrdering),
}

#[derive(Debug, Clone, PartialEq)]
pub struct AtomicAccess {
    pub place: Box<Expression>,
    pub event: terminal_psi::AtomicAccessEvent<usize>,
    pub operands: Vec<Expression>,
    pub result: language_core::atomic::AtomicExpressionResultCustody,
}

impl AtomicOperation {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &Expression> {
        let (place, operands) = match self {
            Self::Access(access) => (Some(access.place.as_ref()), access.operands.as_slice()),
            Self::Fence(_) => (None, &[][..]),
        };
        place.into_iter().chain(operands)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackedIntegerOperation {
    Unary(semantic_vocabulary::PackedIntegerUnaryOperation),
    Binary(semantic_vocabulary::PackedIntegerBinaryOperation),
    FloatBinary(semantic_vocabulary::PackedFloatBinaryOperation),
    FloatTernary(semantic_vocabulary::PackedFloatTernaryOperation),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ValueIndexExpectation {
    Expression(Expression),
    SameAsSlot(usize),
}

#[derive(Debug, Clone, PartialEq)]
pub enum DescriptorControlOperation {
    ReadTaskRegister {
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ReadSegmentSelector {
        register: language_core::descriptor_tables::SegmentRegister,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ReloadSegmentDescriptors {
        kind: language_core::descriptor_tables::SegmentReload,
        entries: u16,
        gdt: Box<Expression>,
        selector: Box<Expression>,
        scratch: Box<Expression>,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ActivateTaskRegister {
        entries: u16,
        gdt: Box<Expression>,
        task_state: Box<Expression>,
        task_state_access: language_core::ReferenceAccess,
        selector: Box<Expression>,
        scratch: Box<Expression>,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
}

impl DescriptorControlOperation {
    pub(crate) fn source_service(&self) -> semantic_vocabulary::ServiceReachId {
        match self {
            Self::ReadTaskRegister { source_service, .. }
            | Self::ReadSegmentSelector { source_service, .. }
            | Self::ReloadSegmentDescriptors { source_service, .. }
            | Self::ActivateTaskRegister { source_service, .. } => *source_service,
        }
    }

    /// Operand expressions in source evaluation order with whether each is
    /// mutably borrowed by the operation.
    pub(crate) fn inputs(&self) -> Vec<(&Expression, bool)> {
        match self {
            Self::ReadTaskRegister { .. } | Self::ReadSegmentSelector { .. } => Vec::new(),
            Self::ReloadSegmentDescriptors {
                gdt,
                selector,
                scratch,
                ..
            } => vec![
                (gdt.as_ref(), true),
                (selector.as_ref(), false),
                (scratch.as_ref(), true),
            ],
            Self::ActivateTaskRegister {
                gdt,
                task_state,
                task_state_access,
                selector,
                scratch,
                ..
            } => vec![
                (gdt.as_ref(), true),
                (
                    task_state.as_ref(),
                    *task_state_access != language_core::ReferenceAccess::Shared,
                ),
                (selector.as_ref(), false),
                (scratch.as_ref(), true),
            ],
        }
    }
}

/// The authenticated core collection operation contract read from
/// `source/library/core/indexing/indexing.omg` and carried from Stage 05
/// reading into lowering (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionContract {
    pub primitive: language_core::sealed_intrinsics::CollectionPrimitive,
    pub requires: Vec<Proposition>,
    pub ensures: Vec<Proposition>,
    pub extent: Option<semantic_vocabulary::ScalarTerm>,
}

/// Resident extent metadata retained from `view_resident_mut` until lowering
/// resolves the two structural domain IDs (`Granted` and `Resident<P, Source>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReadResidentReference {
    pub extent_carrier: StructuralTypeId,
    pub base: StructuralFieldId,
    pub length: StructuralFieldId,
    pub granted: DomainInstance,
    pub resident: DomainInstance,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExpressionKind {
    /// Operand indices refer to the event's source evaluation order.
    Atomic(AtomicOperation),
    /// A cataloged value-producing inline assembly read (`in`, `read_cr*`,
    /// `rdmsr`, `pushfq`, system-register reads).
    RegisterAccess {
        operation: language_core::inline_assembly::AsmRegisterOperation,
        inputs: Vec<Expression>,
        source_service: Option<semantic_vocabulary::ServiceReachId>,
        service: Option<semantic_vocabulary::ServiceId>,
    },
    /// Sealed x86 segment-selector and task-register control operations
    /// lowered directly to Terminal Psi descriptor operations.
    DescriptorControl(DescriptorControlOperation),
    /// In the body of a mathematical machine generic over machines, or of
    /// one that calls such a machine: a machine parameter applied to its
    /// arguments, or a generic mathematical machine applied to the machines
    /// passed for its machine parameters and then its arguments. Only the
    /// mathematical signature reads it; it has no operation.
    Applied {
        head: AppliedHead,
        machines: Vec<PassedMachine>,
        arguments: Vec<Expression>,
    },
    /// Apply the supplied implication to fixed subjects without executing a call.
    /// `source` is one of the machine's proof formals, or a named machine
    /// that does no work, a theorem over indexed data, whose citation is a
    /// fact-only invocation. For a named machine `arguments` are the call's
    /// own, one per formal of the machine.
    TheoremApplication {
        source: terminal_psi::TheoremSource,
        arguments: Vec<Expression>,
        /// For a proof formal, the field path each argument reads: empty
        /// for a scalar subject, and a scalar field's path when the
        /// argument names a record formal. Empty for a named machine.
        fields: Vec<Vec<semantic_vocabulary::CanonicalStructuralPathSegment>>,
        /// For a proof formal, the sum formal given each of the applied
        /// contract's sum subjects, in its order. Empty for a named machine.
        sums: Vec<Expression>,
        /// One proof for each of the applied contract's own proof
        /// parameters, such as `inner` in `Step::<inner>(n)`.
        instantiation: Vec<terminal_psi::TheoremSource>,
    },
    /// The enclosing match's already captured place, never its selector again.
    SavedSubject(arena::Handle<crate::source_state::expression::CompletedValueCapture>),
    /// A logical test needs the operand's prior nominal evidence even when
    /// its runtime predicate never reads that operand.
    TestMembership {
        subject: Box<Expression>,
        domain: DomainInstance,
        predicate: Box<Expression>,
    },
    Integer(IntegerValue),
    /// Concrete fixed-width integer literal whose value exceeds compact `i128`/`u128`.
    WideInteger(Box<bignum::BigInt>),
    /// Exact IEEE representation after one rounding at the landing boundary.
    Float(semantic_vocabulary::IeeeFloatValue),
    Boolean(bool),
    /// Ordinary zero construction, with the same establishment and custody
    /// checks as zero-initialized locals. No source expression is evaluated.
    Zero,
    /// A stored exact selection. Construction keeps code and its required
    /// contract; it evaluates no arguments and invokes no body.
    MachineValue {
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    /// Actual immutable octets established at this expression's operation.
    ByteLiteral(Vec<u8>),
    /// Observe the selected location once, preserving its actual borrow and projection.
    StorageLocation {
        query: terminal_psi::StorageLocationQuery,
        place: Box<Expression>,
        home: Option<String>,
        first_element: Option<StructuralTypeId>,
        first_element_contract: Option<Box<CollectionContract>>,
    },
    /// The selected builtin observation, after evaluating its actual base.
    /// Even a statically known extent cannot erase that evaluation or its
    /// storage use. The observation itself neither moves nor lends backing.
    CollectionMeasure {
        base: Box<Expression>,
        measure: crate::source_state::expression::CollectionMeasure,
    },
    PackedInteger {
        operation: PackedIntegerOperation,
        operands: Vec<Expression>,
    },
    /// Observe the current bytes through the already formed shared loan.
    /// The Boolean result is tied to that exact view, not its whole backing.
    ByteSequencePredicate {
        base: Box<Expression>,
        predicate: semantic_vocabulary::ByteSequencePredicate,
    },
    /// An erased declaration application whose value leaves name body slots.
    ErasedApplication(semantic_vocabulary::ScalarTerm),
    /// A checked scalar computed in its selected target scope.
    ScalarApplication {
        application: semantic_vocabulary::ScalarApplicationId,
    },
    /// One byte of a borrowed byte view, read at `index`. The view is
    /// measured where the byte is read, and the read owes `index < length`
    /// against that measurement (byte_views.md, `ByteSequenceRead`). A byte
    /// of a view is a value and never a place: it is neither assigned nor
    /// lent.
    ByteElement {
        base: Box<Expression>,
        index: Box<Expression>,
        /// The actual byte carrier, retained for address formation as well
        /// as value reads. A callee cannot choose this storage identity.
        element: StructuralTypeId,
        contract: Box<CollectionContract>,
    },
    /// A new descriptor over the same shared backing. Missing endpoints
    /// mean zero and the captured descriptor's own length, respectively.
    CollectionSubslice {
        base: Box<Expression>,
        start: Option<Box<Expression>>,
        end: Option<Box<Expression>>,
        contract: Box<CollectionContract>,
    },
    /// A shared reference to the whole of the view `base` as `[T; extent]`.
    /// The view's length must equal `extent`; the reference borrows the
    /// view's backing and copies nothing.
    CollectionFixedArray {
        base: Box<Expression>,
        extent: u64,
    },
    /// A view of the captured collection, preserving its elements or presenting
    /// their complete representation. Formation borrows that exact backing and
    /// owns a separate loan occurrence.
    CollectionView {
        base: Box<Expression>,
        access: language_core::ReferenceAccess,
        element: StructuralTypeId,
        /// Present for `core::indexing::view` / `view_mut` formations; `None`
        /// for representation recasts and internal mutable view reborrows.
        contract: Option<Box<CollectionContract>>,
    },
    Array {
        elements: Vec<Expression>,
    },
    Index {
        base: Box<Expression>,
        index: Box<Expression>,
        contract: Box<CollectionContract>,
    },
    /// A formal or local. A scalar slot is the value it holds, or for a
    /// local declared without an initializer a fresh read of its home; a
    /// record slot is the root place it holds.
    Slot(usize),
    /// A value materialized as storage owned by this invocation.
    /// Each evaluation establishes a fresh root for the loan.
    OwnedTemporary {
        occurrence: crate::source_state::expression::ExpressionHandle,
        value: Box<Expression>,
        scalar_home: Option<StructuralTypeId>,
    },
    /// `R { a: x, b: y }`: each operand in authored order, then one atomic
    /// establishment of the record `result` names.
    /// `wiki/spec/terminal-psi/structural_access.md`: "Each operand is
    /// evaluated in authored order before this operation. Establishment is
    /// atomic after all operands are available". Each entry is the field's
    /// position in the record's declaration and its operand. A mutable
    /// omission literal has no operand for an uninitialized field.
    Record {
        /// The number of authored operands before the generated defaults.
        /// Only direct initialization of mutable storage can defer establishment.
        mutable_omission: Option<usize>,
        package_witnesses: Vec<StructuralTypeId>,
        fields: Vec<(usize, Expression)>,
        erased: Vec<(StructuralFieldId, Expression)>,
    },
    /// `base.field`: the field at this position of the record `base` names.
    /// `wiki/spec/language/expressions.md`: "Dot access remains data-field
    /// projection; it does not select or invoke a machine."
    Field {
        base: Box<Expression>,
        field: usize,
    },
    /// `S::C { p: x }`, `S::C {}` and `S::C`: each payload operand in
    /// authored order, then one atomic establishment of the sum `result`
    /// names as the case at this position. Each entry is the payload field's
    /// position in the case and its operand. A missing operand follows
    /// the same mutable initialization rule as a record field. `wiki/spec/language/data_and_literals.md`: "Case values
    /// always use their carrier-qualified member path."
    Case {
        /// As for a record, the first generated default follows the authored operands.
        mutable_omission: Option<usize>,
        case: usize,
        fields: Vec<(usize, Expression)>,
        erased: Vec<(StructuralFieldId, Expression)>,
    },
    /// The payload field at position `field` of case `case` of the sum
    /// `base` names. It is storage that exists only while that case is
    /// selected; whether it is, at this use, is the checker's payload
    /// judgment (`terminal-psi-to-terminal-psi`, `places`), not something stated here.
    Payload {
        base: Box<Expression>,
        case: usize,
        field: usize,
    },
    /// `subject in S::C`: whether the sum `subject` names currently holds
    /// the case at this position. A Boolean.
    IsCase {
        subject: Box<Expression>,
        case: usize,
    },
    /// Evaluate the captured operands from left to right before testing any
    /// row. A single scalar or sum may dispatch directly by its value or tag.
    /// Other rows carry short-circuit predicates over the completed captures.
    /// A written wildcard supplies the default. Otherwise the checker must
    /// prove the final test for every remaining arrival.
    Match {
        subjects: Vec<MatchOperand>,
        arms: Vec<(Selector, Expression)>,
        default: Option<Box<Expression>>,
    },
    /// A block-valued dispatch arm: its statements in order, then `value`,
    /// whose result is the block's; `None` is the Unit value. The slots the
    /// statements bind leave scope with the arm, which ends their storage on
    /// its edge out of the dispatch
    /// (`wiki/spec/language/expressions.md`: "A block introduces local scope
    /// and cleanup edges, not a new machine declaration").
    Block {
        statements: Vec<Statement>,
        value: Option<Box<Expression>>,
    },
    /// Both operands, left then right, then the operation under its selected
    /// policy. A suffix selects a policy even when the result is bare.
    Strict {
        operation: Strict,
        policy: Option<Policy>,
        left: Box<Expression>,
        right: Box<Expression>,
    },
    Not(Box<Expression>),
    BitwiseNot(Box<Expression>),
    /// `operand as T` between two integer carriers, neither carrying a
    /// domain: the operand, then the one exact conversion to `result`.
    /// `wiki/spec/language/domains.md`, "Carrier casts": "`value as T`
    /// changes the carrier through a unique exact compiler-derived
    /// transformation: exact widening, or narrowing with representability
    /// proved. The denoted value does not change."
    Cast(Box<Expression>),
    /// A cast that adds or removes an arithmetic policy and keeps the carrier,
    /// `x as +Wrapping` or `w as -Wrapping`: the operand, whose value is the
    /// result. Only `result` differs from the operand, and only in its
    /// policy, so no operation is emitted and the operand keeps the
    /// operations its own type chose.
    Requalify(Box<Expression>),
    /// Establish predicates of this operand before continuing. A domain
    /// addition proves its declared conditions; exact narrowing proves a
    /// same-format conversion roundtrip. Clauses name one formal ValueId(1)
    /// and ordinary simultaneous substitution binds the actual operand.
    /// Every incoming edge owes the predicate before it becomes available.
    Establish {
        operand: Box<Expression>,
        clauses: Vec<Proposition>,
        /// Extra machine-formal scalar values referenced as `ValueId(2..)`
        /// in `clauses` (such as const width binders in a generic body's cast).
        const_values: Vec<ValueId>,
        /// The condition the cast must establish, for a diagnostic.
        stated: terminal_check_tables::program::EstablishedCondition,
    },
    /// Require that a runtime-indexed record operand's erased value-index
    /// fields equal the destination application's index expressions at this
    /// program point (`generics.md`, "Runtime index identity and storage").
    RequireValueIndices {
        operand: Box<Expression>,
        indices: Vec<(StructuralFieldId, ValueIndexExpectation)>,
    },
    /// `&&` when `conjunction`, else `||`: the right operand runs only when
    /// the left does not decide the result.
    ShortCircuit {
        conjunction: bool,
        left: Box<Expression>,
        right: Box<Expression>,
    },
    /// `@place` or `@mutable place` as the argument for a borrowed formal, the
    /// one position the reader serves it in: the place a slot, or a member
    /// path beneath one, names, lent to the call for the call's duration.
    /// `result` is the referent's type. A borrowed formal named whole as the
    /// argument for another borrowed formal is the same expression, a
    /// reborrow of its referent. `wiki/spec/terminal-psi/loans.md`: "Loan
    /// formation captures a place, not a live selector expression."
    ///
    /// `home` is set when the place is a scalar local that is an SSA value
    /// here: lending it needs storage, so lowering gives it a home holding
    /// its current value first, and this is the text identity of that
    /// home's type, as `Statement::Declare` carries one.
    Borrow {
        access: language_core::ReferenceAccess,
        place: Box<Expression>,
        home: Option<String>,
    },
    /// Sealed access-view establishment (`view`, `view_mut`, `view_resident_mut`).
    /// Borrows the ordinary RAM or resident extent place into the placed `AccessView`
    /// carrier without copying its contents.
    EstablishAccessReference {
        access: language_core::ReferenceAccess,
        place: Box<Expression>,
        resident: Option<ReadResidentReference>,
    },
    /// Cross the existing reference descriptor into its original backing.
    /// This neither moves the referent nor drops the descriptor's loan.
    Referent(Box<Expression>),
    /// A checked call to one of the native trust-boundary declarations in core.
    NativeBorrow {
        operation: language_core::sealed_intrinsics::NativeBorrow,
        operand: Box<Expression>,
        services: Vec<semantic_vocabulary::ServiceReachId>,
    },
    /// Late-native code-layout query (`code_layout::<SelectedMachine<Args>>()`).
    NativeCodeLayout {
        machine: MachineId,
    },
    /// Runtime entry address query (`address_of::<SelectedMachine<Args>>()`).
    MachineAddress {
        machine: MachineId,
    },
    /// Evaluate the selected callable first, then arguments in authored order.
    Call {
        callee: CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        static_reach_binding: Option<u32>,
        static_reach_arguments: Vec<terminal_psi::static_reach::StaticReachArgument>,
        forwarded_binders: Vec<(u32, u32)>,
        proof_arguments: Vec<ProofSupply>,
        arguments: Vec<Expression>,
        designated: Option<DesignatedOperands>,
    },
}

/// One proof argument of a call: its source and, when that source is a named
/// theorem with proof parameters of its own, one supply for each of them.
#[derive(Debug, Clone, PartialEq)]
pub struct ProofSupply {
    pub source: terminal_psi::TheoremSource,
    pub instantiation: Vec<terminal_psi::TheoremSource>,
}

impl ProofSupply {
    pub fn plain(source: terminal_psi::TheoremSource) -> Self {
        Self {
            source,
            instantiation: Vec::new(),
        }
    }
}

/// What a mathematical application applies (`ExpressionKind::Applied`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AppliedHead {
    /// A type supplied as a term of a universe, with no machine or value arguments.
    Type(ValueType),
    /// The projection from a mathematical quotient's carrier to its class.
    Project(StructuralTypeId),
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A generic mathematical machine.
    Machine(MachineId),
}

/// A machine passed for a machine parameter of a generic mathematical
/// machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PassedMachine {
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A concrete mathematical machine: its definition.
    Machine(MachineId),
}

/// The code operand remains separate from every explicit argument. A selected
/// value is authenticated against its retained public contract, never replaced
/// by one named body for checking or execution.
#[derive(Debug, Clone, PartialEq)]
pub enum CallTarget {
    Machine(MachineId),
    Selected {
        callable: Box<Expression>,
        contract: semantic_vocabulary::CallableContractId,
    },
    Boundary {
        boundary: semantic_vocabulary::BoundaryMachineId,
        installed_interrupt: Option<usize>,
    },
}

impl CallTarget {
    pub fn operand(&self) -> Option<&Expression> {
        match self {
            Self::Selected { callable, .. } => Some(callable),
            Self::Machine(_) | Self::Boundary { .. } => None,
        }
    }
}

impl From<MachineId> for CallTarget {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine)
    }
}

pub use crate::publication::DesignatedOperands;

/// The operand's completed identity is in scope in every row of this match.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchOperand {
    pub capture: arena::Handle<crate::source_state::expression::CompletedValueCapture>,
    pub value: Expression,
}

/// What one arm of a value-position `match` selects.
#[derive(Debug, Clone, PartialEq)]
pub enum Selector {
    /// The case at this position of the sum the subject names.
    Case(CaseSelector),
    /// A value pattern on a scalar subject: the arm runs when the subject
    /// equals it (patterns.md: "Scalars use value patterns"). Always an
    /// `Integer` or `Boolean` literal of the subject's carrier, so it has no
    /// operand, storage use or call for a walker to visit.
    Value(Expression),
    /// A Boolean condition in authored arm order. A record arm can project
    /// its saved subject here. A subjectless arm evaluates only the condition.
    Guard(Expression),
}

impl Selector {
    /// The case this arm selects, when the subject is a sum.
    pub fn case(&self) -> Option<usize> {
        match self {
            Self::Case(selector) => Some(selector.case),
            Self::Value(_) | Self::Guard(_) => None,
        }
    }

    /// The expression tested before an arm runs. A case predicate is read
    /// only inside that case's selected payload namespace.
    pub fn test(&self) -> Option<&Expression> {
        match self {
            Self::Case(selector) => selector.condition.as_deref(),
            Self::Value(value) | Self::Guard(value) => Some(value),
        }
    }
}

/// One case alternative, with its optional projected-value predicate. A tag
/// alone covers its case; a conditional alternative can still fall through
/// to a later alternative for that same case or the wildcard.
#[derive(Debug, Clone, PartialEq)]
pub struct CaseSelector {
    pub case: usize,
    pub condition: Option<Box<Expression>>,
}

impl CaseSelector {
    pub fn tag(case: usize) -> Self {
        Self {
            case,
            condition: None,
        }
    }
}

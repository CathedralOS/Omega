// We define the closed expression, atomic/packed/descriptor-control operation, call-target, and match-selector IR types consumed by Stage 05 lowering.

/// Opaque marker for a captured match subject.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CompletedValueCapture;

use std::sync::Arc;

use super::{DomainInstance, Policy, Statement, Strict, ValueType};
use crate::SourceOrigin;
use semantic_vocabulary::{
    IntegerValue, MachineId, Proposition, StructuralFieldId, StructuralTypeId, ValueId,
};

pub(crate) fn mutate_arc_slice<T: Clone>(slice: &mut Arc<[T]>, f: impl FnOnce(&mut [T])) {
    if let Some(items) = Arc::get_mut(slice) {
        f(items);
    } else {
        let mut owned = slice.to_vec();
        f(&mut owned);
        *slice = Arc::from(owned);
    }
}

/// A temporary belongs to one machine and one producing expression. Keep
/// the complete arena coordinate after the frontend drops its expression nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TemporaryOccurrence {
    pub(crate) arena_index: u32,
    pub(crate) generation: u32,
}

impl<Node> From<arena::Handle<Node>> for TemporaryOccurrence {
    fn from(expression: arena::Handle<Node>) -> Self {
        Self {
            arena_index: expression.arena_index(),
            generation: expression.generation(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Expression {
    /// Call acknowledgements kept across primitive folding until position checks.
    pub call_context: Option<terminal_psi::CallAcknowledgement>,
    pub kind: ExpressionKind,
    /// `None` for Unit results (Unit machine calls or Unit-valued `match`).
    pub result: Option<ValueType>,
    pub source: SourceOrigin,
}

impl Expression {
    pub(crate) fn new(
        kind: ExpressionKind,
        result: Option<ValueType>,
        source: SourceOrigin,
    ) -> Self {
        Self {
            call_context: None,
            kind,
            result,
            source,
        }
    }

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
}

#[derive(Debug, Clone, PartialEq)]
pub enum AtomicOperation {
    Access(AtomicAccess),
    Fence(terminal_psi::FenceOrdering),
}

#[derive(Debug, Clone, PartialEq)]
pub struct AtomicAccess {
    pub place: Arc<Expression>,
    pub event: terminal_psi::AtomicAccessEvent<usize>,
    pub operands: Arc<[Expression]>,
    pub result: language_core::atomic::AtomicExpressionResultCustody,
    /// What a read-modify-write on a cell whose resident has domains must
    /// establish of the value it installs: the predicates a cast adding
    /// those domains would check (concurrency.md, "Atomic operations").
    pub installs: Option<ResidentEstablishment>,
}

/// The predicate clauses of a resident's domains, read as a cast that adds
/// them reads them (`establish_domains`).
#[derive(Debug, Clone, PartialEq)]
pub struct ResidentEstablishment {
    pub clauses: Arc<[Proposition]>,
    pub const_values: Arc<[ValueId]>,
    pub stated: Option<terminal_check_tables::program::EstablishedCondition>,
}

impl AtomicOperation {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &Expression> {
        let (place, operands) = match self {
            Self::Access(access) => (Some(access.place.as_ref()), access.operands.as_ref()),
            Self::Fence(_) => (None, &[][..]),
        };
        place.into_iter().chain(operands)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackedIntegerOperation {
    Unary(semantic_vocabulary::PackedIntegerUnaryOperation),
    Binary(semantic_vocabulary::PackedIntegerBinaryOperation),
    Ternary(semantic_vocabulary::PackedIntegerTernaryOperation),
    FloatUnary(semantic_vocabulary::PackedFloatUnaryOperation),
    FloatBinary(semantic_vocabulary::PackedFloatBinaryOperation),
    FloatTernary(semantic_vocabulary::PackedFloatTernaryOperation),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ValueIndexExpectation {
    Expression(Expression),
    SameAsSlot(usize),
}

#[allow(dead_code)] // Lowered by `lower/`; awaiting `side_table_lowering` wiring.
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
        gdt: Arc<Expression>,
        selector: Arc<Expression>,
        scratch: Arc<Expression>,
        source_service: semantic_vocabulary::ServiceReachId,
        service: semantic_vocabulary::ServiceId,
    },
    ActivateTaskRegister {
        entries: u16,
        gdt: Arc<Expression>,
        task_state: Arc<Expression>,
        task_state_access: language_core::ReferenceAccess,
        selector: Arc<Expression>,
        scratch: Arc<Expression>,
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

    /// Returns operands in evaluation order with whether each is mutably borrowed.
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

/// Core collection contract read from `source/library/core/collections/indexing.omg`
/// and passed from Stage 05 reading to lowering
/// (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionContract {
    pub primitive: language_core::sealed_intrinsics::CollectionPrimitive,
    pub requires: Arc<[Proposition]>,
    pub ensures: Arc<[Proposition]>,
    pub extent: Option<semantic_vocabulary::ScalarTerm>,
}

#[allow(dead_code)] // Lowered by `lower/`; awaiting `side_table_lowering` wiring.
#[derive(Clone, Debug, PartialEq)]
pub enum BorrowWindow {
    Fixed {
        start: u64,
        end: u64,
    },
    Runtime {
        start: Arc<Expression>,
        end: Arc<Expression>,
    },
}

#[allow(dead_code)] // Some IR variants are lowered by `lower/` and awaiting `side_table_lowering` wiring.
#[derive(Debug, Clone, PartialEq)]
pub enum ExpressionKind {
    CpuSupports(language_core::cpu_features::CpuFeature),
    /// Operand indices follow source evaluation order.
    Atomic(AtomicOperation),
    /// Value-producing inline assembly read (`in`, `read_cr*`, `rdmsr`, `pushfq`, system registers).
    RegisterAccess {
        operation: language_core::inline_assembly::AsmRegisterOperation,
        inputs: Arc<[Expression]>,
        source_service: Option<semantic_vocabulary::ServiceReachId>,
        service: Option<semantic_vocabulary::ServiceId>,
    },
    /// x86 segment-selector and task-register ops lowered directly to Terminal Psi.
    DescriptorControl(DescriptorControlOperation),
    /// Application of a machine parameter or generic mathematical machine.
    /// Read only by the mathematical signature; emits no runtime op.
    Applied {
        head: AppliedHead,
        machines: Arc<[PassedMachine]>,
        arguments: Arc<[Expression]>,
    },
    /// Fact-only theorem application without a runtime call (`source` is a
    /// proof parameter or a pure named theorem machine).
    TheoremApplication {
        source: terminal_psi::TheoremSource,
        arguments: Arc<[Expression]>,
        /// Field path for each proof-parameter argument (empty for scalars or
        /// named theorem machines).
        fields: Arc<[Arc<[semantic_vocabulary::CanonicalStructuralPathSegment]>]>,
        /// Sum parameter for each sum subject of a proof parameter (empty for
        /// named theorem machines).
        sums: Arc<[Expression]>,
        /// Proof arguments for the applied theorem's own proof parameters
        /// (e.g. `inner` in `Step::<inner>(n)`).
        instantiation: Arc<[terminal_psi::TheoremSource]>,
    },
    /// Reference to an enclosing match's already-captured place.
    SavedSubject(arena::Handle<crate::body::expressions::CompletedValueCapture>),
    /// Requires prior nominal domain evidence for `subject` even if `predicate` does not read it.
    TestMembership {
        subject: Arc<Expression>,
        domain: DomainInstance,
        predicate: Arc<Expression>,
    },
    Integer(IntegerValue),
    /// Fixed-width integer literal exceeding `i128`/`u128`.
    WideInteger(Arc<bignum::BigInt>),
    /// Exact IEEE float value rounded once at its target type.
    Float(semantic_vocabulary::IeeeFloatValue),
    Boolean(bool),
    /// Zero construction with the same checks as zero-initialized locals.
    Zero,
    /// Stored callable value pairing a machine descriptor with its contract; performs no call.
    MachineValue {
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    /// Immutable byte slice literal.
    ByteLiteral(Arc<[u8]>),
    /// Queries a storage location without changing its borrow or projection.
    StorageLocation {
        query: terminal_psi::StorageLocationQuery,
        place: Arc<Expression>,
        home: Option<std::sync::Arc<str>>,
        first_element: Option<StructuralTypeId>,
        first_element_contract: Option<Arc<CollectionContract>>,
    },
    /// Builtin collection length/measure query. Always evaluates `base` even
    /// when the length is statically known; neither moves nor borrows backing.
    CollectionMeasure {
        base: Arc<Expression>,
        measure: crate::declaration_selection::CollectionMeasure,
    },
    PackedInteger {
        obligations: Arc<
            [(
                language_core::cpu_features::CpuFeature,
                language_core::cpu_features::CpuFeaturePolicy,
            )],
        >,
        operation: PackedIntegerOperation,
        operands: Arc<[Expression]>,
    },
    /// Tests a predicate on a borrowed byte view (tied to the view, not its whole backing).
    ByteSequencePredicate {
        base: Arc<Expression>,
        predicate: semantic_vocabulary::ByteSequencePredicate,
    },
    /// Erased declaration application whose value leaves reference body slots.
    ErasedApplication(semantic_vocabulary::ScalarTerm),
    /// Compile-time checked scalar evaluated in its target scope.
    ScalarApplication {
        application: semantic_vocabulary::ScalarApplicationId,
    },
    /// Reads one byte from a borrowed byte view at `index`, requiring
    /// `index < length` (`ByteSequenceRead`, byte_views.md). Produces a value, not a place.
    ByteElement {
        base: Arc<Expression>,
        index: Arc<Expression>,
        /// Concrete byte element type for value reads and address queries.
        element: StructuralTypeId,
        contract: Arc<CollectionContract>,
    },
    /// Reads an unaligned little-endian 32-bit or 64-bit unsigned integer from a
    /// byte view at `index`, requiring `embed(index) + (bits / 8) <= embed(length)`.
    ByteWordLoad {
        base: Arc<Expression>,
        index: Arc<Expression>,
        bits: u16,
    },
    /// A sealed cache or spin operation with its checked memory operands.
    CpuHint {
        primitive: language_core::sealed_intrinsics::CpuHintPrimitive,
        operands: Arc<[Expression]>,
    },
    /// Writes an unaligned little-endian 32-bit or 64-bit unsigned integer to a
    /// mutable byte view at `index`, requiring `embed(index) + (bits / 8) <= embed(length)`.
    ByteWordStore {
        base: Arc<Expression>,
        index: Arc<Expression>,
        value: Arc<Expression>,
        bits: u16,
    },
    /// Subslice over the same backing; omitted bounds default to `0` and `base.len`.
    CollectionSubslice {
        base: Arc<Expression>,
        start: Option<Arc<Expression>>,
        end: Option<Arc<Expression>>,
        contract: Arc<CollectionContract>,
    },
    /// Borrows `base` whole as `@[T; extent]`, requiring `base.len == extent` without copying.
    CollectionFixedArray {
        base: Arc<Expression>,
        extent: u64,
    },
    /// Creates an element or representation view borrowing `base` under a new borrow.
    CollectionView {
        base: Arc<Expression>,
        access: language_core::ReferenceAccess,
        element: StructuralTypeId,
        /// Set for `core::indexing::view`/`view_mut`; `None` for recasts and internal reborrows.
        contract: Option<Arc<CollectionContract>>,
    },
    Array {
        elements: Arc<[Expression]>,
    },
    Index {
        base: Arc<Expression>,
        index: Arc<Expression>,
        contract: Arc<CollectionContract>,
    },
    /// Local or parameter slot: SSA value, home read (uninitialized local), or record root place.
    Slot(usize),
    /// Temporary storage owned by this invocation, creating a fresh root per evaluation.
    OwnedTemporary {
        occurrence: TemporaryOccurrence,
        value: Arc<Expression>,
        scalar_home: Option<StructuralTypeId>,
    },
    /// `R { a: x, b: y }`: evaluates operands in source order, then initializes
    /// `result` atomically (`wiki/spec/terminal-psi/structural_access.md`).
    /// Entries pair field index with operand; mutable omission skips uninitialized fields.
    Record {
        /// Count of authored operands before generated defaults (only for mutable init).
        mutable_omission: Option<usize>,
        package_witnesses: Arc<[StructuralTypeId]>,
        fields: Arc<[(usize, Expression)]>,
        erased: Arc<[(StructuralFieldId, Expression)]>,
    },
    /// `base.field`: data field projection (`wiki/spec/language/expressions.md`).
    Field {
        base: Arc<Expression>,
        field: usize,
    },
    /// `S::C { p: x }`, `S::C {}`, or `S::C`: evaluates payload operands in
    /// order, then initializes sum `result` at `case`
    /// (`wiki/spec/language/data_and_literals.md`).
    Case {
        /// Count of authored operands before generated defaults, as in `Record`.
        mutable_omission: Option<usize>,
        case: usize,
        fields: Arc<[(usize, Expression)]>,
        erased: Arc<[(StructuralFieldId, Expression)]>,
    },
    /// Payload field `field` of sum `base`'s case `case`; active-case checking
    /// happens in `terminal-psi-to-terminal-psi` (`places`).
    Payload {
        base: Arc<Expression>,
        case: usize,
        field: usize,
    },
    /// `subject in S::C`: Boolean check whether sum `subject` holds `case`.
    IsCase {
        subject: Arc<Expression>,
        case: usize,
    },
    /// Evaluates subjects left to right, then dispatches by scalar/sum tag or
    /// short-circuit guards. Without a wildcard `default`, the checker must
    /// prove the final arm covers all remaining paths.
    Match {
        subjects: Arc<[MatchOperand]>,
        arms: Arc<[(Selector, Expression)]>,
        default: Option<Arc<Expression>>,
    },
    /// Block-valued arm: runs `statements`, then evaluates `value` (`None` = Unit).
    /// Local storage cleans up on arm exit (`wiki/spec/language/expressions.md`).
    Block {
        statements: Arc<[Statement]>,
        value: Option<Arc<Expression>>,
    },
    /// Binary operation evaluated left to right under its selected overflow policy.
    Strict {
        operation: Strict,
        policy: Option<Policy>,
        left: Arc<Expression>,
        right: Arc<Expression>,
    },
    Not(Arc<Expression>),
    BitwiseNot(Arc<Expression>),
    IntegerBitOp {
        operation: semantic_vocabulary::ScalarBitOperation,
        operand: Arc<Expression>,
    },
    /// `operand as T` between plain integer types: total widening, or exact
    /// narrowing with representability proved (`wiki/spec/language/domains.md`).
    Cast(Arc<Expression>),
    /// Policy-only cast (`x as +Wrapping`, `w as -Wrapping`): changes only
    /// `result`'s policy without emitting an operation.
    Requalify(Arc<Expression>),
    /// Proves `clauses` (over formal `ValueId(1)` plus any `const_values`) on
    /// `operand` before continuing—used for domain additions and exact narrowing.
    Establish {
        operand: Arc<Expression>,
        clauses: Arc<[Proposition]>,
        /// Extra machine-parameter scalar values referenced as `ValueId(2..)`
        /// in `clauses` (e.g. const width parameters in generic casts).
        const_values: Arc<[ValueId]>,
        /// Diagnostic description of the condition to establish.
        stated: terminal_check_tables::program::EstablishedCondition,
    },
    /// Checks that a runtime-indexed record's erased value-index fields match
    /// the destination's index expressions (`generics.md`).
    RequireValueIndices {
        operand: Arc<Expression>,
        indices: Arc<[(StructuralFieldId, ValueIndexExpectation)]>,
    },
    /// Short-circuit `&&` (`conjunction == true`) or `||`: evaluates `right` lazily.
    ShortCircuit {
        conjunction: bool,
        left: Arc<Expression>,
        right: Arc<Expression>,
    },
    /// `@place` or `@mutable place` argument (or reborrow) capturing a place
    /// for a call (`wiki/spec/terminal-psi/loans.md`). When lending an SSA
    /// scalar local, `home` gives the type name for its temporary storage home.
    Borrow {
        access: language_core::ReferenceAccess,
        place: Arc<Expression>,
        home: Option<std::sync::Arc<str>>,
        /// `@items[start..end] as @T`: the literal element window of the
        /// fixed-array `place` that a same-backing recast presents
        /// (recasts.md, "Slices and fixed-array references"). The loan
        /// captures `place`; the formed reference starts at `start`.
        window: Option<BorrowWindow>,
    },
    /// Borrows RAM into an `AccessView` without copying (`view`, `view_mut`).
    EstablishAccessReference {
        access: language_core::ReferenceAccess,
        place: Arc<Expression>,
    },
    /// Dereferences a reference into its backing without moving or dropping the borrow.
    Referent(Arc<Expression>),
    /// Checked call to a core native borrow intrinsic.
    NativeBorrow {
        operation: language_core::sealed_intrinsics::NativeBorrow,
        operand: Arc<Expression>,
        element_count: Option<Arc<Expression>>,
        services: Arc<[semantic_vocabulary::ServiceReachId]>,
    },
    /// `Activation::try_claim::<Bound>(committed)`: claims `committed`
    /// zero-initialized bytes of the calling activation's storage under the
    /// closed `bound`, or rejects a request above it
    /// (resources/activation_storage.md, "The bounded claim"). `backing` is
    /// the owned byte row that reserves the whole bound.
    EstablishActivationClaim {
        bound: u64,
        committed: Arc<Expression>,
        backing: StructuralTypeId,
    },
    /// `ActivationClaim::release(claim)`: consumes the newest live claim of
    /// this activation (resources/activation_storage.md, "Custody").
    ReleaseActivationClaim {
        claim: Arc<Expression>,
    },
    /// Late-native code-layout query (`code_layout::<SelectedMachine<Args>>()`).
    NativeCodeLayout {
        machine: MachineId,
    },
    /// Runtime entry address query (`address_of::<SelectedMachine<Args>>()`).
    MachineAddress {
        machine: MachineId,
    },
    /// Evaluates the callable (if dynamic), then arguments in source order.
    Call {
        callee: CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        static_reach_binding: Option<u32>,
        static_reach_arguments: Arc<[terminal_psi::static_reach::StaticReachArgument]>,
        forwarded_binders: Arc<[(u32, u32)]>,
        proof_arguments: Arc<[ProofSupply]>,
        arguments: Arc<[Expression]>,
        designated: Option<DesignatedOperands>,
    },
}

/// Proof argument for a call, plus instantiations for any nested proof parameters.
#[derive(Debug, Clone, PartialEq)]
pub struct ProofSupply {
    pub source: terminal_psi::TheoremSource,
    pub instantiation: Arc<[terminal_psi::TheoremSource]>,
}

/// Target of a mathematical application (`ExpressionKind::Applied`).
#[allow(dead_code)] // Lowered by `lower/`; awaiting `side_table_lowering` wiring.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AppliedHead {
    /// A transparent mathematical definition applied to a prefix of its inputs.
    Definition(symbols::SymbolHandle),
    /// A type supplied as a term of a universe, with no machine or value arguments.
    Type(ValueType),
    /// Projection from a quotient's underlying type to its equivalence class.
    Project(StructuralTypeId),
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A generic mathematical machine.
    Machine(MachineId),
}

/// A machine passed for a machine parameter of a generic mathematical
/// machine.
#[allow(dead_code)] // Lowered by `lower/`; awaiting `side_table_lowering` wiring.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PassedMachine {
    /// A machine parameter of the machine whose body this is.
    Parameter(symbols::SymbolHandle),
    /// A concrete mathematical machine: its definition.
    Machine(MachineId),
}

/// Call target; dynamic callables check against their public contract, not a concrete body.
#[derive(Debug, Clone, PartialEq)]
pub enum CallTarget {
    Machine(MachineId),
    Selected {
        callable: Arc<Expression>,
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

pub use lowered_source_publication::DesignatedOperands;

/// Match subject captured once and shared across all arms.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchOperand {
    pub capture: arena::Handle<crate::body::expressions::CompletedValueCapture>,
    pub value: Expression,
}

/// Pattern matched by one value-position `match` arm.
#[derive(Debug, Clone, PartialEq)]
pub enum Selector {
    /// Sum case selector.
    Case(CaseSelector),
    /// Scalar `Integer` or `Boolean` literal pattern (patterns.md); has no
    /// subexpressions, storage uses, or calls.
    Value(Expression),
    /// Boolean guard evaluated in arm order (may project saved subjects).
    Guard(Expression),
}

impl Selector {
    /// Returns the sum case index, if this is a `Case` selector.
    pub fn case(&self) -> Option<usize> {
        match self {
            Self::Case(selector) => Some(selector.case),
            Self::Value(_) | Self::Guard(_) => None,
        }
    }

    /// Returns the tested expression (case predicates run inside the case's payload scope).
    pub fn test(&self) -> Option<&Expression> {
        match self {
            Self::Case(selector) => selector.condition.as_deref(),
            Self::Value(value) | Self::Guard(value) => Some(value),
        }
    }
}

/// Sum case arm with an optional guard; an unguarded tag covers the case,
/// while a guarded arm can fall through to later arms.
#[derive(Debug, Clone, PartialEq)]
pub struct CaseSelector {
    pub case: usize,
    pub condition: Option<Arc<Expression>>,
}

impl CaseSelector {
    pub fn tag(case: usize) -> Self {
        Self {
            case,
            condition: None,
        }
    }
}

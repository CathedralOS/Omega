use crate::source_state::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::name::Identifier;
use crate::source_state::static_applications::{
    StaticMachineApplication, StaticMachineApplicationHandle, StaticMachineBinding,
    StaticMachineLifetimeBinding,
};
use arena::{Handle, HandleSpan, RetainedArena as Arena};
pub type BuildSelectionRequest = crate::declaration_selection::BuildSelectionRequest<
    crate::source_state::types::TypeReferenceHandle,
>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildSelectionPhase {
    Preparation,
    Commit,
}

/// An authored input keeps the ledger occurrence captured for its original
/// static argument. Generated runtime arguments do not change that position.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct BuildSelectionInput {
    pub occurrence: AuthoredDeclarationSelectionOccurrenceId,
    pub argument_ordinal: u32,
    pub resolved_target: Option<SymbolHandle>,
    pub target: crate::declaration_selection::AuthoredDeclarationSelectionTarget,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildSelectionInputs {
    pub request: Handle<BuildSelectionCall>,
    pub lexical_owner: SymbolHandle,
    pub phase: BuildSelectionPhase,
    pub inputs: Vec<BuildSelectionInput>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct BuildSelectionInputStorage(Vec<Option<BuildSelectionInputs>>);

impl record_storage::Record for BuildSelectionInputStorage {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        // Older expression tables have no exact input association. They
        // must be rebuilt rather than decoded as permission-bearing rows.
        b"BLDINPUT2".write(output)?;
        self.0.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        if <[u8; 9]>::read(input)? != *b"BLDINPUT2" {
            return Err(input.error("Build input association storage has another version"));
        }
        Ok(Self(Vec::read(input)?))
    }
}
/// What one generated call of the Build selection protocol carries:
/// the request the author wrote and the protocol operation typing chose
/// for this call. A selection is two calls (the lending `prepare` and the
/// committing operation), each with its own row, so a reader identifies
/// the operation from this row rather than from the requirement's name.
///
/// The arena's zero row is the default request, a root binding, with the
/// operation that commits one.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct BuildSelectionCall {
    pub request: BuildSelectionRequest,
    pub operation: language_core::build_protocol::SelectionProtocolOperation,
}

impl Default for BuildSelectionCall {
    fn default() -> Self {
        Self {
            request: BuildSelectionRequest::default(),
            operation: language_core::build_protocol::SelectionProtocolOperation::Bind,
        }
    }
}
use crate::source_symbols::JoinedPath;
use numeric_literals::IntegerLiteral;
use source_text::SourceSpan;
use std::ops::Deref;
use std::sync::Arc;
use symbols::SymbolHandle;

pub(crate) mod display;
mod equality;
mod matching;
#[cfg(test)]
mod member_selection_tests;
pub(crate) mod name_path_insertion;
mod queries;
pub(crate) mod shape;
pub(crate) mod static_members;
mod storage;
pub(crate) mod table_copies;

use equality::source_span_index;
pub use matching::{
    BinaryOperator, CompletedValueCapture, MatchFieldAction, MatchPattern, TableBlockExpression,
    TableDestructurePattern, TableMatchArm, TableMatchExpression, TableMatchField,
    TableSavedSubject, UnaryOperator, ValueCaptureOwner,
};

pub use table_copies::ExpressionCopy;

pub use display::{display_call_label, display_match, display_match_pattern, display_name_path};
pub type ExpressionHandle = Handle<ExpressionNode>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
struct StoredAuthoredSelectionOccurrenceId(Option<AuthoredDeclarationSelectionOccurrenceId>);

impl StoredAuthoredSelectionOccurrenceId {
    fn new(occurrence: AuthoredDeclarationSelectionOccurrenceId) -> Self {
        Self(Some(occurrence))
    }

    fn occurrence(self) -> AuthoredDeclarationSelectionOccurrenceId {
        self.0
            .expect("expression occurrence spans cannot contain the arena dummy sentinel")
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct ExecutableDomainTest {
    pub subject: ExpressionHandle,
    pub domain: SymbolHandle,
    pub application: semantic_vocabulary::SemanticDomainId,
}

/// One resolved leaf domain added or removed by a simultaneous domain cast run.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedDomainEntry {
    pub symbol: SymbolHandle,
    pub semantic_id: semantic_vocabulary::SemanticDomainId,
    pub arguments: HandleSpan<crate::source_state::types::TypeReferenceHandle>,
    pub entry: ExpressionHandle,
}

/// Complete domain-cast accounting plan published by Stage 03 (`domain_cast_accounting`)
/// onto an additive side-table so Stage 05 reads the run directly without walking
/// backwards through nested `Cast` nodes or inverting `result_type`.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedDomainCast {
    pub operand: ExpressionHandle,
    pub input_type: crate::source_state::types::TypeReferenceHandle,
    pub result_type: crate::source_state::types::TypeReferenceHandle,
    pub slice_element: bool,
    pub added_domains: Vec<ResolvedDomainEntry>,
    pub removed_domains: Vec<ResolvedDomainEntry>,
    pub entry_handles: Vec<ExpressionHandle>,
    pub adds_trapping_policy: bool,
}

pub type ResolvedDomainCastHandle = Handle<ResolvedDomainCast>;

// A continuation appends nodes and their provenance in the same private
// rows. Sharing the nodes alone would still copy every metadata column.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub(crate) struct StoredExpression {
    node: ExpressionNode,
    metadata: ExpressionMetadata,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
struct ExpressionMetadata {
    source_span: SourceSpan,
    unresolved_name: crate::source_symbols::UnresolvedName,
    pattern_component: language_core::PatternComponent,
    // Preserve invocation custody without executing the original checked
    // computation again after static materialization replaces its node.
    materialization_source: ExpressionHandle,
    constructed_value_type: Handle<crate::source_state::types::TypeReferenceHandle>,
    construction_required_type: Handle<crate::source_state::types::TypeReferenceHandle>,
    authored_selection_occurrences: HandleSpan<StoredAuthoredSelectionOccurrenceId>,
    executable_domain_tests: HandleSpan<ExecutableDomainTest>,
    resolved_domain_cast: ResolvedDomainCastHandle,
}

fn stored_expression_handle(handle: ExpressionHandle) -> Handle<StoredExpression> {
    Handle::from_parts(handle.arena_index(), handle.generation())
}

fn expression_handle(handle: Handle<StoredExpression>) -> ExpressionHandle {
    Handle::from_parts(handle.arena_index(), handle.generation())
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ExpressionTable {
    build_selection_inputs: BuildSelectionInputStorage,
    expressions: Arena<StoredExpression>,
    build_selection_requests: Arena<BuildSelectionCall>,
    expression_roots: Arena<ExpressionHandle>,
    constructed_value_types: Arena<crate::source_state::types::TypeReferenceHandle>,
    // The source records type attachments only through these initialized
    // prefixes. Materialization may extend, but not rewrite, that input.
    constructed_value_type_count: usize,
    construction_required_types: Arena<crate::source_state::types::TypeReferenceHandle>,
    construction_required_type_count: usize,
    authored_selection_occurrence_ids: Arena<StoredAuthoredSelectionOccurrenceId>,
    executable_domain_test_rows: Arena<ExecutableDomainTest>,
    resolved_domain_casts: Arena<ResolvedDomainCast>,
    expression_handles: Arena<ExpressionHandle>,
    name_path_members: Arena<Identifier>,
    name_path_member_symbols: Arena<SymbolHandle>,
    struct_fields: Arena<TableStructLiteralField>,
    match_arms: Arena<TableMatchArm>,
    match_patterns: Arena<MatchPattern>,
    match_capture_handles: Arena<Handle<CompletedValueCapture>>,
    match_fields: Arena<TableMatchField>,
    completed_values: Arena<CompletedValueCapture>,
    match_proof_selectors: Arena<crate::source_state::statement::OutcomeProofSelector>,
    static_machine_applications: Arena<StaticMachineApplication>,
    static_machine_arguments: Arena<StaticMachineArgument>,
    static_machine_bindings: Arena<StaticMachineBinding>,
    static_machine_lifetime_bindings: Arena<StaticMachineLifetimeBinding>,
}

impl ExpressionTable {
    pub(crate) fn stored_expression_count(&self) -> usize {
        self.expressions.split_item_count()
    }

    pub(crate) fn write_stored_expressions_range(
        &self,
        range: std::ops::Range<usize>,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.expressions.write_split_range(range, output)
    }

    /// Writes `expressions` arena metadata (excluding its item slice) plus all
    /// remaining arenas of `ExpressionTable`.
    pub(crate) fn write_metadata_and_side_arenas_part_a(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.expressions.write_split_header(output)?;
        self.build_selection_inputs.write(output)?;
        self.build_selection_requests.write(output)?;
        self.expression_roots.write(output)?;
        self.constructed_value_types.write(output)?;
        self.constructed_value_type_count.write(output)?;
        self.construction_required_types.write(output)?;
        self.construction_required_type_count.write(output)?;
        self.authored_selection_occurrence_ids.write(output)?;
        self.executable_domain_test_rows.write(output)?;
        self.resolved_domain_casts.write(output)?;
        self.expression_handles.write(output)?;
        self.name_path_members.write(output)?;
        self.name_path_member_symbols.write(output)
    }

    pub(crate) fn write_side_arenas_part_b(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.struct_fields.write(output)?;
        self.match_arms.write(output)?;
        self.match_patterns.write(output)?;
        self.match_capture_handles.write(output)?;
        self.match_fields.write(output)?;
        self.completed_values.write(output)?;
        self.match_proof_selectors.write(output)?;
        self.static_machine_applications.write(output)?;
        self.static_machine_arguments.write(output)?;
        self.static_machine_bindings.write(output)?;
        self.static_machine_lifetime_bindings.write(output)
    }

    pub(crate) fn read_metadata_and_side_arenas_part_a<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<
        (arena::RetainedArenaSplitHeader<StoredExpression>, Self),
        record_storage::RecordError,
    > {
        use record_storage::Record;
        let header = Arena::<StoredExpression>::read_split_header(input)?;
        let table = Self {
            build_selection_inputs: Record::read(input)?,
            expressions: Arena::default(),
            build_selection_requests: Record::read(input)?,
            expression_roots: Record::read(input)?,
            constructed_value_types: Record::read(input)?,
            constructed_value_type_count: Record::read(input)?,
            construction_required_types: Record::read(input)?,
            construction_required_type_count: Record::read(input)?,
            authored_selection_occurrence_ids: Record::read(input)?,
            executable_domain_test_rows: Record::read(input)?,
            resolved_domain_casts: Record::read(input)?,
            expression_handles: Record::read(input)?,
            name_path_members: Record::read(input)?,
            name_path_member_symbols: Record::read(input)?,
            ..Self::default()
        };
        Ok((header, table))
    }

    pub(crate) fn read_side_arenas_part_b<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        Ok(Self {
            struct_fields: Record::read(input)?,
            match_arms: Record::read(input)?,
            match_patterns: Record::read(input)?,
            match_capture_handles: Record::read(input)?,
            match_fields: Record::read(input)?,
            completed_values: Record::read(input)?,
            match_proof_selectors: Record::read(input)?,
            static_machine_applications: Record::read(input)?,
            static_machine_arguments: Record::read(input)?,
            static_machine_bindings: Record::read(input)?,
            static_machine_lifetime_bindings: Record::read(input)?,
            ..Self::default()
        })
    }

    pub(crate) fn merge_side_arenas_part_b(&mut self, part_b: Self) {
        self.struct_fields = part_b.struct_fields;
        self.match_arms = part_b.match_arms;
        self.match_patterns = part_b.match_patterns;
        self.match_capture_handles = part_b.match_capture_handles;
        self.match_fields = part_b.match_fields;
        self.completed_values = part_b.completed_values;
        self.match_proof_selectors = part_b.match_proof_selectors;
        self.static_machine_applications = part_b.static_machine_applications;
        self.static_machine_arguments = part_b.static_machine_arguments;
        self.static_machine_bindings = part_b.static_machine_bindings;
        self.static_machine_lifetime_bindings = part_b.static_machine_lifetime_bindings;
    }

    pub(crate) fn install_stored_expressions(
        &mut self,
        header: arena::RetainedArenaSplitHeader<StoredExpression>,
        items: Vec<StoredExpression>,
    ) -> Result<(), &'static str> {
        self.expressions = Arena::from_split_parts(header, items)?;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ExpressionTableCapacity {
    pub expressions: usize,
    pub authored_selection_occurrences: usize,
    pub expression_handles: usize,
    pub name_path_members: usize,
    pub name_path_member_symbols: usize,
    pub struct_fields: usize,
    pub match_arms: usize,
    pub match_fields: usize,
    pub completed_values: usize,
    pub match_proof_selectors: usize,
}

impl ExpressionTableCapacity {}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ExpressionNode {
    MachineValue(Box<crate::source_state::callable_values::MachineValue>),
    TypeExpression(crate::source_state::types::TypeReferenceHandle),
    Match(TableMatchExpression),
    Block(TableBlockExpression),
    SavedSubject(TableSavedSubject),
    ArrayLiteral(HandleSpan<ExpressionHandle>),
    Atomic(TableAtomicExpression),
    Binary(TableBinaryExpression),
    Boolean(bool),
    Cast(TableCastExpression),
    Call(Box<TableCallExpression>),
    Float(FloatLiteral),
    UndeterminedNaN(numeric_literals::FloatFormat),
    Indexed(TableIndexedExpression),
    Integer(IntegerLiteral),
    Member(TableMemberExpression),
    Borrow(TableBorrowExpression),
    Name(TableNamePath),
    Range(TableRangeExpression),
    StructLiteral(TableStructLiteral),
    String(source_text::SourceBytes),
    Unary(TableUnaryExpression),
    ZeroValue(crate::source_state::types::TypeReferenceHandle),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableBorrowExpression {
    pub target: ExpressionHandle,
    pub access: language_core::ReferenceAccess,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableAtomicExpression {
    pub value: ExpressionHandle,
    /// Comparing exchanges store their receiver in `value` and retain
    /// the authored expected and replacement expressions here, in order.
    pub exchange_operands: Option<[ExpressionHandle; 2]>,
    pub result: ExpressionHandle,
    pub ordering: language_core::atomic::AtomicOrderingPlan,
    pub result_custody: language_core::atomic::AtomicExpressionResultCustody,
}

impl TableAtomicExpression {
    pub fn inputs(self) -> impl Iterator<Item = ExpressionHandle> {
        std::iter::once(self.value).chain(self.exchange_operands.into_iter().flatten())
    }
}

impl Default for ExpressionNode {
    fn default() -> Self {
        Self::Integer(IntegerLiteral::zero())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableBinaryExpression {
    pub left: ExpressionHandle,
    pub operator: BinaryOperator,
    pub right: ExpressionHandle,
    /// The policy an operator suffix chose for this one operation
    /// (`+%`, `+|`, `+!`); `Exact` for the bare operator. Executable code,
    /// contracts and mathematical definitions may retain this suffix for
    /// their policy-aware lowering; constant type positions reject it.
    /// A callable identity includes the selected policy and both operand carriers.
    pub policy: numerics::arithmetic::ArithmeticDomain,
    /// Typing retains the exact operand carriers for a suffixed core operation.
    pub policy_operands: Option<[numerics::integer_carrier::FixedInteger; 2]>,
    /// `true` when the parser formed this subtraction from prefix negation
    /// `-right`; `left` is then the implied zero. Operator selection reads
    /// it to select a declared one-operand `-` (expressions.md, "Operator
    /// families"); with no such declaration the meaning stays `0 - right`.
    pub negation: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableUnaryExpression {
    pub operator: UnaryOperator,
    pub operand: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableCastExpression {
    pub value: ExpressionHandle,
    pub target_type: crate::source_state::types::TypeReferenceHandle,
    /// Declared operand carrier of a value cast, before conversion.
    pub operand_type: crate::source_state::types::TypeReferenceHandle,
    /// Root storage whose geometry an explicit recast must establish.
    pub recast_storage_type: crate::source_state::types::TypeReferenceHandle,
    pub result_type: crate::source_state::types::TypeReferenceHandle,
    pub target_label: HandleSpan<Identifier>,
    /// The written policy, or Exact when none was named. An Entry
    /// preserves this even for removal; result_type records the
    /// resulting qualification independently.
    pub domain: numerics::arithmetic::ArithmeticDomain,
    pub semantic_domain: HandleSpan<Identifier>,
    pub semantic_domain_arguments: HandleSpan<crate::source_state::types::TypeReferenceHandle>,
    pub semantic_domain_symbol: SymbolHandle,
    pub semantic_domain_id: semantic_vocabulary::SemanticDomainId,
    pub form: language_core::cast_form::CastForm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableIndexedExpression {
    pub collection: ExpressionHandle,
    pub index: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TableRangeExpression {
    pub start: ExpressionHandle,
    pub end: ExpressionHandle,
    pub end_inclusive: bool,
}

pub use crate::declaration_selection::CollectionMeasure;

/// A nominal field and a builtin collection observation are different
/// selections. Retaining the selected operation avoids asking a later
/// checker to recover its meaning from a diagnostic member spelling.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum MemberSelection {
    #[default]
    Unresolved,
    Field(SymbolHandle),
    CollectionMeasure(CollectionMeasure),
}

impl MemberSelection {
    pub const fn field_symbol(self) -> SymbolHandle {
        match self {
            Self::Field(symbol) => symbol,
            Self::Unresolved | Self::CollectionMeasure(_) => SymbolHandle::invalid(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableMemberExpression {
    pub receiver: ExpressionHandle,
    pub selection: MemberSelection,
    pub member: Identifier,
    pub case_variant: Option<Identifier>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableCallExpression {
    /// The source operator retained when typing selects its implementing machine.
    pub authored_operator: Option<language_core::operator_spelling::OperatorSpelling>,
    pub runtime_call: Option<crate::source_state::callable_values::RuntimeCallBinding>,
    pub authored_call_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub authored_call_binding: Option<crate::declaration_selection::ResolvedAuthoredCallBinding>,
    pub build_selection: Handle<BuildSelectionCall>,
    pub authored_machine_application: StaticMachineApplicationHandle,
    pub exact_coercion_target: crate::source_state::types::TypeReferenceHandle,
    pub requirement_application: crate::source_state::types::TypeReferenceHandle,
    pub receiver: ExpressionHandle,
    pub target_symbol: SymbolHandle,
    pub static_machine_parameter: SymbolHandle,
    /// Static callback binder (or its selected machine after specialization)
    /// for a proof-only `F::ensures(args, result)` result-relation projection.
    pub callback_result_relation: SymbolHandle,
    pub target: Identifier,
    pub static_requirement_dispatch: Option<crate::source_state::StaticRequirementDispatch>,
    pub machine_arguments: Box<[StaticMachineArgument]>,
    pub quotient_operation: Option<Box<QuotientOperationRequest>>,
    pub private_layout_operation: Option<Box<PrivateLayoutOperationRequest>>,
    pub installed_interrupt_operation: Option<Box<InstalledInterruptOperationRequest>>,
    pub layout_query: Option<Box<DataLayoutQueryRequest>>,
    pub native_code_layout: Option<Box<NativeCodeLayoutRequest>>,
    pub arguments: HandleSpan<ExpressionHandle>,
    pub evidence_arguments: Box<[Identifier]>,
    pub operational_acknowledgement: language_core::CallOperationalAcknowledgement,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct InstalledInterruptOperationRequest {
    pub prepared: Option<Box<PreparedInterruptRegistration>>,
    pub registrar_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub registrar_trait: SymbolHandle,
    pub registrar: StaticMachineArgument,
    pub timer_slot: StaticMachineArgument,
}

/// One installation owns its registrar application, receiving scope and private slot.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PreparedInterruptRegistration {
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub target: SymbolHandle,
    pub receiving_scope: crate::source_state::trait_definition::RetainedTraitScope,
    pub timer_slot: application_identity::callback_declarations::PrivateCallbackSlotSelection,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct NativeCodeLayoutRequest {
    pub operand: StaticMachineArgument,
    pub discards_result: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct AccessBorrowOperationRequest {
    pub factory: SymbolHandle,
    pub source_parameter: SymbolHandle,
    pub view_parameter: SymbolHandle,
    pub access: language_core::ReferenceAccess,
    pub backing: AccessBorrowBacking,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AccessBorrowBacking {
    Ordinary,
    Resident {
        placement_parameter: SymbolHandle,
        extent: SymbolHandle,
        granted: SymbolHandle,
        resident: SymbolHandle,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PrivateLayoutOperationRequest {
    pub selected_slot: StaticMachineArgument,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum DataLayoutQueryRequest {
    Type {
        kind: language_core::data_layout_queries::DataLayoutQueryKind,
        operand: StaticMachineArgument,
    },
    /// The call's single expression is evaluated as a storage location.
    LocationAlignment,
}

impl DataLayoutQueryRequest {
    pub fn type_operand(&self) -> Option<&StaticMachineArgument> {
        match self {
            Self::Type { operand, .. } => Some(operand),
            Self::LocationAlignment => None,
        }
    }

    pub fn type_operand_mut(&mut self) -> Option<&mut StaticMachineArgument> {
        match self {
            Self::Type { operand, .. } => Some(operand),
            Self::LocationAlignment => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum QuotientOperationKind {
    Lift,
    Define,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum QuotientTheoremRole {
    Congruence,
    ForwardPreconditionTransport,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientTheoremSelection {
    pub role: QuotientTheoremRole,
    pub application: StaticMachineArgument,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientOperationRequest {
    pub kind: QuotientOperationKind,
    pub representative_operation: StaticMachineArgument,
    pub theorem_evidence: Box<[QuotientTheoremSelection]>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StaticMachineArgument {
    /// Forwarding keeps the author's exact declaration selection, including
    /// its compiler-copy owner, after names lose their source coordinates.
    pub authored_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub type_reference: crate::source_state::types::TypeReferenceHandle,
    pub path: Box<[Identifier]>,
    pub application: Option<Box<StaticSymbolApplication>>,
    /// An open selected machine keeps its complete prepared binder tuple.
    /// This records source context and grants no invocation authority.
    pub authored_machine_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub const_literal: Option<numeric_literals::IntegerLiteral>,
    pub evidence_projection: Option<EvidenceProjection>,
    pub requirement_binding:
        Option<Box<crate::source_state::callable_values::ExplicitRequirementBinding>>,
    pub symbol: SymbolHandle,
}

impl StaticMachineArgument {
    /// The Boolean this argument is, when it is `true` or `false` and
    /// nothing else. Both are keywords, so no declaration answers them
    /// and typing keeps the argument as that one written word with no
    /// symbol; a name that resolved to a declaration is not one.
    pub fn closed_boolean(&self) -> Option<bool> {
        let [word] = self.path.as_ref() else {
            return None;
        };
        if self.symbol.is_valid()
            || self.type_reference.is_valid()
            || self.application.is_some()
            || self.authored_machine_application.is_valid()
            || self.const_literal.is_some()
            || self.evidence_projection.is_some()
            || self.requirement_binding.is_some()
        {
            return None;
        }
        match word.as_str() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        }
    }

    /// True when this argument's static application carries only lifetime
    /// arguments on an already-selected declaration (no chained member or
    /// type/value arguments).
    pub fn is_lifetime_only_application(&self) -> bool {
        self.application.as_deref().is_some_and(|applied| {
            !applied.member.is_valid()
                && applied.arguments.is_empty()
                && !applied.lifetime_arguments.is_empty()
        })
    }

    pub fn names_implementation(&self, symbols: &crate::source_symbols::SymbolTable) -> bool {
        self.symbol.is_valid()
            && matches!(
                symbols.get(self.symbol).kind,
                symbols::SymbolKind::Conformance | symbols::SymbolKind::ConformanceParameter
            )
    }

    /// A resolved bare path describes its declaration, not a partly
    /// supplied application. The lexical spelling adds no identity.
    pub fn is_bare_declaration(&self) -> bool {
        self.symbol.is_valid()
            && self.type_reference == Default::default()
            && self.authored_machine_application == Default::default()
            && self.authored_selection.is_none()
            && self.application.is_none()
            && self.const_literal.is_none()
            && self.evidence_projection.is_none()
            && self.requirement_binding.is_none()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StaticSymbolApplication {
    pub member: Handle<StaticMachineArgument>,
    pub lifetime_arguments: Box<[Identifier]>,
    pub arguments: Box<[StaticMachineArgument]>,
}

pub type EvidenceProjection = crate::source_symbols::EvidenceMemberReference<Identifier>;

pub type TableNamePath =
    crate::source_symbols::ExpressionNameResolution<Identifier, StaticMachineArgument>;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageConstruction {
    /// One concrete type per hidden binder, in declaration order.
    pub witnesses: Vec<crate::source_state::types::TypeReferenceHandle>,
    /// Input types after substituting the visible arguments and these witnesses.
    pub fields: Vec<PackageFieldType>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PackageFieldType {
    pub symbol: SymbolHandle,
    pub ty: crate::source_state::types::TypeReferenceHandle,
}

impl PackageConstruction {
    pub fn type_references_mut(
        &mut self,
    ) -> impl Iterator<Item = &mut crate::source_state::types::TypeReferenceHandle> {
        self.witnesses
            .iter_mut()
            .chain(self.fields.iter_mut().map(|field| &mut field.ty))
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableStructLiteral {
    /// Construction instantiates the declaration's hidden types in binder order.
    /// These arguments belong to this value, outside its public application type.
    pub package: Option<Box<PackageConstruction>>,
    /// A final source `..` requests ordinary zero values for missing runtime fields.
    pub zero_omitted_fields: bool,
    pub application_type: crate::source_state::types::TypeReferenceHandle,
    pub type_name: Identifier,
    pub type_symbol: SymbolHandle,
    pub case_name: Option<Identifier>,
    pub case_symbol: Option<SymbolHandle>,
    pub fields: HandleSpan<TableStructLiteralField>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableStructLiteralField {
    pub name: Identifier,
    pub field_symbol: SymbolHandle,
    pub value: ExpressionHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NamePath {
    members: Arc<[Identifier]>,
    member_symbols: Arc<[SymbolHandle]>,
    head_symbol: SymbolHandle,
    symbol: SymbolHandle,
    /// The contract owner whose reserved `result` this name denotes, as
    /// `TableNamePath::reserved_result_of`; invalid for every other name.
    /// Held here so `ExpressionTable::insert_name_path` stores the identity
    /// instead of leaving a name that only spells `result`.
    reserved_result_of: SymbolHandle,
}

impl NamePath {
    pub fn unresolved(members: Vec<Identifier>) -> Self {
        let member_symbols = vec![SymbolHandle::invalid(); members.len()];
        Self {
            members: Arc::from(members.into_boxed_slice()),
            member_symbols: Arc::from(member_symbols.into_boxed_slice()),
            head_symbol: SymbolHandle::invalid(),
            symbol: SymbolHandle::invalid(),
            reserved_result_of: SymbolHandle::invalid(),
        }
    }

    pub fn resolved(
        members: Vec<Identifier>,
        head_symbol: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Self {
        let member_symbols = vec![SymbolHandle::invalid(); members.len()];
        Self::resolved_with_member_symbols(members, member_symbols, head_symbol, symbol)
    }

    pub fn resolved_with_member_symbols(
        members: Vec<Identifier>,
        mut member_symbols: Vec<SymbolHandle>,
        head_symbol: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Self {
        if member_symbols.len() != members.len() {
            member_symbols.resize(members.len(), SymbolHandle::invalid());
        }
        if let Some(first_symbol) = member_symbols.first_mut() {
            *first_symbol = head_symbol;
        }
        if let Some(last_symbol) = member_symbols.last_mut() {
            *last_symbol = symbol;
        }
        Self {
            members: Arc::from(members.into_boxed_slice()),
            member_symbols: Arc::from(member_symbols.into_boxed_slice()),
            head_symbol,
            symbol,
            reserved_result_of: SymbolHandle::invalid(),
        }
    }

    /// This name as the reserved `result` of the contract owned by
    /// `owner`. Any later edit of the path's members clears it, because
    /// the edited path is a different name.
    pub fn denoting_reserved_result_of(mut self, owner: SymbolHandle) -> Self {
        self.reserved_result_of = owner;
        self
    }

    pub fn reserved_result_of(&self) -> SymbolHandle {
        self.reserved_result_of
    }

    pub fn resolved_from_iter(
        members: impl IntoIterator<Item = Identifier>,
        head_symbol: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Self {
        Self::resolved(members.into_iter().collect(), head_symbol, symbol)
    }

    pub fn members(&self) -> &[Identifier] {
        &self.members
    }

    pub fn member_symbols(&self) -> &[SymbolHandle] {
        &self.member_symbols
    }

    pub fn member_symbol(&self, index: usize) -> SymbolHandle {
        self.member_symbols
            .get(index)
            .copied()
            .unwrap_or_else(SymbolHandle::invalid)
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn first(&self) -> Option<&Identifier> {
        self.members.first()
    }

    pub fn last(&self) -> Option<&Identifier> {
        self.members.last()
    }

    pub fn last_mut(&mut self) -> Option<&mut Identifier> {
        self.symbol = SymbolHandle::invalid();
        self.reserved_result_of = SymbolHandle::invalid();
        if let Some(last_symbol) = Arc::make_mut(&mut self.member_symbols).last_mut() {
            *last_symbol = SymbolHandle::invalid();
        }
        Arc::make_mut(&mut self.members).last_mut()
    }

    pub fn push(&mut self, member: Identifier) {
        let mut members = self.members.iter().cloned().collect::<Vec<_>>();
        members.push(member);
        self.members = Arc::from(members.into_boxed_slice());

        let mut member_symbols = self.member_symbols.iter().copied().collect::<Vec<_>>();
        member_symbols.push(SymbolHandle::invalid());
        self.member_symbols = Arc::from(member_symbols.into_boxed_slice());
        self.symbol = SymbolHandle::invalid();
        self.reserved_result_of = SymbolHandle::invalid();
    }

    pub fn extend_from_slice(&mut self, members: &[Identifier]) {
        let mut path = self.members.iter().cloned().collect::<Vec<_>>();
        path.extend_from_slice(members);
        self.members = Arc::from(path.into_boxed_slice());

        let mut member_symbols = self.member_symbols.iter().copied().collect::<Vec<_>>();
        member_symbols.extend(std::iter::repeat_with(SymbolHandle::invalid).take(members.len()));
        self.member_symbols = Arc::from(member_symbols.into_boxed_slice());
        self.symbol = SymbolHandle::invalid();
        self.reserved_result_of = SymbolHandle::invalid();
    }

    pub fn head_symbol(&self) -> SymbolHandle {
        self.head_symbol
    }

    pub fn symbol(&self) -> SymbolHandle {
        self.symbol
    }
}

impl Deref for NamePath {
    type Target = [Identifier];

    fn deref(&self) -> &Self::Target {
        self.members()
    }
}

impl<'path> IntoIterator for &'path NamePath {
    type Item = &'path Identifier;
    type IntoIter = std::slice::Iter<'path, Identifier>;

    fn into_iter(self) -> Self::IntoIter {
        self.members.iter()
    }
}

pub use numeric_literals::FloatLiteral;

fn identifier_texts_equal(a: &[Identifier], b: &[Identifier]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(left, right)| left.as_str() == right.as_str())
}

#[macro_export]
macro_rules! executable_leaf_expression_pattern {
    () => {
        $crate::source_state::expression::ExpressionNode::Boolean(_)
            | $crate::source_state::expression::ExpressionNode::Float(_)
            | $crate::source_state::expression::ExpressionNode::UndeterminedNaN(_)
            | $crate::source_state::expression::ExpressionNode::Integer(_)
            | $crate::source_state::expression::ExpressionNode::Name(_)
            | $crate::source_state::expression::ExpressionNode::String(_)
    };
}

#[macro_export]
macro_rules! spelled_literal_expression_pattern {
    () => {
        $crate::source_state::expression::ExpressionNode::Boolean(_)
            | $crate::source_state::expression::ExpressionNode::Float(_)
            | $crate::source_state::expression::ExpressionNode::UndeterminedNaN(_)
            | $crate::source_state::expression::ExpressionNode::Integer(_)
            | $crate::source_state::expression::ExpressionNode::String(_)
            | $crate::source_state::expression::ExpressionNode::ZeroValue(_)
    };
}

#[macro_export]
macro_rules! literal_expression_pattern {
    () => {
        $crate::source_state::expression::ExpressionNode::Boolean(_)
            | $crate::source_state::expression::ExpressionNode::Float(_)
            | $crate::source_state::expression::ExpressionNode::UndeterminedNaN(_)
            | $crate::source_state::expression::ExpressionNode::Integer(_)
            | $crate::source_state::expression::ExpressionNode::Name(_)
            | $crate::source_state::expression::ExpressionNode::String(_)
            | $crate::source_state::expression::ExpressionNode::ZeroValue(_)
    };
}

#[cfg(test)]
mod layout_size_tests {
    use super::*;
    use std::mem::size_of;

    #[test]
    fn typed_expression_and_statement_nodes_stay_compact() {
        assert!(
            size_of::<crate::source_state::name::Identifier>() <= 24,
            "Identifier grew to {} bytes",
            size_of::<crate::source_state::name::Identifier>()
        );
        assert!(
            size_of::<ExpressionNode>() <= 104,
            "ExpressionNode grew to {} bytes",
            size_of::<ExpressionNode>()
        );
        assert!(
            size_of::<crate::source_state::statement::StatementNode>() <= 96,
            "StatementNode grew to {} bytes",
            size_of::<crate::source_state::statement::StatementNode>()
        );
        assert!(
            size_of::<crate::source_state::data::DataDefinition>() <= 232,
            "DataDefinition grew to {} bytes",
            size_of::<crate::source_state::data::DataDefinition>()
        );
        assert!(
            size_of::<crate::source_state::data::TypeParameter>() <= 120,
            "TypeParameter grew to {} bytes",
            size_of::<crate::source_state::data::TypeParameter>()
        );
    }
}

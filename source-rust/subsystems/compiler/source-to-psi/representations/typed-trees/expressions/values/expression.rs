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
pub(crate) mod name_path_insertion;
pub(crate) mod shape;
pub(crate) mod static_members;
pub(crate) mod table_copies;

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

// A continuation appends nodes and their provenance in the same private
// rows. Sharing the nodes alone would still copy every metadata column.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
struct StoredExpression {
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

macro_rules! expression_node_accessors {
($($(#[$doc:meta])* $name:ident($variant:ident) -> $node_type:ty;)*) => {
    $(
        $(#[$doc])*
        pub fn $name(&self, handle: ExpressionHandle) -> Option<&$node_type> {
            match self.expression(handle) {
                ExpressionNode::$variant(node) => Some(node),
                _ => None,
            }
        }
    )*
};
}

impl ExpressionTable {
    pub fn insert_static_member(
        &mut self,
        member: StaticMachineArgument,
    ) -> Handle<StaticMachineArgument> {
        self.static_machine_arguments.insert(member)
    }

    pub fn static_member(
        &self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&StaticMachineArgument> {
        self.static_machine_arguments
            .is_valid(member)
            .then(|| self.static_machine_arguments.get(member))
    }

    pub fn static_member_mut(
        &mut self,
        member: Handle<StaticMachineArgument>,
    ) -> Option<&mut StaticMachineArgument> {
        if self.static_machine_arguments.is_valid(member) {
            Some(self.static_machine_arguments.get_mut(member))
        } else {
            None
        }
    }

    pub fn insert_match_patterns(
        &mut self,
        patterns: impl IntoIterator<Item = MatchPattern>,
    ) -> HandleSpan<MatchPattern> {
        self.match_patterns.insert_many(patterns)
    }

    pub fn match_patterns(&self, patterns: HandleSpan<MatchPattern>) -> &[MatchPattern] {
        self.match_patterns.span_or_empty(patterns)
    }

    pub fn insert_match_captures(
        &mut self,
        captures: impl IntoIterator<Item = Handle<CompletedValueCapture>>,
    ) -> HandleSpan<Handle<CompletedValueCapture>> {
        self.match_capture_handles.insert_many(captures)
    }

    pub fn match_captures(
        &self,
        dispatch: TableMatchExpression,
    ) -> &[Handle<CompletedValueCapture>] {
        self.match_capture_handles.span_or_empty(dispatch.subjects)
    }

    pub fn insert_match_arms(
        &mut self,
        arms: impl IntoIterator<Item = TableMatchArm>,
    ) -> HandleSpan<TableMatchArm> {
        self.match_arms.insert_many(arms)
    }

    pub fn match_arms(&self, arms: HandleSpan<TableMatchArm>) -> &[TableMatchArm] {
        self.match_arms.span_or_empty(arms)
    }

    pub fn insert_match_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableMatchField>,
    ) -> HandleSpan<TableMatchField> {
        self.match_fields.insert_many(fields)
    }

    pub fn match_fields(&self, fields: HandleSpan<TableMatchField>) -> &[TableMatchField] {
        self.match_fields.span_or_empty(fields)
    }

    pub fn match_field_mut(&mut self, field: Handle<TableMatchField>) -> &mut TableMatchField {
        self.match_fields.get_mut(field)
    }

    pub fn insert_match_subject(
        &mut self,
        subject: ExpressionHandle,
    ) -> Handle<CompletedValueCapture> {
        self.completed_values.insert(CompletedValueCapture {
            subject,
            owner: ValueCaptureOwner::Match,
            definition: ExpressionHandle::invalid(),
            value_anchor: ExpressionHandle::invalid(),
        })
    }

    pub fn insert_call_operand_capture(
        &mut self,
        subject: ExpressionHandle,
        owner: ValueCaptureOwner,
    ) -> Handle<CompletedValueCapture> {
        self.completed_values.insert(CompletedValueCapture {
            subject,
            owner,
            value_anchor: subject,
            ..Default::default()
        })
    }

    pub fn value_capture(&self, capture: Handle<CompletedValueCapture>) -> &CompletedValueCapture {
        self.completed_values.get(capture)
    }

    pub fn contains_value_capture(&self, capture: Handle<CompletedValueCapture>) -> bool {
        self.completed_values.is_valid(capture)
    }

    pub fn saved_subject_source(&self, saved: &TableSavedSubject) -> Option<ExpressionHandle> {
        if !self.contains_value_capture(saved.capture) {
            return None;
        }
        let capture = self.value_capture(saved.capture);
        if !self.expression_is_valid(capture.definition) {
            return None;
        }
        let ExpressionNode::Match(dispatch) = self.expression(capture.definition) else {
            return None;
        };
        let position = self
            .match_captures(*dispatch)
            .iter()
            .position(|&id| id == saved.capture)?;
        if !saved.pattern_head.is_valid()
            && saved.component == language_core::PatternComponent::Fields
        {
            return self
                .expression_is_valid(capture.subject)
                .then_some(capture.subject);
        }
        (self.expression_is_valid(capture.subject)
            && self.match_arms(dispatch.arms).iter().any(|arm| {
                matches!(self.match_patterns(arm.patterns).get(position), Some(MatchPattern::Destructure(pattern))
                if pattern.head == saved.pattern_head
                && (saved.component == language_core::PatternComponent::Fields
                    || self.match_fields(pattern.fields).iter().any(|field|
                        field.component == language_core::PatternComponent::Case
                            && matches!(field.action, MatchFieldAction::Bind(_)))))
            }))
        .then_some(capture.subject)
    }

    pub fn insert_match_proof_selectors(
        &mut self,
        selectors: impl IntoIterator<Item = crate::source_state::statement::OutcomeProofSelector>,
    ) -> HandleSpan<crate::source_state::statement::OutcomeProofSelector> {
        self.match_proof_selectors.insert_many(selectors)
    }

    pub fn match_proof_selectors(
        &self,
        selectors: HandleSpan<crate::source_state::statement::OutcomeProofSelector>,
    ) -> &[crate::source_state::statement::OutcomeProofSelector] {
        self.match_proof_selectors.span_or_empty(selectors)
    }

    pub fn match_subject_values(
        &self,
        dispatch: TableMatchExpression,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_captures(dispatch)
            .iter()
            .map(|&capture| self.value_capture(capture).subject)
    }

    pub fn match_row_dependencies(
        &self,
        arm: &TableMatchArm,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_patterns(arm.patterns)
            .iter()
            .flat_map(|&pattern| self.match_pattern_dependencies(pattern))
            .chain(arm.guard.is_valid().then_some(arm.guard))
    }

    pub fn match_row_operands(
        &self,
        arm: &TableMatchArm,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.match_patterns(arm.patterns)
            .iter()
            .flat_map(|&pattern| self.match_pattern_operands(pattern))
            .chain(arm.guard.is_valid().then_some(arm.guard))
    }

    pub fn match_pattern_dependencies(
        &self,
        pattern: MatchPattern,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        // The lowered condition includes field equalities, the authored
        // guard and any case test. Its graph owns those dependencies.
        let roots = match pattern {
            MatchPattern::Value(value) => [value, ExpressionHandle::invalid()],
            MatchPattern::Destructure(pattern) => [pattern.head, pattern.condition],
            MatchPattern::Wildcard => [ExpressionHandle::invalid(); 2],
        };
        roots.into_iter().filter(|root| root.is_valid())
    }

    pub fn match_pattern_operands(
        &self,
        pattern: MatchPattern,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        let value = match pattern {
            MatchPattern::Value(value) => value,
            MatchPattern::Destructure(pattern) => pattern.condition,
            MatchPattern::Wildcard => ExpressionHandle::invalid(),
        };
        value.is_valid().then_some(value).into_iter()
    }

    pub fn new() -> Self {
        Self::with_expression_capacity(0)
    }

    pub fn with_expression_capacity(expression_capacity: usize) -> Self {
        Self::with_expression_and_handle_capacity(expression_capacity, 0)
    }

    pub fn with_expression_and_handle_capacity(
        expression_capacity: usize,
        expression_handle_capacity: usize,
    ) -> Self {
        Self::with_capacities(ExpressionTableCapacity {
            expressions: expression_capacity,
            expression_handles: expression_handle_capacity,
            ..ExpressionTableCapacity::default()
        })
    }

    pub fn with_capacities(capacity: ExpressionTableCapacity) -> Self {
        Self {
            build_selection_inputs: BuildSelectionInputStorage::default(),
            expressions: Arena::with_capacity(capacity.expressions),
            build_selection_requests: Arena::default(),
            expression_roots: Arena::with_capacity(capacity.expressions),
            constructed_value_types: Arena::default(),
            constructed_value_type_count: 0,
            construction_required_types: Arena::default(),
            construction_required_type_count: 0,
            authored_selection_occurrence_ids: Arena::with_capacity(
                capacity.authored_selection_occurrences,
            ),
            executable_domain_test_rows: Arena::default(),
            expression_handles: Arena::with_capacity(capacity.expression_handles),
            name_path_members: Arena::with_capacity(capacity.name_path_members),
            name_path_member_symbols: Arena::with_capacity(capacity.name_path_member_symbols),
            struct_fields: Arena::with_capacity(capacity.struct_fields),
            match_arms: Arena::with_capacity(capacity.match_arms),
            match_patterns: Arena::new(),
            match_capture_handles: Arena::new(),
            match_fields: Arena::with_capacity(capacity.match_fields),
            completed_values: Arena::with_capacity(capacity.completed_values),
            match_proof_selectors: Arena::with_capacity(capacity.match_proof_selectors),
            static_machine_applications: Arena::default(),
            static_machine_arguments: Arena::default(),
            static_machine_bindings: Arena::default(),
            static_machine_lifetime_bindings: Arena::default(),
        }
    }

    pub(crate) fn finish_output_page(&mut self) {
        // Later source applications replace expression nodes. Their child
        // lists remain append batches rather than tiny per-owner pages.
        self.expressions.finish_append_page();
    }

    pub fn clear(&mut self) {
        self.build_selection_inputs.0.clear();
        self.expressions.retire_all_retain_capacity();
        self.build_selection_requests.retire_all_retain_capacity();
        self.expression_roots.retire_all_retain_capacity();
        self.constructed_value_types.retire_all_retain_capacity();
        self.constructed_value_type_count = 0;
        self.construction_required_types
            .retire_all_retain_capacity();
        self.construction_required_type_count = 0;
        self.authored_selection_occurrence_ids
            .retire_all_retain_capacity();
        self.executable_domain_test_rows
            .retire_all_retain_capacity();
        self.expression_handles.retire_all_retain_capacity();
        self.name_path_members.retire_all_retain_capacity();
        self.name_path_member_symbols.retire_all_retain_capacity();
        self.struct_fields.retire_all_retain_capacity();
        self.match_arms.retire_all_retain_capacity();
        self.match_patterns.retire_all_retain_capacity();
        self.match_capture_handles.retire_all_retain_capacity();
        self.match_fields.retire_all_retain_capacity();
        self.completed_values.retire_all_retain_capacity();
        self.match_proof_selectors.retire_all_retain_capacity();
        self.static_machine_applications
            .retire_all_retain_capacity();
        self.static_machine_arguments.retire_all_retain_capacity();
        self.static_machine_bindings.retire_all_retain_capacity();
        self.static_machine_lifetime_bindings
            .retire_all_retain_capacity();
    }

    pub fn retain_static_machine_application(
        &mut self,
        registration_operation: SymbolHandle,
        target: Identifier,
        arguments: &[StaticMachineArgument],
    ) -> StaticMachineApplicationHandle {
        let arguments = self
            .static_machine_arguments
            .insert_many(arguments.iter().cloned());
        self.static_machine_applications
            .insert(StaticMachineApplication {
                callable_contract_source: StaticMachineApplicationHandle::invalid(),
                source_record_receiver: None,
                registration_operation,
                lexical_owner: SymbolHandle::invalid(),
                target,
                arguments,
                input_selections: HandleSpan::empty(),
                selected_machine_arguments: HandleSpan::empty(),
                bindings: HandleSpan::empty(),
                lifetime_bindings: HandleSpan::empty(),
                lifetime_binding_declaration: SymbolHandle::invalid(),
                binding_declaration: SymbolHandle::invalid(),
                conformance_selection: None,
                forwarded_machine_binders: Box::new([]),
            })
    }

    /// Fill an inferred argument tuple without losing the application's
    /// retained source selections and supplying scope.
    pub fn set_static_machine_application_arguments(
        &mut self,
        application: StaticMachineApplicationHandle,
        arguments: &[StaticMachineArgument],
    ) {
        let arguments = self
            .static_machine_arguments
            .insert_many(arguments.iter().cloned());
        self.static_machine_applications
            .get_mut(application)
            .arguments = arguments;
    }

    pub fn static_machine_applications(
        &self,
    ) -> impl Iterator<Item = (StaticMachineApplicationHandle, &StaticMachineApplication)> {
        self.static_machine_applications.iter()
    }

    pub fn static_machine_application_is_valid(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> bool {
        self.static_machine_applications.is_valid(application)
    }

    pub fn static_machine_application(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &StaticMachineApplication {
        self.static_machine_applications.get(application)
    }

    pub fn static_machine_application_mut(
        &mut self,
        application: StaticMachineApplicationHandle,
    ) -> &mut StaticMachineApplication {
        self.static_machine_applications.get_mut(application)
    }

    pub fn static_machine_application_bindings(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineBinding] {
        self.static_machine_bindings
            .span_or_empty(self.static_machine_application(application).bindings)
    }

    pub fn snapshot_static_machine_bindings(
        &mut self,
        application: StaticMachineApplicationHandle,
    ) -> HandleSpan<StaticMachineBinding> {
        let mut bindings = self
            .static_machine_application_bindings(application)
            .to_vec();
        for binding in &mut bindings {
            if let crate::source_state::static_applications::StaticMachineBindingValue::Machine(argument)
            | crate::source_state::static_applications::StaticMachineBindingValue::Proof(
                argument,
            )
            | crate::source_state::static_applications::StaticMachineBindingValue::Conformance(
                argument,
            ) = &mut binding.value
            {
                *argument = self.copy_static_argument_from_self(argument);
            }
        }
        self.static_machine_bindings.insert_many(bindings)
    }

    pub fn static_machine_binding_snapshot(
        &self,
        bindings: HandleSpan<StaticMachineBinding>,
    ) -> &[StaticMachineBinding] {
        self.static_machine_bindings.span_or_empty(bindings)
    }

    pub fn static_machine_application_bindings_mut(
        &mut self,
        application: StaticMachineApplicationHandle,
    ) -> &mut [StaticMachineBinding] {
        let bindings = self.static_machine_applications.get(application).bindings;
        self.static_machine_bindings.span_mut_or_empty(bindings)
    }

    pub fn set_static_machine_application_bindings(
        &mut self,
        application: StaticMachineApplicationHandle,
        bindings: &[StaticMachineBinding],
    ) {
        let previous = self.static_machine_applications.get(application).bindings;
        if self.static_machine_bindings.span_or_empty(previous) == bindings {
            return;
        }
        if previous.len() == bindings.len() {
            self.static_machine_bindings
                .span_mut_or_empty(previous)
                .clone_from_slice(bindings);
        } else {
            let bindings = self
                .static_machine_bindings
                .insert_many(bindings.iter().cloned());
            self.static_machine_applications
                .get_mut(application)
                .bindings = bindings;
        }
    }

    pub fn static_machine_application_arguments(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineArgument] {
        self.static_machine_arguments
            .span_or_empty(self.static_machine_application(application).arguments)
    }

    pub fn static_machine_application_selected_machines(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineArgument] {
        self.static_machine_arguments.span_or_empty(
            self.static_machine_application(application)
                .selected_machine_arguments,
        )
    }

    pub fn static_machine_application_selected_machines_mut(
        &mut self,
        application: StaticMachineApplicationHandle,
    ) -> &mut [StaticMachineArgument] {
        let selected = self
            .static_machine_applications
            .get(application)
            .selected_machine_arguments;
        self.static_machine_arguments.span_mut_or_empty(selected)
    }

    pub fn set_static_machine_application_selected_machines(
        &mut self,
        application: StaticMachineApplicationHandle,
        selected: &[StaticMachineArgument],
    ) {
        if self.static_machine_application_selected_machines(application) == selected {
            return;
        }
        let selected = self
            .static_machine_arguments
            .insert_many(selected.iter().cloned());
        self.static_machine_applications
            .get_mut(application)
            .selected_machine_arguments = selected;
    }

    pub fn static_machine_application_lifetimes(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineLifetimeBinding] {
        self.static_machine_lifetime_bindings.span_or_empty(
            self.static_machine_application(application)
                .lifetime_bindings,
        )
    }

    pub fn set_static_machine_application_lifetimes(
        &mut self,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
        bindings: &[StaticMachineLifetimeBinding],
    ) {
        self.static_machine_applications
            .get_mut(application)
            .lifetime_binding_declaration = declaration;
        let previous = self
            .static_machine_applications
            .get(application)
            .lifetime_bindings;
        if self
            .static_machine_lifetime_bindings
            .span_or_empty(previous)
            == bindings
        {
            return;
        }
        if previous.len() == bindings.len() {
            self.static_machine_lifetime_bindings
                .span_mut_or_empty(previous)
                .clone_from_slice(bindings);
        } else {
            let bindings = self
                .static_machine_lifetime_bindings
                .insert_many(bindings.iter().cloned());
            self.static_machine_applications
                .get_mut(application)
                .lifetime_bindings = bindings;
        }
    }

    pub fn static_machine_application_arguments_mut(
        &mut self,
        application: StaticMachineApplicationHandle,
    ) -> &mut [StaticMachineArgument] {
        let arguments = self.static_machine_applications.get(application).arguments;
        self.static_machine_arguments.span_mut_or_empty(arguments)
    }

    pub fn direct_pattern_component(
        &self,
        expression: ExpressionHandle,
    ) -> Option<language_core::PatternComponent> {
        self.expression_is_valid(expression)
            .then(|| self.metadata(expression).pattern_component)
    }

    /// A component belongs to the produced occurrence, not the current node
    /// shape. Replacing a name by its captured place must retain this view.
    pub fn set_pattern_component(
        &mut self,
        expression: ExpressionHandle,
        component: language_core::PatternComponent,
    ) {
        if self.metadata(expression).pattern_component != component {
            self.metadata_mut(expression).pattern_component = component;
        }
    }

    pub fn insert(&mut self, expression: ExpressionNode) -> ExpressionHandle {
        let component = match &expression {
            ExpressionNode::SavedSubject(saved) => saved.component,
            _ => language_core::PatternComponent::Fields,
        };
        let captures = match &expression {
            ExpressionNode::Match(dispatch) => dispatch.subjects,
            _ => HandleSpan::empty(),
        };
        let alias_capture = match &expression {
            ExpressionNode::SavedSubject(saved) => saved.capture,
            _ => Handle::invalid(),
        };
        let handle = expression_handle(self.expressions.insert(StoredExpression {
            node: expression,
            metadata: ExpressionMetadata {
                pattern_component: component,
                ..Default::default()
            },
        }));
        if self.completed_values.is_valid(alias_capture) {
            let capture = self.completed_values.get_mut(alias_capture);
            if !capture.value_anchor.is_valid() {
                capture.value_anchor = handle;
            }
        }
        for &capture in self.match_capture_handles.span_or_empty(captures) {
            if !self.completed_values.is_valid(capture) {
                continue;
            }
            let subject = self.completed_values.get_mut(capture);
            if !subject.definition.is_valid() {
                subject.definition = handle;
            }
        }
        self.expression_roots.insert(handle);
        self.build_selection_inputs.0.push(None);
        handle
    }

    fn metadata(&self, handle: ExpressionHandle) -> &ExpressionMetadata {
        source_span_index(handle);
        &self
            .expressions
            .get(stored_expression_handle(handle))
            .metadata
    }

    fn metadata_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionMetadata {
        source_span_index(handle);
        &mut self
            .expressions
            .get_mut(stored_expression_handle(handle))
            .metadata
    }

    pub fn materialization_source(&self, handle: ExpressionHandle) -> ExpressionHandle {
        self.metadata(handle).materialization_source
    }

    pub fn retain_materialization_source(
        &mut self,
        value: ExpressionHandle,
        authored: ExpressionHandle,
    ) {
        assert!(value.is_valid() && authored.is_valid() && value != authored);
        assert!(!self.materialization_source(value).is_valid());
        self.metadata_mut(value).materialization_source = authored;
    }

    pub fn source_span(&self, handle: ExpressionHandle) -> SourceSpan {
        self.metadata(handle).source_span
    }

    pub fn try_source_span(&self, handle: ExpressionHandle) -> Option<SourceSpan> {
        if !self.expression_is_valid(handle) {
            return None;
        }
        Some(self.metadata(handle).source_span)
    }

    /// The source owner's scoped result, retained through copying and typing.
    pub fn unresolved_name(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_symbols::UnresolvedName {
        if !self.expression_is_valid(handle) {
            return Default::default();
        }
        self.metadata(handle).unresolved_name
    }

    pub fn set_unresolved_name(
        &mut self,
        handle: ExpressionHandle,
        outcome: crate::source_symbols::UnresolvedName,
    ) {
        self.metadata_mut(handle).unresolved_name = outcome;
    }

    pub fn insert_build_selection_call(
        &mut self,
        call: BuildSelectionCall,
    ) -> Handle<BuildSelectionCall> {
        self.build_selection_requests.insert(call)
    }

    pub fn build_selection_call(
        &self,
        call: Handle<BuildSelectionCall>,
    ) -> Option<&BuildSelectionCall> {
        self.build_selection_requests
            .is_valid(call)
            .then(|| self.build_selection_requests.get(call))
    }

    /// Readiness is checked for every authored call, including calls outside the
    /// selected entry's executable closure. The commit row names its lexical owner.
    pub fn build_provider_readiness_calls(
        &self,
    ) -> impl Iterator<
        Item = (
            &crate::declaration_selection::ProviderReadinessRequest<
                crate::source_state::types::TypeReferenceHandle,
            >,
            SymbolHandle,
        ),
    > {
        self.build_selection_inputs
            .0
            .iter()
            .flatten()
            .filter_map(|inputs| {
                if inputs.phase != BuildSelectionPhase::Commit {
                    return None;
                }
                match self.build_selection_request(inputs.request)? {
                    BuildSelectionRequest::ProviderReadiness(request) => {
                        Some((request, inputs.lexical_owner))
                    }
                    _ => None,
                }
            })
    }

    pub fn build_selection_request(
        &self,
        call: Handle<BuildSelectionCall>,
    ) -> Option<&BuildSelectionRequest> {
        self.build_selection_call(call).map(|call| &call.request)
    }

    pub(crate) fn replace_build_selection_request(
        &mut self,
        request: Handle<BuildSelectionCall>,
        replacement: BuildSelectionRequest,
    ) {
        self.build_selection_requests.get_mut(request).request = replacement;
    }

    pub fn retain_build_selection_inputs(
        &mut self,
        expression: ExpressionHandle,
        inputs: BuildSelectionInputs,
    ) -> Result<(), &'static str> {
        self.build_selection_call_request(expression, inputs.request)?;
        if !inputs.lexical_owner.is_valid() {
            return Err("Build input association has no lexical source owner");
        }
        self.require_build_selection_phase(inputs.request, inputs.phase)?;
        if inputs.phase == BuildSelectionPhase::Preparation && !inputs.inputs.is_empty() {
            return Err("Build preparation carries designation inputs");
        }
        let slot = self
            .build_selection_inputs
            .0
            .get_mut(source_span_index(expression))
            .ok_or("Build call lost its input association slot")?;
        if slot.as_ref().is_some_and(|previous| previous != &inputs) {
            return Err("Build call changes its exact input association");
        }
        *slot = Some(inputs);
        let _ = self
            .expressions
            .get_mut(stored_expression_handle(expression));
        Ok(())
    }

    fn build_selection_call_request(
        &self,
        expression: ExpressionHandle,
        request: Handle<BuildSelectionCall>,
    ) -> Result<(), &'static str> {
        if !self
            .expressions
            .is_valid(stored_expression_handle(expression))
        {
            return Err("Build input association names a stale expression");
        }
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return Err("Build input association names no call");
        };
        if !self.build_selection_requests.is_valid(request) || call.build_selection != request {
            return Err("Build input association names another request or generation");
        }
        Ok(())
    }

    fn require_build_selection_phase(
        &self,
        call: Handle<BuildSelectionCall>,
        phase: BuildSelectionPhase,
    ) -> Result<(), &'static str> {
        let call = self
            .build_selection_call(call)
            .ok_or("Build input phase names a stale operation")?;
        if call.operation.prepares() != (phase == BuildSelectionPhase::Preparation) {
            return Err("Build input phase differs from its actual protocol operation");
        }
        Ok(())
    }

    pub fn build_selection_inputs(
        &self,
        expression: ExpressionHandle,
    ) -> Result<Option<&BuildSelectionInputs>, &'static str> {
        if !self
            .expressions
            .is_valid(stored_expression_handle(expression))
        {
            return Err("Build input lookup names a stale expression");
        }
        let inputs = self
            .build_selection_inputs
            .0
            .get(source_span_index(expression))
            .ok_or("expression has no Build input association slot")?;
        let ExpressionNode::Call(call) = self.expression(expression) else {
            return if inputs.is_some() {
                Err("Build input association is attached to a non-call")
            } else {
                Ok(None)
            };
        };
        if !call.build_selection.is_valid() {
            return if inputs.is_some() {
                Err("ordinary call retains a Build input association")
            } else {
                Ok(None)
            };
        }
        let inputs = inputs
            .as_ref()
            .ok_or("Build call has no exact input association")?;
        self.build_selection_call_request(expression, inputs.request)?;
        self.require_build_selection_phase(inputs.request, inputs.phase)?;
        if !inputs.lexical_owner.is_valid()
            || (inputs.phase == BuildSelectionPhase::Preparation && !inputs.inputs.is_empty())
        {
            return Err("Build call has an invalid source input association");
        }
        Ok(Some(inputs))
    }

    pub fn set_source_span(&mut self, handle: ExpressionHandle, source_span: SourceSpan) {
        self.metadata_mut(handle).source_span = source_span;
    }

    pub fn constructed_value_type_reference(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_state::types::TypeReferenceHandle {
        if !self.expression_is_valid(handle) {
            return crate::source_state::types::TypeReferenceHandle::invalid();
        }
        let reference = self.metadata(handle).constructed_value_type;
        if reference.is_valid() {
            *self.constructed_value_types.get(reference)
        } else {
            crate::source_state::types::TypeReferenceHandle::invalid()
        }
    }

    pub fn set_constructed_value_type_reference(
        &mut self,
        handle: ExpressionHandle,
        type_reference: crate::source_state::types::TypeReferenceHandle,
    ) {
        let position = source_span_index(handle);
        let reference = self.metadata(handle).constructed_value_type;
        if reference.is_valid() {
            *self.constructed_value_types.get_mut(reference) = type_reference;
        } else {
            let reference = self.constructed_value_types.insert(type_reference);
            self.metadata_mut(handle).constructed_value_type = reference;
        }
        self.constructed_value_type_count = self.constructed_value_type_count.max(position + 1);
    }

    pub fn construction_required_type_reference(
        &self,
        handle: ExpressionHandle,
    ) -> crate::source_state::types::TypeReferenceHandle {
        if !self.expression_is_valid(handle) {
            return crate::source_state::types::TypeReferenceHandle::invalid();
        }
        let reference = self.metadata(handle).construction_required_type;
        if reference.is_valid() {
            *self.construction_required_types.get(reference)
        } else {
            crate::source_state::types::TypeReferenceHandle::invalid()
        }
    }

    pub fn set_construction_required_type_reference(
        &mut self,
        handle: ExpressionHandle,
        type_reference: crate::source_state::types::TypeReferenceHandle,
    ) {
        let position = source_span_index(handle);
        let reference = self.metadata(handle).construction_required_type;
        if reference.is_valid() {
            *self.construction_required_types.get_mut(reference) = type_reference;
        } else {
            let reference = self.construction_required_types.insert(type_reference);
            self.metadata_mut(handle).construction_required_type = reference;
        }
        self.construction_required_type_count =
            self.construction_required_type_count.max(position + 1);
    }

    pub fn attach_authored_selection_occurrences(
        &mut self,
        handle: ExpressionHandle,
        occurrences: impl IntoIterator<Item = AuthoredDeclarationSelectionOccurrenceId>,
    ) {
        let mut combined = self
            .authored_selection_occurrences(handle)
            .collect::<Vec<_>>();

        for occurrence in occurrences {
            if !combined.contains(&occurrence) {
                combined.push(occurrence);
            }
        }

        let retained = self.authored_selection_occurrence_ids.insert_many(
            combined
                .into_iter()
                .map(StoredAuthoredSelectionOccurrenceId::new),
        );
        self.metadata_mut(handle).authored_selection_occurrences = retained;
    }

    pub fn authored_selection_occurrences(
        &self,
        handle: ExpressionHandle,
    ) -> impl ExactSizeIterator<Item = AuthoredDeclarationSelectionOccurrenceId> + '_ {
        self.authored_selection_occurrence_ids
            .span_or_empty(self.metadata(handle).authored_selection_occurrences)
            .iter()
            .copied()
            .map(StoredAuthoredSelectionOccurrenceId::occurrence)
    }

    pub fn executable_domain_tests(&self, expression: ExpressionHandle) -> &[ExecutableDomainTest] {
        self.executable_domain_test_rows
            .span_or_empty(self.metadata(expression).executable_domain_tests)
    }

    pub fn retain_executable_domain_test(
        &mut self,
        expression: ExpressionHandle,
        test: ExecutableDomainTest,
    ) {
        if !self.executable_domain_tests(expression).contains(&test) {
            let mut tests = self.metadata(expression).executable_domain_tests;
            self.executable_domain_test_rows
                .append_to_span(&mut tests, test);
            self.metadata_mut(expression).executable_domain_tests = tests;
        }
    }

    pub(crate) fn replace_executable_domain_tests(
        &mut self,
        expression: ExpressionHandle,
        tests: impl IntoIterator<Item = ExecutableDomainTest>,
    ) {
        let tests = self.executable_domain_test_rows.insert_many(tests);
        self.metadata_mut(expression).executable_domain_tests = tests;
    }

    pub fn insert_expression_handles(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expression_handles.insert_many(expressions)
    }

    crate::source_state::span_columns! {
        expression_handles(ExpressionHandle)
            reserve reserve_expression_handles("expression handle span count overflow")
            set set_expression_handle_at_offset
            push push_expression_handle;
        struct_fields(TableStructLiteralField)
            reserve reserve_struct_fields("struct literal field span count overflow")
            set set_struct_field_at_offset
            push push_struct_field;
        name_path_members(Identifier)
            reserve reserve_name_path_members("name path member span count overflow")
            set set_name_path_member_at_offset
            push push_name_path_member;
        name_path_member_symbols(SymbolHandle)
            reserve reserve_name_path_member_symbols("name path member symbol span count overflow")
            set set_name_path_member_symbol_at_offset
            push push_name_path_member_symbol;
    }

    pub fn insert_struct_fields(
        &mut self,
        fields: impl IntoIterator<Item = TableStructLiteralField>,
    ) -> HandleSpan<TableStructLiteralField> {
        self.struct_fields.insert_many(fields)
    }

    pub fn expression_handle_at_offset(
        &self,
        expressions: HandleSpan<ExpressionHandle>,
        offset: u32,
    ) -> ExpressionHandle {
        *self.expression_handles.get(expressions.handle_at(offset))
    }

    pub fn expression_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionNode {
        &mut self
            .expressions
            .get_mut(stored_expression_handle(handle))
            .node
    }

    #[inline]
    pub fn expression(&self, handle: ExpressionHandle) -> &ExpressionNode {
        &self.expressions.get(stored_expression_handle(handle)).node
    }

    expression_node_accessors! {
        name_path_node(Name) -> TableNamePath;

        range_node(Range) -> TableRangeExpression;

        call_node(Call) -> TableCallExpression;

        member_node(Member) -> TableMemberExpression;

        indexed_node(Indexed) -> TableIndexedExpression;

        cast_node(Cast) -> TableCastExpression;

        binary_node(Binary) -> TableBinaryExpression;

        boolean_node(Boolean) -> bool;

        match_node(Match) -> TableMatchExpression;

        array_literal_node(ArrayLiteral) -> HandleSpan<ExpressionHandle>;

        struct_literal_node(StructLiteral) -> TableStructLiteral;

        string_node(String) -> source_text::SourceBytes;

        unary_node(Unary) -> TableUnaryExpression;

        integer_node(Integer) -> IntegerLiteral;

    }

    #[inline]
    pub fn expression_is_valid(&self, handle: ExpressionHandle) -> bool {
        self.expressions.is_valid(stored_expression_handle(handle))
    }

    pub fn borrow_expression(&self, handle: ExpressionHandle) -> Option<&TableBorrowExpression> {
        let ExpressionNode::Borrow(borrow) = self.expression(handle) else {
            return None;
        };
        Some(borrow)
    }

    pub fn authored_length_receiver(
        &self,
        expression: ExpressionHandle,
    ) -> Option<ExpressionHandle> {
        let member = self.member_node(expression)?;
        if member.case_variant.is_some() {
            return None;
        }
        // A selected operation has already acquired its meaning. An
        // unresolved occurrence can still request source completion,
        // but its spelling alone supplies no selected operation.
        match member.selection {
            MemberSelection::CollectionMeasure(CollectionMeasure::Length) => Some(member.receiver),
            MemberSelection::Unresolved
                if CollectionMeasure::from_authored_spelling(member.member.as_str())
                    == Some(CollectionMeasure::Length) =>
            {
                Some(member.receiver)
            }
            _ => None,
        }
    }

    pub fn name_path_string(&self, span: HandleSpan<Identifier>) -> String {
        self.name_path_members(span).joined_path()
    }

    pub fn iter_expressions(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.expression_roots
            .iter()
            .map(|(_, handle)| (*handle, self.expression(*handle)))
    }

    /// Include nested rows so handle-indexed consumers can authenticate
    /// expressions that are absent from the root traversal.
    pub fn iter_backing_expressions(
        &self,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.expressions
            .iter()
            .map(|(handle, row)| (expression_handle(handle), &row.node))
    }

    pub fn iter_expressions_from(
        &self,
        start_arena_index: usize,
    ) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> + '_ {
        let start_root = self
            .expression_roots
            .partition_point(|handle| (handle.arena_index() as usize) < start_arena_index);
        self.expression_roots
            .iter_from(start_root)
            .filter(move |(_, handle)| handle.arena_index() as usize >= start_arena_index)
            .map(|(_, handle)| (*handle, self.expression(*handle)))
    }

    /// Keep the unowned expression roots `retain` accepts. It reads the
    /// table as it was before any root left.
    pub fn retain_expression_roots(
        &mut self,
        mut retain: impl FnMut(&Self, ExpressionHandle) -> bool,
    ) {
        let table = &*self;
        let retained = table
            .expression_roots
            .iter()
            .map(|(_, handle)| *handle)
            .filter(|handle| retain(table, *handle))
            .collect::<Vec<_>>();
        self.expression_roots.reset_retain_capacity();
        self.expression_roots.insert_many(retained);
    }

    #[inline]
    pub fn expression_handles(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expression_handles.span_or_empty(span)
    }

    #[inline]
    pub fn struct_fields(
        &self,
        span: HandleSpan<TableStructLiteralField>,
    ) -> &[TableStructLiteralField] {
        self.struct_fields.span_or_empty(span)
    }

    #[inline]
    pub fn single_name_member(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(&TableNamePath, &Identifier)> {
        let path = self.name_path_node(expression)?;
        if path.static_application.is_valid() {
            return None;
        }
        let [name] = self.name_path_members(path.members) else {
            return None;
        };
        Some((path, name))
    }

    pub fn name_path_members(&self, span: HandleSpan<Identifier>) -> &[Identifier] {
        self.name_path_members.span_or_empty(span)
    }

    pub(crate) fn checked_name_path_members(
        &self,
        span: HandleSpan<Identifier>,
    ) -> Option<&[Identifier]> {
        self.name_path_members.span(span)
    }

    #[inline]
    pub fn name_path_member_symbols(&self, span: HandleSpan<SymbolHandle>) -> &[SymbolHandle] {
        self.name_path_member_symbols.span_or_empty(span)
    }

    pub fn name_path_is_single_member(&self, path: &TableNamePath) -> bool {
        !path.static_application.is_valid()
            && path.symbol.is_valid()
            && path.head_symbol == path.symbol
            && self.name_path_members(path.members).len() == 1
    }

    pub fn names_reserved_result(&self, expression: ExpressionHandle) -> bool {
        let Some(path) = self.name_path_node(expression) else {
            return false;
        };
        !path.static_application.is_valid()
            && !path.symbol.is_valid()
            && !path.head_symbol.is_valid()
            && matches!(self.name_path_members(path.members), [name] if name.is_reserved_result())
            && self
                .name_path_member_symbols(path.member_symbols)
                .iter()
                .all(|symbol| !symbol.is_valid())
    }

    pub fn names_parameter(
        &self,
        expression: ExpressionHandle,
        parameter: &crate::source_state::signature::StateParameter,
    ) -> bool {
        let Some(path) = self.name_path_node(expression) else {
            return false;
        };
        if path.static_application.is_valid() {
            return false;
        }
        let [name] = self.name_path_members(path.members) else {
            return false;
        };
        (parameter.symbol.is_valid()
            && (path.symbol == parameter.symbol || path.head_symbol == parameter.symbol))
            || name.as_str() == parameter.name.as_str()
    }

    pub(crate) fn static_arguments_equal_with(
        &self,
        left: &StaticMachineArgument,
        right: &StaticMachineArgument,
        equal_types: &impl Fn(
            crate::source_state::types::TypeReferenceHandle,
            crate::source_state::types::TypeReferenceHandle,
        ) -> bool,
    ) -> bool {
        self.static_arguments_equal_inner(left, right, equal_types, &mut Vec::new())
    }

    fn static_arguments_equal_inner(
        &self,
        left: &StaticMachineArgument,
        right: &StaticMachineArgument,
        equal_types: &impl Fn(
            crate::source_state::types::TypeReferenceHandle,
            crate::source_state::types::TypeReferenceHandle,
        ) -> bool,
        members: &mut Vec<(Handle<StaticMachineArgument>, Handle<StaticMachineArgument>)>,
    ) -> bool {
        left.symbol == right.symbol
            && left.path == right.path
            && left.const_literal == right.const_literal
            && left.evidence_projection == right.evidence_projection
            && equal_types(left.type_reference, right.type_reference)
            && match (&left.application, &right.application) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    left.lifetime_arguments == right.lifetime_arguments
                        && left.arguments.len() == right.arguments.len()
                        && left
                            .arguments
                            .iter()
                            .zip(&right.arguments)
                            .all(|(left, right)| {
                                self.static_arguments_equal_inner(left, right, equal_types, members)
                            })
                        && if !left.member.is_valid() && !right.member.is_valid() {
                            true
                        } else if members.contains(&(left.member, right.member)) {
                            false
                        } else if let (Some(left_member), Some(right_member)) = (
                            self.static_member(left.member),
                            self.static_member(right.member),
                        ) {
                            members.push((left.member, right.member));
                            let equal = self.static_arguments_equal_inner(
                                left_member,
                                right_member,
                                equal_types,
                                members,
                            );
                            members.pop();
                            equal
                        } else {
                            false
                        }
                }
                _ => false,
            }
    }

    /// Materializing a constant may append its value and its children.
    /// Every expression already present must still have the same meaning,
    /// including the rows that its handles refer to.
    pub fn retains_input_storage(&self, source: &Self) -> bool {
        fn rows<T: Default + PartialEq>(current: &Arena<T>, source: &Arena<T>) -> bool {
            super::retains_input_rows(current, source, |_, current, original| current == original)
        }
        if self.constructed_value_type_count < source.constructed_value_type_count
            || self.construction_required_type_count < source.construction_required_type_count
        {
            return false;
        }
        if !super::retains_input_rows(
            &self.expressions,
            &source.expressions,
            |handle, current, original| {
                let position = source_span_index(expression_handle(handle));
                let mut expected = original.metadata;
                // A source records attachments through its initialized prefix.
                // Adding one beyond that prefix does not rewrite a source input.
                if position >= source.constructed_value_type_count {
                    expected.constructed_value_type = current.metadata.constructed_value_type;
                }
                if position >= source.construction_required_type_count {
                    expected.construction_required_type =
                        current.metadata.construction_required_type;
                }
                expected == current.metadata && original.node == current.node
            },
        ) {
            return false;
        }
        macro_rules! storage {
            ($($arena:ident),* $(,)?) => {{
                // Exhaustive destructuring makes adding an unaccounted
                // storage family a compile error. Node changes are the
                // explicit exception, authenticated by the materializer.
                let Self {
                    expressions: _,
                    build_selection_inputs: _,
                    constructed_value_type_count: _,
                    construction_required_type_count: _,
                    $($arena: _,)*
                } = self;
                if self.build_selection_inputs.0.get(..source.build_selection_inputs.0.len())
                    != Some(source.build_selection_inputs.0.as_slice())
                {
                    return false;
                }
                $(if !rows(&self.$arena, &source.$arena) { return false; })*
                true
            }};
        }
        storage!(
            build_selection_requests,
            expression_roots,
            constructed_value_types,
            construction_required_types,
            authored_selection_occurrence_ids,
            executable_domain_test_rows,
            expression_handles,
            name_path_members,
            name_path_member_symbols,
            struct_fields,
            match_arms,
            match_patterns,
            match_capture_handles,
            match_fields,
            completed_values,
            match_proof_selectors,
            static_machine_applications,
            static_machine_arguments,
            static_machine_bindings,
            static_machine_lifetime_bindings,
        )
    }

    pub fn expressions_structurally_equal(&self, a: ExpressionHandle, b: ExpressionHandle) -> bool {
        if a == b {
            return true;
        }
        if !a.is_valid()
            || !b.is_valid()
            || self.direct_pattern_component(a) != self.direct_pattern_component(b)
        {
            return false;
        }
        match (self.expression(a), self.expression(b)) {
            (ExpressionNode::Match(x), ExpressionNode::Match(y)) => {
                let x_arms = self.match_arms(x.arms);
                let y_arms = self.match_arms(y.arms);
                self.match_captures(*x) == self.match_captures(*y)
                    && x_arms.len() == y_arms.len()
                    && x_arms.iter().zip(y_arms).all(|(x, y)| {
                        let left = self.match_patterns(x.patterns);
                        let right = self.match_patterns(y.patterns);
                        let patterns_equal = left.len() == right.len()
                            && left.iter().zip(right).all(|(&x, &y)| match (x, y) {
                                (MatchPattern::Value(x), MatchPattern::Value(y)) => {
                                    self.expressions_structurally_equal(x, y)
                                }
                                (MatchPattern::Wildcard, MatchPattern::Wildcard) => true,
                                (
                                    MatchPattern::Destructure(left),
                                    MatchPattern::Destructure(right),
                                ) => left == right,
                                _ => false,
                            });
                        patterns_equal
                            && self.expressions_structurally_equal(x.guard, y.guard)
                            && self.expressions_structurally_equal(x.value, y.value)
                    })
            }
            (ExpressionNode::SavedSubject(left), ExpressionNode::SavedSubject(right)) => {
                if left.component != right.component {
                    return false;
                }
                left.capture == right.capture
                    && self.expressions_structurally_equal(left.pattern_head, right.pattern_head)
            }
            (ExpressionNode::Integer(x), ExpressionNode::Integer(y)) => x == y,
            (ExpressionNode::Boolean(x), ExpressionNode::Boolean(y)) => x == y,
            (ExpressionNode::String(x), ExpressionNode::String(y)) => x == y,
            (ExpressionNode::Float(x), ExpressionNode::Float(y)) => x == y,
            (ExpressionNode::UndeterminedNaN(left), ExpressionNode::UndeterminedNaN(right)) => {
                left == right
            }
            (ExpressionNode::Name(x), ExpressionNode::Name(y)) => {
                x.head_symbol == y.head_symbol
                    && x.symbol == y.symbol
                    && match (
                        self.static_member(x.static_application),
                        self.static_member(y.static_application),
                    ) {
                        (Some(left), Some(right)) => {
                            self.static_arguments_equal_with(left, right, &|left, right| {
                                left == right
                            })
                        }
                        (None, None) => {
                            !x.static_application.is_valid() && !y.static_application.is_valid()
                        }
                        _ => false,
                    }
                    && identifier_texts_equal(
                        self.name_path_members(x.members),
                        self.name_path_members(y.members),
                    )
            }
            (ExpressionNode::Member(x), ExpressionNode::Member(y)) => {
                x.selection == y.selection
                    && x.member.as_str() == y.member.as_str()
                    && self.expressions_structurally_equal(x.receiver, y.receiver)
            }
            (ExpressionNode::Borrow(x), ExpressionNode::Borrow(y)) => {
                x.access == y.access && self.expressions_structurally_equal(x.target, y.target)
            }
            (ExpressionNode::Unary(x), ExpressionNode::Unary(y)) => {
                x.operator == y.operator
                    && self.expressions_structurally_equal(x.operand, y.operand)
            }
            (ExpressionNode::Binary(x), ExpressionNode::Binary(y)) => {
                x.operator == y.operator
                    && x.policy == y.policy
                    && x.negation == y.negation
                    && self.expressions_structurally_equal(x.left, y.left)
                    && self.expressions_structurally_equal(x.right, y.right)
            }
            (ExpressionNode::Indexed(x), ExpressionNode::Indexed(y)) => {
                self.expressions_structurally_equal(x.collection, y.collection)
                    && self.expressions_structurally_equal(x.index, y.index)
            }
            (ExpressionNode::Range(x), ExpressionNode::Range(y)) => {
                x.end_inclusive == y.end_inclusive
                    && self.optional_expression_structurally_equal(x.start, y.start)
                    && self.optional_expression_structurally_equal(x.end, y.end)
            }
            (ExpressionNode::Call(x), ExpressionNode::Call(y)) => {
                // Descriptor identity and an effect-free signature do not
                // establish a mathematical function or repeatable result.
                x.runtime_call.is_none()
                    && y.runtime_call.is_none()
                    && x.target_symbol == y.target_symbol
                    && x.callback_result_relation == y.callback_result_relation
                    && x.exact_coercion_target == y.exact_coercion_target
                    && x.target.as_str() == y.target.as_str()
                    && self.expressions_structurally_equal(x.receiver, y.receiver)
                    && self.expression_spans_structurally_equal(x.arguments, y.arguments)
            }
            _ => false,
        }
    }

    fn optional_expression_structurally_equal(
        &self,
        a: ExpressionHandle,
        b: ExpressionHandle,
    ) -> bool {
        if a.is_valid() != b.is_valid() {
            return false;
        }
        !a.is_valid() || self.expressions_structurally_equal(a, b)
    }

    fn expression_spans_structurally_equal(
        &self,
        a: HandleSpan<ExpressionHandle>,
        b: HandleSpan<ExpressionHandle>,
    ) -> bool {
        let a = self.expression_handles(a);
        let b = self.expression_handles(b);
        a.len() == b.len()
            && a.iter()
                .zip(b.iter())
                .all(|(x, y)| self.expressions_structurally_equal(*x, *y))
    }

    pub fn expression_count(&self) -> usize {
        self.expressions.len()
    }

    pub fn expression_nodes(&self) -> impl Iterator<Item = &ExpressionNode> {
        self.iter_expressions().map(|(_, node)| node)
    }

    pub fn expression_entries(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.iter_expressions()
    }

    pub fn display_name(&self, handle: ExpressionHandle) -> String {
        let mut rendered = String::new();
        self.write_display_name(handle, &mut rendered);
        rendered
    }

    pub fn write_display_name(&self, handle: ExpressionHandle, out: &mut String) {
        self.expression(handle).write_display_name(self, out);
    }

    /// The value of a closed integer calculation, as an array extent
    /// (`[u8; 6 / 2]`) reads it: the exact value under each typed
    /// operand's carrier, or `None`. A calculation with no exact value
    /// (`7 / 2`, `200u8 + 100u8`, a division by zero), one under an
    /// operator suffix (`+%`) and one outside `i64` read as `None`,
    /// never as a truncated or wrapped number.
    pub fn constant_integer_value(&self, handle: ExpressionHandle) -> Option<i64> {
        use crate::source_state::const_integer::{ExactInteger, Operators, exact_value};
        if !handle.is_valid() {
            return None;
        }
        if let ExpressionNode::Borrow(inner) = self.expression(handle) {
            return self.constant_integer_value(inner.target);
        }
        match exact_value(self, handle, Operators::WithQuotients, &|_| None) {
            ExactInteger::Value { value, .. } => value.to_i64(),
            ExactInteger::Undecided | ExactInteger::Refused(_) => None,
        }
    }

    pub fn string_literal(&self, handle: ExpressionHandle) -> Option<&[u8]> {
        match self.expression(handle) {
            ExpressionNode::String(value) => Some(value.as_ref()),
            _ => None,
        }
    }
}

fn source_span_index(handle: ExpressionHandle) -> usize {
    usize::try_from(handle.arena_index())
        .expect("expression index overflow")
        .checked_sub(1)
        .expect("invalid expression handle has no source span")
}

impl Default for ExpressionTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ExpressionNode {
    MachineValue(crate::source_state::callable_values::MachineValue),
    TypeExpression(crate::source_state::types::TypeReferenceHandle),
    Match(TableMatchExpression),
    Block(TableBlockExpression),
    SavedSubject(TableSavedSubject),
    ArrayLiteral(HandleSpan<ExpressionHandle>),
    Atomic(TableAtomicExpression),
    Binary(TableBinaryExpression),
    Boolean(bool),
    Cast(TableCastExpression),
    Call(TableCallExpression),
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

#[cfg(test)]
mod member_selection_tests;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TableMemberExpression {
    pub receiver: ExpressionHandle,
    pub selection: MemberSelection,
    pub member: Identifier,
    pub case_variant: Option<Identifier>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableCallExpression {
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
    pub quotient_operation: Option<QuotientOperationRequest>,
    pub private_layout_operation: Option<PrivateLayoutOperationRequest>,
    pub installed_interrupt_operation: Option<InstalledInterruptOperationRequest>,
    pub layout_query: Option<DataLayoutQueryRequest>,
    pub native_code_layout: Option<NativeCodeLayoutRequest>,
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
        {
            return None;
        }
        match word.as_str() {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        }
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
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StaticSymbolApplication {
    pub member: Handle<StaticMachineArgument>,
    pub lifetime_arguments: Box<[Identifier]>,
    pub arguments: Box<[StaticMachineArgument]>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct EvidenceProjection {
    pub term: Identifier,
    pub member: Identifier,
    /// The local, formal or constant the term names, or invalid when it
    /// names none. A proof argument reads a constant's or an immutable
    /// local's stored selection through it.
    pub term_symbol: symbols::SymbolHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableNamePath {
    pub members: HandleSpan<Identifier>,
    pub member_symbols: HandleSpan<SymbolHandle>,
    pub head_symbol: SymbolHandle,
    pub symbol: SymbolHandle,
    pub static_application: arena::Handle<StaticMachineArgument>,
    /// The callable whose reserved `result` this name denotes, or invalid
    /// when it denotes no result. Stage 02 sets it once, where it decides a
    /// contract name is the reserved result occurrence
    /// (`wiki/spec/terminal-psi/calls_and_outcomes.md`: "The reserved
    /// result occurrence belongs to its contract owner, not any local or
    /// parameter spelled `result`"), so a later reader takes the result
    /// by this identity instead of comparing the spelling. `symbol` stays
    /// invalid, as before, so readers of the spelling route are unchanged.
    pub reserved_result_of: SymbolHandle,
}

impl TableNamePath {
    pub const fn new(
        members: HandleSpan<Identifier>,
        member_symbols: HandleSpan<SymbolHandle>,
        head_symbol: SymbolHandle,
        symbol: SymbolHandle,
    ) -> Self {
        Self {
            members,
            member_symbols,
            head_symbol,
            symbol,
            static_application: arena::Handle::invalid(),
            reserved_result_of: SymbolHandle::invalid(),
        }
    }

    pub fn resolved_symbol(&self) -> Option<SymbolHandle> {
        if self.static_application.is_valid() {
            return None;
        }
        self.head_symbol
            .is_valid()
            .then_some(self.head_symbol)
            .or_else(|| self.symbol.is_valid().then_some(self.symbol))
    }
}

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

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BinaryOperator {
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
    CaseMembership,
}

impl BinaryOperator {
    pub fn is_arithmetic(self) -> bool {
        matches!(
            self,
            BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
        )
    }

    pub fn is_shift(self) -> bool {
        matches!(self, Self::ShiftLeft | Self::ShiftRight)
    }

    /// Choose the policy of an unsuffixed core signature once the exact
    /// operand carriers and absence of other domains have been checked.
    pub fn core_integer_policy(
        self,
        left: numerics::arithmetic::ArithmeticDomain,
        right: numerics::arithmetic::ArithmeticDomain,
    ) -> Option<numerics::arithmetic::ArithmeticDomain> {
        self.scalar_operation()?.selected_policy(left, right)
    }

    pub fn scalar_operation(self) -> Option<numerics::intrinsics::ScalarBinaryOperation> {
        use numerics::intrinsics::ScalarBinaryOperation as Operation;
        Some(match self {
            Self::Add => Operation::Add,
            Self::Subtract => Operation::Subtract,
            Self::Multiply => Operation::Multiply,
            Self::Divide => Operation::Divide,
            Self::Modulo => Operation::Remainder,
            Self::ShiftLeft => Operation::ShiftLeft,
            Self::ShiftRight => Operation::ShiftRight,
            Self::BitwiseAnd => Operation::BitwiseAnd,
            Self::BitwiseOr => Operation::BitwiseOr,
            Self::BitwiseXor => Operation::BitwiseXor,
            Self::Equal => Operation::Equal,
            Self::NotEqual => Operation::NotEqual,
            Self::Less => Operation::Less,
            Self::LessOrEqual => Operation::LessOrEqual,
            Self::Greater => Operation::Greater,
            Self::GreaterOrEqual => Operation::GreaterOrEqual,
            Self::And | Self::Or | Self::CaseMembership => return None,
        })
    }

    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
        )
    }

    pub fn evaluate_comparison<T: Ord>(self, left: &T, right: &T) -> Option<bool> {
        Some(match self {
            BinaryOperator::Equal => left == right,
            BinaryOperator::NotEqual => left != right,
            BinaryOperator::Less => left < right,
            BinaryOperator::LessOrEqual => left <= right,
            BinaryOperator::Greater => left > right,
            BinaryOperator::GreaterOrEqual => left >= right,
            _ => return None,
        })
    }

    pub fn mirrored(self) -> BinaryOperator {
        match self {
            BinaryOperator::Less => BinaryOperator::Greater,
            BinaryOperator::LessOrEqual => BinaryOperator::GreaterOrEqual,
            BinaryOperator::Greater => BinaryOperator::Less,
            BinaryOperator::GreaterOrEqual => BinaryOperator::LessOrEqual,
            other => other,
        }
    }

    pub fn complement(self) -> Option<BinaryOperator> {
        match self {
            BinaryOperator::Equal => Some(BinaryOperator::NotEqual),
            BinaryOperator::NotEqual => Some(BinaryOperator::Equal),
            BinaryOperator::Less => Some(BinaryOperator::GreaterOrEqual),
            BinaryOperator::LessOrEqual => Some(BinaryOperator::Greater),
            BinaryOperator::Greater => Some(BinaryOperator::LessOrEqual),
            BinaryOperator::GreaterOrEqual => Some(BinaryOperator::Less),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum UnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchExpression {
    pub subjects: HandleSpan<Handle<CompletedValueCapture>>,
    pub arms: HandleSpan<TableMatchArm>,
}

/// A block-valued dispatch arm: its statements run in order in the
/// block's own scope, then `tail` supplies the arm's value, whose type is
/// the block's. A block without a tail has the Unit value. The statements
/// are ordinary typed body statements in the body statement table.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableBlockExpression {
    pub statements: HandleSpan<crate::source_state::statement::StatementNode>,
    pub tail: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CompletedValueCapture {
    pub subject: ExpressionHandle,
    pub owner: ValueCaptureOwner,
    pub definition: ExpressionHandle,
    pub value_anchor: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum ValueCaptureOwner {
    #[default]
    Match,
    ExpressionArgument {
        call: ExpressionHandle,
        position: u32,
    },
    StatementArgument {
        call: crate::source_state::statement::StatementHandle,
        position: u32,
    },
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableSavedSubject {
    pub component: language_core::PatternComponent,
    pub capture: Handle<CompletedValueCapture>,
    pub pattern_head: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchArm {
    pub patterns: HandleSpan<MatchPattern>,
    pub guard: ExpressionHandle,
    pub value: ExpressionHandle,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
/// A component tests one captured subject. The row owns its guard.
pub enum MatchPattern {
    Value(ExpressionHandle),
    Destructure(TableDestructurePattern),
    #[default]
    Wildcard,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableDestructurePattern {
    pub application_type: crate::source_state::types::TypeReferenceHandle,
    pub head: ExpressionHandle,
    pub fields: HandleSpan<TableMatchField>,
    pub has_rest: bool,
    pub guard: ExpressionHandle,
    pub condition: ExpressionHandle,
    pub proof_selectors: HandleSpan<crate::source_state::statement::OutcomeProofSelector>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchField {
    pub component: language_core::PatternComponent,
    pub member: Identifier,
    pub field_symbol: SymbolHandle,
    pub action: MatchFieldAction,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum MatchFieldAction {
    Bind(Identifier),
    Equal(ExpressionHandle),
    #[default]
    Waive,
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

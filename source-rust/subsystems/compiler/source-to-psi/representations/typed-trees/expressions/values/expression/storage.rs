//! Storage allocation, match-capture tables, static-member entries, and
//! static-machine application bindings on `ExpressionTable`.

use super::*;
use crate::source_state::static_applications::StaticMachineBindingValue;

/// Validate the whole source span before appending. Handles stay valid when
/// reserving starts a new page or moves the current page's storage.
fn snapshot_span<Row: Default + Clone>(
    arena: &mut Arena<Row>,
    source: HandleSpan<Row>,
    mut detach_members: impl FnMut(&mut Row),
) -> HandleSpan<Row> {
    let mut snapshot = HandleSpan::empty();
    if source.is_empty() {
        return snapshot;
    }
    let count = arena.span_or_empty(source).len();
    arena.reserve(count);
    for handle in source.handles() {
        let mut row = arena.get(handle).clone();
        detach_members(&mut row);
        snapshot.push_contiguous(arena.append(row));
    }
    snapshot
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
            resolved_domain_casts: Arena::default(),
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

    pub fn reserve(&mut self, capacity: ExpressionTableCapacity) {
        self.expressions.reserve(capacity.expressions);
        self.expression_roots.reserve(capacity.expressions);
        self.authored_selection_occurrence_ids
            .reserve(capacity.authored_selection_occurrences);
        self.expression_handles.reserve(capacity.expression_handles);
        self.name_path_members.reserve(capacity.name_path_members);
        self.name_path_member_symbols
            .reserve(capacity.name_path_member_symbols);
        self.struct_fields.reserve(capacity.struct_fields);
        self.match_arms.reserve(capacity.match_arms);
        self.match_fields.reserve(capacity.match_fields);
        self.completed_values.reserve(capacity.completed_values);
        self.match_proof_selectors
            .reserve(capacity.match_proof_selectors);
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
        self.resolved_domain_casts.retire_all_retain_capacity();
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

    /// Consume the selected operands once. An explicit application records
    /// its lifetime declaration even when it supplies only type arguments.
    /// A mismatched lifetime list publishes neither operands nor a new row.
    pub fn retain_cleanup_application(
        &mut self,
        owner: SymbolHandle,
        selected: StaticMachineArgument,
        lifetime_parameters: impl ExactSizeIterator<Item = Identifier>,
    ) -> StaticMachineApplicationHandle {
        let supplied = selected
            .application
            .as_ref()
            .map_or(0, |authored| authored.lifetime_arguments.len());
        if supplied != lifetime_parameters.len() {
            return StaticMachineApplicationHandle::invalid();
        }
        let mut application = StaticMachineApplication {
            registration_operation: selected.symbol,
            target: selected.path.into_vec().pop().unwrap_or_default(),
            lexical_owner: owner,
            binding_declaration: selected.symbol,
            ..Default::default()
        };
        if let Some(authored) = selected.application {
            application.lifetime_binding_declaration = selected.symbol;
            if !authored.arguments.is_empty() {
                application.arguments = self
                    .static_machine_arguments
                    .insert_many(authored.arguments);
            }
            if !authored.lifetime_arguments.is_empty() {
                let bindings = lifetime_parameters.zip(authored.lifetime_arguments).map(
                    |(parameter, argument)| StaticMachineLifetimeBinding {
                        parameter,
                        argument,
                    },
                );
                application.lifetime_bindings =
                    self.static_machine_lifetime_bindings.insert_many(bindings);
            }
        }
        self.static_machine_applications.insert(application)
    }

    /// Retain the substituted arguments and the original declaration selections.
    /// Lifetime bindings can be overwritten in place, so each application
    /// needs its own span even when no lifetime was substituted.
    pub fn retain_applied_static_machine_application(
        &mut self,
        original: StaticMachineApplicationHandle,
        lexical_owner: SymbolHandle,
        arguments: impl IntoIterator<Item = StaticMachineArgument>,
    ) -> StaticMachineApplicationHandle {
        let source = self.static_machine_applications.get(original);
        let lifetime_bindings = snapshot_span(
            &mut self.static_machine_lifetime_bindings,
            source.lifetime_bindings,
            |_| {},
        );
        let applied = StaticMachineApplication {
            registration_operation: source.registration_operation,
            target: source.target.clone(),
            lexical_owner,
            arguments: self.static_machine_arguments.insert_many(arguments),
            binding_declaration: source.binding_declaration,
            lifetime_binding_declaration: source.lifetime_binding_declaration,
            lifetime_bindings,
            ..Default::default()
        };
        self.static_machine_applications.insert(applied)
    }

    /// Fill an inferred argument tuple without losing the application's
    /// retained source selections and supplying scope.
    pub fn set_static_machine_application_arguments(
        &mut self,
        application: StaticMachineApplicationHandle,
        arguments: &[StaticMachineArgument],
    ) {
        let previous = self.static_machine_applications.get(application).arguments;
        if self.static_machine_arguments.span_or_empty(previous) == arguments {
            return;
        }
        if previous.len() == arguments.len() {
            self.static_machine_arguments
                .span_mut_or_empty(previous)
                .clone_from_slice(arguments);
        } else {
            let arguments = self
                .static_machine_arguments
                .insert_many(arguments.iter().cloned());
            self.static_machine_applications
                .get_mut(application)
                .arguments = arguments;
        }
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
        let source = self.static_machine_application(application).bindings;
        snapshot_span(
            &mut self.static_machine_bindings,
            source,
            |binding| match &mut binding.value {
                StaticMachineBindingValue::Machine(argument)
                | StaticMachineBindingValue::Proof(argument)
                | StaticMachineBindingValue::Conformance(argument) => {
                    Self::copy_static_argument_members_in_place(
                        &mut self.static_machine_arguments,
                        None,
                        argument,
                    );
                }
                StaticMachineBindingValue::Type(_)
                | StaticMachineBindingValue::Const(_)
                | StaticMachineBindingValue::RuntimeValue { .. } => {}
            },
        )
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
        let previous = self
            .static_machine_applications
            .get(application)
            .selected_machine_arguments;
        if self.static_machine_arguments.span_or_empty(previous) == selected {
            return;
        }
        if previous.len() == selected.len() {
            self.static_machine_arguments
                .span_mut_or_empty(previous)
                .clone_from_slice(selected);
        } else {
            let selected = self
                .static_machine_arguments
                .insert_many(selected.iter().cloned());
            self.static_machine_applications
                .get_mut(application)
                .selected_machine_arguments = selected;
        }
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
        let entry = self.static_machine_applications.get_mut(application);
        if entry.lifetime_binding_declaration != declaration {
            entry.lifetime_binding_declaration = declaration;
        }
        let previous = entry.lifetime_bindings;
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn cleanup_arity_refusal_keeps_all_operand_arenas_empty() {
        let mut symbols = SymbolTableBuilder::default();
        let owner = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Lease"));
        let release = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("release"));
        let mut table = ExpressionTable::default();
        let applied = StaticSymbolApplication {
            member: Handle::invalid(),
            arguments: Box::from([StaticMachineArgument::default()]),
            lifetime_arguments: Box::from([Identifier::from("storage"), Identifier::from("view")]),
        };
        for application in [None, Some(Box::new(applied))] {
            let selection = StaticMachineArgument {
                symbol: release,
                application,
                ..Default::default()
            };
            let handle = table.retain_cleanup_application(
                owner,
                selection,
                std::iter::once(Identifier::from("source")),
            );
            assert!(!handle.is_valid());
            assert!(table.static_machine_applications.is_empty());
            assert!(table.static_machine_arguments.is_empty());
            assert!(table.static_machine_lifetime_bindings.is_empty());
        }
    }
}

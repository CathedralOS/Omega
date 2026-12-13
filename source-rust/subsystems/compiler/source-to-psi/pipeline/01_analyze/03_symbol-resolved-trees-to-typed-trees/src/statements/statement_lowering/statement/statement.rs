const INLINE_LOCAL_TYPE_LIMIT: usize = 16;

#[inline]
fn local_symbol_hash(symbol: symbols::SymbolHandle) -> usize {
    let arena_wide = symbol.arena_index() as u64;
    let generation_wide = symbol.generation() as u64;
    let mut mixed = arena_wide ^ (generation_wide << 17);
    mixed ^= mixed >> 16;
    let low_bits = mixed & 4_294_967_295u64;
    mixed ^= low_bits << 11;
    mixed ^= mixed >> 19;
    mixed as usize
}

/// Types already produced in this state, without any permission to read or
/// move their values. Later initializers reuse the exact type handles.
#[derive(Default)]
pub(crate) struct LocalTypes {
    pub(crate) owner: symbols::SymbolHandle,
    rows: Vec<(
        symbols::SymbolHandle,
        Option<crate::source_state::types::TypeReferenceHandle>,
    )>,
    slots: Vec<Option<usize>>,
}

impl LocalTypes {
    pub(crate) fn new(
        program: &crate::source_state::TypedTrees,
        state: &crate::source_state::state::State,
        source: &crate::source_resolved::SymbolResolvedTrees,
        statements: &[crate::source_resolved::statement::StatementNode],
    ) -> Result<Self, diagnostics::Diagnostic> {
        use crate::source_resolved::statement::StatementNode;
        let binding = |statement: &StatementNode| match statement {
            StatementNode::LocalData(local) if local.role.has_ordinary_initializer() => {
                Some(local.symbol)
            }
            _ => None,
        };
        // Prepare only this body's binders. A slot exists before its
        // initializer runs, but has no type available until publication.
        let parameters = program.state_parameters(state);
        let mut declared = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            if parameter.symbol.is_valid() {
                declared.push(parameter.symbol);
            }
        }
        let bodies = crate::tables::resolved_statements(source);
        let declarations = &source.tables.declarations;
        for statement in statements {
            if let Some(symbol) = binding(statement) {
                if symbol.is_valid() {
                    declared.push(symbol);
                }
            } else if let StatementNode::Assembly(handle) = statement {
                let graph = declarations.assembly_graphs.get(*handle);
                for block in declarations.assembly_blocks.span_or_empty(graph.blocks) {
                    for instruction in bodies.statements(block.statement_nodes) {
                        if let Some(symbol) = binding(instruction)
                            && symbol.is_valid()
                        {
                            declared.push(symbol);
                        }
                    }
                }
            }
        }
        if declared
            .iter()
            .any(|symbol| !program.symbols.symbols().nodes().is_valid(*symbol))
        {
            return Err(diagnostics::Diagnostic::error(
                "local type information names an unavailable binder",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::LocalTypeBindingInvalid));
        }
        let mut types = Self {
            owner: state.symbol,
            rows: Vec::with_capacity(declared.len()),
            slots: Vec::new(),
        };
        for symbol in declared {
            types.declare_if_absent(symbol);
        }
        for parameter in parameters {
            types.insert(parameter.symbol, parameter.type_reference)?;
        }
        Ok(types)
    }

    fn declare_if_absent(&mut self, symbol: symbols::SymbolHandle) -> bool {
        if self.slots.is_empty() {
            if self.rows.iter().any(|(existing, _)| *existing == symbol) {
                return false;
            }
            self.rows.push((symbol, None));
            if self.rows.len() > INLINE_LOCAL_TYPE_LIMIT {
                self.rehash_slots(64);
            }
            return true;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = local_symbol_hash(symbol) & mask;
        loop {
            match self.slots[slot_index] {
                None => break,
                Some(row_index) => {
                    if self.rows[row_index].0 == symbol {
                        return false;
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
        let row_index = self.rows.len();
        self.rows.push((symbol, None));
        if self.rows.len() * 10 >= self.slots.len() * 7 {
            self.rehash_slots(self.slots.len() * 2);
        } else {
            self.slots[slot_index] = Some(row_index);
        }
        true
    }

    fn rehash_slots(&mut self, new_capacity: usize) {
        let mut next_slots = vec![None; new_capacity];
        let mask = new_capacity - 1;
        for (row_index, (symbol, _)) in self.rows.iter().enumerate() {
            let mut slot_index = local_symbol_hash(*symbol) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(row_index);
        }
        self.slots = next_slots;
    }

    fn insert(
        &mut self,
        symbol: symbols::SymbolHandle,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Result<(), diagnostics::Diagnostic> {
        if !symbol.is_valid() {
            return Ok(());
        }
        let position = self.position(symbol).ok_or_else(|| {
            diagnostics::Diagnostic::error("local type information has no declared binder")
                .with_refusal_kind(diagnostics::TypingRefusalKind::LocalTypeBindingInvalid)
        })?;
        if self.rows[position].1.replace(reference).is_some() {
            return Err(
                diagnostics::Diagnostic::error("local type information repeats a binder")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::LocalTypeBindingInvalid),
            );
        }
        Ok(())
    }

    /// A block's locals are typed in the body that holds the block.
    pub(crate) fn declare_block_locals(
        &mut self,
        statements: &[crate::source_resolved::statement::StatementNode],
    ) -> Result<(), diagnostics::Diagnostic> {
        use crate::source_resolved::statement::StatementNode;
        for statement in statements {
            let StatementNode::LocalData(local) = statement else {
                continue;
            };
            if !local.role.has_ordinary_initializer() || !local.symbol.is_valid() {
                continue;
            }
            if !self.declare_if_absent(local.symbol) {
                return Err(diagnostics::Diagnostic::error(
                    "local type information repeats a block binder",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::LocalTypeBindingInvalid));
            }
        }
        Ok(())
    }

    fn position(&self, symbol: symbols::SymbolHandle) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .rows
                .iter()
                .position(|(existing, _)| *existing == symbol);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = local_symbol_hash(symbol) & mask;
        loop {
            let row_index = self.slots[slot_index]?;
            if self.rows[row_index].0 == symbol {
                return Some(row_index);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn record(
        &mut self,
        statement: &crate::source_state::statement::StatementNode,
    ) -> Result<(), diagnostics::Diagnostic> {
        if let Some(local) = statement.as_local_data()
            && local.role.has_ordinary_initializer()
        {
            // An initializer not yet typed supplies no receiving type.
            // A produced Unit result still has its own valid handle.
            if local.type_reference.is_valid() {
                self.insert(local.symbol, local.type_reference)?;
            }
        }
        Ok(())
    }

    pub(crate) fn get(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<crate::source_state::types::TypeReferenceHandle> {
        self.position(symbol)
            .and_then(|position| self.rows[position].1)
    }
}
pub(crate) mod arguments;
pub(crate) mod calls;
pub(crate) mod root_bindings;
pub(crate) mod transitions;

use crate::contracts::proof_facts::lower_statement_fact;
use crate::expressions::expression::native_code_layout::result_type;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table_mut, type_references};
use crate::types::type_reference::lower_type_reference_handle_from_table;
use diagnostics::{Diagnostic, TypingRefusalKind};
use typed::statement::TableLocalData;

use self::arguments::lower_statement_expression;
use self::calls::lower_call_statement;
use self::transitions::lower_transition_statement;
use crate::expressions::result_types::ExpressionTypes;
pub(crate) mod assembly;

pub(crate) fn lower_statement_into(
    lowerer: &mut Lowerer,
    statement: &resolved::statement::StatementNode,
    closes_run: bool,
    out: &mut Vec<typed::statement::StatementNode>,
) -> Result<(), Diagnostic> {
    if let resolved::statement::StatementNode::LocalData(local) = statement
        && let Some(operation) = crate::expressions::atomic_calls::update_initializer(
            lowerer.source_trees,
            local.initial_value,
        )?
    {
        let zero = lowerer.typed_trees.expression_table.insert(
            typed::expression::ExpressionNode::Integer(numeric_literals::IntegerLiteral::zero()),
        );
        let binding = lower_local(lowerer, local, Some(zero))?;
        let assignment = operation.assignment(lowerer, &binding, local.initial_value)?;
        let binding = typed::statement::StatementNode::LocalData(binding);
        lowerer.local_types.record(&binding)?;
        out.push(binding);
        out.push(assignment);
        return Ok(());
    }
    if let resolved::statement::StatementNode::Assembly(handle) = statement {
        assembly::lower_into(lowerer, *handle, out)
    } else {
        let pending = lowerer.pending_blocks.len();
        let statement = lower_statement_node(lowerer, statement, closes_run)?;
        lowerer.local_types.record(&statement)?;
        complete_blocks(lowerer, pending)?;
        out.push(statement);
        Ok(())
    }
}

/// Type the statements of each block the last statement's expressions
/// produced, beyond `first`, in order. A block's locals join the body's
/// local types; resolution already confined their names to the block.
fn complete_blocks(lowerer: &mut Lowerer, first: usize) -> Result<(), Diagnostic> {
    while lowerer.pending_blocks.len() > first {
        let block = lowerer.pending_blocks.remove(first);
        let statements =
            crate::tables::resolved_statements(lowerer.source_trees).statements(block.statements);
        lowerer.local_types.declare_block_locals(statements)?;
        let outer = std::mem::replace(&mut lowerer.block_captures, block.captures);
        let mut lowered = Vec::with_capacity(statements.len());
        let completed = (|| {
            for statement in statements {
                lower_statement_into(lowerer, statement, true, &mut lowered)?;
            }
            Ok::<_, Diagnostic>(())
        })();
        lowerer.block_captures = outer;
        completed?;
        let span =
            crate::tables::statement_table_mut(&mut lowerer.typed_trees).insert_statements(lowered);
        let typed::expression::ExpressionNode::Block(node) = lowerer
            .typed_trees
            .expression_table
            .expression_mut(block.block)
        else {
            return Err(Diagnostic::error("a typed block value lost its node")
                .with_refusal_kind(TypingRefusalKind::BlockValuePositionInvalid));
        };
        node.statements = span;
    }
    Ok(())
}

fn lower_local(
    lowerer: &mut Lowerer,
    local_data: &resolved::statement::TableLocalData,
    observed_result_slot: Option<typed::expression::ExpressionHandle>,
) -> Result<TableLocalData, Diagnostic> {
    let role = if observed_result_slot.is_some() {
        language_core::LocalBindingRole::AtomicObservedResult
    } else {
        local_data.role
    };
    let declared_is_unit = matches!(
        type_references(lowerer.source_trees).type_reference(local_data.type_reference),
        resolved::types::TypeReferenceNode::Unit
    );
    let type_reference = if declared_is_unit
        && local_data.initial_value.is_valid()
        && local_data.type_is_inferred
        && role.has_ordinary_initializer()
    {
        ExpressionTypes::in_state(lowerer)
            .infer(local_data.initial_value)?
            .unwrap_or_else(typed::types::TypeReferenceHandle::invalid)
    } else {
        lower_type_reference_handle_from_table(lowerer, local_data.type_reference)?
    };
    let expressions = crate::tables::resolved_expressions(lowerer.source_trees);
    let written = expressions.match_fields(local_data.pattern_fields);
    let placed = if role == language_core::LocalBindingRole::RecordPattern {
        if local_data.type_is_inferred {
            let record = ExpressionTypes::in_state(lowerer).record(local_data.initial_value)?;
            crate::patterns::data_patterns::field_rows(
                expressions,
                local_data.initial_value,
                written,
                record,
            )?
        } else {
            match crate::patterns::data_patterns::check_head(
                lowerer.source_trees,
                expressions,
                local_data.initial_value,
                type_references(lowerer.source_trees).type_reference(local_data.type_reference),
            )? {
                crate::patterns::data_patterns::PatternHead::Record(record) => {
                    crate::patterns::data_patterns::field_rows(
                        expressions,
                        local_data.initial_value,
                        written,
                        Ok(record),
                    )?
                }
                crate::patterns::data_patterns::PatternHead::Case(case) => {
                    let variant_name = case.variant.name.clone();
                    let placed = crate::patterns::data_patterns::case_field_rows(
                        expressions,
                        local_data.initial_value,
                        written,
                        &case,
                    )?;
                    for row in &placed.fields {
                        if matches!(row.action, resolved::expression::MatchFieldAction::Bind(_)) {
                            lowerer
                                .pending_case_pattern_fields
                                .push_back((row.field.symbol, variant_name.clone()));
                        }
                    }
                    Some(placed)
                }
            }
        }
    } else {
        None
    };
    let pending_case_field = if role == language_core::LocalBindingRole::Value
        && observed_result_slot.is_none()
        && local_data.initial_value.is_valid()
        && !lowerer.pending_case_pattern_fields.is_empty()
        && matches!(
            expressions.expression(local_data.initial_value),
            resolved::expression::ExpressionNode::Member(member) if member.position.is_none()
        ) {
        lowerer.pending_case_pattern_fields.pop_front()
    } else {
        None
    };
    let pattern_subject = placed
        .as_ref()
        .map_or_else(symbols::SymbolHandle::invalid, |placed| placed.record);
    let pattern_fields = if placed.is_none() && written.is_empty() {
        arena::HandleSpan::empty()
    } else {
        use resolved::expression::MatchFieldAction as Authored;
        use typed::expression::{MatchFieldAction, TableMatchField};
        let action = |action: &Authored| match action {
            Authored::Bind(binding) => {
                MatchFieldAction::Bind(crate::lowerer::name::lower_name(binding))
            }
            Authored::Waive | Authored::Equal(_) => MatchFieldAction::Waive,
        };
        let roster = match placed {
            Some(placed) => placed
                .fields
                .iter()
                .map(|row| TableMatchField {
                    component: language_core::PatternComponent::Fields,
                    member: crate::lowerer::name::lower_name(&row.field.name),
                    field_symbol: row.field.symbol,
                    action: action(&row.action),
                })
                .collect::<Vec<_>>(),
            None => written
                .iter()
                .map(|field| TableMatchField {
                    component: field.component,
                    member: crate::lowerer::name::lower_name(&field.member),
                    field_symbol: field.field_symbol,
                    action: action(&field.action),
                })
                .collect::<Vec<_>>(),
        };
        crate::tables::expression_table_mut(&mut lowerer.typed_trees).insert_match_fields(roster)
    };
    let initial_value = match observed_result_slot {
        Some(value) => value,
        None => {
            let value = local_data
                .initial_value
                .is_valid()
                .then(|| lower_statement_expression(lowerer, local_data.initial_value))
                .transpose()?
                .unwrap_or_else(typed::expression::ExpressionHandle::invalid);
            if let Some((field_symbol, variant_name)) = pending_case_field
                && value.is_valid()
                && let typed::expression::ExpressionNode::Member(member) =
                    lowerer.typed_trees.expression_table.expression_mut(value)
            {
                member.selection = typed::expression::MemberSelection::Field(field_symbol);
                member.case_variant = Some(crate::lowerer::name::lower_name(&variant_name));
                crate::expressions::expression::table::member_binding::finalize_authored_member_selection(
                    &mut lowerer.typed_trees,
                    value,
                )?;
            }
            value
        }
    };
    Ok(TableLocalData {
        pattern_fields,
        pattern_subject,
        role,
        symbol: local_data.symbol,
        name: crate::lowerer::name::lower_name(&local_data.name),
        type_reference,
        initial_value,
        is_mutable: local_data.is_mutable,
        type_is_inferred: local_data.type_is_inferred,
        is_operand_capture: local_data.is_operand_capture,
        relevance: local_data.relevance,
        reflected_query_origin: None,
    })
}

fn lower_statement_node(
    lowerer: &mut Lowerer,
    statement: &resolved::statement::StatementNode,
    closes_run: bool,
) -> Result<typed::statement::StatementNode, Diagnostic> {
    if let resolved::statement::StatementNode::Call(call) = statement
        && let Some(assignment) = crate::expressions::atomic_calls::store(lowerer, call)?
    {
        return Ok(assignment);
    }
    match statement {
        resolved::statement::StatementNode::Assembly(_) => Err(Diagnostic::error(
            "internal compiler error: inline assembly typed without its enclosing statement context",
        )
        .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid)),
        resolved::statement::StatementNode::RootBinding(binding) => {
            root_bindings::lower(lowerer, binding)
        }
        resolved::statement::StatementNode::AssemblyFact(fact) => Ok(
            typed::statement::StatementNode::AssemblyFact(typed::statement::TableAssemblyFact {
                kind: match fact.kind {
                    resolved::statement::AssemblyFactKind::Requires => {
                        typed::statement::AssemblyFactKind::Requires
                    }
                    resolved::statement::AssemblyFactKind::Ensures => {
                        typed::statement::AssemblyFactKind::Ensures
                    }
                },
                fact: lower_statement_fact(lowerer, fact.expression)?,
            }),
        ),
        resolved::statement::StatementNode::Assignment(assignment) => Ok(
            typed::statement::StatementNode::Assignment(typed::statement::TableAssignment {
                target: lower_statement_expression(lowerer, assignment.target)?,
                value: lower_statement_expression(lowerer, assignment.value)?,
            }),
        ),
        resolved::statement::StatementNode::Call(call)
            if call.receiver.is_empty()
                && lowerer
                    .source_trees
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                    == Some(symbols::BuiltinFunction::CodeLayout)
                && !crate::expressions::runtime_callables::callee_is_value(
                    Some(lowerer.source_trees),
                    &lowerer.source_trees.tables.bodies.expressions,
                    call.callee,
                ) =>
        {
            let mut request = crate::expressions::expression::native_code_layout::lower_request(
                Some(lowerer.source_trees),
                &mut lowerer.typed_trees,
                lowerer.type_reference_exposure,
                &call.machine_arguments,
                call.arguments.len(),
                call.evidence_arguments.len(),
            )?;
            request.discards_result = true;
            let result = result_type(Some(lowerer.source_trees), &mut lowerer.typed_trees)?;
            let discards_result = request.discards_result;
            let expression = lowerer.typed_trees.expression_table.insert(
                typed::expression::ExpressionNode::Call(Box::new(
                    typed::expression::TableCallExpression {
                        authored_operator: None,
                        runtime_call: None,
                        authored_call_selection: call.authored_call_selection,
                        authored_call_binding: None,
                        authored_machine_application: Default::default(),
                        exact_coercion_target: Default::default(),
                        requirement_application: Default::default(),
                        receiver: Default::default(),
                        target_symbol: call.target_symbol,
                        static_machine_parameter: Default::default(),
                        callback_result_relation: Default::default(),
                        target: crate::lowerer::name::lower_name(&call.target),
                        static_requirement_dispatch: None,
                        machine_arguments: Box::default(),
                        quotient_operation: None,
                        private_layout_operation: None,
                        installed_interrupt_operation: None,
                        layout_query: None,
                        native_code_layout: Some(Box::new(request)),
                        build_selection: Default::default(),
                        arguments: Default::default(),
                        evidence_arguments: Box::default(),
                        operational_acknowledgement: call.operational_acknowledgement,
                    },
                )),
            );
            expression_table_mut(&mut lowerer.typed_trees)
                .set_constructed_value_type_reference(expression, result);
            expression_table_mut(&mut lowerer.typed_trees)
                .set_source_span(expression, call.target.source_span());
            Ok(typed::statement::StatementNode::Evaluate {
                expression,
                discards_result,
            })
        }
        resolved::statement::StatementNode::Call(call) => lower_call_statement(lowerer, call),
        resolved::statement::StatementNode::ProofOutputBindingStatement(_) => {
            unreachable!("evidence packages are classified out before runtime statement lowering")
        }
        resolved::statement::StatementNode::Evaluate {
            expression,
            discards_result,
        } => Ok(typed::statement::StatementNode::Evaluate {
            expression: lower_statement_expression(lowerer, *expression)?,
            discards_result: *discards_result,
        }),
        resolved::statement::StatementNode::Expression(expression) => {
            Ok(typed::statement::StatementNode::Expression(
                lower_statement_expression(lowerer, *expression)?,
            ))
        }
        resolved::statement::StatementNode::LocalData(local) => {
            lower_local(lowerer, local, None).map(typed::statement::StatementNode::LocalData)
        }
        resolved::statement::StatementNode::Transition(transition) => {
            Ok(typed::statement::StatementNode::Transition(
                lower_transition_statement(lowerer, transition, closes_run)?,
            ))
        }
    }
}

#[cfg(test)]
mod local_types_tests {
    use super::LocalTypes;
    use crate::source_state::types::TypeReferenceHandle;
    use symbols::SymbolHandle;

    #[test]
    fn local_types_handles_inline_spill_growth_and_single_publication() {
        let mut locals = LocalTypes::default();
        for arena_index in (1u32..=80).rev() {
            let symbol = SymbolHandle::from_parts(arena_index, 1);
            assert!(symbol.is_valid());
            assert!(locals.declare_if_absent(symbol));
            assert!(!locals.declare_if_absent(symbol));
            assert_eq!(locals.get(symbol), None);
        }
        assert!(locals.slots.len() >= 128);

        for arena_index in 1u32..=80 {
            let symbol = SymbolHandle::from_parts(arena_index, 1);
            let type_ref = TypeReferenceHandle::from_parts(arena_index + 500, 1);
            locals.insert(symbol, type_ref).expect("first publication");
            assert_eq!(locals.get(symbol), Some(type_ref));
            assert!(locals.insert(symbol, type_ref).is_err());
        }

        // Undeclared symbol and generation-distinct symbol are rejected on publish.
        let undeclared = SymbolHandle::from_parts(5, 2);
        assert_eq!(locals.get(undeclared), None);
        assert!(
            locals
                .insert(undeclared, TypeReferenceHandle::from_parts(999, 1))
                .is_err()
        );
        assert!(locals.declare_if_absent(undeclared));
        let gen2_ref = TypeReferenceHandle::from_parts(999, 1);
        locals
            .insert(undeclared, gen2_ref)
            .expect("publish generation 2");
        assert_eq!(locals.get(undeclared), Some(gen2_ref));
        assert_eq!(
            locals.get(SymbolHandle::from_parts(5, 1)),
            Some(TypeReferenceHandle::from_parts(505, 1))
        );
    }
}

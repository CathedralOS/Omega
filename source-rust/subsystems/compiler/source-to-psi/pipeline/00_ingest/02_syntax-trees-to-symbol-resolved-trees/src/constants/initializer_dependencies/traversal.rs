//! Walk constant-initializer expressions, contracts, calls, and reached machine
//! bodies to gather exact source-span dependencies.

use super::{AuthoredCallDependency, Collector, span_key, sym_key};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionKind, AuthoredDeclarationSelectionTarget,
    ResolvedAuthoredCallBinding,
};
use crate::selections::call_identity::{call_declaration_source, selected_declaration_source};
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_resolved::signature::SignatureContract;
use crate::source_resolved::{
    expression::{ExpressionHandle, ExpressionNode},
    machine::MachineBodyStatus,
};
use crate::tables::body_expressions;
use crate::tables::resolved_declarations;
use language_core::data_layout_queries::is_data_layout_query_spelling;
use source_text::SourceSpan;
use std::iter::once;
use symbols::{SymbolHandle, SymbolKind};

impl<'program, 'selection> Collector<'program, 'selection> {
    pub(super) fn collect(&mut self) -> Result<(), String> {
        while !self.expressions.is_empty() || !self.machines.is_empty() || !self.types.is_empty() {
            if let Some(work) = self.expressions.pop() {
                self.lexical_owner = work.lexical_owner;
                let expression = work.value;
                let initializer = !self.initializer_expressions.is_empty()
                    && self.initializer_expressions.contains(&work);
                let newly_visited = self.visited_expressions.insert(work);
                let newly_visited_initializer =
                    initializer && self.visited_initializer_expressions.insert(work);
                if !newly_visited && !newly_visited_initializer {
                    continue;
                }
                self.expression(expression, initializer)?;
            } else if let Some(machine) = self.machines.pop() {
                if !self.visited_machines.insert(machine) {
                    continue;
                }
                self.machine(machine)?;
            } else if let Some(work) = self.types.pop() {
                self.lexical_owner = work.lexical_owner;
                self.type_reference(work.value)?;
            }
        }
        Ok(())
    }

    pub(super) fn call(
        &mut self,
        target: SymbolHandle,
        reference: SourceSpan,
    ) -> Result<(), String> {
        let symbol = self.program.symbols.get(target);
        let trait_requirement =
            symbol.kind == SymbolKind::State && self.is_trait_requirement(symbol.parent, target);
        if trait_requirement {
            self.visited_traits.insert(symbol.parent);
            self.dependencies.pending_target_observation = true;
            return self.record_logical_call(target, reference);
        }
        let bound_requirement = symbol.kind == SymbolKind::State
            && symbol.parent.is_valid()
            && self.program.symbols.get(symbol.parent).kind == SymbolKind::ConformanceParameter;
        if matches!(
            symbol.kind,
            SymbolKind::Operator | SymbolKind::MachineParameter
        ) || bound_requirement
        {
            return self.record_logical_call(target, reference);
        }
        let machine = match symbol.kind {
            SymbolKind::Machine => target,
            SymbolKind::MathematicalDefinition | SymbolKind::Proposition
                if self.deferred_machines.is_some() =>
            {
                return self.type_declaration(target);
            }
            SymbolKind::State
                if self.program.symbols.get(symbol.parent).kind == SymbolKind::Machine =>
            {
                symbol.parent
            }
            _ if self.deferred_machines.is_some() => return Ok(()),
            _ => {
                return Err(format!(
                    "internal compiler error: constant initializer call did not resolve to a machine declaration (selected {:?} at {reference:?})",
                    symbol.kind,
                ));
            }
        };
        let declaration = call_declaration_source(self.program, target)?;
        if self.deferred_machines.is_none() {
            let selection = (reference, declaration);
            if self
                .seen_calls
                .insert((span_key(reference), span_key(declaration)))
            {
                self.dependencies.calls.push(selection);
            }
            let target = if symbol.kind == SymbolKind::Machine {
                let owner = self.lookup_machine(
                    machine,
                    "constant callable selection lost its machine",
                    "constant callable selection has ambiguous machine identity",
                )?;
                let states = self.program.machine_state_handles(owner.states);
                if states.len() != owner.states.len() {
                    return Err("constant callable selection has stale machine states".into());
                }
                let entry = states
                    .first()
                    .ok_or("constant callable selection has no entry state")?;
                self.program.machine_state(*entry).symbol
            } else {
                target
            };
            let dependency = AuthoredCallDependency {
                reference,
                declaration,
                target,
            };
            if self.seen_call_targets.insert((
                span_key(reference),
                span_key(declaration),
                sym_key(target),
            )) {
                self.dependencies.call_targets.push(dependency);
            }
        }
        if self.follow_dependencies {
            self.machines.push(machine);
        }
        Ok(())
    }

    fn record_logical_call(
        &mut self,
        target: SymbolHandle,
        reference: SourceSpan,
    ) -> Result<(), String> {
        let declaration = selected_declaration_source(self.program, target)?;
        if self.deferred_machines.is_none() {
            let selection = (reference, declaration);
            if self
                .seen_calls
                .insert((span_key(reference), span_key(declaration)))
            {
                self.dependencies.calls.push(selection);
            }
            let dependency = AuthoredCallDependency {
                reference,
                declaration,
                target,
            };
            if self.seen_call_targets.insert((
                span_key(reference),
                span_key(declaration),
                sym_key(target),
            )) {
                self.dependencies.call_targets.push(dependency);
            }
        }
        Ok(())
    }

    fn call_dependency(
        &mut self,
        site: crate::selections::body_calls::CallSite<'_>,
        target_span: SourceSpan,
        occurrences: impl Iterator<
            Item = source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        >,
        static_arguments: &[StaticMachineArgument],
    ) -> Result<(), String> {
        let receiver_symbol = site.receiver_symbol;
        let target_symbol = site.target_symbol;
        let target_name = site.member.as_str();
        if let Some(binding) = self
            .body_call_routing
            .named_binding(&site, static_arguments)?
        {
            return self.realized_call_dependency(binding, target_span);
        }
        if let Some(binding) = self.body_call_routing.binding(self.lexical_owner, &site)? {
            return self.realized_call_dependency(binding, target_span);
        }
        if !target_symbol.is_valid() {
            if let Some(selections) = self.selections {
                // The same occurrence survives typing. Its selected declaration can be a
                // machine or its entry state; call() follows the owning authored body.
                for selection in occurrences.filter_map(|id| selections.get(id)) {
                    if selection.kind() == AuthoredDeclarationSelectionKind::Call
                        && let Some(chosen) = selection.target().as_resolved()
                    {
                        self.call(chosen.selected_symbol(), target_span)?;
                    }
                }
                return Ok(());
            }
            let symbols = &self.program.symbols;
            let candidates = if symbols.get(receiver_symbol).kind == SymbolKind::Module {
                symbols
                    .child_handles(receiver_symbol)
                    .into_iter()
                    .flatten()
                    .filter(|candidate| {
                        symbols.get(*candidate).kind == SymbolKind::Machine
                            && symbols.name(*candidate) == target_name
                    })
                    .collect::<Vec<_>>()
            } else if !receiver_symbol.is_valid() {
                symbols.top_level_candidates_from_source(
                    target_name,
                    &[SymbolKind::Machine],
                    target_span,
                )
            } else {
                Vec::new()
            };
            if !candidates.is_empty() {
                if self.deferred_machines.is_some() {
                    if self.follow_dependencies {
                        self.available_machines.extend_unique(candidates);
                    }
                    return Ok(());
                }
                let declarations = candidates
                    .iter()
                    .map(|candidate| call_declaration_source(self.program, *candidate))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(selected_calls) = self.selected_calls {
                    let mut choices = selected_calls
                        .iter()
                        .filter(|(reference, _)| *reference == target_span);
                    if let Some((_, declaration)) = choices.next() {
                        if choices.next().is_some() {
                            return Err(
                                "constant overload has no unique typed source selection".into()
                            );
                        }
                        let mut selected = candidates.iter().zip(&declarations).filter_map(
                            |(candidate, source)| (source == declaration).then_some(*candidate),
                        );
                        let Some(chosen) = selected.next() else {
                            return Err(
                                "constant overload selection is outside its exact scoped family"
                                    .into(),
                            );
                        };
                        if selected.next().is_some() {
                            return Err(
                                "constant overload selection is outside its exact scoped family"
                                    .into(),
                            );
                        }
                        return self.call(chosen, target_span);
                    }
                }
                self.available_machines.extend_unique(candidates);
                let pending_key = (
                    span_key(target_span),
                    declarations.iter().copied().map(span_key).collect(),
                );
                if self.seen_pending_calls.insert(pending_key) {
                    self.dependencies
                        .pending_calls
                        .push((target_span, declarations));
                }
                return Ok(());
            }
        }
        self.call(target_symbol, target_span)
    }

    fn realized_call_dependency(
        &mut self,
        binding: ResolvedAuthoredCallBinding,
        reference: SourceSpan,
    ) -> Result<(), String> {
        if binding.original == binding.selected {
            return self.call(binding.original, reference);
        }
        self.record_logical_call(binding.original, reference)?;
        if self.follow_dependencies {
            self.machines
                .push(self.program.symbols.get(binding.selected).parent);
        }
        Ok(())
    }

    pub(super) fn expression(
        &mut self,
        expression: ExpressionHandle,
        initializer: bool,
    ) -> Result<(), String> {
        let child_frontier = self.expressions.len();
        self.expression_dependencies(expression, initializer)?;
        if initializer && self.expressions.len() > child_frontier {
            let table = body_expressions(self.program);
            let lexical_owner = self.lexical_owner;
            let added = &self.expressions[child_frontier..];
            let initializer_expressions = &mut self.initializer_expressions;
            if added.len() <= super::INLINE_SYMBOL_SET_LIMIT {
                table.visit_children(table.expression(expression), |child| {
                    let work = super::DependencyWork {
                        value: child,
                        lexical_owner,
                    };
                    if added.contains(&work) {
                        initializer_expressions.insert(work);
                    }
                });
            } else {
                let added_set: super::WorkSet<ExpressionNode> = added.iter().copied().collect();
                table.visit_children(table.expression(expression), |child| {
                    let work = super::DependencyWork {
                        value: child,
                        lexical_owner,
                    };
                    if added_set.contains(&work) {
                        initializer_expressions.insert(work);
                    }
                });
            }
        }
        Ok(())
    }

    fn expression_dependencies(
        &mut self,
        expression: ExpressionHandle,
        initializer: bool,
    ) -> Result<(), String> {
        let program = self.program;
        let table = &program.tables.bodies.expressions;
        if !table.expression_is_valid(expression) {
            return Err("constant initializer dependency has a stale expression".to_owned());
        }
        let authored = table.materialization_source(expression);
        if authored.is_valid() {
            self.queue_expression(authored);
            if initializer {
                self.initializer_expressions
                    .insert(self.expression_work(authored));
            }
        }
        if initializer
            && matches!(
                table.expression(expression),
                ExpressionNode::Binary(_) | ExpressionNode::Unary(_)
            )
        {
            let reference = table.source_span(expression);
            if self.seen_initializer_operators.insert(span_key(reference)) {
                self.dependencies.initializer_operators.push(reference);
            }
        }
        let (direct_constant, terminal_segment) = match table.expression(expression) {
            ExpressionNode::Name(path) => (
                super::super::selected_expression_constant(program, expression),
                table
                    .name_path_members(path.members)
                    .last()
                    .map(|member| member.source_span()),
            ),
            _ => (None, None),
        };
        for occurrence in table.authored_selection_occurrences(expression) {
            let selection = self
                .program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or("constant initializer lost its declaration selection")?;
            // Typing binds the resolved token's occurrence to its ordinary machine.
            if selection.kind() == AuthoredDeclarationSelectionKind::Operator {
                let target = self
                    .selections
                    .and_then(|rows| rows.get(occurrence))
                    .map(|row| row.target());
                if let Some(AuthoredDeclarationSelectionTarget::Resolved(selected)) = target {
                    self.call(selected.selected_symbol(), selection.source_span())?;
                }
                continue;
            }
            let AuthoredDeclarationSelectionTarget::Resolved(selected) = selection.target() else {
                continue;
            };
            if self.program.symbols.get(selected.selected_symbol()).kind != SymbolKind::Const {
                continue;
            }
            let reference = direct_constant
                .filter(|(_, selected_symbol)| {
                    *selected_symbol == selected.selected_symbol()
                        && terminal_segment == Some(selection.source_span())
                })
                .map_or(selection.source_span(), |(reference, _)| reference);
            self.constant(selected.selected_symbol(), reference)?;
        }
        match table.expression(expression) {
            ExpressionNode::Call(call) => {
                self.static_arguments(&call.machine_arguments)?;
                let builtin = program
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol);
                let native_query = builtin == Some(symbols::BuiltinFunction::CodeLayout)
                    && !call.receiver.is_valid();
                if native_query && self.deferred_machines.is_none() {
                    return Err("late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation".to_owned());
                }
                let address_query = builtin == Some(symbols::BuiltinFunction::AddressOf)
                    && !call.receiver.is_valid();
                if address_query && self.deferred_machines.is_none() {
                    return Err(
                        "address exposure cannot determine a portable compile-time constant"
                            .to_owned(),
                    );
                }
                let layout_query = is_data_layout_query_spelling(
                    call.target.as_str(),
                    call.target_symbol.is_valid(),
                    call.receiver.is_valid(),
                );
                self.dependencies.pending_target_observation |= layout_query;
                let arguments = table.expression_handles(call.arguments);
                if !native_query && !address_query && !layout_query {
                    let receiver_symbol = table
                        .name_path_node(call.receiver)
                        .map_or_else(SymbolHandle::invalid, |path| path.symbol);
                    self.call_dependency(
                        crate::selections::body_calls::CallSite {
                            receiver_symbol,
                            target_symbol: call.target_symbol,
                            member: &call.target,
                            requirement_application: call.requirement_application,
                            local_receiver: !call.receiver.is_valid(),
                            argument_count: arguments.len(),
                        },
                        call.target.source_span(),
                        table.authored_selection_occurrences(expression),
                        &call.machine_arguments,
                    )?;
                }
                if call.receiver.is_valid() {
                    self.queue_expression(call.receiver);
                }
                if arguments.len() != call.arguments.len() {
                    return Err("constant call arguments have a stale span".to_owned());
                }
                self.queue_expressions(arguments.iter().rev().copied());
            }
            ExpressionNode::Binary(binary) => self.queue_expressions([binary.right, binary.left]),
            ExpressionNode::Unary(unary) => self.queue_expression(unary.operand),
            ExpressionNode::Cast(cast) => {
                self.type_child(cast.target_type)?;
                self.type_arguments(cast.semantic_domain_arguments)?;
                self.queue_expression(cast.value);
            }
            ExpressionNode::Member(member) => self.queue_expression(member.receiver),
            ExpressionNode::Borrow(borrow) => self.queue_expression(borrow.target),
            ExpressionNode::Indexed(indexed) => {
                self.queue_expressions([indexed.index, indexed.collection])
            }
            ExpressionNode::Membership(membership) => {
                self.type_arguments(membership.domain_arguments)?;
                self.queue_expression(membership.value);
            }
            ExpressionNode::Atomic(atomic) => self.queue_expressions([atomic.result, atomic.value]),
            ExpressionNode::Range(range) => self.queue_expressions(
                [range.end, range.start]
                    .into_iter()
                    .filter(|handle| handle.is_valid()),
            ),
            ExpressionNode::ArrayLiteral(elements) => {
                let values = table.expression_handles(*elements);
                if values.len() != elements.len() {
                    return Err("constant array dependency has a stale span".to_owned());
                }
                self.queue_expressions(values.iter().rev().copied());
            }
            ExpressionNode::RequirementBinding(binding) => {
                self.queue_expression(binding.machine);
            }
            ExpressionNode::StructLiteral(literal) => {
                self.type_declaration(literal.type_symbol)?;
                let fields = table.struct_fields(literal.fields);
                if fields.len() != literal.fields.len() {
                    return Err("constant constructor dependency has a stale span".to_owned());
                }
                self.queue_expressions(fields.iter().rev().map(|field| field.value));
            }
            ExpressionNode::Block(block) => {
                if block.tail.is_valid() {
                    self.queue_expression(block.tail);
                }
                let statements = program
                    .tables
                    .declarations
                    .state_statements
                    .span_or_empty(block.statements);
                for statement in statements.iter().rev() {
                    statement.visit_operands(table, |operand| {
                        if operand.is_valid() {
                            self.queue_expression(operand);
                        }
                    });
                }
            }
            ExpressionNode::Match(dispatch) => {
                let arms = table.match_arms(dispatch.arms);
                if arms.len() != dispatch.arms.len() {
                    return Err("constant dispatch dependency has a stale span".to_owned());
                }
                for arm in arms.iter().rev() {
                    self.queue_expression(arm.value);
                    self.queue_expressions(table.match_row_dependencies(arm));
                }
                for subject in table.match_subject_values(*dispatch) {
                    self.queue_expression(subject);
                }
            }
            ExpressionNode::SavedSubject(saved) => {
                self.queue_expressions([
                    table.match_subject(saved.capture).subject,
                    saved.pattern_head,
                ]);
            }
            ExpressionNode::Name(path) => {
                if let Some((reference, selected)) = direct_constant {
                    self.constant(selected, reference)?;
                } else {
                    match program.symbols.get(path.symbol).kind {
                        SymbolKind::MathematicalDefinition | SymbolKind::Proposition => {
                            self.type_declaration(path.symbol)?
                        }
                        SymbolKind::Variant => {
                            self.type_declaration(program.symbols.get(path.symbol).parent)?
                        }
                        SymbolKind::Machine | SymbolKind::State => {
                            // Taking code needs its exact body available,
                            // without publishing an invocation or provider edge.
                            let symbol = program.symbols.get(path.symbol);
                            let direct = if symbol.kind == SymbolKind::Machine {
                                Some(path.symbol)
                            } else if program.symbols.get(symbol.parent).kind == SymbolKind::Machine
                            {
                                Some(symbol.parent)
                            } else {
                                None
                            };
                            let owner = if let Some(owner) = direct {
                                Some(owner)
                            } else if let Some(conformance) =
                                self.lookup_first_conformance(path.head_symbol)
                            {
                                let mut rows = conformance
                                    .rows
                                    .iter()
                                    .filter(|row| row.requirement == path.symbol);
                                if let Some(row) = rows.next() {
                                    if rows.next().is_some() {
                                        return Err("named code dependency has ambiguous implementation rows".into());
                                    }
                                    Some(if row.source.owns_realization() {
                                        crate::names::owned_conformance_realization(program, row)
                                            .map_err(str::to_owned)?
                                    } else {
                                        row.realization_machine
                                    })
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                            if let Some(owner) = owner.filter(|owner| owner.is_valid())
                                && self.follow_dependencies
                            {
                                self.available_machines.insert(owner);
                            }
                        }
                        _ => {}
                    }
                }
            }
            ExpressionNode::TypeExpression(reference) | ExpressionNode::ZeroValue(reference) => {
                self.type_child(*reference)?
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::String(_) => {}
        }
        Ok(())
    }

    /*
        Invocation formation demands the complete published clauses before a
        body can execute. A helper whose value body is independent can still
        need selected providers to form its requires/ensures operands.
    */
    pub(super) fn contracts(
        &mut self,
        contracts: arena::HandleSpan<SignatureContract>,
    ) -> Result<(), String> {
        let program = self.program;
        let clauses = program.signature_contracts(contracts);
        if clauses.len() != contracts.len() {
            return Err("constant dependency has stale signature clauses".to_owned());
        }
        for clause in clauses {
            self.predicate_facts(clause.facts)?;
        }
        Ok(())
    }

    /*
        Type/default-domain and invocation predicates share the same exact
        dependency roster. Readiness selects their bodies; it proves no clause.
    */
    pub(super) fn predicate_facts(
        &mut self,
        span: arena::HandleSpan<ProofFact>,
    ) -> Result<(), String> {
        let facts = self.program.proof_facts(span);
        if facts.len() != span.len() {
            return Err("constant dependency has stale predicate facts".to_owned());
        }
        for fact in facts {
            match fact {
                ProofFact::Expression(expression) => {
                    self.queue_expression(*expression);
                }
                ProofFact::Membership(membership) => {
                    self.queue_expression(membership.value);
                    self.queue_types(
                        self.program
                            .child_type_references(membership.domain_arguments),
                    );
                }
            }
        }
        Ok(())
    }

    pub(super) fn machine(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        use crate::source_resolved::statement::{Statement, TransitionGuard, TransitionTarget};
        self.lexical_owner = symbol;
        let program = self.program;
        let machine = self.lookup_machine(
            symbol,
            "constant dependency call lost its machine body",
            "constant dependency machine is ambiguous",
        )?;
        self.contracts(machine.contracts)?;
        self.type_parameters(machine.type_parameters)?;
        for equation in resolved_declarations(program)
            .declared_type_equations
            .span_or_empty(machine.declared_type_equations)
        {
            self.queue_types([&equation.parameter, &equation.definition]);
        }
        if let Some(reference) = &machine.attached_data_application {
            self.queue_type(reference);
        }
        if machine.body_status == MachineBodyStatus::Deferred {
            let Some(deferred) = &mut self.deferred_machines else {
                return Err(format!(
                    "internal compiler error: constant dependency `{}` is missing a deferred machine body at {:?}",
                    program.symbols.display_path(symbol, "::"),
                    program.symbols.symbol_source_span(symbol),
                ));
            };
            deferred.push(symbol);
            return Ok(());
        }
        let states = program.machine_state_handles(machine.states);
        if states.len() != machine.states.len() {
            return Err("constant dependency machine has stale states".to_owned());
        }
        let owned_values = program.machine_owned_data(machine.owned_data);
        if owned_values.len() != machine.owned_data.len() {
            return Err("constant dependency machine has stale owned initializers".to_owned());
        }
        for owned in owned_values {
            self.queue_type(&owned.type_reference);
            if owned.initial_value.is_valid() {
                self.queue_expression(owned.initial_value);
            }
        }
        let expressions = &program.tables.bodies.expressions;
        let mut statements = Vec::new();
        for handle in states {
            let state = program.machine_state(*handle);
            self.contracts(state.contracts)?;
            self.state_parameters(state.parameters)?;
            if let Some(reference) = &state.return_type {
                self.queue_type(reference);
            }
            if !state.symbol.is_valid()
                || program.symbols.get(state.symbol).parent != machine.symbol
            {
                return Err("constant dependency has a stale or foreign state".to_owned());
            }
            let body = program.construction_statements(state.construction_statement_span());
            if body.len() != state.construction_statement_span().len() {
                return Err("constant dependency state has stale statements".to_owned());
            }
            statements.clear();
            statements.extend(body.iter().rev());
            while let Some(statement) = statements.pop() {
                // A block value's statements run inside the body.
                for span in crate::source_resolved::block_values::statement_block_spans(
                    expressions,
                    statement,
                )
                .into_iter()
                .rev()
                {
                    statements.extend(
                        program
                            .tables
                            .declarations
                            .state_statements
                            .span_or_empty(span)
                            .iter()
                            .rev(),
                    );
                }
                match statement {
                    Statement::Assembly(handle) => {
                        let declarations = &program.tables.declarations;
                        let graph = declarations.assembly_graphs.get(*handle);
                        let blocks = declarations.assembly_blocks.span_or_empty(graph.blocks);
                        if blocks.len() != graph.blocks.len() {
                            return Err("constant dependency assembly has stale blocks".to_owned());
                        }
                        for block in blocks.iter().rev() {
                            for span in [block.requires, block.ensures, block.ranking] {
                                let expressions =
                                    declarations.assembly_expressions.span_or_empty(span);
                                if expressions.len() != span.len() {
                                    return Err("constant dependency assembly has stale contracts"
                                        .to_owned());
                                }
                                self.queue_expressions(expressions.iter().copied());
                            }
                            let body = declarations
                                .state_statements
                                .span_or_empty(block.instructions);
                            if body.len() != block.instructions.len() {
                                return Err("constant dependency assembly has stale instructions"
                                    .to_owned());
                            }
                            statements.extend(body.iter().rev());
                        }
                    }
                    Statement::Expression(expression) | Statement::Evaluate { expression, .. } => {
                        self.queue_expression(*expression)
                    }
                    Statement::LocalData(local) => {
                        self.queue_type(&local.type_reference);
                        if local.initial_value.is_valid() {
                            self.queue_expression(local.initial_value);
                        }
                    }
                    Statement::Assignment(assignment) => {
                        self.queue_expressions([assignment.target, assignment.value])
                    }
                    Statement::RootBinding(binding) => {
                        self.queue_expression(binding.receiver);
                        if binding.implementation_operand.is_valid() {
                            self.queue_expression(binding.implementation_operand);
                        }
                    }
                    Statement::AssemblyFact(fact) => self.queue_expression(fact.expression),
                    Statement::ProofOutputBindingStatement(binding) => {
                        self.queue_expression(binding.call)
                    }
                    Statement::Call(call) => {
                        self.static_arguments(&call.machine_arguments)?;
                        let native_query = program
                            .symbols
                            .builtin_function_for_symbol(call.target_symbol)
                            == Some(symbols::BuiltinFunction::CodeLayout)
                            && call.receiver.is_empty();
                        if native_query && self.deferred_machines.is_none() {
                            return Err("late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation".to_owned());
                        }
                        let arguments = expressions.expression_handles(call.arguments);
                        if !native_query {
                            self.call_dependency(
                                crate::selections::body_calls::CallSite {
                                    receiver_symbol: call.receiver_symbol,
                                    target_symbol: call.target_symbol,
                                    member: &call.target,
                                    requirement_application: arena::Handle::invalid(),
                                    local_receiver: call.receiver.is_empty(),
                                    argument_count: arguments.len(),
                                },
                                call.target.source_span(),
                                call.authored_call_selection.into_iter(),
                                &call.machine_arguments,
                            )?;
                        }
                        if arguments.len() != call.arguments.len() {
                            return Err("constant statement call has stale arguments".to_owned());
                        }
                        self.queue_expressions(arguments.iter().rev().copied());
                    }
                    Statement::Transition(transition) => {
                        if let TransitionGuard::When(guard) = &transition.guard {
                            self.queue_expression(*guard);
                        }
                        for target in once(&transition.target).chain(transition.continuation.iter())
                        {
                            match target {
                                TransitionTarget::Value(value) => self.queue_expression(*value),
                                TransitionTarget::Named(target) => {
                                    let path = resolved_declarations(program)
                                        .statement_path_members
                                        .span_or_empty(target.path);
                                    let name = path
                                        .last()
                                        .ok_or("constant transition lost its callable name")?;
                                    let values = expressions.expression_handles(target.arguments);
                                    self.call_dependency(
                                        crate::selections::body_calls::CallSite {
                                            receiver_symbol: target.receiver_symbol,
                                            target_symbol: target.symbol,
                                            member: name,
                                            requirement_application: arena::Handle::invalid(),
                                            local_receiver: path.len() == 1,
                                            argument_count: values.len(),
                                        },
                                        target.source_span,
                                        target.authored_call_selection.into_iter(),
                                        &[],
                                    )?;
                                    if values.len() != target.arguments.len() {
                                        return Err(
                                            "constant transition has stale arguments".to_owned()
                                        );
                                    }
                                    self.queue_expressions(values.iter().rev().copied());
                                }
                                TransitionTarget::Terminal => {}
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

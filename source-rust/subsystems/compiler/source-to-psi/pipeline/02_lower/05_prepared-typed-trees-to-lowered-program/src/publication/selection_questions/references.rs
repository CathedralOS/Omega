//! TypedReferences traversal wiring for selection-question capture.

use super::capture::{Capture, ExpressionScope, product_alias_input};
use super::{
    RawDependencyKind, RawSelectionQuestion, RawSelectionRole, RawSelectionTarget, TransitionRead,
};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionIntrinsic, AuthoredDeclarationSelectionLateBinding,
    AuthoredDeclarationSelectionTarget,
};
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::{StaticArgumentCall, TypedReferences};
use crate::source_state::statement::{StatementHandle, StatementNode, StatementRootRole};
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::types::{ProductTypeInput, TypeReferenceHandle};
use symbols::{SymbolHandle, SymbolKind};

impl Extend<SymbolHandle> for Capture<'_> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        for symbol in symbols {
            // An open template call names no declaration itself; its
            // authored occurrence carries every alternative's selection.
            if self.completed_open_call(symbol).is_some() {
                continue;
            }
            if self
                .next_authored_symbol
                .is_some_and(|(target, _)| target == symbol)
            {
                // Its exact authored question already carries the target,
                // purpose and, for a designation, actual input commitment.
                self.next_authored_symbol = None;
                continue;
            }
            self.dependency(
                symbol,
                RawSelectionRole::Execution,
                if self.describing() {
                    RawDependencyKind::Description
                } else {
                    RawDependencyKind::Declaration
                },
            );
        }
    }
}

impl TypedReferences for Capture<'_> {
    fn inferred_type_references(&self) -> bool {
        false
    }
    fn machine_body(&mut self, machine: &crate::source_state::machine::Machine) -> bool {
        self.bodies.contains(machine.symbol)
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if !self.admitted.contains(symbol) {
            return false;
        }
        if !self.valid_symbol(symbol, "visited declaration") {
            return false;
        }
        self.owner = symbol;
        self.scopes.clear();
        self.expressions.clear();
        self.statement = None;
        self.runtime_statement = None;
        self.seen_declarations.insert(symbol);
        true
    }
    fn callable_signature(&mut self, signature: &crate::source_state::signature::StateSignature) {
        self.seen_signatures.insert(signature.symbol);
    }
    fn expands_nominal_callback_binders(&self) -> bool {
        // A binder names its requirement and supplies arguments. A use that
        // reads the applied header already visits that precise signature view.
        false
    }
    fn callable_signature_contents(
        &mut self,
        signature: &crate::source_state::signature::StateSignature,
    ) -> bool {
        let mut views = self
            .signature_views
            .iter()
            .filter(|view| view.symbol == signature.symbol);
        match views.next() {
            Some(first) => {
                // Each admitted view is read once in its supplier's scope.
                // Encountering it again in a declaration's binder telescope
                // must not attribute its substituted arguments to the trait.
                self.active_signature_view == Some(signature)
                    || (!self.admitted.contains(signature.symbol)
                        && (first == signature || views.any(|view| view == signature)))
            }
            // A closed requirement has its own symbol. Its admitted parent
            // also exposes the template, whose clauses are a separate read.
            // So are a template requirement's, which its own check form reads.
            None => {
                // A refinement's own clause is read as part of its base
                // requirement's admitted view (stage 04 appends it there), so
                // that view answers its questions in the supplier's scope.
                if self.refinement_read_in_view(signature) {
                    return false;
                }
                // Walking a trait also visits signatures formed for its other
                // applications. Only an admitted view reads those substituted
                // parameters. The declaration reads its original signature.
                let substituted = self
                    .typed
                    .trait_machine_signature(signature.symbol)
                    .is_some_and(|(_, declared)| declared != signature);
                if substituted
                    || (!self.admitted.contains(signature.symbol)
                        && self
                            .typed
                            .closed_requirement_application(signature.symbol)
                            .is_some())
                {
                    return false;
                }
                let key = (
                    signature.symbol.arena_index(),
                    signature.symbol.generation(),
                );
                let parent = self.typed.symbols.get(signature.symbol).parent;
                let parent_key = (parent.arena_index(), parent.generation());
                let order = |symbol: &SymbolHandle| (symbol.arena_index(), symbol.generation());
                self.closed_signature_templates
                    .binary_search_by_key(&key, order)
                    .is_err()
                    && self
                        .template_requirements
                        .binary_search_by_key(&key, order)
                        .is_err()
                    && self
                        .template_requirements
                        .binary_search_by_key(&parent_key, order)
                        .is_err()
            }
        }
    }
    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.scopes.push(self.owner);
        if self.valid_symbol(owner, "lexical scope owner") {
            self.owner = owner;
        }
    }
    fn leave_lexical_scope(&mut self) {
        match self.scopes.pop() {
            Some(owner) => self.owner = owner,
            None => self.fail("source selection left a lexical scope that was not entered"),
        }
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if !self.typed.expression_table.expression_is_valid(expression) {
            self.fail("source selection traversed a stale expression");
            return false;
        }
        // A declaration query names a formal; it does not read that formal's
        // argument value. Preserve the existing Core query classification on
        // its exact operand, without widening ordinary local visibility.
        let description = self.description_operand(expression);
        if self
            .seen_expressions
            .contains(&(self.owner, expression, !description))
        {
            self.fail("one source expression changes its declaration-description role");
            return false;
        }
        let key = (self.owner, expression, description);
        if !self.seen_expressions.insert(key) {
            return false;
        }
        // The reader decided this disjunct false and never read it, so its
        // operators have no source question to answer.
        if self.completed_operators.is_vacuous(self.owner, expression) {
            return false;
        }
        let designated = match self.designated(expression) {
            Ok(designated) => designated,
            Err(reason) => {
                self.fail_at(reason.detail, reason.source_span);
                return false;
            }
        };
        let runtime = match self.typed.expression_table.expression(expression) {
            ExpressionNode::Call(call) => match self.runtime_call(
                crate::source_state::SourceNode::Expression(expression),
                StaticArgumentCall::Expression(expression, call),
            ) {
                Ok(runtime) => runtime,
                Err(reason) => {
                    self.fail_at(reason.detail, reason.source_span);
                    return false;
                }
            },
            _ => None,
        };
        self.expressions.push(ExpressionScope {
            expression,
            description,
            designated,
            runtime,
        });
        true
    }
    fn leave_expression(&mut self, expression: ExpressionHandle) {
        if !matches!(self.expressions.pop(), Some(scope) if scope.expression == expression) {
            self.fail("source selection expression scopes do not match");
        }
    }
    fn statement_handle(&mut self, statement: StatementHandle) {
        self.runtime_statement = None;
        if !self.typed.statement_table.statement_is_valid(statement) {
            self.fail("source selection traversed a stale statement");
            self.statement = None;
        } else {
            self.statement = Some(statement);
        }
    }
    fn statement_expression(&mut self, role: StatementRootRole) -> bool {
        let required = match role {
            StatementRootRole::TransitionGuard => TransitionRead::Guard,
            StatementRootRole::TransitionValue | StatementRootRole::TransitionArgument => {
                TransitionRead::GuardAndTarget
            }
            _ => return true,
        };
        self.statement.is_none_or(|statement| {
            self.completed_operators
                .transition_read(self.owner, statement)
                >= required
        })
    }
    fn statement(&mut self, statement: &StatementNode) -> bool {
        self.runtime_statement = None;
        let StatementNode::Call(call) = statement else {
            return true;
        };
        if call.runtime_call.is_none() {
            return true;
        }
        let Some(handle) = self.statement else {
            self.fail("runtime call has no exact statement occurrence");
            return false;
        };
        if !std::ptr::eq(statement, self.typed.statement_table.statement(handle)) {
            self.fail("runtime call statement belongs to another source occurrence");
            return false;
        }
        match self.runtime_call(
            crate::source_state::SourceNode::Statement(handle),
            StaticArgumentCall::Statement(call),
        ) {
            Ok(runtime) => {
                self.runtime_statement = runtime;
                true
            }
            Err(reason) => {
                self.fail_at(reason.detail, reason.source_span);
                false
            }
        }
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            self.fail("source selection traversed a stale type");
            return false;
        }
        let reader = self.dependency_owner.unwrap_or(self.owner);
        if !self.seen_types.insert((self.owner, reader, reference)) {
            return false;
        }
        let typed = self.typed;
        match typed.supplied_invocation_type(reader, reference) {
            Ok(Some((supplier, actual))) => {
                // Read the retained input under the declaration that supplied
                // it. The copied body still reads its own authored selections.
                let previous = self.dependency_owner.take();
                self.enter_lexical_scope(supplier);
                crate::source_state::references::visit_type_reference(typed, self, actual);
                self.leave_lexical_scope();
                self.dependency_owner = previous;
                return false;
            }
            Ok(None) => {}
            Err(reason) => {
                self.fail(reason);
                return false;
            }
        }
        if !self.product_alias_instances.contains(&reference) {
            return true;
        }
        for alias in typed
            .type_reference_table
            .type_alias_applications(reference)
        {
            match product_alias_input(typed, alias) {
                Ok(Some(_)) => {
                    crate::source_state::references::visit_type_reference(
                        typed,
                        self,
                        alias.application,
                    );
                }
                Ok(None) => {}
                Err(reason) => {
                    self.fail(reason);
                    return false;
                }
            }
        }
        // The alias declaration owns the selections in its expansion. The
        // Build owns the written alias and arguments visited above.
        false
    }
    fn proof_fact(&mut self, fact: arena::Handle<crate::source_state::domain::ProofFact>) -> bool {
        if !self.typed.proof_facts.is_valid(fact) {
            self.fail("source selection traversed a stale proof fact");
            return false;
        }
        // A closed application reads substituted facts. Its family's check form
        // (or closed domain application theories) answers the selections in the
        // declaration's original facts.
        let owner = (self.owner.arena_index(), self.owner.generation());
        if self
            .typed
            .domain_definition(self.owner)
            .is_some_and(|domain| {
                domain.facts.handles().any(|source| source == fact)
                    && (self
                        .template_requirements
                        .binary_search_by_key(&owner, |symbol| {
                            (symbol.arena_index(), symbol.generation())
                        })
                        .is_ok()
                        || (!self.typed.domain_type_parameters(domain).is_empty()
                            && self.typed.applied_domain_applications.iter().any(|row| {
                                row.declaration == self.owner
                                    && row.theory.as_ref().is_some_and(Result::is_ok)
                            })))
            })
        {
            return false;
        }
        self.seen_facts.insert((self.owner, fact))
    }
    fn authored_selection(&mut self, occurrence: AuthoredDeclarationSelectionOccurrenceId) {
        self.next_authored_symbol = None;
        let Some(row) = self
            .typed
            .authored_declaration_selections()
            .get(occurrence)
            .copied()
        else {
            self.fail("admitted source retains an unknown authored selection occurrence");
            return;
        };
        if !self.valid_symbol(self.owner, "authored selection owner") {
            return;
        }
        let designation = self.expressions.last().and_then(|scope| {
            scope
                .designated
                .iter()
                .find_map(|(selected, input)| (*selected == occurrence).then_some(*input))
        });
        let role = if designation.is_some() {
            RawSelectionRole::ProductDesignation
        } else {
            RawSelectionRole::Execution
        };
        let runtime = if let Some(scope) = self.expressions.last() {
            scope.runtime
        } else {
            self.runtime_statement
        }
        .filter(|runtime| runtime.occurrence == occurrence);
        // A generic template's call left open by an operand of a type
        // parameter's type selects, per type alternative, the machine that
        // alternative's read chose. Each is a question of this occurrence.
        if runtime.is_none()
            && designation.is_none()
            && self.completed_operators.has_calls()
            && row.target()
                == AuthoredDeclarationSelectionTarget::LateBound(
                    AuthoredDeclarationSelectionLateBinding::CheckedCall,
                )
            && let Some(scope) = self.expressions.last()
        {
            let selected = self
                .completed_operators
                .calls(self.owner, scope.expression, occurrence);
            if selected.len() > 0 {
                for symbol in selected {
                    let Some(target) = self.target(symbol) else {
                        return;
                    };
                    self.output.questions.push(RawSelectionQuestion {
                        lexical_owner: self.owner,
                        occurrence,
                        role,
                        target,
                        designation: None,
                    });
                }
                return;
            }
        }
        let target = if let Some(runtime) = runtime {
            if designation.is_some() {
                self.fail("computed runtime call is also a Product designation");
                return;
            }
            RawSelectionTarget::RuntimeCall {
                node: runtime.node,
                binding: runtime.binding,
            }
        } else {
            match row.target() {
                AuthoredDeclarationSelectionTarget::Resolved(target) => {
                    let symbol = target.selected_symbol();
                    self.next_authored_symbol = Some((symbol, role));
                    let Some(target) = self.target(symbol) else {
                        return;
                    };
                    target
                }
                AuthoredDeclarationSelectionTarget::Intrinsic(
                    AuthoredDeclarationSelectionIntrinsic::CoreIntegerOperator(application),
                ) => RawSelectionTarget::CoreIntegerOperator(application),
                AuthoredDeclarationSelectionTarget::Intrinsic(intrinsic) => {
                    RawSelectionTarget::Intrinsic(intrinsic)
                }
                AuthoredDeclarationSelectionTarget::LateBound(binding) => {
                    if binding == AuthoredDeclarationSelectionLateBinding::CheckedOperator
                        && self.expressions.last().is_some_and(|scope| {
                            self.completed_operators.contains(
                                self.owner,
                                scope.expression,
                                occurrence,
                            )
                        })
                    {
                        RawSelectionTarget::Intrinsic(
                            AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
                        )
                    } else {
                        let Some(input) = designation else {
                            let expression = self.expressions.last().map(|scope| {
                                self.typed.expression_table.display_name(scope.expression)
                            });
                            let completion = self.expressions.last().map(|scope| {
                                let table = &self.typed.expression_table;
                                let node = match table.expression(scope.expression) {
                                    ExpressionNode::Binary(binary) => {
                                        format!("binary {:?}", binary.operator)
                                    }
                                    node => format!("{:?}", std::mem::discriminant(node)),
                                };
                                let views = self
                                    .signature_views
                                    .iter()
                                    .filter(|view| view.symbol == self.owner)
                                    .count();
                                format!(
                                    "{}; node={node}; materialization source={:?}; admitted signature views={views}",
                                    self.completed_operators.diagnostic_reads(
                                        self.owner,
                                        scope.expression,
                                        occurrence,
                                    ),
                                    table.materialization_source(scope.expression),
                                )
                            });
                            self.fail_at(format!(
                                "admitted source selection {:?} remains unresolved as {binding:?} in `{}` at {}; operator completion: {}",
                                row.kind(),
                                self.typed.symbols.display_path(self.owner, "::"),
                                expression.as_deref().unwrap_or("a declaration"),
                                completion.as_deref().unwrap_or("no expression scope"),
                            ), Some(row.source_span()));
                            return;
                        };
                        match input.resolved_target {
                            Some(symbol) => {
                                let Some(target) = self.target(symbol) else {
                                    return;
                                };
                                target
                            }
                            // Recording an unresolved Product input is inert. Its
                            // exact request and application remain owed at Product
                            // admission; this never supplies executable code.
                            None => RawSelectionTarget::ProductInput { binding, input },
                        }
                    }
                }
            }
        };
        let runtime_key = match target {
            RawSelectionTarget::RuntimeCall {
                node: crate::source_state::SourceNode::Expression(handle),
                ..
            } => Some((0, handle.arena_index(), handle.generation())),
            RawSelectionTarget::RuntimeCall {
                node: crate::source_state::SourceNode::Statement(handle),
                ..
            } => Some((1, handle.arena_index(), handle.generation())),
            _ => None,
        };
        let question = RawSelectionQuestion {
            lexical_owner: self.owner,
            occurrence,
            role,
            target,
            designation,
        };
        if self
            .seen_questions
            .insert((self.owner, occurrence, role, designation, runtime_key))
        {
            // A folded constant has no emitted row. Retain its checked source
            // declaration so publication can authenticate the selected occurrence.
            if role == RawSelectionRole::Execution
                && let RawSelectionTarget::Declaration(symbol) = target
                && self.typed.symbols.get(symbol).kind == SymbolKind::Const
            {
                self.output.declarations.push(symbol);
            }
            self.output.questions.push(question);
        }
    }
    fn callable_use(&mut self, symbol: SymbolHandle) {
        if let Some(selected) = self.completed_open_call(symbol) {
            for symbol in selected {
                self.dependency(
                    symbol,
                    RawSelectionRole::Execution,
                    RawDependencyKind::Invocation,
                );
            }
            return;
        }
        self.dependency(
            symbol,
            RawSelectionRole::Execution,
            RawDependencyKind::Invocation,
        );
    }
    fn code_selection(&mut self, symbol: SymbolHandle) {
        self.dependency(
            symbol,
            RawSelectionRole::Execution,
            RawDependencyKind::CodeSelection,
        );
    }
    fn static_application(
        &mut self,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        formation_owner: SymbolHandle,
    ) {
        if let Err(reason) = self.typed.static_record_source_receiver(application) {
            self.fail(format!("invalid retained const-record receiver: {reason}"));
        }
        // A Product use can share a header formed by Build. Retain and validate
        // that forming declaration without claiming the use selects its code.
        self.formation_owner(formation_owner);
    }
    fn product_type_input(&mut self, input: ProductTypeInput, symbol: SymbolHandle) {
        if input.declaration != symbol || !self.product_inputs.types.contains(&input) {
            self.fail("a retained Product type does not match its selected operand");
        } else {
            // The Build already issued the designation. Reading its resulting
            // type in a prepared contract does not select code in Build.
            self.formation_owner(symbol);
        }
    }
    fn product_application_head(
        &mut self,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
    ) {
        if self
            .product_inputs
            .heads
            .contains(&(application, self.owner, declaration))
        {
            self.formation_owner(declaration);
        } else {
            self.fail("a retained Product application head does not match its supplying operand");
        }
    }
    fn formation_owner(&mut self, owner: SymbolHandle) {
        if self.valid_symbol(owner, "application formation owner") {
            self.output.declarations.push(owner);
        }
    }
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.dependency(
            symbol,
            RawSelectionRole::Execution,
            RawDependencyKind::Description,
        );
    }
    fn layout_realization_dependency(&mut self, symbol: SymbolHandle) {
        self.dependency(
            symbol,
            RawSelectionRole::Execution,
            RawDependencyKind::Layout,
        );
    }
}

impl<'a> Capture<'a> {
    /// The machines this form's reads selected for the call now being
    /// walked, when its generic template left the call open. `None` for any
    /// other symbol, so a missing target elsewhere still reaches admission.
    fn completed_open_call(
        &self,
        symbol: SymbolHandle,
    ) -> Option<impl ExactSizeIterator<Item = SymbolHandle> + 'a> {
        if symbol.is_valid() || !self.completed_operators.has_calls() {
            return None;
        }
        let scope = self.expressions.last()?;
        let ExpressionNode::Call(call) = self.typed.expression_table.expression(scope.expression)
        else {
            return None;
        };
        if call.target_symbol.is_valid() {
            return None;
        }
        let selected = self.completed_operators.calls(
            self.owner,
            scope.expression,
            call.authored_call_selection?,
        );
        (selected.len() > 0).then_some(selected)
    }
}

impl Capture<'_> {
    /// True when an admitted signature view carries every postcondition of
    /// this refinement clause, keyed by each clause's authored keyword span.
    fn refinement_read_in_view(
        &self,
        signature: &crate::source_state::signature::StateSignature,
    ) -> bool {
        if self.signature_views.is_empty() {
            return false;
        }
        let contracts = self.typed.state_signature_contracts(signature);
        if contracts.is_empty()
            || contracts
                .iter()
                .any(|contract| contract.keyword_source_span.is_none())
        {
            return false;
        }
        let carried_by_view = self.signature_views.iter().any(|view| {
            view.symbol != signature.symbol && {
                let carried = self.typed.state_signature_contracts(view);
                contracts.iter().all(|expected| {
                    carried.iter().any(|contract| {
                        contract.kind == expected.kind
                            && contract.keyword_source_span == expected.keyword_source_span
                    })
                })
            }
        });
        if !carried_by_view {
            return false;
        }
        self.typed.traits().into_iter().any(|declaration| {
            declaration
                .refinement_clauses
                .iter()
                .any(|clause| clause.signature.symbol == signature.symbol)
        })
    }
}

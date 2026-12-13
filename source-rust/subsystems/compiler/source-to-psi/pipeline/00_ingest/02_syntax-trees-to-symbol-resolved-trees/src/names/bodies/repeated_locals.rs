//! A local value binding must have a fresh name among the value bindings
//! visible at its declaration. Each machine starts with its own parameters
//! and visible static values. A state gains locals in statement order.
//! Match and transition arms extend that scope with their subject, field,
//! and proof bindings. Ending an arm removes those names before its sibling.
//! A block value adds its own locals in statement order and removes them at
//! its end, so disjoint blocks may reuse a name (state_contracts.md,
//! "Disjoint arms or blocks may reuse names").
//! Arm uses have already become references to the saved dispatch subject;
//! the patterns retain the authored names and their diagnostic spans.

use crate::names::scopes::DeclarationTypeScopes;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, MatchFieldAction, MatchPattern,
    TableDestructurePattern,
};
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::statement::{Statement, TransitionGuard, TransitionTarget};
use crate::source_resolved::types::{PackageOpening, TypeReference, TypeReferenceArena};
use crate::source_resolved::{GenericBindingOverlap, SymbolResolvedTrees};
use diagnostics::Diagnostic;

pub(in crate::names) fn check_bindings_for_machines(
    program: &SymbolResolvedTrees,
    selected_machines: &[symbols::SymbolHandle],
    declaration_type_scopes: Option<&DeclarationTypeScopes>,
) -> Result<Vec<GenericBindingOverlap>, Vec<Diagnostic>> {
    inspect_machine_bindings(
        program,
        Some(selected_machines),
        declaration_type_scopes,
        &mut |_, _| {},
    )
}

/// Each visited annotation sees the formal openings of its state and the
/// local openings that were introduced before it in the same lexical block.
pub(in crate::names) fn inspect_machine_bindings(
    program: &SymbolResolvedTrees,
    selected_machines: Option<&[symbols::SymbolHandle]>,
    declaration_type_scopes: Option<&DeclarationTypeScopes>,
    annotation: &mut dyn FnMut(&TypeReference, &[&PackageOpening]),
) -> Result<Vec<GenericBindingOverlap>, Vec<Diagnostic>> {
    if selected_machines.is_some_and(|selected| selected.is_empty()) {
        return Ok(Vec::new());
    }
    let selected = selected_machines.map(crate::resolver::SelectedMachines::new);
    let symbols = &program.symbols;
    let declarations = &program.tables.declarations;
    let expressions = &program.tables.bodies.expressions;
    let mut diagnostics = Vec::new();
    let mut overlaps = Vec::new();
    let owned_scopes;
    let inherited = match declaration_type_scopes {
        Some(scopes) => scopes,
        None => {
            owned_scopes = DeclarationTypeScopes::of(program)?;
            &owned_scopes
        }
    };
    for definition in program.machines.iter() {
        if !definition.symbol.is_valid()
            || selected
                .as_ref()
                .is_some_and(|selected| !selected.contains(definition.symbol))
        {
            continue;
        }
        let machine = symbols.name(definition.symbol);
        let mut visible = crate::names::scopes::declaration_type_scope(
            program.machine_type_parameters(definition),
            inherited.parameters(definition.symbol),
        );
        if definition.attached_data_symbol.is_valid()
            && let Some(data) = program.data_definition_by_symbol(definition.attached_data_symbol)
        {
            visible = crate::names::scopes::declaration_type_scope(
                &visible,
                program.data_type_parameters(data.type_parameters),
            );
        }
        let mut record_overlap = |name: &DiagnosticName| {
            if let Some(parameter) = visible
                .iter()
                .find(|binder| binder.name.as_str() == name.as_str())
            {
                overlaps.push(GenericBindingOverlap {
                    machine: definition.symbol,
                    parameter: parameter.symbol,
                    binding: name.source_span(),
                });
            }
        };
        for &state_handle in program.machine_state_handles(definition.states) {
            let state = program.machine_state(state_handle);
            if !state.symbol.is_valid() {
                continue;
            }
            let state_name = symbols.name(state.symbol);
            let child_types = &declarations.child_type_references;
            let mut opened_scope = Vec::new();
            let mut declared = ScopedDeclaredNames::default();
            for parameter in declarations
                .state_parameters
                .span_or_empty(state.parameters)
            {
                if !parameter.symbol.is_valid() {
                    continue;
                }
                let name = symbols.name(parameter.symbol);
                record_overlap(&parameter.name);
                record_opening_names(
                    symbols,
                    child_types,
                    &parameter.type_reference,
                    &visible,
                    &mut opened_scope,
                    &mut diagnostics,
                );
                // A use of the name could only ever reach the first of two
                // parameters that share it, so the second is refused where
                // it is declared, like a local that repeats a visible name.
                if declared.contains(name) {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "machine `{machine}` state `{state_name}` has duplicate parameter \
                             `{name}`: an earlier parameter with this name is still visible"
                        ))
                        .with_refusal_kind(diagnostics::ResolutionRefusalKind::DuplicateParameter)
                        .with_source_span(parameter.name.source_span()),
                    );
                }
                declared.push(name.to_owned());
            }
            for parameter in declarations
                .state_parameters
                .span_or_empty(state.parameters)
            {
                annotation(&parameter.type_reference, &opened_scope);
            }
            if let Some(result) = &state.return_type {
                annotation(result, &opened_scope);
            }
            let parameter_count = declared.len();
            let mut arms = ArmBindings {
                expressions,
                statements: &declarations.state_statements,
                symbols,
                record_overlap: &mut record_overlap,
                annotation,
                child_types,
                opened_scope,
                type_parameters: &visible,
                declared,
                parameter_count,
                machine,
                state_name,
                diagnostics: &mut diagnostics,
            };
            arms.sequence(
                declarations
                    .state_statements
                    .span_or_empty(state.construction_statement_span()),
            );
        }
    }
    if diagnostics.is_empty() {
        Ok(overlaps)
    } else {
        Err(diagnostics)
    }
}

/// A witness type may share spelling in disjoint bodies or blocks. Two live
/// binders for the same type name would make the second subject unreachable.
fn record_opening_names<'program>(
    symbols: &crate::source_symbols::SymbolTable,
    types: &'program TypeReferenceArena,
    reference: &TypeReference,
    type_parameters: &[TypeParameter],
    scope: &mut Vec<&'program PackageOpening>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if types.package_openings.is_empty() {
        return;
    }
    for opening in types.annotation_openings(reference) {
        let name = opening.name.as_str();
        if scope.iter().any(|earlier| earlier.name.as_str() == name)
            || type_parameters.iter().any(|parameter| {
                parameter.name.as_str() == name
                    && parameter.symbol.is_valid()
                    && crate::names::type_references::introduces_type(symbols, &parameter.kind)
            })
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "package opening `{}` conflicts with a type name already in scope",
                    opening.name.as_str(),
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::PackageOpeningNameConflict)
                .with_source_span(opening.name.source_span()),
            );
        }
        if opening.symbol.is_valid() {
            scope.push(opening);
        }
    }
}

/// One state's walk over its arm bindings. `declared` holds the names in
/// scope: parameters, earlier locals, then the bindings of each enclosing
/// arm, pushed on entry to the arm and popped on exit.
struct ArmBindings<'walk> {
    expressions: &'walk ExpressionTable,
    statements: &'walk arena::RetainedArena<Statement>,
    child_types: &'walk crate::source_resolved::types::TypeReferenceArena,
    opened_scope: Vec<&'walk PackageOpening>,
    type_parameters: &'walk [TypeParameter],
    symbols: &'walk crate::source_symbols::SymbolTable,
    record_overlap: &'walk mut dyn FnMut(&DiagnosticName),
    annotation: &'walk mut dyn FnMut(&TypeReference, &[&PackageOpening]),
    declared: ScopedDeclaredNames,
    parameter_count: usize,
    machine: &'walk str,
    state_name: &'walk str,
    diagnostics: &'walk mut Vec<Diagnostic>,
}

impl ArmBindings<'_> {
    /// A body's or block's statements in order: each local enters the scope
    /// after its own initializer and must not reuse a visible name.
    fn sequence(&mut self, statements: &[Statement]) {
        let (machine, state_name) = (self.machine, self.state_name);
        for statement in statements {
            self.statement(statement);
            let Statement::LocalData(local) = statement else {
                continue;
            };
            if !local.role.is_runtime_binding() || !local.symbol.is_valid() {
                continue;
            }
            let name = self.symbols.name(local.symbol);
            (self.record_overlap)(&local.name);
            record_opening_names(
                self.symbols,
                self.child_types,
                &local.type_reference,
                self.type_parameters,
                &mut self.opened_scope,
                self.diagnostics,
            );
            let shadowed = self.declared.position(name);
            self.declared.push(name.to_owned());
            if let Some(position) = shadowed {
                let message = if position < self.parameter_count {
                    format!(
                        "machine `{machine}` state `{state_name}` local data `{name}` conflicts \
                         with an existing name: a parameter with this name is still visible"
                    )
                } else {
                    format!(
                        "machine `{machine}` state `{state_name}` has duplicate local data `{name}`: \
                         an earlier local with this name is still visible"
                    )
                };
                self.diagnostics.push(
                    Diagnostic::error(message)
                        .with_source_span(local.name.source_span())
                        .with_refusal_kind(diagnostics::ResolutionRefusalKind::BindingNameConflict),
                );
            }
        }
    }

    fn statement(&mut self, statement: &Statement) {
        match statement {
            Statement::Assembly(_) | Statement::AssemblyFact(_) => {}
            Statement::RootBinding(binding) => {
                self.expression(binding.receiver);
                self.expression(binding.implementation_operand);
            }
            Statement::Assignment(assignment) => {
                self.expression(assignment.target);
                self.expression(assignment.value);
            }
            Statement::Call(call) => {
                self.expression(call.callee);
                self.expressions_in(call.arguments);
            }
            Statement::ProofOutputBindingStatement(binding) => self.expression(binding.call),
            Statement::Expression(expression) | Statement::Evaluate { expression, .. } => {
                self.expression(*expression)
            }
            Statement::LocalData(local) => {
                (self.annotation)(&local.type_reference, &self.opened_scope);
                self.expression(local.initial_value);
            }
            Statement::Transition(transition) => {
                let scope = self.declared.len();
                let mut names = Vec::new();
                for pattern in &transition.patterns {
                    self.expression(pattern.subject);
                    names.extend(self.field_bindings(&pattern.pattern));
                }
                names.extend(
                    transition
                        .proof_selectors
                        .iter()
                        .map(|selector| selector.binding.clone()),
                );
                self.bind(names);
                // The resolved guard already joins each pattern's
                // condition with the authored guard.
                if let TransitionGuard::When(guard) = &transition.guard {
                    self.expression(*guard);
                }
                for target in
                    std::iter::once(&transition.target).chain(transition.continuation.as_ref())
                {
                    match target {
                        TransitionTarget::Named(named) => self.expressions_in(named.arguments),
                        TransitionTarget::Value(value) => self.expression(*value),
                        TransitionTarget::Terminal => {}
                    }
                }
                self.declared.truncate(scope);
            }
        }
    }

    fn expressions_in(&mut self, span: arena::HandleSpan<ExpressionHandle>) {
        for expression in self.expressions.expression_handles(span) {
            self.expression(*expression);
        }
    }

    fn expression(&mut self, expression: ExpressionHandle) {
        if !expression.is_valid() {
            return;
        }
        let expressions = self.expressions;
        match expressions.expression(expression) {
            ExpressionNode::Block(block) => {
                let scope = self.declared.len();
                let types = self.opened_scope.len();
                let statements = self.statements;
                self.sequence(statements.span_or_empty(block.statements));
                self.expression(block.tail);
                self.declared.truncate(scope);
                self.opened_scope.truncate(types);
            }
            ExpressionNode::Match(dispatch) => {
                for subject in expressions.match_subject_values(*dispatch) {
                    self.expression(subject);
                }
                for arm in expressions.match_arms(dispatch.arms) {
                    let scope = self.declared.len();
                    for &component in expressions.match_patterns(arm.patterns) {
                        match component {
                            MatchPattern::Value(value) => self.expression(value),
                            MatchPattern::Destructure(pattern) => {
                                let mut names = self.field_bindings(&pattern);
                                names.extend(
                                    expressions
                                        .match_proof_selectors(pattern.proof_selectors)
                                        .iter()
                                        .map(|selector| selector.binding.clone()),
                                );
                                self.bind(names);
                                self.expression(pattern.condition);
                            }
                            MatchPattern::Wildcard => {}
                        }
                    }
                    self.expression(arm.guard);
                    self.expression(arm.value);
                    self.declared.truncate(scope);
                }
            }
            ExpressionNode::SavedSubject(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::String(_) => {}
            ExpressionNode::TypeExpression(reference) | ExpressionNode::ZeroValue(reference) => {
                self.type_use(*reference);
            }
            ExpressionNode::RequirementBinding(binding) => {
                self.expression(binding.machine);
            }
            ExpressionNode::ArrayLiteral(values) => self.expressions_in(*values),
            ExpressionNode::Atomic(atomic) => {
                self.expression(atomic.value);
                self.expression(atomic.result);
            }
            ExpressionNode::Binary(binary) => {
                self.expression(binary.left);
                self.expression(binary.right);
            }
            ExpressionNode::Cast(cast) => {
                self.type_use(cast.target_type);
                self.expression(cast.value);
            }
            ExpressionNode::Call(call) => {
                self.expression(call.callee);
                self.expression(call.receiver);
                self.expressions_in(call.arguments);
            }
            ExpressionNode::Indexed(indexed) => {
                self.expression(indexed.collection);
                self.expression(indexed.index);
            }
            ExpressionNode::Membership(membership) => self.expression(membership.value),
            ExpressionNode::Member(member) => self.expression(member.receiver),
            ExpressionNode::Borrow(borrow) => self.expression(borrow.target),
            ExpressionNode::Range(range) => {
                self.expression(range.start);
                self.expression(range.end);
            }
            ExpressionNode::StructLiteral(literal) => {
                self.type_use(literal.application_type);
                for field in expressions.struct_fields(literal.fields) {
                    self.expression(field.value);
                }
            }
            ExpressionNode::Unary(unary) => self.expression(unary.operand),
        }
    }

    fn type_use(&mut self, handle: arena::Handle<crate::source_resolved::types::TypeReference>) {
        if handle.is_valid() {
            (self.annotation)(self.child_types.get(handle), &self.opened_scope);
        }
    }

    fn field_bindings(&self, pattern: &TableDestructurePattern) -> Vec<DiagnosticName> {
        let whole = pattern
            .subject_binding
            .is_valid()
            .then(|| self.expressions.name_path_node(pattern.subject_binding))
            .flatten()
            .and_then(|path| self.expressions.name_path_members(path.members).first())
            .cloned();
        whole
            .into_iter()
            .chain(
                self.expressions
                    .match_fields(pattern.fields)
                    .iter()
                    .filter_map(|field| match &field.action {
                        MatchFieldAction::Bind(binding) => Some(binding.clone()),
                        MatchFieldAction::Equal(_) | MatchFieldAction::Waive => None,
                    }),
            )
            .collect()
    }

    /// Refuse each of one arm's bindings whose name is already in scope,
    /// then bring them into scope for the arm's body. Repeats inside one
    /// arm were refused by the parser.
    fn bind(&mut self, names: Vec<DiagnosticName>) {
        for binding in names {
            (self.record_overlap)(&binding);
            let name = binding.as_str();
            if self.declared.contains(name) {
                let (machine, state_name) = (self.machine, self.state_name);
                self.diagnostics.push(
                    Diagnostic::error(format!(
                        "machine `{machine}` state `{state_name}` pattern binding `{name}` \
                             conflicts with an existing name in the visible value scope"
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::BindingNameConflict)
                    .with_source_span(binding.source_span()),
                );
            }
            self.declared.push(name.to_owned());
        }
    }
}

const SCOPED_DECLARED_INLINE_THRESHOLD: usize = 16;

fn declared_name_hash(name: &str) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(name)
}

/// Scoped stack of visible binding names supporting O(1) amortized membership /
/// earliest-position queries and O(popped) LIFO `truncate` without tombstones.
#[derive(Default)]
struct ScopedDeclaredNames {
    names: Vec<String>,
    hashes: Vec<u64>,
    buckets: Vec<Option<usize>>,
    prev_in_bucket: Vec<Option<usize>>,
}

impl ScopedDeclaredNames {
    fn len(&self) -> usize {
        self.names.len()
    }

    fn contains(&self, name: &str) -> bool {
        self.position(name).is_some()
    }

    fn position(&self, name: &str) -> Option<usize> {
        if self.buckets.is_empty() {
            return self.names.iter().position(|earlier| earlier == name);
        }
        let hash = declared_name_hash(name);
        let bucket_index = (hash as usize) & (self.buckets.len() - 1);
        let mut earliest: Option<usize> = None;
        let mut current = self.buckets[bucket_index];
        while let Some(entry_index) = current {
            if self.hashes[entry_index] == hash && self.names[entry_index] == name {
                earliest = Some(earliest.map_or(entry_index, |prev| prev.min(entry_index)));
            }
            current = self.prev_in_bucket[entry_index];
        }
        earliest
    }

    fn push(&mut self, name: String) {
        let entry_index = self.names.len();
        let hash = declared_name_hash(&name);
        self.names.push(name);
        self.hashes.push(hash);
        if self.buckets.is_empty() {
            if self.names.len() > SCOPED_DECLARED_INLINE_THRESHOLD {
                let capacity = self
                    .names
                    .len()
                    .saturating_mul(2)
                    .max(SCOPED_DECLARED_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                self.rebuild_buckets(capacity);
            }
            return;
        }
        if self.names.len() > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        } else {
            let bucket_index = (hash as usize) & (self.buckets.len() - 1);
            let previous_head = self.buckets[bucket_index];
            self.prev_in_bucket.push(previous_head);
            self.buckets[bucket_index] = Some(entry_index);
        }
    }

    fn truncate(&mut self, target_len: usize) {
        if target_len >= self.names.len() {
            return;
        }
        if self.buckets.is_empty() {
            self.names.truncate(target_len);
            self.hashes.truncate(target_len);
            return;
        }
        let mask = self.buckets.len() - 1;
        while self.names.len() > target_len {
            let popped_index = self.names.len() - 1;
            let bucket_index = (self.hashes[popped_index] as usize) & mask;
            self.buckets[bucket_index] = self.prev_in_bucket[popped_index];
            self.names.pop();
            self.hashes.pop();
            self.prev_in_bucket.pop();
        }
    }

    fn rebuild_buckets(&mut self, capacity: usize) {
        let mask = capacity - 1;
        let mut buckets: Vec<Option<usize>> = vec![None; capacity];
        let mut prev_in_bucket: Vec<Option<usize>> = vec![None; self.names.len()];
        for (entry_index, &hash) in self.hashes.iter().enumerate() {
            let bucket_index = (hash as usize) & mask;
            prev_in_bucket[entry_index] = buckets[bucket_index];
            buckets[bucket_index] = Some(entry_index);
        }
        self.buckets = buckets;
        self.prev_in_bucket = prev_in_bucket;
    }
}

#[cfg(test)]
mod scoped_declared_names_tests {
    use super::ScopedDeclaredNames;

    #[test]
    fn scoped_declared_names_promotes_preserves_earliest_position_and_truncates_lifo() {
        let mut names = ScopedDeclaredNames::default();
        for idx in 0..24 {
            names.push(format!("v_{idx}"));
        }
        assert!(!names.buckets.is_empty());
        assert_eq!(names.position("v_0"), Some(0));
        assert_eq!(names.position("v_23"), Some(23));
        assert_eq!(names.position("missing"), None);

        // Push inner scope including a shadow of `v_3` and fresh `inner_a`.
        let saved = names.len();
        names.push("v_3".to_owned());
        names.push("inner_a".to_owned());
        assert_eq!(names.position("v_3"), Some(3));
        assert_eq!(names.position("inner_a"), Some(25));

        // Leave inner scope: `inner_a` disappears while outer `v_3` stays visible.
        names.truncate(saved);
        assert_eq!(names.len(), 24);
        assert_eq!(names.position("inner_a"), None);
        assert_eq!(names.position("v_3"), Some(3));
        assert!(names.contains("v_23"));

        // Re-push in a sibling scope cleanly.
        names.push("inner_a".to_owned());
        assert_eq!(names.position("inner_a"), Some(24));
    }
}

/*
    Symbol assignment inside expression tables: `references` resolves names,
    cases, receivers and calls against the lexical value frontier, and
    this module walks every expression a statement, signature or contract owns.
*/

/// Resolution may visit an arm again after it has added a membership test.
pub(in crate::names) fn leading_domain_membership(
    table: &crate::source_resolved::expression::ExpressionTable,
    mut condition: crate::source_resolved::expression::ExpressionHandle,
    domain: symbols::SymbolHandle,
) -> Option<&crate::source_resolved::expression::TableMembershipExpression> {
    use crate::source_resolved::expression::{BinaryOperator, ExpressionNode};
    while table.expression_is_valid(condition) {
        match table.expression(condition) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                condition = binary.left;
            }
            ExpressionNode::Membership(test) if test.domain_symbol == domain => return Some(test),
            _ => break,
        }
    }
    None
}

mod references;

pub(in crate::names) use references::{
    NameRole, assign_member_symbol, assign_membership_symbol, assign_name_symbol,
    assign_requirement_binding_symbols, assign_struct_literal_symbols, lexical_value_head,
    normalize_qualified_case_value, retain_unresolved_call, unresolved_call_name,
};

#[cfg(test)]
mod case_pattern_tests;

use crate::source_symbols::{JoinedPath, SymbolTable};
use arena::HandleSpan;
use symbols::SymbolHandle;

use crate::names::expression_paths::assign_pattern_field_symbols;
use crate::names::scopes::MachineScope;
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::expression::ExpressionTable;
use crate::source_resolved::expression::MatchPattern;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_resolved::signature::StateParameter;
use crate::source_resolved::types::TypeReference;
use references::{assign_call_symbol, assign_pattern_head_symbol};

/*
    Public entry into a walk: reborrow the shared tables and scope into the
    visit context, then run the named method on the carried value.
*/
macro_rules! context_wrapped {
    ($name:ident ($parameter:ident : $ty:ty) => $method:ident) => {
        pub(in crate::names) fn $name(
            symbols: &SymbolTable,
            machine: &MachineScope<'_>,
            parameters: &[StateParameter],
            state_symbol: SymbolHandle,
            expression_table: &mut ExpressionTable,
            child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
            $parameter: $ty,
        ) {
            ExpressionSymbolContext {
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                declaration_references: &[],
            }
            .$method($parameter);
        }
    };
}

context_wrapped! {
    assign_pattern_head_symbols(expression: ExpressionHandle) => assign_pattern_head
}

context_wrapped! {
    assign_static_argument_type_symbols(
        argument: &StaticMachineArgument
    ) => assign_static_argument_type_symbols
}

/*
    Assign static-argument type symbols for every machine argument the call
    carries.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_static_arguments_type_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    machine_arguments: &[StaticMachineArgument],
) {
    for argument in machine_arguments {
        assign_static_argument_type_symbols(
            symbols,
            machine,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            argument,
        );
    }
}

pub(in crate::names) fn assign_statement_expression_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    expression: ExpressionHandle,
) {
    if !expression.is_valid() {
        return;
    }

    assign_expression_table_symbols(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        child_type_references,
        expression,
    );
}

/*
    Alias RHS references retain their exact authored occurrences independently
    from substituted caller inputs. Only those references use declaration lookup;
    the same expression walk resolves every other leaf in its ordinary context.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_expression_with_declaration_references(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    expression: ExpressionHandle,
    declaration_references: &[source_text::SourceSpan],
) {
    ExpressionSymbolContext {
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        child_type_references,
        declaration_references,
    }
    .assign_expression_table_symbols(expression);
}

context_wrapped! {
    assign_expression_span_symbols(
        expressions: HandleSpan<ExpressionHandle>
    ) => assign_expression_span_symbols
}

context_wrapped! {
    assign_expression_table_symbols(
        expression: ExpressionHandle
    ) => assign_expression_table_symbols
}

/*
    Each recursive visit reborrows the same tables and lexical scope. Keep the
    indexed span reads and independent type-reference checks at their visit sites:
    earlier recursive visits may mutate the tables that later visits read.
*/
struct ExpressionSymbolContext<'visit, 'scope> {
    symbols: &'visit SymbolTable,
    machine: &'visit MachineScope<'scope>,
    parameters: &'visit [StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &'visit mut ExpressionTable,
    child_type_references: &'visit mut crate::source_resolved::types::TypeReferenceArena,
    declaration_references: &'visit [source_text::SourceSpan],
}

impl ExpressionSymbolContext<'_, '_> {
    /*
        Reassigns one type reference with this context's symbol table, machine
        scope, parameters, state symbol, and child arenas — every walk's call.
    */
    fn reassign_type_reference(&mut self, type_reference: arena::Handle<TypeReference>) {
        if !type_reference.is_valid() {
            return;
        }
        crate::names::type_references::reassign_type_reference_symbols_and_values(
            self.symbols,
            self.machine,
            self.parameters,
            self.state_symbol,
            self.expression_table,
            self.child_type_references,
            type_reference,
        );
    }

    fn reassign_domain_arguments(
        &mut self,
        domain: HandleSpan<crate::source_resolved::name::DiagnosticName>,
        arguments: HandleSpan<TypeReference>,
    ) {
        for handle in arguments.handles() {
            self.reassign_type_reference(handle);
        }
        if !arguments.is_empty() {
            let path = self.expression_table.name_path_members(domain);
            if let Some(name) = path.last() {
                crate::names::type_references::assign_domain_index_values(
                    self.symbols,
                    self.machine,
                    self.parameters,
                    &crate::source_resolved::name::DiagnosticName::from_str(
                        &path.joined_path(),
                        name.source_span(),
                    ),
                    arguments,
                    self.child_type_references,
                    self.declaration_references,
                );
            }
        }
    }

    fn assign_static_argument_type_symbols(&mut self, argument: &StaticMachineArgument) {
        if argument.type_reference.is_valid() {
            self.reassign_type_reference(argument.type_reference);
        }
        if let Some(application) = &argument.application {
            for nested in &application.arguments {
                self.assign_static_argument_type_symbols(nested);
            }
            self.assign_member_argument_symbols(argument.symbol, application.member);
        }
    }

    fn assign_declaration_argument_symbols(&mut self, argument: &mut StaticMachineArgument) {
        if argument.type_reference.is_valid() {
            self.reassign_type_reference(argument.type_reference);
        }
        crate::names::targets::assign_static_argument_symbol(
            self.symbols,
            self.machine.symbol,
            self.machine.type_parameters,
            argument,
            true,
        );
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                self.assign_declaration_argument_symbols(nested);
            }
            self.assign_member_argument_symbols(argument.symbol, application.member);
        }
    }

    fn assign_member_argument_symbols(
        &mut self,
        owner: SymbolHandle,
        handle: arena::Handle<StaticMachineArgument>,
    ) {
        let Some(mut member) = self.expression_table.static_member(handle).cloned() else {
            return;
        };
        self.reassign_type_reference(member.type_reference);
        // The member itself belongs to its applied owner, not the lexical
        // namespace. Its supplied arguments still have ordinary lexical scope.
        // A known data declaration already owns its member identities;
        // only their substituted types need the later application owner.
        // Type-dependent selections remain deferred when no such owner exists.
        if self.symbols.symbols().nodes().is_valid(owner)
            && matches!(
                self.symbols.get(owner).kind,
                symbols::SymbolKind::Data | symbols::SymbolKind::Variant
            )
        {
            let selected = crate::names::paths::resolve_path_members_from_head(
                self.symbols,
                owner,
                &member.path,
            );
            member.symbol = selected
                .last()
                .copied()
                .filter(|_| !member.path.is_empty())
                .filter(|_| selected.len() == member.path.len() + 1)
                .filter(|selected| {
                    member.path.last().is_some_and(|name| {
                        self.symbols
                            .source_reference_may_select_symbol(name.source_span(), *selected)
                    })
                })
                .unwrap_or_else(SymbolHandle::invalid);
        }
        if let Some(application) = &mut member.application {
            for argument in &mut application.arguments {
                self.assign_declaration_argument_symbols(argument);
            }
            self.assign_member_argument_symbols(member.symbol, application.member);
        }
        *self
            .expression_table
            .static_member_mut(handle)
            .expect("selected member belongs to this expression table") = member;
    }

    fn assign_expression_span_symbols(&mut self, expressions: HandleSpan<ExpressionHandle>) {
        let count = expressions.count();
        for offset in 0..count {
            let expression = self.expression_table.expression_handles(expressions)[offset as usize];
            self.assign_expression_table_symbols(expression);
        }
    }

    fn assign_pattern_head(&mut self, expression: ExpressionHandle) {
        if !expression.is_valid() {
            return;
        }
        if let ExpressionNode::Name(path) = *self.expression_table.expression(expression) {
            if !self.declaration_references.is_empty()
                && self
                    .declaration_references
                    .contains(&self.expression_table.source_span(expression))
            {
                let declaration = self.machine.declaration_scope(SymbolHandle::invalid(), &[]);
                assign_pattern_head_symbol(
                    self.symbols,
                    &declaration,
                    &[],
                    SymbolHandle::invalid(),
                    self.expression_table,
                    &path,
                    expression,
                );
                return;
            }
            assign_pattern_head_symbol(
                self.symbols,
                self.machine,
                self.parameters,
                self.state_symbol,
                self.expression_table,
                &path,
                expression,
            );
        } else {
            self.assign_expression_table_symbols(expression);
        }
    }

    fn assign_expression_table_symbols(&mut self, expression: ExpressionHandle) {
        if !expression.is_valid() {
            return;
        }

        enum Action {
            Done,
            One(ExpressionHandle),
            Two(ExpressionHandle, ExpressionHandle),
            Match(crate::source_resolved::expression::TableMatchExpression),
            SavedSubject(crate::source_resolved::expression::TableSavedSubject),
            ArrayLiteral(HandleSpan<ExpressionHandle>),
            Cast {
                value: ExpressionHandle,
                target_type: arena::Handle<TypeReference>,
                semantic_domain: HandleSpan<crate::source_resolved::name::DiagnosticName>,
                semantic_domain_arguments: HandleSpan<TypeReference>,
            },
            Call {
                callee: ExpressionHandle,
                requirement_application: arena::Handle<TypeReference>,
                receiver: ExpressionHandle,
                arguments: HandleSpan<ExpressionHandle>,
                has_machine_arguments: bool,
            },
            Member {
                receiver: ExpressionHandle,
                member: crate::source_resolved::name::DiagnosticName,
            },
            Membership {
                value: ExpressionHandle,
                domain: HandleSpan<crate::source_resolved::name::DiagnosticName>,
                domain_arguments: HandleSpan<TypeReference>,
            },
            Name(crate::source_resolved::expression::TableNamePath),
            RequirementBinding {
                machine: ExpressionHandle,
                trait_arguments: HandleSpan<TypeReference>,
            },
            StructLiteral {
                application_type: arena::Handle<TypeReference>,
                fields: HandleSpan<crate::source_resolved::expression::TableStructLiteralField>,
            },
            TypeRef(arena::Handle<TypeReference>),
        }

        let action = match self.expression_table.expression(expression) {
            // A block has its own scope: `statements::blocks` assigns its
            // statements and final value once the enclosing body has
            // its symbols.
            ExpressionNode::Block(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::String(_) => Action::Done,
            ExpressionNode::Match(dispatch) => Action::Match(*dispatch),
            ExpressionNode::SavedSubject(saved) => Action::SavedSubject(*saved),
            ExpressionNode::Atomic(atomic) => Action::Two(atomic.result, atomic.value),
            ExpressionNode::ArrayLiteral(values) => Action::ArrayLiteral(*values),
            ExpressionNode::Binary(binary) => Action::Two(binary.left, binary.right),
            ExpressionNode::Cast(cast) => Action::Cast {
                value: cast.value,
                target_type: cast.target_type,
                semantic_domain: cast.semantic_domain,
                semantic_domain_arguments: cast.semantic_domain_arguments,
            },
            ExpressionNode::Call(call) => Action::Call {
                callee: call.callee,
                requirement_application: call.requirement_application,
                receiver: call.receiver,
                arguments: call.arguments,
                has_machine_arguments: !call.machine_arguments.is_empty(),
            },
            ExpressionNode::Indexed(indexed) => Action::Two(indexed.collection, indexed.index),
            ExpressionNode::Range(range) => Action::Two(range.start, range.end),
            ExpressionNode::Member(member) => Action::Member {
                receiver: member.receiver,
                member: member.member.clone(),
            },
            ExpressionNode::Membership(membership) => Action::Membership {
                value: membership.value,
                domain: membership.domain,
                domain_arguments: membership.domain_arguments,
            },
            ExpressionNode::Borrow(inner) => Action::One(inner.target),
            ExpressionNode::Unary(unary) => Action::One(unary.operand),
            ExpressionNode::Name(path) => Action::Name(*path),
            ExpressionNode::RequirementBinding(binding) => Action::RequirementBinding {
                machine: binding.machine,
                trait_arguments: binding.trait_arguments,
            },
            ExpressionNode::StructLiteral(struct_literal) => Action::StructLiteral {
                application_type: struct_literal.application_type,
                fields: struct_literal.fields,
            },
            ExpressionNode::TypeExpression(type_reference)
            | ExpressionNode::ZeroValue(type_reference) => Action::TypeRef(*type_reference),
        };

        match action {
            Action::Done => {}
            Action::One(child) => {
                self.assign_expression_table_symbols(child);
            }
            Action::Two(first, second) => {
                if first.is_valid() {
                    self.assign_expression_table_symbols(first);
                }
                if second.is_valid() {
                    self.assign_expression_table_symbols(second);
                }
            }
            Action::Match(dispatch) => {
                let captures = self.expression_table.match_captures(dispatch).to_vec();
                for &capture in &captures {
                    self.assign_expression_table_symbols(
                        self.expression_table.match_subject(capture).subject,
                    );
                }
                for offset in 0..dispatch.arms.count() {
                    let arm = self.expression_table.match_arms(dispatch.arms)[offset as usize];
                    let mut patterns = self.expression_table.match_patterns(arm.patterns).to_vec();
                    let mut patterns_changed = false;
                    for (component, &capture) in patterns.iter_mut().zip(&captures) {
                        let dependencies = self
                            .expression_table
                            .match_pattern_dependencies(*component)
                            .collect::<Vec<_>>();
                        // A guard is an ordinary condition, not a pattern head.
                        let head = match *component {
                            MatchPattern::Value(head) => head,
                            MatchPattern::Destructure(pattern) => pattern.head,
                            MatchPattern::Wildcard => Default::default(),
                        };
                        for pattern in dependencies {
                            if pattern == head {
                                self.assign_pattern_head(pattern);
                            } else {
                                self.assign_expression_table_symbols(pattern);
                            }
                        }
                        if self.normalize_payload_free_case_pattern(component) {
                            patterns_changed = true;
                        }
                        if self.normalize_domain_pattern(capture, component) {
                            patterns_changed = true;
                        }
                        if let MatchPattern::Destructure(pattern) = *component {
                            self.reassign_type_reference(pattern.application_type);
                            assign_pattern_field_symbols(
                                self.symbols,
                                self.expression_table,
                                pattern,
                            );
                        }
                    }
                    if patterns_changed {
                        let patterns = self.expression_table.insert_match_patterns(patterns);
                        self.expression_table
                            .match_arm_mut(dispatch.arms.handle_at(offset))
                            .patterns = patterns;
                    }
                    self.assign_expression_table_symbols(arm.guard);
                    self.assign_expression_table_symbols(arm.value);
                }
            }
            Action::SavedSubject(saved) => {
                if self.expression_table.match_subject(saved.capture).purpose
                    == crate::source_resolved::expression::SubjectCapturePurpose::Transition
                {
                    let subject = self.expression_table.match_subject(saved.capture).subject;
                    self.assign_expression_table_symbols(subject);
                    self.assign_pattern_head(saved.pattern_head);
                }
            }
            Action::ArrayLiteral(values) => {
                self.assign_expression_span_symbols(values);
            }
            Action::Cast {
                value,
                target_type,
                semantic_domain,
                semantic_domain_arguments,
            } => {
                self.assign_expression_table_symbols(value);
                self.reassign_type_reference(target_type);
                self.reassign_domain_arguments(semantic_domain, semantic_domain_arguments);
            }
            Action::Call {
                callee,
                requirement_application,
                receiver,
                arguments,
                has_machine_arguments,
            } => {
                if callee.is_valid() {
                    self.assign_expression_table_symbols(callee);
                }
                if has_machine_arguments {
                    let machine_arguments = if let ExpressionNode::Call(call) =
                        self.expression_table.expression_mut(expression)
                    {
                        std::mem::take(&mut call.machine_arguments)
                    } else {
                        Box::default()
                    };
                    for argument in &machine_arguments {
                        self.assign_static_argument_type_symbols(argument);
                    }
                    if let ExpressionNode::Call(call) =
                        self.expression_table.expression_mut(expression)
                    {
                        call.machine_arguments = machine_arguments;
                    }
                }
                if requirement_application.is_valid() {
                    self.reassign_type_reference(requirement_application);
                }
                if receiver.is_valid() {
                    self.assign_expression_table_symbols(receiver);
                }
                self.assign_expression_span_symbols(arguments);
                let declaration;
                let (machine, parameters, state) = if !self.declaration_references.is_empty()
                    && self
                        .declaration_references
                        .contains(&self.expression_table.source_span(expression))
                {
                    declaration = self.machine.declaration_scope(SymbolHandle::invalid(), &[]);
                    (&declaration, &[][..], SymbolHandle::invalid())
                } else {
                    (self.machine, self.parameters, self.state_symbol)
                };
                assign_call_symbol(
                    self.symbols,
                    machine,
                    parameters,
                    state,
                    self.expression_table,
                    self.child_type_references,
                    receiver,
                    expression,
                );
            }
            Action::Member { receiver, member } => {
                self.assign_expression_table_symbols(receiver);
                assign_member_symbol(
                    self.symbols,
                    self.machine,
                    self.state_symbol,
                    self.expression_table,
                    receiver,
                    &member,
                    expression,
                );
            }
            Action::Membership {
                value,
                domain,
                domain_arguments,
            } => {
                self.assign_expression_table_symbols(value);
                self.reassign_domain_arguments(domain, domain_arguments);
                assign_membership_symbol(
                    self.symbols,
                    Some(self.machine.type_aliases),
                    self.expression_table,
                    domain,
                    expression,
                );
            }
            Action::Name(path) => {
                if path.static_application.is_valid()
                    && let Some(mut selected) = self
                        .expression_table
                        .static_member(path.static_application)
                        .cloned()
                {
                    self.assign_declaration_argument_symbols(&mut selected);
                    *self
                        .expression_table
                        .static_member_mut(path.static_application)
                        .expect("selected declaration application belongs to this table") =
                        selected;
                }
                if !self.declaration_references.is_empty()
                    && self
                        .declaration_references
                        .contains(&self.expression_table.source_span(expression))
                {
                    let declaration = self.machine.declaration_scope(SymbolHandle::invalid(), &[]);
                    assign_name_symbol(
                        self.symbols,
                        &declaration,
                        &[],
                        SymbolHandle::invalid(),
                        self.expression_table,
                        &path,
                        expression,
                    );
                    return;
                }
                assign_name_symbol(
                    self.symbols,
                    self.machine,
                    self.parameters,
                    self.state_symbol,
                    self.expression_table,
                    &path,
                    expression,
                );
            }
            Action::RequirementBinding {
                machine,
                trait_arguments,
            } => {
                self.assign_expression_table_symbols(machine);
                for reference in trait_arguments.handles() {
                    self.reassign_type_reference(reference);
                }
                references::assign_requirement_binding_symbols(
                    self.symbols,
                    self.expression_table,
                    expression,
                );
            }
            Action::StructLiteral {
                application_type,
                fields,
            } => {
                self.reassign_type_reference(application_type);
                let count = fields.count();
                for offset in 0..count {
                    let value = self.expression_table.struct_fields(fields)[offset as usize].value;
                    self.assign_expression_table_symbols(value);
                }
                assign_struct_literal_symbols(
                    self.symbols,
                    Some(self.machine.type_aliases),
                    self.expression_table,
                    expression,
                );
            }
            Action::TypeRef(type_reference) => {
                self.reassign_type_reference(type_reference);
            }
        }
    }

    /// A bare, resolved payload-free case observes the same case as empty
    /// braces. Complete its subject capture here, where the selected symbol
    /// and its real payload are known, before typing consumes the pattern.
    /// Value calls and applied heads keep their own representation; no
    /// spelling lookup or implicit waiver can substitute for this selection.
    fn normalize_payload_free_case_pattern(&mut self, component: &mut MatchPattern) -> bool {
        use crate::source_resolved::expression::{
            ExpressionHandle, ExpressionNode, MatchPattern, TableDestructurePattern,
        };
        let MatchPattern::Value(head) = *component else {
            return false;
        };
        let (head, application) = crate::names::lookup::normalize_payload_free_head(
            self.symbols,
            self.expression_table,
            head,
        )
        .unwrap_or((head, Default::default()));
        let Some(path) = self.expression_table.name_path_node(head) else {
            return false;
        };
        let selected = path.symbol;
        if path.static_application.is_valid()
            || !crate::names::lookup::is_payload_free_variant(self.symbols, selected)
        {
            return false;
        }
        let condition = self.expression_table.insert(ExpressionNode::Boolean(true));
        self.expression_table
            .set_source_span(condition, self.expression_table.source_span(head));
        if let Some(exposure) = self.expression_table.authored_expression_exposure(head) {
            self.expression_table
                .set_authored_expression_exposure(condition, exposure);
        }
        if let Some(partition) = self.expression_table.compiler_selection_partition(head) {
            self.expression_table
                .set_compiler_selection_partition(condition, partition);
        }
        *component = MatchPattern::Destructure(TableDestructurePattern {
            subject_binding: Default::default(),
            application_type: application,
            head,
            fields: HandleSpan::empty(),
            has_rest: false,
            guard: ExpressionHandle::invalid(),
            condition,
            proof_selectors: HandleSpan::empty(),
        });
        true
    }

    /*
        A selected domain head is an ordinary predicate on the one captured
        subject. Normalize it where declaration identity is known, before the
        authored-selection ledger and typing consume the expression graph. The
        membership node therefore retains the same visibility, provenance and
        executable-predicate obligations as an authored `subject in Domain`.
    */
    fn normalize_domain_pattern(
        &mut self,
        capture: arena::Handle<crate::source_resolved::expression::MatchSubjectCapture>,
        component: &mut MatchPattern,
    ) -> bool {
        use crate::source_resolved::expression::{
            BinaryOperator, ExpressionHandle, ExpressionNode, MatchPattern, TableBinaryExpression,
            TableDestructurePattern, TableMembershipExpression, TableSavedSubject,
        };
        let (head, previous) = match *component {
            MatchPattern::Value(head) => (head, None),
            MatchPattern::Destructure(pattern) => (pattern.head, Some(pattern)),
            MatchPattern::Wildcard => return false,
        };
        let Some(path) = self.expression_table.name_path_node(head).copied() else {
            return false;
        };
        let members = self.expression_table.name_path_members(path.members);
        let domain = match crate::names::membership_selection(
            self.symbols,
            &members.joined_path(),
            self.expression_table.source_span(head),
        ) {
            Ok(Some(crate::names::MembershipSelection::Domain(domain))) => domain,
            Err(_) => SymbolHandle::invalid(),
            _ => return false,
        };
        if let Some(previous) = previous
            && let Some(membership) =
                leading_domain_membership(self.expression_table, previous.condition, domain)
            && let ExpressionNode::SavedSubject(saved) =
                self.expression_table.expression(membership.value)
            && saved.capture == capture
            && saved.pattern_head == head
        {
            return false;
        }
        if let ExpressionNode::Name(path) = self.expression_table.expression_mut(head) {
            path.symbol = domain;
        }
        if let Some(offset) = path.member_symbols.count().checked_sub(1) {
            self.expression_table.set_name_path_member_symbol_at_offset(
                path.member_symbols,
                offset,
                domain,
            );
        }
        let saved = self
            .expression_table
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: Default::default(),
                capture,
                pattern_head: head,
            }));
        let condition =
            self.expression_table
                .insert(ExpressionNode::Membership(TableMembershipExpression {
                    is_pattern: false,
                    value: saved,
                    domain: path.members,
                    domain_arguments: arena::HandleSpan::empty(),
                    domain_symbol: domain,
                    case_type_symbol: SymbolHandle::invalid(),
                    case_symbol: SymbolHandle::invalid(),
                }));
        self.expression_table
            .set_source_span(condition, self.expression_table.source_span(head));
        if let Some(exposure) = self.expression_table.authored_expression_exposure(head) {
            self.expression_table
                .set_authored_expression_exposure(condition, exposure);
        }
        if let Some(partition) = self.expression_table.compiler_selection_partition(head) {
            self.expression_table
                .set_compiler_selection_partition(condition, partition);
        }
        *component = MatchPattern::Destructure(if let Some(previous) = previous {
            let condition =
                self.expression_table
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        negation: false,
                        left: condition,
                        operator: BinaryOperator::And,
                        right: previous.condition,
                    }));
            TableDestructurePattern {
                condition,
                ..previous
            }
        } else {
            TableDestructurePattern {
                subject_binding: Default::default(),
                application_type: Default::default(),
                head,
                fields: HandleSpan::empty(),
                has_rest: true,
                guard: ExpressionHandle::invalid(),
                condition,
                proof_selectors: HandleSpan::empty(),
            }
        });
        true
    }
}

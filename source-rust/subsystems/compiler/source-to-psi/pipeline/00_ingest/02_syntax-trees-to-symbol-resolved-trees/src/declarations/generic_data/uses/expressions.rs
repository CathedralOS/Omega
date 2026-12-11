/* Executable expression collection outside generic templates. */

use super::super::{
    ExpressionHandle, ExpressionNode, HandleSpan, Identifier, Item, SortedSet, StatementNode,
    SyntaxTrees,
};
use crate::tables::syntax_type_references;
/*
    Marks expressions reached by a collection walk; `mark` reports whether
    the expression was new, so a shared subtree is walked once.
*/
pub(in crate::declarations) trait ExpressionMarks {
    fn mark(&mut self, expression: ExpressionHandle) -> bool;
}

impl ExpressionMarks for crate::tables::HandleSet<ExpressionNode> {
    fn mark(&mut self, expression: ExpressionHandle) -> bool {
        self.insert(expression)
    }
}

/* Construction-order inventory; no lexical selection is performed here. */
#[derive(Default)]
struct ExpressionInventory {
    seen: ConcreteExpressions,
    handles: Vec<ExpressionHandle>,
}

impl ExpressionMarks for ExpressionInventory {
    fn mark(&mut self, expression: ExpressionHandle) -> bool {
        if !self.seen.mark(expression) {
            return false;
        }
        self.handles.push(expression);
        true
    }
}

pub(crate) fn statement_type_inputs(
    syntax: &SyntaxTrees,
    statement: syntax_trees::statement::StatementHandle,
) -> Vec<syntax_trees::types::TypeReferenceHandle> {
    let mut inputs = Vec::new();
    let mut expressions = ExpressionInventory::default();
    // A block value's statements declare their own locals and calls.
    let mut pending = vec![statement];
    while let Some(statement) = pending.pop() {
        if let StatementNode::LocalData(local) = syntax.statements.statement(statement) {
            inputs.push(local.type_reference);
        }
        if let StatementNode::Transition(transition) = syntax.statements.statement(statement) {
            inputs.extend(
                syntax
                    .statements
                    .transition_patterns(transition.patterns)
                    .iter()
                    .map(|row| row.pattern.application_type),
            );
        }
        let first = expressions.handles.len();
        collect_statement_expression_handles(syntax, statement, &mut expressions);
        for expression in &expressions.handles[first..] {
            if let ExpressionNode::Block(block) = syntax.expressions.expression(*expression) {
                pending.extend(syntax.statements.block_statements(block.statements));
            }
        }
    }
    for expression in expressions.handles {
        visit_expression_type_inputs(syntax, expression, &mut |reference| inputs.push(reference));
    }
    inputs.retain(|reference| reference.is_valid());
    inputs
}

pub(in crate::declarations) fn visit_expression_type_inputs(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    visit: &mut impl FnMut(syntax_trees::types::TypeReferenceHandle),
) {
    match syntax.expressions.expression(expression) {
        ExpressionNode::StructLiteral(literal) if literal.application_type.is_valid() => {
            visit(literal.application_type)
        }
        ExpressionNode::Match(dispatch) => {
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for component in syntax.expressions.match_patterns(arm.patterns) {
                    if let syntax_trees::expression::MatchPattern::Destructure(pattern) = component
                        && pattern.application_type.is_valid()
                    {
                        visit(pattern.application_type);
                    }
                }
            }
        }
        ExpressionNode::Membership(membership) => {
            for &argument in
                syntax_type_references(syntax).type_reference_handles(membership.domain_arguments)
            {
                visit(argument);
            }
        }
        ExpressionNode::Cast(cast) => {
            visit(cast.target_type);
            for &argument in syntax_type_references(syntax)
                .type_reference_handles(cast.semantic_domain_arguments)
            {
                visit(argument);
            }
        }
        ExpressionNode::TypeExpression(reference) | ExpressionNode::ZeroValue(reference) => {
            visit(*reference)
        }
        ExpressionNode::Call(call) => {
            visit_static_argument_type_inputs(syntax, &call.machine_arguments, visit)
        }
        ExpressionNode::Name {
            application: Some(application),
            ..
        } => {
            visit_static_argument_type_inputs(syntax, &application.arguments, visit);
            if let Some(member) = syntax.expressions.static_member(application.member) {
                visit_static_argument_type_inputs(syntax, std::slice::from_ref(member), visit);
            }
        }
        _ => {}
    }
}

pub(in crate::declarations) fn visit_static_argument_type_inputs(
    syntax: &SyntaxTrees,
    arguments: &[syntax_trees::expression::StaticMachineArgument],
    visit: &mut impl FnMut(syntax_trees::types::TypeReferenceHandle),
) {
    for argument in arguments {
        if argument.type_reference.is_valid() {
            visit(argument.type_reference);
        }
        if let Some(application) = &argument.application {
            visit_static_argument_type_inputs(syntax, &application.arguments, visit);
            if let Some(member) = syntax.expressions.static_member(application.member) {
                visit_static_argument_type_inputs(syntax, std::slice::from_ref(member), visit);
            }
        }
    }
}

#[derive(Default)]
pub(in crate::declarations::generic_data) struct ConcreteExpressions(
    crate::tables::HandleSet<ExpressionNode>,
);

impl ConcreteExpressions {
    pub(in crate::declarations::generic_data) fn contains(
        &self,
        expression: ExpressionHandle,
    ) -> bool {
        self.0.contains(&expression)
    }
}

impl ExpressionMarks for ConcreteExpressions {
    fn mark(&mut self, expression: ExpressionHandle) -> bool {
        self.0.insert(expression)
    }
}

pub(in crate::declarations::generic_data) fn selected_machine_expression_handles(
    syntax: &SyntaxTrees,
    declarations: &[syntax_trees::item::ItemHandle],
) -> ConcreteExpressions {
    let mut handles = ConcreteExpressions::default();
    for state in selected_machine_state_handles(syntax, declarations) {
        let state = syntax.items.state(state);
        for statement in syntax.items.statements(state.statements) {
            collect_statement_expression_handles(syntax, *statement, &mut handles);
        }
    }
    handles
}

pub(in crate::declarations::generic_data) fn selected_machine_state_handles(
    syntax: &SyntaxTrees,
    declarations: &[syntax_trees::item::ItemHandle],
) -> Vec<syntax_trees::item::StateHandle> {
    concrete_machine_declarations(syntax, declarations)
        .into_iter()
        .flat_map(|machine| syntax.items.state_handles(machine.states).iter().copied())
        .collect()
}

/*
    Inline conformance bodies own ordinary machines, including every state.
    Their closed type uses must join the same normalization inventory as free
    machines; lowering the conformance later cannot repair stale constructor
    identities. Open enclosing binders remain templates, not concrete work.
*/
pub(in crate::declarations::generic_data) fn concrete_machine_declarations<'syntax>(
    syntax: &'syntax SyntaxTrees,
    declarations: &[syntax_trees::item::ItemHandle],
) -> Vec<&'syntax syntax_trees::item::Machine> {
    let generic_data = syntax
        .root_items()
        .filter_map(|item| match item {
            Item::Data(data) if !data.type_parameters.is_empty() => Some(data.name.as_str(syntax)),
            _ => None,
        })
        .collect::<SortedSet<&str>>();
    let is_concrete = |machine: &syntax_trees::item::Machine| {
        machine.type_parameters.is_empty()
            && !machine
                .attached_data
                .as_ref()
                .is_some_and(|attached| generic_data.contains(attached.as_str(syntax)))
    };
    let mut machines = Vec::new();
    let mut pending = syntax
        .root_item_handles()
        .iter()
        .rev()
        .map(|handle| (*handle, false))
        .collect::<Vec<_>>();
    while let Some((declaration, enclosing_work)) = pending.pop() {
        let owned = enclosing_work || declarations.contains(&declaration);
        let mut enter_machine = |machine: &'syntax syntax_trees::item::Machine| {
            if !is_concrete(machine) {
                return;
            }
            if owned {
                machines.push(machine);
            }
            pending.extend(
                (0..machine.nested_machines.count())
                    .rev()
                    .map(|offset| (machine.nested_machines.handle_at(offset), owned)),
            );
        };
        match syntax.root_item(declaration) {
            Item::Machine(machine) => enter_machine(machine),
            Item::Conformance(conformance) if conformance.type_parameters.is_empty() => {
                for member in syntax.items.conformance_members(conformance.members) {
                    use syntax_trees::item::ConformanceMember;
                    let machine = match member {
                        ConformanceMember::Machine(machine)
                        | ConformanceMember::Synthesized(machine)
                        | ConformanceMember::TraitDefault { machine, .. } => machine,
                        ConformanceMember::Selection { .. } => continue,
                    };
                    enter_machine(machine);
                }
            }
            _ => {}
        }
    }
    machines
}

pub(in crate::declarations) fn collect_statement_expression_handles(
    syntax: &SyntaxTrees,
    statement: syntax_trees::statement::StatementHandle,
    handles: &mut impl ExpressionMarks,
) {
    use syntax_trees::statement::TransitionGuardNode;
    match syntax.tables.statements.statement(statement) {
        StatementNode::AuthoredAssembly(handle) => {
            syntax
                .statements
                .authored_assembly(*handle)
                .visit_operands(syntax, |operand| {
                    collect_expression_handles(syntax, operand, handles);
                });
        }
        StatementNode::Assembly(handle) => {
            let graph = syntax.tables.statements.assembly(*handle);
            for block in syntax.tables.statements.assembly_blocks(graph.blocks) {
                for expression in syntax
                    .tables
                    .statements
                    .assembly_expressions(block.requires)
                    .iter()
                    .chain(syntax.tables.statements.assembly_expressions(block.ensures))
                    .chain(syntax.tables.statements.assembly_expressions(block.ranking))
                {
                    collect_expression_handles(syntax, *expression, handles);
                }
                for instruction in syntax
                    .tables
                    .statements
                    .assembly_instructions(block.instructions)
                {
                    collect_statement_expression_handles(syntax, *instruction, handles);
                }
            }
        }
        StatementNode::RootBinding(binding) => {
            collect_expression_handles(syntax, binding.receiver, handles);
            if binding.implementation_operand.is_valid() {
                collect_expression_handles(syntax, binding.implementation_operand, handles);
            }
        }
        StatementNode::AssemblyFact(fact) => {
            collect_expression_handles(syntax, fact.expression, handles)
        }
        StatementNode::Assignment(assignment) => {
            collect_expression_handles(syntax, assignment.target, handles);
            collect_expression_handles(syntax, assignment.value, handles);
        }
        StatementNode::Call(call) => collect_expression_handles(syntax, call.expression, handles),
        StatementNode::ProofOutputBindingStatement(binding) => {
            collect_expression_handles(syntax, binding.call, handles)
        }
        StatementNode::Expression(expression) => {
            collect_expression_handles(syntax, *expression, handles)
        }
        StatementNode::LocalData(local) => {
            collect_expression_handles(syntax, local.initial_value, handles)
        }
        StatementNode::Dispatch(handle) => {
            syntax
                .statements
                .dispatch(*handle)
                .visit_operands(syntax, |operand| {
                    collect_expression_handles(syntax, operand, handles);
                })
        }
        StatementNode::Transition(transition) => {
            for retained in syntax.statements.transition_patterns(transition.patterns) {
                collect_expression_handles(syntax, retained.subject, handles);
                collect_expression_handles(syntax, retained.pattern.head, handles);
                collect_expression_handles(syntax, retained.pattern.guard, handles);
            }

            if let TransitionGuardNode::When(guard) = transition.guard {
                collect_expression_handles(syntax, guard, handles);
            }
            for target in transition.targets() {
                if let Some(value) = syntax.statements.transition_target(target).expression() {
                    collect_expression_handles(syntax, value, handles);
                }
            }
        }
    }
}

pub(in crate::declarations) fn collect_expression_handles(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    handles: &mut impl ExpressionMarks,
) {
    if !expression.is_valid() || !handles.mark(expression) {
        return;
    }
    match syntax.expressions.expression(expression) {
        ExpressionNode::Block(block) => {
            for statement in syntax.statements.block_statements(block.statements) {
                collect_statement_expression_handles(syntax, *statement, handles);
            }
            collect_expression_handles(syntax, block.tail, handles);
        }
        ExpressionNode::Match(dispatch) => {
            for &capture in syntax.expressions.match_captures(*dispatch) {
                collect_expression_handles(
                    syntax,
                    syntax.expressions.match_subject(capture).subject,
                    handles,
                );
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                collect_expression_handles(syntax, arm.guard, handles);
                for &component in syntax.expressions.match_patterns(arm.patterns) {
                    for child in syntax.expressions.match_pattern_dependencies(component) {
                        collect_expression_handles(syntax, child, handles);
                    }
                }
                collect_expression_handles(syntax, arm.value, handles);
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            collect_expression_handles(
                syntax,
                syntax.expressions.match_subject(saved.capture).subject,
                handles,
            );
            collect_expression_handles(syntax, saved.pattern_head, handles);
        }
        ExpressionNode::ArrayLiteral(expressions) => {
            for expression in syntax.expressions.expression_handles(*expressions) {
                collect_expression_handles(syntax, *expression, handles);
            }
        }
        ExpressionNode::Atomic(atomic) => {
            collect_expression_handles(syntax, atomic.value, handles);
            collect_expression_handles(syntax, atomic.result, handles);
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_handles(syntax, binary.left, handles);
            collect_expression_handles(syntax, binary.right, handles);
        }
        ExpressionNode::Cast(cast) => collect_expression_handles(syntax, cast.value, handles),
        ExpressionNode::Call(call) => {
            collect_expression_handles(syntax, call.callee, handles);
            collect_expression_handles(syntax, call.receiver, handles);
            for argument in syntax.expressions.expression_handles(call.arguments) {
                collect_expression_handles(syntax, *argument, handles);
            }
        }
        ExpressionNode::Indexed(indexed) => {
            collect_expression_handles(syntax, indexed.collection, handles);
            collect_expression_handles(syntax, indexed.index, handles);
        }
        ExpressionNode::Membership(membership) => {
            collect_expression_handles(syntax, membership.value, handles)
        }
        ExpressionNode::Member(member) => {
            collect_expression_handles(syntax, member.receiver, handles)
        }
        ExpressionNode::Borrow(inner) => collect_expression_handles(syntax, inner.target, handles),
        ExpressionNode::Range(range) => {
            collect_expression_handles(syntax, range.start, handles);
            collect_expression_handles(syntax, range.end, handles);
        }
        ExpressionNode::RequirementBinding(binding) => {
            collect_expression_handles(syntax, binding.machine, handles);
        }
        ExpressionNode::StructLiteral(literal) => {
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_expression_handles(syntax, field.value, handles);
            }
        }
        ExpressionNode::Unary(unary) => collect_expression_handles(syntax, unary.operand, handles),
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::String(_)
        | ExpressionNode::ZeroValue(_)
        | ExpressionNode::TypeExpression(_) => {}
    }
}

/*
    Advisory constructor rewriting borrows the actual value frontier. A captured
    Name remains authored syntax for the ordinary resolver; no binding is chosen
    here. Callers visit concrete machines, whose template binders are already gone.
*/
pub(in crate::declarations::generic_data) struct ConstructorFrontier<'a> {
    pub parameters: HandleSpan<syntax_trees::item::StateParameterHandle>,
    pub prior_statements: &'a [syntax_trees::statement::StatementHandle],
}

impl ConstructorFrontier<'_> {
    pub fn captures(&self, syntax: &SyntaxTrees, path: HandleSpan<Identifier>) -> bool {
        let [head] = syntax.expressions.identifier_path_members(path) else {
            return false;
        };
        self.captures_name(syntax, head)
    }

    pub fn captures_name(&self, syntax: &SyntaxTrees, name: &Identifier) -> bool {
        self.prior_statements.iter().rev().any(|statement| matches!(
        syntax.statements.statement(*statement), StatementNode::LocalData(local) if local.name.as_str(syntax) == name.as_str(syntax)
    )) || syntax.items.state_parameters(self.parameters).iter().any(|parameter|
        syntax.items.state_parameter(*parameter).name.as_str(syntax) == name.as_str(syntax))
    }
}

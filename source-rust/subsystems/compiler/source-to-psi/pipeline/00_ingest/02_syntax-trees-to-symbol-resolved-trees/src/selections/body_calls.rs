/*
    One traversal over a machine's call sites (statement calls, expression
    calls, transition callees and arguments, signature/contract facts, and `via` expressions)
    shared by passes that re-point call targets after symbol assignment.
    Each pass supplies only its decision; the reach over the body is defined once here.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::SignatureContract;
use crate::source_resolved::statement::StatementNode;
use crate::source_resolved::statement::TransitionGuardNode;
use crate::source_resolved::statement::TransitionTargetHandle;
use crate::source_resolved::statement::TransitionTargetNode;
use crate::source_resolved::types::TypeReference;
use crate::tables::body_expressions;
use crate::tables::body_statements;
use crate::tables::resolved_declarations;
use symbols::SymbolHandle;

/* One call the traversal offers to a decision. */
pub(crate) struct CallSite<'a> {
    /* The target state symbol ordinary resolution assigned, or invalid. */
    pub(crate) target_symbol: SymbolHandle,
    /* The member name, independent of the call carrier's qualified spelling. */
    pub(crate) member: &'a DiagnosticName,
    /* The resolved declaration the call is qualified by, or invalid. */
    pub(crate) receiver_symbol: SymbolHandle,
    /*
        The complete authored trait application before `::`. Declaration-only
        routing cannot replace it with a lexical implementation of that trait;
        typed application formation owns the argument correspondence.
    */
    pub(crate) requirement_application: arena::Handle<TypeReference>,
    /* The call is unqualified: it names no receiver declaration. */
    pub(crate) local_receiver: bool,
    /* Authored operands, excluding any receiver. */
    pub(crate) argument_count: usize,
}

/*
    Reusable scratch buffers for a call-retargeting pass so walking many
    machines and nested blocks allocates one visited bitset and one child
    expression stack instead of cloning AST nodes or allocating per node.
*/
#[derive(Default)]
pub(crate) struct CallRetargetWalk {
    visited: VisitedExpressions,
    expr_stack: Vec<ExpressionHandle>,
    assembly_blocks: Vec<arena::HandleSpan<StatementNode>>,
    state_spans: Vec<arena::HandleSpan<StatementNode>>,
    declaration_expressions: Vec<ExpressionHandle>,
}

/*
    Headers are refreshed even when a different body's completion caused the
    global contract reference walk. Only selected bodies enter this completion.
*/
pub(crate) fn retarget_machine_calls(
    program: &mut SymbolResolvedTrees,
    machine: SymbolHandle,
    include_body: bool,
    walk: &mut CallRetargetWalk,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
) {
    walk.state_spans.clear();
    walk.declaration_expressions.clear();
    let Some(machine_row) = program.machine(machine) else {
        return;
    };
    if include_body {
        walk.state_spans.extend(
            program
                .machine_state_handles(machine_row.states)
                .iter()
                .map(|handle| program.machine_state(*handle).statement_nodes),
        );
    }
    append_contract_expressions(
        program,
        program.signature_contracts(machine_row.contracts),
        &mut walk.declaration_expressions,
    );
    walk.declaration_expressions.extend(
        program
            .machine_trait_conformances(machine_row.satisfies)
            .iter()
            .map(|conformance| conformance.via_expression),
    );
    for state in program
        .machine_state_handles(machine_row.states)
        .iter()
        .map(|handle| program.machine_state(*handle))
    {
        append_contract_expressions(
            program,
            program.signature_contracts(state.contracts),
            &mut walk.declaration_expressions,
        );
    }

    let declaration_count = walk.declaration_expressions.len();
    if declaration_count > 0 {
        walk.visited.clear();
        for index in 0..declaration_count {
            let expression = walk.declaration_expressions[index];
            retarget_expression(program, expression, decide, walk);
        }
    }

    let state_span_count = walk.state_spans.len();
    for index in 0..state_span_count {
        let statements = walk.state_spans[index];
        retarget_statement_span(program, statements, decide, walk, true);
    }
}

/*
    Named qualifiers do not depend on an executable owner. Trait, operator and
    structural callable headers need the same exact row after reference refresh.
*/
pub(crate) fn retarget_signature_contract_calls(
    program: &mut SymbolResolvedTrees,
    first_contract: usize,
    walk: &mut CallRetargetWalk,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
) {
    if program.tables.declarations.signature_contracts.len() <= first_contract {
        return;
    }
    walk.declaration_expressions.clear();
    append_contract_expressions(
        program,
        program
            .tables
            .declarations
            .signature_contracts
            .iter_from(first_contract)
            .map(|(_, contract)| contract),
        &mut walk.declaration_expressions,
    );
    let expression_count = walk.declaration_expressions.len();
    if expression_count == 0 {
        return;
    }
    walk.visited.clear();
    for index in 0..expression_count {
        let expression = walk.declaration_expressions[index];
        retarget_expression(program, expression, decide, walk);
    }
}

fn append_contract_expressions<'program>(
    program: &'program SymbolResolvedTrees,
    contracts: impl IntoIterator<Item = &'program SignatureContract>,
    expressions: &mut Vec<ExpressionHandle>,
) {
    for contract in contracts {
        for fact in program.proof_facts(contract.facts) {
            match fact {
                ProofFact::Expression(expression) => {
                    expressions.push(*expression);
                }
                ProofFact::Membership(membership) => {
                    expressions.push(membership.value);
                }
            }
        }
    }
}

fn retarget_statement_span(
    program: &mut SymbolResolvedTrees,
    statements: arena::HandleSpan<StatementNode>,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
    walk: &mut CallRetargetWalk,
    clear_per_statement: bool,
) {
    for handle in statements.handles() {
        if clear_per_statement {
            walk.visited.clear();
        }
        let expr_start = walk.expr_stack.len();
        let mut call_replacement = None;
        let mut transition_targets = None;
        let asm_start = walk.assembly_blocks.len();
        match program.tables.bodies.statements.statement(handle) {
            StatementNode::Assembly(asm_handle) => {
                let graph = program.tables.declarations.assembly_graphs.get(*asm_handle);
                let blocks = resolved_declarations(program)
                    .assembly_blocks
                    .span_or_empty(graph.blocks);
                for block in blocks {
                    walk.expr_stack.extend_from_slice(
                        resolved_declarations(program)
                            .assembly_expressions
                            .span_or_empty(block.requires),
                    );
                    walk.expr_stack.extend_from_slice(
                        resolved_declarations(program)
                            .assembly_expressions
                            .span_or_empty(block.ensures),
                    );
                    walk.expr_stack.extend_from_slice(
                        resolved_declarations(program)
                            .assembly_expressions
                            .span_or_empty(block.ranking),
                    );
                    walk.assembly_blocks.push(block.statement_nodes);
                }
            }
            StatementNode::RootBinding(binding) => {
                walk.expr_stack.push(binding.receiver);
                if binding.implementation_operand.is_valid() {
                    walk.expr_stack.push(binding.implementation_operand);
                }
            }
            StatementNode::AssemblyFact(fact) => {
                walk.expr_stack.push(fact.expression);
            }
            StatementNode::Assignment(assignment) => {
                walk.expr_stack
                    .extend([assignment.target, assignment.value]);
            }
            StatementNode::Call(call) => {
                let arguments = body_statements(program).expression_handles(call.arguments);
                walk.expr_stack.extend_from_slice(arguments);
                let site = CallSite {
                    target_symbol: call.target_symbol,
                    member: &call.target,
                    receiver_symbol: call.receiver_symbol,
                    requirement_application: arena::Handle::invalid(),
                    local_receiver: call.receiver.is_empty(),
                    argument_count: arguments.len(),
                };
                call_replacement = decide(&site);
            }
            StatementNode::ProofOutputBindingStatement(package) => {
                walk.expr_stack.push(package.call);
            }
            StatementNode::Expression(expression) | StatementNode::Evaluate { expression, .. } => {
                walk.expr_stack.push(*expression);
            }
            StatementNode::LocalData(local) => {
                walk.expr_stack.push(local.initial_value);
            }
            StatementNode::Transition(transition) => {
                if let TransitionGuardNode::When(guard) = transition.guard {
                    walk.expr_stack.push(guard);
                }
                transition_targets = Some((transition.target, transition.continuation));
            }
        }
        if let Some(target) = call_replacement
            && let StatementNode::Call(call) =
                program.tables.bodies.statements.statement_mut(handle)
        {
            call.target_symbol = target;
        }
        if let Some((target, continuation)) = transition_targets {
            retarget_transition_target(program, target, decide, &mut walk.expr_stack);
            if continuation.is_valid() {
                retarget_transition_target(program, continuation, decide, &mut walk.expr_stack);
            }
        }
        let asm_end = walk.assembly_blocks.len();
        for index in asm_start..asm_end {
            let block_statements = walk.assembly_blocks[index];
            retarget_statement_span(program, block_statements, decide, walk, false);
        }
        walk.assembly_blocks.truncate(asm_start);
        drain_expressions(program, expr_start, decide, walk);
    }
}

fn drain_expressions(
    program: &mut SymbolResolvedTrees,
    start: usize,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
    walk: &mut CallRetargetWalk,
) {
    let end = walk.expr_stack.len();
    for index in start..end {
        let expression = walk.expr_stack[index];
        retarget_expression(program, expression, decide, walk);
    }
    walk.expr_stack.truncate(start);
}

fn retarget_transition_target(
    program: &mut SymbolResolvedTrees,
    target: TransitionTargetHandle,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
    expressions: &mut Vec<ExpressionHandle>,
) {
    let replacement = match body_statements(program).transition_target(target) {
        TransitionTargetNode::Named {
            path, arguments, ..
        } => {
            let argument_handles = body_statements(program).expression_handles(*arguments);
            expressions.extend_from_slice(argument_handles);
            let members = body_statements(program).name_path_members(path.members);
            members.last().and_then(|member| {
                decide(&CallSite {
                    target_symbol: path.symbol,
                    member,
                    receiver_symbol: path.receiver_symbol,
                    requirement_application: arena::Handle::invalid(),
                    local_receiver: members.len() == 1,
                    argument_count: argument_handles.len(),
                })
            })
        }
        TransitionTargetNode::Value(value) => {
            expressions.push(*value);
            None
        }
        TransitionTargetNode::Terminal => None,
    };
    if let Some(replacement) = replacement
        && let TransitionTargetNode::Named { path: retained, .. } = program
            .tables
            .bodies
            .statements
            .transition_target_mut(target)
    {
        if retained.head_symbol == retained.symbol {
            retained.head_symbol = replacement;
        }
        retained.symbol = replacement;
    }
}

fn retarget_expression(
    program: &mut SymbolResolvedTrees,
    mut expression: ExpressionHandle,
    decide: &mut dyn FnMut(&CallSite<'_>) -> Option<SymbolHandle>,
    walk: &mut CallRetargetWalk,
) {
    loop {
        if !expression.is_valid() || !walk.visited.insert(expression) {
            return;
        }
        enum Next {
            Done,
            One(ExpressionHandle),
            Two(ExpressionHandle, ExpressionHandle),
            Block(arena::HandleSpan<StatementNode>, ExpressionHandle),
            Stack(usize),
        }
        let mut call_replacement = None;
        let next = match body_expressions(program).expression(expression) {
            ExpressionNode::Block(block) => Next::Block(block.statement_nodes, block.tail),
            ExpressionNode::Match(dispatch) => {
                let start = walk.expr_stack.len();
                let dispatch = *dispatch;
                walk.expr_stack
                    .extend(body_expressions(program).match_subject_values(dispatch));
                for arm in program.tables.bodies.expressions.match_arms(dispatch.arms) {
                    walk.expr_stack
                        .extend(body_expressions(program).match_row_dependencies(arm));
                    walk.expr_stack.push(arm.value);
                }
                Next::Stack(start)
            }
            ExpressionNode::ArrayLiteral(values) => {
                let start = walk.expr_stack.len();
                walk.expr_stack.extend_from_slice(
                    program
                        .tables
                        .bodies
                        .expressions
                        .expression_handles(*values),
                );
                Next::Stack(start)
            }
            ExpressionNode::Atomic(atomic) => Next::Two(atomic.value, atomic.result),
            ExpressionNode::Binary(binary) => Next::Two(binary.left, binary.right),
            ExpressionNode::Cast(cast) => Next::One(cast.value),
            ExpressionNode::Call(call) => {
                let start = walk.expr_stack.len();
                if call.receiver.is_valid() {
                    walk.expr_stack.push(call.receiver);
                }
                let arguments = body_expressions(program).expression_handles(call.arguments);
                walk.expr_stack.extend_from_slice(arguments);
                let receiver_symbol = if call.receiver.is_valid() {
                    match program.tables.bodies.expressions.expression(call.receiver) {
                        ExpressionNode::Name(path) => path.symbol,
                        _ => SymbolHandle::invalid(),
                    }
                } else {
                    SymbolHandle::invalid()
                };
                let site = CallSite {
                    target_symbol: call.target_symbol,
                    member: &call.target,
                    receiver_symbol,
                    requirement_application: call.requirement_application,
                    local_receiver: !call.receiver.is_valid(),
                    argument_count: arguments.len(),
                };
                call_replacement = decide(&site);
                Next::Stack(start)
            }
            ExpressionNode::Indexed(indexed) => Next::Two(indexed.collection, indexed.index),
            ExpressionNode::Membership(membership) => Next::One(membership.value),
            ExpressionNode::Member(member) => Next::One(member.receiver),
            ExpressionNode::Borrow(inner) => Next::One(inner.target),
            ExpressionNode::Range(range) => Next::Two(range.start, range.end),
            ExpressionNode::StructLiteral(literal) => {
                let start = walk.expr_stack.len();
                walk.expr_stack.extend(
                    body_expressions(program)
                        .struct_fields(literal.fields)
                        .iter()
                        .map(|field| field.value),
                );
                Next::Stack(start)
            }
            ExpressionNode::RequirementBinding(binding) => Next::One(binding.machine),
            ExpressionNode::Unary(unary) => Next::One(unary.operand),
            ExpressionNode::SavedSubject(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => Next::Done,
        };
        if let Some(target) = call_replacement
            && let ExpressionNode::Call(call) =
                program.tables.bodies.expressions.expression_mut(expression)
        {
            call.target_symbol = target;
        }
        match next {
            Next::Done => return,
            Next::One(child) => expression = child,
            Next::Two(first, second) => {
                retarget_expression(program, first, decide, walk);
                expression = second;
            }
            Next::Block(statements, tail) => {
                retarget_statement_span(program, statements, decide, walk, false);
                expression = tail;
            }
            Next::Stack(start) => {
                drain_expressions(program, start, decide, walk);
                return;
            }
        }
    }
}

/*
    The expressions one retarget walk has already reached. The walk asked a
    `Vec` whether it held each handle, which made a program-wide contract walk
    quadratic in its expression count. Handles are dense arena positions, so one
    bit per position answers the same question in constant time; the visit
    order is unchanged because only the membership test moved.
*/
#[derive(Default)]
struct VisitedExpressions {
    words: Vec<u64>,
    /*
        Words holding a set bit, so a per-statement walk clears what it touched
        rather than the whole table.
    */
    touched: Vec<usize>,
}

impl VisitedExpressions {
    /* Mark `expression` reached; false when an earlier step reached it. */
    fn insert(&mut self, expression: ExpressionHandle) -> bool {
        let index = expression.arena_index() as usize;
        let (word, bit) = (index / 64, 1u64 << (index % 64));
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        if self.words[word] & bit != 0 {
            return false;
        }
        if self.words[word] == 0 {
            self.touched.push(word);
        }
        self.words[word] |= bit;
        true
    }

    fn clear(&mut self) {
        for word in self.touched.drain(..) {
            self.words[word] = 0;
        }
    }
}

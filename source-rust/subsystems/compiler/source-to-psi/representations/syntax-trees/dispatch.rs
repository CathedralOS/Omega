//! Structural audit of authored dispatch, before reachability, inlining or folding.
//! A machine's implicit value return is a TableTransition. Only a TableDispatch
//! represents an authored transition. Check the two forms separately.

use crate::SyntaxTrees;
use crate::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, StaticMachineArgument,
    StaticSymbolApplication,
};
use crate::statement::{StatementHandle, StatementNode, TransitionExit, TransitionGuardNode};
use crate::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use source_text::SourceSpan;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    TerminalMatch,
    TransitionInMatch,
    NonterminalTransition,
    ArmBlock,
    NestedDispatch,
    SubjectCall,
    GuardCall,
    ResultCall,
    ArgumentCall,
    OperatorCall,
}

impl Rule {
    pub fn code(self) -> &'static str {
        match self {
            Self::TerminalMatch => "terminal-match",
            Self::TransitionInMatch => "transition-in-match",
            Self::NonterminalTransition => "nonterminal-transition",
            Self::ArmBlock => "transition-arm-block",
            Self::NestedDispatch => "transition-nested-dispatch",
            Self::SubjectCall => "transition-subject-call",
            Self::GuardCall => "transition-guard-call",
            Self::ResultCall => "transition-result-call",
            Self::ArgumentCall => "transition-argument-call",
            Self::OperatorCall => "transition-operator-call",
        }
    }

    pub fn message(self) -> &'static str {
        match self {
            Self::TerminalMatch => {
                "a match must rejoin local work; use transition for machine completion"
            }
            Self::TransitionInMatch => {
                "a match cannot contain a transition; rejoin locally or use a successor"
            }
            Self::NonterminalTransition => {
                "transition must be the final executable statement of a machine"
            }
            Self::ArmBlock => {
                "a transition arm cannot contain a statement block; move branch-local work into a successor"
            }
            Self::NestedDispatch => {
                "a transition cannot contain another dispatch; move branch-local work into a successor"
            }
            Self::SubjectCall => {
                "a transition subject cannot contain a call; bind its result before dispatch"
            }
            Self::GuardCall => {
                "a transition guard cannot contain a call; preserve conditional evaluation in a successor"
            }
            Self::ResultCall => {
                "a transition result cannot contain an intermediate call; forward one entire call or use a successor"
            }
            Self::ArgumentCall => {
                "a terminal call cannot contain a call in its callee or arguments; use a successor"
            }
            Self::OperatorCall => {
                "a transition operand cannot call a user-defined operator; move the operation outside dispatch"
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Violation {
    pub rule: Rule,
    pub span: SourceSpan,
}

impl fmt::Display for Violation {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "[{}] {}", self.rule.code(), self.rule.message())
    }
}

/// The positions of an authored expression. A bare tail value completes a
/// machine, while an arm of a local match always yields to the match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Position {
    Local,
    Completion,
    Subject,
    Guard,
    Arm,
    Result,
    Argument,
}

impl Position {
    fn operand(self) -> Self {
        match self {
            Self::Completion => Self::Local,
            Self::Arm => Self::Result,
            Self::Local | Self::Subject | Self::Guard | Self::Result | Self::Argument => self,
        }
    }
}

pub fn audit_body(
    syntax: &SyntaxTrees,
    statements: &[StatementHandle],
    mut report: impl FnMut(Violation),
) {
    let mut walk = Walk {
        syntax,
        pending: Vec::new(),
        report: &mut report,
    };
    for (index, &statement) in statements.iter().enumerate() {
        let misplaced = (index + 1 != statements.len()).then_some(Rule::NonterminalTransition);
        walk.statement(statement, misplaced);
        walk.pending.reverse();
        walk.drain();
    }
}

// Expression nesting is unbounded (including chains of binary operations).
// Use an explicit stack and walk each authored operand once. In particular,
// a method receiver is already a child of its authored callee.
enum Operand<'a> {
    Expression(ExpressionHandle),
    Type(TypeReferenceHandle),
    Application(&'a StaticSymbolApplication),
}

struct Walk<'a> {
    syntax: &'a SyntaxTrees,
    pending: Vec<(Operand<'a>, Position)>,
    report: &'a mut dyn FnMut(Violation),
}

impl<'a> Walk<'a> {
    fn push(&mut self, value: ExpressionHandle, position: Position) {
        if value.is_valid() {
            self.pending.push((Operand::Expression(value), position));
        }
    }

    // Domain operands and static arguments can contain authored expressions.
    // Follow their syntax before const normalisation can erase calls or matches.
    fn push_type(&mut self, value: TypeReferenceHandle, position: Position) {
        if value.is_valid() {
            self.pending.push((Operand::Type(value), position));
        }
    }

    fn static_argument(&mut self, argument: &'a StaticMachineArgument, position: Position) {
        self.push_type(argument.type_reference, position);
        if let Some(application) = &argument.application {
            self.pending
                .push((Operand::Application(application), position));
        }
    }

    fn type_operands(&mut self, value: TypeReferenceHandle, position: Position) {
        let types = &self.syntax.type_references;
        match types.type_reference(value) {
            TypeReferenceNode::ConstExpression(expression) => self.push(*expression, position),
            TypeReferenceNode::Generic { arguments, .. } => {
                for &argument in types.type_reference_handles(*arguments) {
                    self.push_type(argument, position);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => self.push_type(*referee, position),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.push_type(*base_type, position);
                for constraint in types.constraints(*constraints) {
                    for &argument in types.type_reference_handles(constraint.arguments) {
                        self.push_type(argument, position);
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.push_type(*element_type, position);
                if let FixedArrayLength::Expression(length) = length {
                    self.push_type(*length, position);
                }
            }
            TypeReferenceNode::Slice { element_type } => self.push_type(*element_type, position),
            TypeReferenceNode::StaticSelection(path)
            | TypeReferenceNode::ConstructorCarrier(path) => {
                self.static_argument(path, position);
            }
            TypeReferenceNode::Callable { signature } => {
                let items = &self.syntax.items;
                let signature = items.state_signature(*signature);
                for &parameter in items.state_parameters(signature.parameters) {
                    self.push_type(items.state_parameter(parameter).type_reference, position);
                }
                self.push_type(signature.return_type, position);
                for span in [signature.service_reaches, signature.invokes] {
                    for &reference in types.type_reference_handles(span) {
                        self.push_type(reference, position);
                    }
                }
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    fn pattern(&mut self, pattern: MatchPattern, position: Position) {
        match pattern {
            MatchPattern::Wildcard => {}
            MatchPattern::Value(value) => self.push(value, position),
            MatchPattern::Destructure(row) => {
                self.push(row.head, position);
                self.push_type(row.application_type, position);
                for field in self.syntax.expressions.match_fields(row.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        self.push(value, position);
                    }
                }
                self.push(row.guard, position);
            }
        }
    }

    // The grammar admits statement blocks only as dispatch arms. Transition
    // blocks are diagnosed at the enclosing arm and need no cascading diagnostics.
    fn statement(&mut self, handle: StatementHandle, misplaced: Option<Rule>) {
        let table = &self.syntax.statements;
        match table.statement(handle) {
            StatementNode::Dispatch(id) => {
                let dispatch = table.dispatch(*id);
                let span = dispatch.source_span;
                if let Some(rule) = misplaced {
                    (self.report)(Violation { rule, span });
                }
                for &subject in table.expression_handles(dispatch.subjects) {
                    self.push(subject, Position::Subject);
                }
                for arm in dispatch.arms.iter() {
                    for slot in arm.patterns.iter() {
                        self.pattern(slot.pattern, Position::Guard);
                    }
                    if let TransitionGuardNode::When(guard) = arm.guard {
                        self.push(guard, Position::Guard);
                    }
                    if let Some(value) = table.transition_target(arm.target).expression() {
                        self.push(value, Position::Arm);
                    }
                }
            }
            StatementNode::Transition(id) => {
                let transition = table.transition(*id);
                for target in transition.targets() {
                    if let Some(value) = table.transition_target(target).expression() {
                        self.push(value, Position::Completion);
                    }
                }
            }
            StatementNode::Expression(value) => self.push(*value, Position::Local),
            StatementNode::Assignment(assignment) => {
                self.push(assignment.target, Position::Local);
                self.push(assignment.value, Position::Local);
            }
            StatementNode::Call(call) => self.push(call.expression, Position::Local),
            StatementNode::LocalData(local) => {
                self.push(table.local_data(*local).initial_value, Position::Local)
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                self.push(binding.call, Position::Local)
            }
            StatementNode::RootBinding(binding) => {
                let binding = table.root_binding(*binding);
                self.push(binding.receiver, Position::Local);
                self.push(binding.implementation_operand, Position::Local);
            }
            StatementNode::Assembly(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::AuthoredAssembly(_) => {}
        }
    }

    fn direct_crash(&self, statements: &[StatementHandle]) -> bool {
        // An empty arm is represented by a Terminal target, never a block.
        let [only] = statements else { return false };
        let table = &self.syntax.statements;
        matches!(table.statement(*only), StatementNode::Transition(id)
            if matches!(table.transition(*id).exit, TransitionExit::Crash(_)))
    }

    fn drain(&mut self) {
        let expressions = &self.syntax.expressions;
        let types = &self.syntax.type_references;
        while let Some((next, position)) = self.pending.pop() {
            let base = self.pending.len();
            let handle = match next {
                Operand::Expression(handle) => handle,
                Operand::Type(reference) => {
                    self.type_operands(reference, position);
                    self.pending[base..].reverse();
                    continue;
                }
                Operand::Application(application) => {
                    for argument in application.arguments.iter() {
                        self.static_argument(argument, position);
                    }
                    if let Some(member) = expressions.static_member(application.member) {
                        self.static_argument(member, position);
                    }
                    self.pending[base..].reverse();
                    continue;
                }
            };
            let violation = |rule| Violation {
                rule,
                span: expressions.source_span(handle),
            };
            let operand = position.operand();
            match expressions.expression(handle) {
                ExpressionNode::Match(dispatch) => {
                    if position == Position::Completion {
                        (self.report)(violation(Rule::TerminalMatch));
                    } else if position != Position::Local {
                        (self.report)(violation(Rule::NestedDispatch));
                    }
                    for &capture in expressions.match_captures(*dispatch) {
                        self.push(expressions.match_subject(capture).subject, Position::Local);
                    }
                    for arm in expressions.match_arms(dispatch.arms) {
                        for &pattern in expressions.match_patterns(arm.patterns) {
                            self.pattern(pattern, Position::Local);
                        }
                        self.push(arm.guard, Position::Local);
                        self.push(arm.value, Position::Local);
                    }
                }
                ExpressionNode::Block(block) => {
                    let table = &self.syntax.statements;
                    let statements = table.block_statements(block.statements);
                    if matches!(position, Position::Local | Position::Completion) {
                        for &statement in statements {
                            self.statement(statement, Some(Rule::TransitionInMatch));
                        }
                        self.push(block.tail, position);
                    } else if position != Position::Arm
                        || block.tail.is_valid()
                        || !self.direct_crash(statements)
                    {
                        (self.report)(violation(Rule::ArmBlock));
                    }
                }
                ExpressionNode::Call(call) => {
                    let rule = match position {
                        Position::Subject => Some(Rule::SubjectCall),
                        Position::Guard => Some(Rule::GuardCall),
                        Position::Result => Some(Rule::ResultCall),
                        Position::Argument => Some(Rule::ArgumentCall),
                        Position::Local | Position::Completion | Position::Arm => None,
                    };
                    if let Some(rule) = rule {
                        (self.report)(violation(rule));
                    }
                    let child = if position == Position::Arm {
                        Position::Argument
                    } else {
                        operand
                    };
                    self.push(
                        if call.callee.is_valid() {
                            call.callee
                        } else {
                            call.receiver
                        },
                        child,
                    );
                    for argument in call.machine_arguments.iter() {
                        self.static_argument(argument, child);
                    }
                    for &argument in expressions.expression_handles(call.arguments) {
                        self.push(argument, child);
                    }
                }
                ExpressionNode::Unary(node) => self.push(node.operand, operand),
                ExpressionNode::Binary(node) => {
                    self.push(node.left, operand);
                    self.push(node.right, operand);
                }
                ExpressionNode::Cast(id) => {
                    let cast = expressions.cast(*id);
                    self.push(cast.value, operand);
                    self.push_type(cast.target_type, operand);
                    for &argument in types.type_reference_handles(cast.semantic_domain_arguments) {
                        self.push_type(argument, operand);
                    }
                }
                ExpressionNode::Borrow(node) => self.push(node.target, operand),
                ExpressionNode::Indexed(node) => {
                    self.push(node.collection, operand);
                    self.push(node.index, operand);
                }
                ExpressionNode::Range(node) => {
                    self.push(node.start, operand);
                    self.push(node.end, operand);
                }
                ExpressionNode::Membership(id) => {
                    let membership = expressions.membership(*id);
                    self.push(membership.value, operand);
                    for &argument in types.type_reference_handles(membership.domain_arguments) {
                        self.push_type(argument, operand);
                    }
                }
                ExpressionNode::Member(id) => self.push(expressions.member(*id).receiver, operand),
                ExpressionNode::Atomic(node) => {
                    self.push(node.value, operand);
                    self.push(node.result, operand);
                }
                ExpressionNode::RequirementBinding(node) => {
                    self.push(node.machine, operand);
                    for &argument in types.type_reference_handles(node.trait_arguments) {
                        self.push_type(argument, operand);
                    }
                }
                ExpressionNode::ArrayLiteral(values) => {
                    for &value in expressions.expression_handles(*values) {
                        self.push(value, operand);
                    }
                }
                ExpressionNode::StructLiteral(id) => {
                    let literal = expressions.struct_literal(*id);
                    self.push_type(literal.application_type, operand);
                    for field in expressions.struct_fields(literal.fields) {
                        self.push(field.value, operand);
                    }
                }
                ExpressionNode::Name { application, .. } => {
                    if let Some(application) = application {
                        self.pending
                            .push((Operand::Application(application), operand));
                    }
                }
                ExpressionNode::TypeExpression(reference)
                | ExpressionNode::ZeroValue(reference) => {
                    self.push_type(*reference, operand);
                }
                ExpressionNode::SavedSubject(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::String(_) => {}
            }
            self.pending[base..].reverse();
        }
    }
}

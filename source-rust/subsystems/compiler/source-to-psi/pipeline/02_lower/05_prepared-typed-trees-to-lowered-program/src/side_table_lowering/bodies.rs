//! Stage 05 machine body lowering directly from frozen `SyntaxTrees` and Stage 02–04
//! additive side-tables into `crate::body::Body` (zero AST cloning).

use arena::IdTable;
use prepared_source::side_table::{PreparedConstValue, SpecId};
use semantic_vocabulary::{
    CrashCause, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerValue, MachineId, ScalarType,
};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchPattern, UnaryOperator,
};
use syntax_trees::item::{CrashCause as SyntaxCrashCause, Item};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use terminal_check_tables::{Checked, Construct};

use super::context::{LoweredMachinePlan, SideTableContext};
use super::declarations::substitute_generic_param_type;
use crate::body::{
    ArmGuard, Body, CallTarget, CaseSelector, Expression, ExpressionKind, Policy, Signature,
    Statement, Strict, Target, ValueType,
};
use crate::{SourceOrigin, Unserved, refuse};

/// Lowers every planned machine/specialization body into `IdTable<MachineId, Body>`.
pub(crate) fn lower_machine_bodies(
    context: &SideTableContext<'_>,
    signatures: &IdTable<MachineId, Signature>,
) -> Checked<IdTable<MachineId, Body>> {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();

    for plan in &context.machine_plans {
        let signature = signatures.get(plan.machine_id).ok_or_else(|| {
            refuse(
                plan.machine_id,
                Construct::Machine,
                Unserved::Machine("missing lowered signature for planned machine"),
            )
        })?;
        let body = lower_single_machine(context, *plan, signature)?;
        let pushed_id = bodies.push(body);
        debug_assert_eq!(pushed_id, plan.machine_id);
    }

    Ok(bodies)
}

/// Flat binding table mapping local/parameter `SymbolId`s and names to Stage 05 body slots
/// (zero `HashMap`/`BTreeMap`).
struct SlotScope {
    slots: Vec<ValueType>,
    symbol_slots: Vec<(u32, usize)>,
    name_slots: Vec<(String, usize)>,
}

impl SlotScope {
    fn new(formal_types: &[ValueType]) -> Self {
        Self {
            slots: formal_types.to_vec(),
            symbol_slots: Vec::with_capacity(formal_types.len() + 8),
            name_slots: Vec::with_capacity(formal_types.len() + 8),
        }
    }

    fn bind_formal(&mut self, slot: usize, symbol_id: Option<u32>, name: String) {
        if let Some(symbol_id) = symbol_id
            && symbol_id != 0
        {
            self.symbol_slots.push((symbol_id, slot));
        }
        self.name_slots.push((name, slot));
    }

    fn push_local(&mut self, value_type: ValueType, symbol_id: Option<u32>, name: String) -> usize {
        let slot = self.slots.len();
        self.slots.push(value_type);
        self.bind_formal(slot, symbol_id, name);
        slot
    }

    fn lookup_symbol(&self, symbol_id: u32) -> Option<usize> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_slots
            .iter()
            .rev()
            .find_map(|&(bound_sym, slot)| (bound_sym == symbol_id).then_some(slot))
    }

    fn lookup_name(&self, name: &str) -> Option<usize> {
        self.name_slots
            .iter()
            .rev()
            .find_map(|(bound_name, slot)| (bound_name == name).then_some(*slot))
    }
}

struct BodyLowerer<'a> {
    context: &'a SideTableContext<'a>,
    machine_id: MachineId,
    active_spec: Option<SpecId>,
    spec_type_args: &'a [u32],
    scope: SlotScope,
    has_result: bool,
}

fn lower_single_machine(
    context: &SideTableContext<'_>,
    plan: LoweredMachinePlan,
    signature: &Signature,
) -> Checked<Body> {
    let Item::Machine(machine_decl) = context.syntax.items.item(plan.item_handle) else {
        return Err(refuse(
            plan.machine_id,
            Construct::Machine,
            Unserved::Machine("planned item handle is not a Machine"),
        ));
    };

    let states = context.syntax.items.state_handles(machine_decl.states);
    let Some(&first_state_handle) = states.first() else {
        return Ok(Body {
            assembly_target_requirement: Default::default(),
            slots: signature.parameters.clone(),
            statements: Vec::new(),
        });
    };
    let state = context.syntax.items.state(first_state_handle);
    let spec_type_args = plan
        .spec_id
        .map(|spec_id| context.prepared.specialization_type_args(spec_id))
        .unwrap_or(&[]);

    let mut scope = SlotScope::new(&signature.parameters);
    let param_handles = context.syntax.items.state_parameters(state.parameters);
    for (position, &param_handle) in param_handles.iter().enumerate() {
        let param = context.syntax.items.state_parameter(param_handle);
        let param_name = param.name.as_str(context.syntax).to_owned();
        scope.bind_formal(position, None, param_name);
    }

    let mut lowerer = BodyLowerer {
        context,
        machine_id: plan.machine_id,
        active_spec: plan.spec_id,
        spec_type_args,
        scope,
        has_result: signature.result.is_some(),
    };

    let statement_handles = context.syntax.items.statements(state.statements);
    let mut lowered_statements = Vec::with_capacity(statement_handles.len());
    for (index, &statement_handle) in statement_handles.iter().enumerate() {
        let is_tail = index + 1 == statement_handles.len();
        lowerer.lower_statement(statement_handle, is_tail, &mut lowered_statements)?;
    }

    Ok(Body {
        assembly_target_requirement: state.assembly_target_requirement,
        slots: lowerer.scope.slots,
        statements: lowered_statements,
    })
}

impl<'a> BodyLowerer<'a> {
    fn origin_for_expression(&self, handle: ExpressionHandle) -> SourceOrigin {
        if handle.is_valid() {
            let span = self.context.syntax.expressions.source_span(handle);
            SourceOrigin::of(span)
        } else {
            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
        }
    }

    fn expression_value_type(&self, handle: ExpressionHandle) -> Checked<Option<ValueType>> {
        let Some(raw_type_id) = self
            .context
            .effective_expression_type(self.active_spec, handle)
        else {
            return Ok(None);
        };
        let concrete_type_id =
            substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args);
        self.context.lower_type(self.machine_id, concrete_type_id)
    }

    fn lower_statement(
        &mut self,
        statement_handle: StatementHandle,
        is_tail: bool,
        out: &mut Vec<Statement>,
    ) -> Checked<()> {
        let node = self.context.syntax.statements.statement(statement_handle);
        match node {
            StatementNode::LocalData(local) => {
                let raw_type_id = self
                    .context
                    .local_statement_type(statement_handle, local.type_reference)
                    .or_else(|| {
                        if local.initial_value.is_valid() {
                            self.context
                                .effective_expression_type(self.active_spec, local.initial_value)
                        } else {
                            None
                        }
                    })
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Statement("local binding missing TypeId in TypedSideTable"),
                        )
                    })?;
                let concrete_type_id =
                    substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args);
                let value_type = self
                    .context
                    .lower_type(self.machine_id, concrete_type_id)?
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Statement("unit local binding not supported"),
                        )
                    })?;
                let local_symbol = self
                    .context
                    .resolved
                    .local_symbol(self.context.dense_index, statement_handle)
                    .map(|symbol| symbol.raw());
                let local_name = local.name.as_str(self.context.syntax).to_owned();
                let slot = self.scope.push_local(value_type, local_symbol, local_name);

                if local.initial_value.is_valid() {
                    let init_expr = self.lower_expression(local.initial_value)?;
                    if local.relevance == language_core::BindingRelevance::Erased {
                        out.push(Statement::Witness {
                            slot,
                            term: init_expr,
                        });
                    } else {
                        out.push(Statement::Bind {
                            slot,
                            value: init_expr,
                        });
                    }
                } else {
                    let home = match value_type {
                        ValueType::Scalar(scalar, _) => Some(format!("{scalar:?}")),
                        ValueType::Record(..) | ValueType::Rigid(_) => None,
                    };
                    out.push(Statement::Declare {
                        slot,
                        home,
                        source: SourceOrigin::of(local.name.source_span()),
                    });
                }
                Ok(())
            }
            StatementNode::Assignment(assignment) => {
                let value = self.lower_expression(assignment.value)?;
                let target_expr = self.lower_expression(assignment.target)?;
                if let ExpressionKind::Slot(slot) = target_expr.kind {
                    out.push(Statement::Bind { slot, value });
                } else {
                    out.push(Statement::Store {
                        slot_home: None,
                        destination: target_expr,
                        value,
                        source: self.origin_for_expression(assignment.target),
                    });
                }
                Ok(())
            }
            StatementNode::Call(call) => {
                let expression = self.lower_expression(call.expression)?;
                if is_tail && !call.discards_result && self.has_result {
                    let source = expression.source;
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::Value(expression),
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: call.discards_result,
                    });
                }
                Ok(())
            }
            StatementNode::Expression(expr_handle) => {
                let expression = self.lower_expression(*expr_handle)?;
                if is_tail {
                    let source = expression.source;
                    let target = if expression.result.is_some() {
                        Target::Value(expression)
                    } else {
                        out.push(Statement::Evaluate {
                            expression,
                            discards_result: false,
                        });
                        Target::Unit
                    };
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target,
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: false,
                    });
                }
                Ok(())
            }
            StatementNode::Transition(transition) => {
                let guard = match transition.guard {
                    TransitionGuardNode::Always => ArmGuard::Always,
                    TransitionGuardNode::When(condition) => {
                        let condition_expr = self.lower_expression(condition)?;
                        if transition.ends_dispatch {
                            ArmGuard::Final(condition_expr)
                        } else {
                            ArmGuard::When(condition_expr)
                        }
                    }
                };
                let target = match transition.exit {
                    TransitionExit::Crash(cause) => Target::Crash(lower_crash_cause(cause)),
                    TransitionExit::Ordinary => self.lower_transition_target(transition.target)?,
                };
                out.push(Statement::Arm {
                    guard,
                    target,
                    source: SourceOrigin::of(transition.source_span),
                });
                Ok(())
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self.context.syntax.statements.dispatch(*dispatch_handle);
                let subjects = self
                    .context
                    .syntax
                    .statements
                    .expression_handles(dispatch.subjects);
                if subjects.is_empty() {
                    // Guard-only transition { cond -> target, _ -> fallback }
                    for arm in &dispatch.arms {
                        let guard = match arm.guard {
                            TransitionGuardNode::Always => ArmGuard::Always,
                            TransitionGuardNode::When(condition) => {
                                ArmGuard::When(self.lower_expression(condition)?)
                            }
                        };
                        let target = self.lower_transition_target(arm.target)?;
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: SourceOrigin::of(arm.source_span),
                        });
                    }
                    return Ok(());
                }
                if subjects.len() == 1 {
                    let subject_expr = self.lower_expression(subjects[0])?;
                    if let Some(ValueType::Record(record_id, _, _)) = subject_expr.result {
                        let mut arms = Vec::new();
                        let mut default_arm = None;
                        for arm in &dispatch.arms {
                            let target = self.lower_transition_target(arm.target)?;
                            let arm_origin = SourceOrigin::of(arm.source_span);
                            match arm.patterns.first().map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => {
                                    default_arm = Some((target, arm_origin));
                                }
                                Some(MatchPattern::Destructure(destructure)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, destructure.head)?;
                                    let guard_expr = if destructure.guard.is_valid() {
                                        Some(Box::new(self.lower_expression(destructure.guard)?))
                                    } else {
                                        None
                                    };
                                    arms.push((
                                        CaseSelector {
                                            case: case_index,
                                            condition: guard_expr,
                                        },
                                        target,
                                        arm_origin,
                                    ));
                                }
                                Some(MatchPattern::Value(pattern_expr)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, pattern_expr)?;
                                    arms.push((CaseSelector::tag(case_index), target, arm_origin));
                                }
                            }
                        }
                        out.push(Statement::Dispatch {
                            subject: subject_expr,
                            arms,
                            default: default_arm,
                            source: SourceOrigin::of(dispatch.source_span),
                        });
                        return Ok(());
                    }

                    // Scalar dispatch: lower each arm as a guarded Statement::Arm.
                    for arm in &dispatch.arms {
                        let target = self.lower_transition_target(arm.target)?;
                        let arm_origin = SourceOrigin::of(arm.source_span);
                        let guard = match arm.patterns.first().map(|pat| pat.pattern) {
                            None | Some(MatchPattern::Wildcard) => match arm.guard {
                                TransitionGuardNode::Always => ArmGuard::Always,
                                TransitionGuardNode::When(condition) => {
                                    ArmGuard::When(self.lower_expression(condition)?)
                                }
                            },
                            Some(MatchPattern::Value(pattern_expr)) => {
                                let rhs = self.lower_expression(pattern_expr)?;
                                let lhs = subject_expr.clone();
                                let eq_expr = Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Strict {
                                        operation: Strict::Equal,
                                        policy: None,
                                        left: Box::new(lhs),
                                        right: Box::new(rhs),
                                    },
                                    result: Some(ValueType::plain(ScalarType::Boolean)),
                                    source: arm_origin,
                                };
                                ArmGuard::When(eq_expr)
                            }
                            Some(MatchPattern::Destructure(_)) => {
                                return Err(refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Transition("destructure pattern on scalar dispatch"),
                                ));
                            }
                        };
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: arm_origin,
                        });
                    }
                    return Ok(());
                }
                Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Transition("multi-subject dispatch on side-table path"),
                ))
            }
            _ => Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Statement("statement variant not yet lowered on side-table path"),
            )),
        }
    }

    fn lower_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
    ) -> Checked<Target> {
        if !target_handle.is_valid() {
            return Ok(Target::Unit);
        }
        match self
            .context
            .syntax
            .statements
            .transition_target(target_handle)
        {
            TransitionTargetNode::Terminal => Ok(Target::Unit),
            TransitionTargetNode::Value(expr_handle) | TransitionTargetNode::Named(expr_handle) => {
                if !expr_handle.is_valid() {
                    return Ok(Target::Unit);
                }
                let expr = self.lower_expression(*expr_handle)?;
                if expr.result.is_some() {
                    Ok(Target::Value(expr))
                } else {
                    Ok(Target::Unit)
                }
            }
        }
    }

    fn lower_expression(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        let source = self.origin_for_expression(handle);
        let result_type = self.expression_value_type(handle)?;

        // Stage 04 folded constants take priority: zero re-evaluation on the lowering cliff.
        if let Some(const_value) = self
            .context
            .effective_expression_const(self.active_spec, handle)
            && let Some(folded) = self.lower_prepared_const(const_value, result_type, source)?
        {
            return Ok(folded);
        }

        let node = self.context.syntax.expressions.expression(handle);
        match node {
            ExpressionNode::Boolean(value) => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(*value),
                result: Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Boolean))),
                source,
            }),
            ExpressionNode::Integer(literal) => {
                let effective_type = result_type.unwrap_or_else(|| {
                    let default_u64 =
                        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64)
                            .expect("u64");
                    ValueType::plain(ScalarType::Integer(default_u64))
                });
                let integer_value = integer_value_from_literal(literal, effective_type)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("integer literal exceeds i128/u128 carrier"),
                        )
                    })?;
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(integer_value),
                    result: Some(effective_type),
                    source,
                })
            }
            ExpressionNode::Float(spelling) => {
                let format = match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::IeeeFloat(fmt)) => fmt,
                    _ => IeeeFloatFormat::Binary64,
                };
                let parsed = spelling
                    .as_str(self.context.syntax)
                    .parse::<f64>()
                    .map_err(|_| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("invalid float literal spelling"),
                        )
                    })?;
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => {
                        IeeeFloatValue::Binary32((parsed as f32).to_bits())
                    }
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(parsed.to_bits()),
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Float(ieee),
                    result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                })
            }
            ExpressionNode::String(bytes) => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::ByteLiteral(bytes.to_vec()),
                result: result_type,
                source,
            }),
            ExpressionNode::ZeroValue(_) => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Zero,
                result: result_type,
                source,
            }),
            ExpressionNode::ArrayLiteral(elements_span) => {
                let mut elements = Vec::new();
                for &element_handle in self
                    .context
                    .syntax
                    .expressions
                    .expression_handles(*elements_span)
                {
                    elements.push(self.lower_expression(element_handle)?);
                }
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Array { elements },
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Name { members, .. } => {
                let symbol = self
                    .context
                    .effective_expression_symbol(self.active_spec, handle);
                if let Some(symbol_id) = symbol {
                    // 1. Local or formal slot bound by Stage 02 SymbolId.
                    if let Some(slot) = self.scope.lookup_symbol(symbol_id.raw()) {
                        let slot_type = result_type.or_else(|| self.scope.slots.get(slot).copied());
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: slot_type,
                            source,
                        });
                    }
                    // 2. Stage 04 folded declaration constant.
                    if let Some(const_value) =
                        self.context.prepared.symbol_const_value(symbol_id.raw())
                        && let Some(folded) =
                            self.lower_prepared_const(const_value, result_type, source)?
                    {
                        return Ok(folded);
                    }
                }
                // 3. Fallback by written identifier name for formals/locals or nullary sum cases.
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(*members);
                if path.len() == 1 {
                    let ident_name = path[0].as_str(self.context.syntax);
                    if let Some(slot) = self.scope.lookup_name(ident_name) {
                        let slot_type = result_type.or_else(|| self.scope.slots.get(slot).copied());
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: slot_type,
                            source,
                        });
                    }
                }
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && let Some(last_ident) = path.last()
                    && let Some(metadata) = self.context.record_metadata_for(record_id)
                    && let Some(case_index) = metadata
                        .case_names
                        .iter()
                        .position(|name| name == last_ident.as_str(self.context.syntax))
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Case {
                            mutable_omission: None,
                            case: case_index,
                            fields: Vec::new(),
                            erased: Vec::new(),
                        },
                        result: result_type,
                        source,
                    });
                }
                Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unresolved identifier in side-table lowering"),
                ))
            }
            ExpressionNode::Binary(binary) => {
                let left = self.lower_expression(binary.left)?;
                let right = self.lower_expression(binary.right)?;
                match binary.operator {
                    BinaryOperator::And => Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::ShortCircuit {
                            conjunction: true,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source,
                    }),
                    BinaryOperator::Or => Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::ShortCircuit {
                            conjunction: false,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source,
                    }),
                    other => {
                        let strict_op = lower_binary_operator(other);
                        let policy = Policy::of_domain(binary.policy);
                        let effective_result = if strict_op.is_comparison() {
                            Some(ValueType::plain(ScalarType::Boolean))
                        } else {
                            result_type.or(left.result)
                        };
                        Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Strict {
                                operation: strict_op,
                                policy,
                                left: Box::new(left),
                                right: Box::new(right),
                            },
                            result: effective_result,
                            source,
                        })
                    }
                }
            }
            ExpressionNode::Unary(unary) => {
                let operand = self.lower_expression(unary.operand)?;
                let kind = match unary.operator {
                    UnaryOperator::LogicalNot => ExpressionKind::Not(Box::new(operand)),
                    UnaryOperator::BitwiseNot => ExpressionKind::BitwiseNot(Box::new(operand)),
                    UnaryOperator::Dereference => ExpressionKind::Referent(Box::new(operand)),
                };
                Ok(Expression {
                    call_context: None,
                    kind,
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Cast(cast) => {
                let operand = self.lower_expression(cast.value)?;
                let target_type = result_type.or_else(|| {
                    self.context
                        .type_reference_type(cast.target_type)
                        .and_then(|ty| {
                            let concrete = substitute_generic_param_type(
                                self.context,
                                ty,
                                self.spec_type_args,
                            );
                            self.context
                                .lower_type(self.machine_id, concrete)
                                .ok()
                                .flatten()
                        })
                });
                let kind = if cast.domain != numerics::arithmetic::ArithmeticDomain::Exact {
                    ExpressionKind::Requalify(Box::new(operand))
                } else {
                    ExpressionKind::Cast(Box::new(operand))
                };
                Ok(Expression {
                    call_context: None,
                    kind,
                    result: target_type,
                    source,
                })
            }
            ExpressionNode::Call(call) => {
                let target_machine = self
                    .context
                    .resolve_call_machine(self.active_spec, handle, call.callee)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        )
                    })?;
                let mut arguments = Vec::new();
                if call.receiver.is_valid() {
                    arguments.push(self.lower_expression(call.receiver)?);
                }
                for &arg_handle in self
                    .context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                {
                    arguments.push(self.lower_expression(arg_handle)?);
                }
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Call {
                        callee: CallTarget::Machine(target_machine),
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                        arguments,
                        designated: None,
                    },
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::StructLiteral(literal) => {
                let Some(ValueType::Record(record_id, _, _)) = result_type else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("struct literal missing Record result type"),
                    ));
                };
                let metadata = self
                    .context
                    .record_metadata_for(record_id)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("missing metadata for RecordType"),
                        )
                    })?
                    .clone();
                let literal_fields = self
                    .context
                    .syntax
                    .expressions
                    .struct_fields(literal.fields);

                if !metadata.case_names.is_empty() {
                    // Sum case construction: `Choice::B { v: 10 }`
                    let ctor_name = literal.constructor_name.as_str(self.context.syntax);
                    let case_name = ctor_name.rsplit("::").next().unwrap_or(ctor_name);
                    let case_index = metadata
                        .case_names
                        .iter()
                        .position(|name| name == case_name)
                        .ok_or_else(|| {
                            refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression("unknown sum case in struct literal"),
                            )
                        })?;
                    let payload_names = &metadata.case_field_names[case_index];
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        let field_index = payload_names
                            .iter()
                            .position(|name| name == field_name)
                            .unwrap_or(ordinal);
                        let value = self.lower_expression(field.value)?;
                        fields.push((field_index, value));
                    }
                    Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Case {
                            mutable_omission: None,
                            case: case_index,
                            fields,
                            erased: Vec::new(),
                        },
                        result: result_type,
                        source,
                    })
                } else {
                    // Record construction: `Point { x: 1, y: 2 }`
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        let field_index = metadata
                            .field_names
                            .iter()
                            .position(|name| name == field_name)
                            .unwrap_or(ordinal);
                        let value = self.lower_expression(field.value)?;
                        fields.push((field_index, value));
                    }
                    Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Record {
                            mutable_omission: None,
                            package_witnesses: Vec::new(),
                            fields,
                            erased: Vec::new(),
                        },
                        result: result_type,
                        source,
                    })
                }
            }
            ExpressionNode::Member(member) => {
                let base = self.lower_expression(member.receiver)?;
                let Some(ValueType::Record(record_id, _, _)) = base.result else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("member access on non-record receiver"),
                    ));
                };
                let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("missing record metadata for member access"),
                    )
                })?;
                let field_index = if let Some(position) = member.position {
                    position as usize
                } else {
                    let member_name = member.member.as_str(self.context.syntax);
                    metadata
                        .field_names
                        .iter()
                        .position(|name| name == member_name)
                        .ok_or_else(|| {
                            refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression("unknown field name on record"),
                            )
                        })?
                };
                let effective_result = result_type.or_else(|| {
                    self.context
                        .records
                        .get(record_id)
                        .and_then(|record| record.fields().get(field_index))
                        .map(|field| field.value_type)
                });
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Field {
                        base: Box::new(base),
                        field: field_index,
                    },
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::Borrow(borrow) => {
                let place = self.lower_expression(borrow.target)?;
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: borrow.access,
                        place: Box::new(place),
                        home: None,
                        window: None,
                    },
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Block(block) => {
                let mut block_statements = Vec::new();
                for &stmt_handle in self
                    .context
                    .syntax
                    .statements
                    .block_statements(block.statements)
                {
                    self.lower_statement(stmt_handle, false, &mut block_statements)?;
                }
                let value = if block.tail.is_valid() {
                    Some(Box::new(self.lower_expression(block.tail)?))
                } else {
                    None
                };
                let effective_result =
                    result_type.or_else(|| value.as_deref().and_then(|v| v.result));
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Block {
                        statements: block_statements,
                        value,
                    },
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::Membership(membership) => {
                let subject = self.lower_expression(membership.value)?;
                let Some(ValueType::Record(record_id, _, _)) = subject.result else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("membership check on non-sum subject"),
                    ));
                };
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(membership.domain);
                let last_name = path
                    .last()
                    .map(|ident| ident.as_str(self.context.syntax))
                    .unwrap_or("");
                let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("missing sum metadata for membership check"),
                    )
                })?;
                let case_index = metadata
                    .case_names
                    .iter()
                    .position(|name| name == last_name)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("unknown sum case in membership expression"),
                        )
                    })?;
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::IsCase {
                        subject: Box::new(subject),
                        case: case_index,
                    },
                    result: Some(ValueType::plain(ScalarType::Boolean)),
                    source,
                })
            }
            _ => Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("expression variant not yet lowered on side-table path"),
            )),
        }
    }

    fn lower_prepared_const(
        &self,
        const_value: PreparedConstValue,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        match const_value {
            PreparedConstValue::Uint(value) => {
                let effective_type = result_type.unwrap_or_else(|| {
                    let default_u64 =
                        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64)
                            .expect("u64");
                    ValueType::plain(ScalarType::Integer(default_u64))
                });
                let int_val = match effective_type.scalar().and_then(|s| s.as_integer()) {
                    Some(int_ty) if int_ty.sign() == IntegerSign::Signed => {
                        IntegerValue::Signed(i128::from(value))
                    }
                    _ => IntegerValue::Unsigned(u128::from(value)),
                };
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(int_val),
                    result: Some(effective_type),
                    source,
                }))
            }
            PreparedConstValue::Int(value) => {
                let effective_type = result_type.unwrap_or_else(|| {
                    let default_i64 =
                        semantic_vocabulary::IntegerType::new(IntegerSign::Signed, 64)
                            .expect("i64");
                    ValueType::plain(ScalarType::Integer(default_i64))
                });
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(IntegerValue::Signed(i128::from(value))),
                    result: Some(effective_type),
                    source,
                }))
            }
            PreparedConstValue::Bool(value) => Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(value),
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source,
            })),
            PreparedConstValue::FloatBits(bits) => {
                let format = match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::IeeeFloat(fmt)) => fmt,
                    _ => IeeeFloatFormat::Binary64,
                };
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(bits as u32),
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
                };
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Float(ieee),
                    result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                }))
            }
            PreparedConstValue::NullaryCase { .. } | PreparedConstValue::EvaluatedRef { .. } => {
                Ok(None)
            }
        }
    }

    fn resolve_case_index(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        pattern_expr: ExpressionHandle,
    ) -> Checked<usize> {
        let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Transition("missing sum metadata for dispatch case"),
            )
        })?;
        if let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(pattern_expr)
        {
            let path = self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members);
            if let Some(last) = path.last() {
                let case_name = last.as_str(self.context.syntax);
                if let Some(index) = metadata
                    .case_names
                    .iter()
                    .position(|name| name == case_name)
                {
                    return Ok(index);
                }
            }
        }
        Err(refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Transition("unresolved sum case pattern in dispatch"),
        ))
    }
}

fn lower_crash_cause(cause: SyntaxCrashCause) -> CrashCause {
    match cause {
        SyntaxCrashCause::Trap => CrashCause::Trap,
        SyntaxCrashCause::Abort => CrashCause::Abort,
    }
}

fn lower_binary_operator(operator: BinaryOperator) -> Strict {
    match operator {
        BinaryOperator::Add => Strict::Add,
        BinaryOperator::Subtract => Strict::Subtract,
        BinaryOperator::Multiply => Strict::Multiply,
        BinaryOperator::Divide => Strict::Divide,
        BinaryOperator::Modulo => Strict::Remainder,
        BinaryOperator::ShiftLeft => Strict::ShiftLeft,
        BinaryOperator::ShiftRight => Strict::ShiftRight,
        BinaryOperator::BitwiseAnd => Strict::BitwiseAnd,
        BinaryOperator::BitwiseOr => Strict::BitwiseOr,
        BinaryOperator::BitwiseXor => Strict::BitwiseXor,
        BinaryOperator::Equal => Strict::Equal,
        BinaryOperator::NotEqual => Strict::NotEqual,
        BinaryOperator::Less => Strict::Less,
        BinaryOperator::LessOrEqual => Strict::LessOrEqual,
        BinaryOperator::Greater => Strict::Greater,
        BinaryOperator::GreaterOrEqual => Strict::GreaterOrEqual,
        BinaryOperator::And | BinaryOperator::Or => unreachable!("short-circuit handled above"),
    }
}

fn integer_value_from_literal(
    literal: &numeric_literals::IntegerLiteral,
    value_type: ValueType,
) -> Option<IntegerValue> {
    let raw_i64 = literal.value_i64()?;
    let is_signed = value_type
        .scalar()
        .and_then(|scalar| scalar.as_integer())
        .is_some_and(|int_type| int_type.sign() == IntegerSign::Signed);
    if is_signed {
        Some(IntegerValue::Signed(i128::from(raw_i64)))
    } else {
        let unsigned = u128::try_from(raw_i64).ok()?;
        Some(IntegerValue::Unsigned(unsigned))
    }
}

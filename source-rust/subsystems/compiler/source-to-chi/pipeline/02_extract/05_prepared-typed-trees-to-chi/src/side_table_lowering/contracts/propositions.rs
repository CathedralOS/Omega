// Core proposition and scalar-term lowering, contract place resolution, arithmetic policy inference, and compile-time const bindings.

use super::*;

pub(super) fn lower_proposition_into(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
    out: &mut Vec<Proposition>,
) -> Checked<()> {
    let mut prop = lower_proposition(context, scope, expression_handle)?;
    push_flattened_proposition(&mut prop, out);
    Ok(())
}

pub(super) fn push_flattened_proposition(prop: &mut Proposition, out: &mut Vec<Proposition>) {
    match prop {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => {
            for part in parts.iter_mut() {
                push_flattened_proposition(part, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn assembly_effect(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<symbol_resolved_trees::side_table::AssemblyEffect> {
    let symbol = context.effective_expression_symbol(None, expression)?;
    context
        .resolved
        .assembly_effects
        .iter()
        .find_map(|&(candidate, effect)| (candidate == symbol).then_some(effect))
}

pub(super) fn lower_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Checked<Proposition> {
    let node = context
        .syntax
        .expressions
        .expression(expression_handle)
        .clone();
    match node {
        ExpressionNode::Boolean(true) => Ok(Proposition::Truth),
        ExpressionNode::Boolean(false) => Ok(Proposition::Falsehood),
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::And => {
                let left = lower_proposition(context, scope, bin.left)?;
                if matches!(left, Proposition::Falsehood) {
                    return Ok(left);
                }
                // Propagate a sum-variant membership and prior conjunct premises established on
                // the left into the right conjunct so payload projections and clause call
                // preconditions see the left condition.
                let mut right_scope = if let Some(case_id) = active_case_from_proposition(&left) {
                    scope.with_active_case(case_id)
                } else {
                    scope.clone()
                };
                let mut left_premises = left.clone();
                push_flattened_proposition(&mut left_premises, &mut right_scope.premises);
                let right = lower_proposition(context, &right_scope, bin.right)?;
                let mut parts = Vec::new();
                push_flattened_conjunction(left, &mut parts);
                push_flattened_conjunction(right, &mut parts);
                crate::canonical::conjunction(parts, scope.machine_id)
            }
            BinaryOperator::Or => {
                let left = lower_proposition(context, scope, bin.left)?;
                let mut right_scope = scope.clone();
                let mut negated_left = negate_proposition_for_premise(&left);
                push_flattened_proposition(&mut negated_left, &mut right_scope.premises);
                let right = lower_proposition(context, &right_scope, bin.right)?;
                let mut parts = Vec::new();
                push_flattened_disjunction(left, &mut parts);
                push_flattened_disjunction(right, &mut parts);
                crate::canonical::disjunction(parts, scope.machine_id)
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                if let ExpressionNode::Match(match_expr) =
                    context.syntax.expressions.expression(bin.left).clone()
                {
                    return lower_match_comparison(
                        context,
                        scope,
                        match_expr,
                        bin.operator,
                        bin.right,
                        true,
                    );
                }
                if let ExpressionNode::Match(match_expr) =
                    context.syntax.expressions.expression(bin.right).clone()
                {
                    return lower_match_comparison(
                        context,
                        scope,
                        match_expr,
                        bin.operator,
                        bin.left,
                        false,
                    );
                }
                lower_binary_comparison(context, scope, bin.operator, bin.left, bin.right)
            }
            _ => Err(
                Unserved::Expression("unsupported binary operator in contract proposition")
                    .at_machine(scope.machine_id),
            ),
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            let inner = lower_proposition(context, scope, unary.operand)?;
            Ok(Proposition::Implication {
                premise: Box::new(inner),
                conclusion: Box::new(Proposition::Falsehood),
            })
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = context.syntax.expressions.membership(membership_handle);
            let domain_members = context
                .syntax
                .expressions
                .identifier_path_members(membership.domain);
            if let Some(domain_def) = resolve_membership_domain(
                context,
                domain_members,
                membership.value,
                Some(expression_handle),
            ) {
                let mut parts = Vec::new();
                expand_domain_facts_with_args(
                    context,
                    scope,
                    membership.value,
                    domain_def,
                    membership.domain_arguments,
                    &mut parts,
                )?;
                return if parts.is_empty() {
                    Ok(Proposition::Truth)
                } else {
                    crate::canonical::conjunction(parts, scope.machine_id)
                };
            }
            let domain_name = domain_members
                .last()
                .map(|ident| ident.as_str(context.syntax).to_owned())
                .unwrap_or_default();
            if context.is_declared_domain_name(&domain_name) {
                return Ok(Proposition::Truth);
            }
            if let Some(prop) = try_lower_structural_case_membership(
                context,
                scope,
                membership.value,
                &domain_name,
                context
                    .resolved
                    .expression_symbol(context.dense_index, expression_handle),
            )? {
                return Ok(prop);
            }
            Err(
                Unserved::Expression("unknown domain in contract membership expression")
                    .at_machine(scope.machine_id),
            )
        }
        ExpressionNode::Call(call) => {
            if let Some(effect) = assembly_effect(context, expression_handle) {
                use symbol_resolved_trees::side_table::AssemblyEffect;
                let invalid = || {
                    Unserved::Expression("invalid checked assembly effect operands")
                        .at_machine(scope.machine_id)
                };
                let [first, second] = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                else {
                    return Err(invalid());
                };
                let unsigned = |argument, width| {
                    let scalar = ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, width).map_err(|_| invalid())?,
                    );
                    let (term, actual) = lower_scalar_term(context, scope, argument, Some(scalar))?;
                    if actual != scalar {
                        return Err(invalid());
                    }
                    Ok(term)
                };
                return match effect {
                    AssemblyEffect::PortWritten => Ok(Proposition::PortWritten {
                        port: unsigned(*first, 16)?,
                        byte: unsigned(*second, 8)?,
                    }),
                    AssemblyEffect::ModelSpecificWritten => Ok(Proposition::ModelSpecificWritten {
                        index: unsigned(*first, 32)?,
                        value: unsigned(*second, 64)?,
                    }),
                    AssemblyEffect::AtomicReleaseWritten { .. } => Err(Unserved::Expression(
                        "atomic release effect in contract proposition",
                    )
                    .at_machine(scope.machine_id)),
                };
            }
            if let Some(feature) =
                context.cpu_feature_query(scope.machine_id, expression_handle, &call)?
            {
                return Ok(match context.target.cpu_support(feature) {
                    Some(true) => Proposition::Truth,
                    Some(false) => Proposition::Falsehood,
                    None => Proposition::CpuSupports(feature),
                });
            }
            if let Some(prop) =
                try_eval_compile_time_contract_call(context, scope, expression_handle)
            {
                return Ok(prop);
            }
            if let Some(prop) = try_lower_identity_call(context, scope, expression_handle, &call)? {
                return Ok(prop);
            }
            if intrinsic_expression(context, expression_handle) == Some(IntrinsicDeclaration::Old) {
                if !scope.at_completion {
                    let mut error =
                        Unserved::Expression("old(...) is only allowed in ensures clauses")
                            .at_machine(scope.machine_id);
                    error.source_span = Some(call.target.source_span());
                    return Err(error);
                }
                let arguments = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments);
                if let [inner] = arguments {
                    let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
                    return lower_proposition(context, &old_scope, *inner);
                }
            }
            if is_mere_call(context, expression_handle, &call) {
                let arguments = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments);
                if let [inner] = arguments {
                    let inner_prop = lower_proposition(context, scope, *inner)?;
                    return Ok(Proposition::IsMere(Box::new(inner_prop)));
                }
            }
            if let Some(symbol_resolved_trees::side_table::CoreObservation::Bytes(predicate)) =
                context.core_observation(scope.machine_id, expression_handle, &call)?
                && let Some(prop) = try_lower_byte_predicate_call(context, scope, &call, predicate)?
            {
                return Ok(prop);
            }
            if let Some(prop) =
                try_lower_callback_contract_call(context, scope, expression_handle, &call)?
            {
                return Ok(prop);
            }
            if let Some(prop) =
                try_inline_proposition_call(context, scope, expression_handle, &call)?
            {
                return Ok(prop);
            }
            let mut error =
                Unserved::Expression("unsupported call expression in contract proposition")
                    .at_machine(scope.machine_id);
            error.source_span = Some(call.target.source_span());
            Err(error)
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return lower_proposition(context, &caller_scope, substituted);
            }
            let (term, scalar_type) = lower_scalar_term(
                context,
                scope,
                expression_handle,
                Some(ScalarType::UnsizedBoolean),
            )?;
            if scalar_type.is_boolean() {
                crate::canonical::equal(term, ScalarTerm::Boolean(true), scope.machine_id)
            } else {
                Err(
                    Unserved::Expression("non-boolean expression in contract proposition")
                        .at_machine(scope.machine_id),
                )
            }
        }
        ExpressionNode::Block(block) => {
            if !block.statements.is_empty() || !block.tail.is_valid() {
                return Err(Unserved::Expression(
                    "unsupported block expression in contract proposition",
                )
                .at_machine(scope.machine_id));
            }
            lower_proposition(context, scope, block.tail)
        }
        ExpressionNode::Match(match_expr) => lower_match_proposition(context, scope, match_expr),
        _ => {
            let (term, scalar_type) = lower_scalar_term(
                context,
                scope,
                expression_handle,
                Some(ScalarType::UnsizedBoolean),
            )?;
            if scalar_type.is_boolean() {
                crate::canonical::equal(term, ScalarTerm::Boolean(true), scope.machine_id)
            } else {
                Err(
                    Unserved::Expression("non-boolean expression in contract proposition")
                        .at_machine(scope.machine_id),
                )
            }
        }
    }
}

// A quoted sequence supplies a finite extent. Compare that extent and
// each observed byte, using the same structural reads as indexed clauses.
// In particular, matching lengths alone never prove matching contents.
fn byte_literal_comparison(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let expressions = &context.syntax.expressions;
    let byte_view = |expression| {
        let (version, root, path, record) =
            resolve_structural_place_with_version(context, scope, expression)?;
        matches!(
            context.records.get(record).map(|record| &record.shape),
            Some(StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
            ))
        )
        .then_some((version, root, path))
    };
    let (view, bytes) = match (expressions.expression(left), expressions.expression(right)) {
        (ExpressionNode::String(left_bytes), ExpressionNode::String(right_bytes)) => {
            let matches = left_bytes == right_bytes;
            let holds = if operator == BinaryOperator::NotEqual {
                !matches
            } else {
                matches
            };
            return Ok(Some(if holds {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            }));
        }
        (ExpressionNode::String(bytes), _) => (right, bytes),
        (_, ExpressionNode::String(bytes)) => (left, bytes),
        _ => {
            if let (
                Some((left_version, left_root, left_path)),
                Some((right_version, right_root, right_path)),
            ) = (byte_view(left), byte_view(right))
            {
                let equality = Proposition::DeclarationIdentity(
                    semantic_vocabulary::ClauseIdentity::byte_contents(
                        semantic_vocabulary::ByteContentsClauseValue::Observation {
                            version: left_version,
                            root: left_root,
                            path: left_path
                                .into_iter()
                                .map(ScalarReadProjection::from)
                                .collect(),
                        },
                        semantic_vocabulary::ByteContentsClauseValue::Observation {
                            version: right_version,
                            root: right_root,
                            path: right_path
                                .into_iter()
                                .map(ScalarReadProjection::from)
                                .collect(),
                        },
                    ),
                );
                return Ok(Some(if operator == BinaryOperator::NotEqual {
                    negate_proposition(equality)
                } else {
                    equality
                }));
            }
            return Ok(None);
        }
    };
    let Some((_, root, path)) = byte_view(view) else {
        return Ok(None);
    };
    if intrinsic_expression(context, view) == Some(IntrinsicDeclaration::Old) {
        return Err(
            Unserved::Expression("old byte view in a contract comparison")
                .at_machine(scope.machine_id),
        );
    }
    let index_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let byte_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let index = |offset: usize| ScalarTerm::Integer {
        scalar_type: index_type,
        value: IntegerValue::Unsigned(offset as u128),
    };
    let mut parts = Vec::with_capacity(bytes.len() + 1);
    parts.push(crate::canonical::equal(
        ScalarTerm::ViewExtent {
            root,
            path: path.clone(),
            scalar_type: index_type,
        },
        index(bytes.len()),
        scope.machine_id,
    )?);
    let prefix: Vec<_> = path.into_iter().map(ScalarReadProjection::from).collect();
    for (offset, &byte) in bytes.iter().enumerate() {
        let mut path = Vec::with_capacity(prefix.len() + 1);
        path.extend_from_slice(&prefix);
        path.push(ScalarReadProjection::Index(Box::new(index(offset))));
        parts.push(crate::canonical::equal(
            ScalarTerm::StructuralRead {
                version: scope.place_version,
                root,
                path,
                scalar_type: ScalarType::Integer(byte_type),
            },
            ScalarTerm::Integer {
                scalar_type: byte_type,
                value: IntegerValue::Unsigned(u128::from(byte)),
            },
            scope.machine_id,
        )?);
    }
    let equality = crate::canonical::conjunction(parts, scope.machine_id)?;
    Ok(Some(if operator == BinaryOperator::NotEqual {
        negate_proposition(equality)
    } else {
        equality
    }))
}

pub(super) fn lower_binary_comparison(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    operator: BinaryOperator,
    left_expression: ExpressionHandle,
    right_expression: ExpressionHandle,
) -> Checked<Proposition> {
    if should_lower_as_rational_comparison(context, scope, left_expression, right_expression) {
        let left_math = lower_rational_math_term(context, scope, left_expression)?;
        let right_math = lower_rational_math_term(context, scope, right_expression)?;
        return lower_rational_math_comparison(scope, operator, left_math, right_math);
    }
    if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
        && let Some(comparison) =
            byte_literal_comparison(context, scope, operator, left_expression, right_expression)?
    {
        return Ok(comparison);
    }
    if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
        && let Some(prop) = try_lower_boundary_float_semantics_equality(
            context,
            scope,
            operator,
            left_expression,
            right_expression,
        )
    {
        return Ok(prop);
    }
    if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
        && let Some(prop) = try_lower_type_equality_proposition(
            context,
            scope,
            operator,
            left_expression,
            right_expression,
        )
    {
        return Ok(prop);
    }
    if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
        && let Some(prop) = try_lower_boolean_equality_proposition(
            context,
            scope,
            operator,
            left_expression,
            right_expression,
        )?
    {
        return Ok(prop);
    }
    let left_hint = infer_operand_scalar_hint(context, scope, left_expression);
    let right_hint = infer_operand_scalar_hint(context, scope, right_expression);
    let (left_term, left_type) =
        lower_scalar_term(context, scope, left_expression, left_hint.or(right_hint))?;
    let (right_term, right_type) = lower_scalar_term(
        context,
        scope,
        right_expression,
        right_hint.or(Some(left_type)),
    )?;
    // Mixed-width integer comparisons in contracts embed both operands into
    // unbounded integer math rather than truncating or rejecting cross-width checks.
    if left_type != right_type
        && matches!(left_type, ScalarType::Integer(_))
        && matches!(right_type, ScalarType::Integer(_))
        && let (Some(left_math), Some(right_math)) = (
            IntegerMathTerm::embed(left_term.clone()),
            IntegerMathTerm::embed(right_term.clone()),
        )
    {
        return match operator {
            BinaryOperator::Equal => crate::canonical::canonical_clause(
                Proposition::IntegerMathEqual(left_math, right_math),
                scope.machine_id,
            ),
            BinaryOperator::NotEqual => crate::canonical::disjunction(
                vec![
                    Proposition::IntegerMathLessThan(left_math.clone(), right_math.clone()),
                    Proposition::IntegerMathLessThan(right_math, left_math),
                ],
                scope.machine_id,
            ),
            BinaryOperator::Less => crate::canonical::canonical_clause(
                Proposition::IntegerMathLessThan(left_math, right_math),
                scope.machine_id,
            ),
            BinaryOperator::LessOrEqual => crate::canonical::canonical_clause(
                Proposition::IntegerMathLessOrEqual(left_math, right_math),
                scope.machine_id,
            ),
            BinaryOperator::Greater => crate::canonical::canonical_clause(
                Proposition::IntegerMathLessThan(right_math, left_math),
                scope.machine_id,
            ),
            BinaryOperator::GreaterOrEqual => crate::canonical::canonical_clause(
                Proposition::IntegerMathLessOrEqual(right_math, left_math),
                scope.machine_id,
            ),
            _ => unreachable!(),
        };
    }
    if let ScalarType::IeeeFloat(format) = left_type {
        let (kind, left, right) = match operator {
            BinaryOperator::Equal => (IeeeFloatComparisonKind::Equal, left_term, right_term),
            BinaryOperator::NotEqual => (IeeeFloatComparisonKind::NotEqual, left_term, right_term),
            BinaryOperator::Less => (IeeeFloatComparisonKind::LessThan, left_term, right_term),
            BinaryOperator::LessOrEqual => {
                (IeeeFloatComparisonKind::LessOrEqual, left_term, right_term)
            }
            BinaryOperator::Greater => (IeeeFloatComparisonKind::LessThan, right_term, left_term),
            BinaryOperator::GreaterOrEqual => {
                (IeeeFloatComparisonKind::LessOrEqual, right_term, left_term)
            }
            _ => unreachable!(),
        };
        let (left, right) = if kind.is_symmetric() && left > right {
            (right, left)
        } else {
            (left, right)
        };
        return crate::canonical::canonical_clause(
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            },
            scope.machine_id,
        );
    }
    match operator {
        BinaryOperator::Equal => crate::canonical::equal(left_term, right_term, scope.machine_id),
        BinaryOperator::NotEqual => {
            if matches!(left_type, ScalarType::Integer(_)) {
                crate::canonical::disjunction(
                    vec![
                        Proposition::LessThan(left_term.clone(), right_term.clone()),
                        Proposition::LessThan(right_term, left_term),
                    ],
                    scope.machine_id,
                )
            } else {
                let eq = crate::canonical::equal(left_term, right_term, scope.machine_id)?;
                Ok(Proposition::Implication {
                    premise: Box::new(eq),
                    conclusion: Box::new(Proposition::Falsehood),
                })
            }
        }
        BinaryOperator::Less => Ok(Proposition::LessThan(left_term, right_term)),
        BinaryOperator::LessOrEqual => Ok(Proposition::LessOrEqual(left_term, right_term)),
        BinaryOperator::Greater => Ok(Proposition::LessThan(right_term, left_term)),
        BinaryOperator::GreaterOrEqual => Ok(Proposition::LessOrEqual(right_term, left_term)),
        _ => unreachable!(),
    }
}

pub(super) enum ContractMatchSubject {
    Boolean(Proposition),
    IntegerMath(IntegerMathTerm),
    Scalar(ScalarTerm, ScalarType),
}

pub(super) fn lower_contract_match_subject(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    subject_expression: ExpressionHandle,
) -> Checked<ContractMatchSubject> {
    let is_bool_comparison = matches!(
        context.syntax.expressions.expression(subject_expression),
        ExpressionNode::Binary(bin)
            if matches!(
                bin.operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::And
                    | BinaryOperator::Or
            )
    ) || matches!(
        context.syntax.expressions.expression(subject_expression),
        ExpressionNode::Boolean(_)
    );
    if is_bool_comparison {
        if let Some(const_bool) = try_eval_const_bool_expr(context, scope, subject_expression) {
            return Ok(ContractMatchSubject::Boolean(if const_bool {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            }));
        }
        return lower_proposition(context, scope, subject_expression)
            .map(ContractMatchSubject::Boolean);
    }
    if is_integer_math_expr(context, scope, subject_expression) {
        return lower_integer_math_term(context, scope, subject_expression)
            .map(ContractMatchSubject::IntegerMath);
    }
    lower_scalar_term(context, scope, subject_expression, None)
        .map(|(term, ty)| ContractMatchSubject::Scalar(term, ty))
}

pub(super) fn lower_contract_match_pattern(
    context: &SideTableContext<'_>,
    arm_scope: &ClauseScope<'_>,
    subject: &ContractMatchSubject,
    pattern_expression: ExpressionHandle,
) -> Checked<Proposition> {
    match subject {
        ContractMatchSubject::Boolean(subject_prop) => {
            match context.syntax.expressions.expression(pattern_expression) {
                ExpressionNode::Boolean(true) => Ok(subject_prop.clone()),
                ExpressionNode::Boolean(false) => Ok(negate_proposition_for_premise(subject_prop)),
                _ => {
                    let pat = lower_proposition(context, arm_scope, pattern_expression)?;
                    crate::canonical::conjunction(
                        vec![
                            Proposition::Implication {
                                premise: Box::new(subject_prop.clone()),
                                conclusion: Box::new(pat.clone()),
                            },
                            Proposition::Implication {
                                premise: Box::new(pat),
                                conclusion: Box::new(subject_prop.clone()),
                            },
                        ],
                        arm_scope.machine_id,
                    )
                }
            }
        }
        ContractMatchSubject::IntegerMath(subject_math) => {
            let pat_math = lower_integer_math_term(context, arm_scope, pattern_expression)?;
            lower_integer_math_comparison(
                arm_scope.machine_id,
                BinaryOperator::Equal,
                subject_math.clone(),
                pat_math,
            )
        }
        ContractMatchSubject::Scalar(subject_term, subject_ty) => {
            let (val_term, _) =
                lower_scalar_term(context, arm_scope, pattern_expression, Some(*subject_ty))?;
            crate::canonical::equal(subject_term.clone(), val_term, arm_scope.machine_id)
        }
    }
}

fn lower_match_comparison(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    match_expression: syntax_trees::expression::TableMatchExpression,
    operator: BinaryOperator,
    other_expression: ExpressionHandle,
    match_on_left: bool,
) -> Checked<Proposition> {
    use syntax_trees::expression::MatchPattern;

    let captures = context.syntax.expressions.match_captures(match_expression);
    if captures.len() != 1 {
        return Err(
            Unserved::Expression("contract match requires a single subject")
                .at_machine(scope.machine_id),
        );
    }
    let subject_expression = context
        .syntax
        .expressions
        .match_subject(captures[0])
        .subject;
    let arms = context.syntax.expressions.match_arms(match_expression.arms);
    if arms.is_empty() {
        return Err(
            Unserved::Expression("contract match requires at least one arm")
                .at_machine(scope.machine_id),
        );
    }
    let subject = lower_contract_match_subject(context, scope, subject_expression)?;
    let mut prior_conditions = Vec::new();
    let mut clauses = Vec::new();
    for arm in arms {
        let patterns = context.syntax.expressions.match_patterns(arm.patterns);
        if patterns.len() > 1 {
            return Err(
                Unserved::Expression("contract match arm requires a single pattern")
                    .at_machine(scope.machine_id),
            );
        }
        let mut arm_scope = scope.clone();
        let mut arm_premises: Vec<Proposition> = prior_conditions
            .iter()
            .map(negate_proposition_for_premise)
            .collect();
        for premise in &arm_premises {
            push_flattened_proposition(&mut premise.clone(), &mut arm_scope.premises);
        }
        match patterns.first() {
            Some(MatchPattern::Value(val_expr)) => {
                let matched =
                    lower_contract_match_pattern(context, &arm_scope, &subject, *val_expr)?;
                prior_conditions.push(matched.clone());
                push_flattened_proposition(&mut matched.clone(), &mut arm_scope.premises);
                arm_premises.push(matched);
            }
            Some(MatchPattern::Wildcard) | None => {}
            Some(MatchPattern::Destructure(_)) => {
                return Err(Unserved::Expression(
                    "destructure pattern on scalar subject in contract match",
                )
                .at_machine(scope.machine_id));
            }
        }
        if arm.guard.is_valid() {
            let guard = lower_proposition(context, &arm_scope, arm.guard)?;
            push_flattened_proposition(&mut guard.clone(), &mut arm_scope.premises);
            arm_premises.push(guard);
        }
        let (left_operand, right_operand) = if match_on_left {
            (arm.value, other_expression)
        } else {
            (other_expression, arm.value)
        };
        let mut body =
            lower_binary_comparison(context, &arm_scope, operator, left_operand, right_operand)?;
        let mut body_clauses = Vec::new();
        push_flattened_proposition(&mut body, &mut body_clauses);
        if arm_premises.is_empty() {
            clauses.extend(body_clauses);
        } else {
            let premise = crate::canonical::conjunction(arm_premises, scope.machine_id)?;
            for conclusion in body_clauses {
                clauses.push(Proposition::Implication {
                    premise: Box::new(premise.clone()),
                    conclusion: Box::new(conclusion),
                });
            }
        }
    }
    crate::canonical::conjunction(clauses, scope.machine_id)
}

fn resolve_contract_match_case_index(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    record_id: StructuralTypeId,
    pattern_expression: ExpressionHandle,
) -> Checked<usize> {
    let metadata = context.record_metadata_for(record_id).ok_or_else(|| {
        Unserved::Expression("missing sum metadata in contract match").at_machine(machine_id)
    })?;
    if let ExpressionNode::Name {
        members,
        application,
    } = context.syntax.expressions.expression(pattern_expression)
    {
        if let Some((owner, ordinal)) = context
            .effective_expression_symbol(None, pattern_expression)
            .and_then(|symbol| context.resolved.variant_owner(symbol))
        {
            let owner_matches = metadata.owner == Some(owner.raw())
                || context
                    .layout_storage_records
                    .iter()
                    .any(|row| row.record_id == record_id && row.value_symbol_id == owner.raw());
            if owner_matches && (ordinal as usize) < metadata.case_names.len() {
                return Ok(ordinal as usize);
            }
        }
        let trailing_applied_name = application.as_ref().and_then(|applied| {
            let mut next_member = applied.member;
            let mut last_name = None;
            while let Some(member) = context.syntax.expressions.static_member(next_member) {
                if let Some(ident) = member.path.last() {
                    last_name = Some(ident.as_str(context.syntax));
                }
                next_member = member
                    .application
                    .as_ref()
                    .map_or(arena::Handle::default(), |nested| nested.member);
            }
            last_name
        });
        let path = context.syntax.expressions.identifier_path_members(*members);
        let case_name =
            trailing_applied_name.or_else(|| path.last().map(|ident| ident.as_str(context.syntax)));
        if let Some(case_name) = case_name
            && let Some(index) = metadata
                .case_names
                .iter()
                .position(|name| name.as_ref() == case_name)
        {
            return Ok(index);
        }
    }
    Err(Unserved::Expression("unresolved sum variant in contract match").at_machine(machine_id))
}

fn lower_match_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    match_expression: syntax_trees::expression::TableMatchExpression,
) -> Checked<Proposition> {
    use syntax_trees::expression::{MatchFieldAction, MatchPattern};

    let captures = context.syntax.expressions.match_captures(match_expression);
    if captures.len() != 1 {
        return Err(
            Unserved::Expression("contract match requires a single subject")
                .at_machine(scope.machine_id),
        );
    }
    let subject_expression = context
        .syntax
        .expressions
        .match_subject(captures[0])
        .subject;
    let arms = context.syntax.expressions.match_arms(match_expression.arms);
    if arms.is_empty() {
        return Err(
            Unserved::Expression("contract match requires at least one arm")
                .at_machine(scope.machine_id),
        );
    }
    let mut clauses = Vec::new();
    if let Some((subject_place, subject_path, subject_record_id)) =
        resolve_structural_place(context, scope, subject_expression)
    {
        let record = context.records.get(subject_record_id).ok_or_else(|| {
            Unserved::Expression("missing record definition in contract match")
                .at_machine(scope.machine_id)
        })?;
        let metadata = context.record_metadata_for(subject_record_id);
        let mut covered_cases = Vec::new();
        for arm in arms {
            let patterns = context.syntax.expressions.match_patterns(arm.patterns);
            if patterns.len() != 1 {
                return Err(
                    Unserved::Expression("contract match arm requires a single pattern")
                        .at_machine(scope.machine_id),
                );
            }
            match &patterns[0] {
                MatchPattern::Destructure(destructure) => {
                    if !destructure.proof_selectors.is_empty() {
                        return Err(Unserved::Expression(
                            "unsupported proof selector in contract match",
                        )
                        .at_machine(scope.machine_id));
                    }
                    let mut arm_scope = scope.clone();
                    let mut arm_premises = Vec::new();
                    if !destructure.head.is_valid() && destructure.subject_binding.is_valid() {
                        let ExpressionNode::Name { members, .. } = context
                            .syntax
                            .expressions
                            .expression(destructure.subject_binding)
                        else {
                            return Err(Unserved::Expression(
                                "unsupported subject binding in contract match",
                            )
                            .at_machine(scope.machine_id));
                        };
                        let idents = context.syntax.expressions.identifier_path_members(*members);
                        if idents.len() != 1 {
                            return Err(Unserved::Expression(
                                "unsupported subject binding in contract match",
                            )
                            .at_machine(scope.machine_id));
                        }
                        arm_scope.pattern_place_bindings.push((
                            Arc::from(idents[0].as_str(context.syntax)),
                            subject_place,
                            subject_path.clone(),
                            ValueType::record(subject_record_id),
                        ));
                    } else {
                        let (case_opt, field_names, fields) = match &record.shape {
                            StorageShape::Sum(cases) => {
                                let case_index = resolve_contract_match_case_index(
                                    context,
                                    scope.machine_id,
                                    subject_record_id,
                                    destructure.head,
                                )?;
                                covered_cases.push(case_index);
                                let case = cases.get(case_index).ok_or_else(|| {
                                    Unserved::Expression(
                                        "sum case index out of bounds in contract match",
                                    )
                                    .at_machine(scope.machine_id)
                                })?;
                                let membership = Proposition::StructuralCaseMembership {
                                    subject: semantic_vocabulary::StructuralCaseSubject::new(
                                        subject_place,
                                        subject_path.clone(),
                                    ),
                                    case: case.id,
                                };
                                arm_scope.active_case = Some(case.id);
                                arm_scope.premises.push(membership.clone());
                                arm_premises.push(membership);
                                let names = metadata
                                    .and_then(|meta| meta.case_field_names.get(case_index))
                                    .unwrap_or(&[]);
                                (Some(case.id), names, case.fields.as_ref())
                            }
                            StorageShape::Record(fields) => {
                                let names = metadata
                                    .map(|meta| meta.field_names.as_slice())
                                    .unwrap_or(&[]);
                                (None, names, fields.as_ref())
                            }
                            _ => {
                                return Err(Unserved::Expression(
                                    "destructure match on non-aggregate subject in contract",
                                )
                                .at_machine(scope.machine_id));
                            }
                        };
                        let match_fields =
                            context.syntax.expressions.match_fields(destructure.fields);
                        for (ordinal, field) in match_fields.iter().enumerate() {
                            let member_name = field.member.as_str(context.syntax);
                            let field_index = if !member_name.is_empty() {
                                field_names
                                    .iter()
                                    .position(|name| name.as_ref() == member_name)
                                    .ok_or_else(|| {
                                        Unserved::Expression(
                                            "unknown field in contract match pattern",
                                        )
                                        .at_machine(scope.machine_id)
                                    })?
                            } else {
                                ordinal
                            };
                            let record_field = fields.get(field_index).ok_or_else(|| {
                                Unserved::Expression(
                                    "field index out of bounds in contract match pattern",
                                )
                                .at_machine(scope.machine_id)
                            })?;
                            let mut field_path = subject_path.clone();
                            if let Some(case_id) = case_opt {
                                field_path.push(CanonicalStructuralPathSegment::Case(case_id));
                            }
                            field_path.push(CanonicalStructuralPathSegment::Field(record_field.id));
                            match &field.action {
                                MatchFieldAction::Bind(ident) => {
                                    arm_scope.pattern_place_bindings.push((
                                        Arc::from(ident.as_str(context.syntax)),
                                        subject_place,
                                        field_path,
                                        record_field.value_type,
                                    ));
                                }
                                MatchFieldAction::Waive => {}
                                MatchFieldAction::Equal(val_expr) => {
                                    let Some(scalar_ty) = record_field.value_type.scalar() else {
                                        return Err(Unserved::Expression(
                                            "non-scalar equality pattern in contract match",
                                        )
                                        .at_machine(scope.machine_id));
                                    };
                                    let (val_term, _) = lower_scalar_term(
                                        context,
                                        &arm_scope,
                                        *val_expr,
                                        Some(scalar_ty),
                                    )?;
                                    let field_term = scalar_field_term(
                                        arm_scope.place_version,
                                        subject_place,
                                        field_path,
                                        scalar_ty,
                                    );
                                    let eq = crate::canonical::equal(
                                        field_term,
                                        val_term,
                                        scope.machine_id,
                                    )?;
                                    arm_scope.premises.push(eq.clone());
                                    arm_premises.push(eq);
                                }
                            }
                        }
                    }
                    if destructure.guard.is_valid() {
                        let guard = lower_proposition(context, &arm_scope, destructure.guard)?;
                        push_flattened_proposition(&mut guard.clone(), &mut arm_scope.premises);
                        arm_premises.push(guard);
                    }
                    if arm.guard.is_valid() {
                        let guard = lower_proposition(context, &arm_scope, arm.guard)?;
                        push_flattened_proposition(&mut guard.clone(), &mut arm_scope.premises);
                        arm_premises.push(guard);
                    }
                    let mut body_clauses = Vec::new();
                    lower_proposition_into(context, &arm_scope, arm.value, &mut body_clauses)?;
                    if arm_premises.is_empty() {
                        clauses.extend(body_clauses);
                    } else {
                        let premise =
                            crate::canonical::conjunction(arm_premises, scope.machine_id)?;
                        for conclusion in body_clauses {
                            clauses.push(Proposition::Implication {
                                premise: Box::new(premise.clone()),
                                conclusion: Box::new(conclusion),
                            });
                        }
                    }
                }
                MatchPattern::Wildcard => {
                    let mut arm_scope = scope.clone();
                    let mut arm_premises = Vec::new();
                    if let StorageShape::Sum(cases) = &record.shape {
                        let uncovered: Vec<Proposition> = cases
                            .iter()
                            .enumerate()
                            .filter(|(index, _)| !covered_cases.contains(index))
                            .map(|(_, case)| Proposition::StructuralCaseMembership {
                                subject: semantic_vocabulary::StructuralCaseSubject::new(
                                    subject_place,
                                    subject_path.clone(),
                                ),
                                case: case.id,
                            })
                            .collect();
                        if uncovered.is_empty() {
                            continue;
                        }
                        let rest = crate::canonical::disjunction(uncovered, scope.machine_id)?;
                        arm_scope.premises.push(rest.clone());
                        arm_premises.push(rest);
                    }
                    if arm.guard.is_valid() {
                        let guard = lower_proposition(context, &arm_scope, arm.guard)?;
                        push_flattened_proposition(&mut guard.clone(), &mut arm_scope.premises);
                        arm_premises.push(guard);
                    }
                    let mut body_clauses = Vec::new();
                    lower_proposition_into(context, &arm_scope, arm.value, &mut body_clauses)?;
                    if arm_premises.is_empty() {
                        clauses.extend(body_clauses);
                    } else {
                        let premise =
                            crate::canonical::conjunction(arm_premises, scope.machine_id)?;
                        for conclusion in body_clauses {
                            clauses.push(Proposition::Implication {
                                premise: Box::new(premise.clone()),
                                conclusion: Box::new(conclusion),
                            });
                        }
                    }
                }
                MatchPattern::Value(_) => {
                    return Err(Unserved::Expression(
                        "value pattern on structural subject in contract match",
                    )
                    .at_machine(scope.machine_id));
                }
            }
        }
        return crate::canonical::conjunction(clauses, scope.machine_id);
    }

    let subject = lower_contract_match_subject(context, scope, subject_expression)?;
    let mut prior_conditions = Vec::new();
    for arm in arms {
        let patterns = context.syntax.expressions.match_patterns(arm.patterns);
        if patterns.len() != 1 {
            return Err(
                Unserved::Expression("contract match arm requires a single pattern")
                    .at_machine(scope.machine_id),
            );
        }
        let mut arm_scope = scope.clone();
        let mut arm_premises: Vec<Proposition> = prior_conditions
            .iter()
            .map(negate_proposition_for_premise)
            .collect();
        match &patterns[0] {
            MatchPattern::Value(val_expr) => {
                let matched =
                    lower_contract_match_pattern(context, &arm_scope, &subject, *val_expr)?;
                prior_conditions.push(matched.clone());
                arm_premises.push(matched);
            }
            MatchPattern::Wildcard => {}
            MatchPattern::Destructure(_) => {
                return Err(Unserved::Expression(
                    "destructure pattern on scalar subject in contract match",
                )
                .at_machine(scope.machine_id));
            }
        }
        if arm_premises
            .iter()
            .any(|premise| matches!(premise, Proposition::Falsehood))
        {
            continue;
        }
        if arm.guard.is_valid() {
            let guard = lower_proposition(context, &arm_scope, arm.guard)?;
            if matches!(guard, Proposition::Falsehood) {
                continue;
            }
            arm_premises.push(guard);
        }
        for premise in &arm_premises {
            push_flattened_proposition(&mut premise.clone(), &mut arm_scope.premises);
        }
        let mut body_clauses = Vec::new();
        lower_proposition_into(context, &arm_scope, arm.value, &mut body_clauses)?;
        if arm_premises.is_empty() {
            clauses.extend(body_clauses);
        } else {
            let premise = crate::canonical::conjunction(arm_premises, scope.machine_id)?;
            for conclusion in body_clauses {
                clauses.push(Proposition::Implication {
                    premise: Box::new(premise.clone()),
                    conclusion: Box::new(conclusion),
                });
            }
        }
    }
    crate::canonical::conjunction(clauses, scope.machine_id)
}

pub(super) fn infer_operand_scalar_hint(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<ScalarType> {
    if let Some(raw_ty) = context.effective_expression_type(None, expression_handle) {
        let concrete = substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
        if let Some(scalar) = scalar_type_from_type_id(context, concrete) {
            return Some(scalar);
        }
    }
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Call(call) => {
            let machine = resolved_inline_machine(
                context,
                scope.conformance,
                scope.spec_type_args,
                expression_handle,
                call,
            )?;
            let [entry] = context.syntax.items.state_handles(machine.states) else {
                return None;
            };
            let result = context.syntax.items.state(*entry).return_type;
            let declared = context.type_reference_type(result)?;
            let concrete = substitute_generic_param_type(context, declared, scope.spec_type_args);
            scalar_type_from_type_id(context, concrete)
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return infer_operand_scalar_hint(context, &caller_scope, substituted);
                }
                if let Some((_, _, _, field_ty)) = scope
                    .pattern_place_bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _, _, _)| binding_name.as_ref() == name)
                {
                    return field_ty.scalar();
                }
                if let Some((_, _, ty)) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name.as_ref() == name)
                {
                    return Some(*ty);
                }
                if name == "result"
                    && let Some((_, ty)) = scope.result_value
                {
                    return Some(ty);
                }
                if name == "self"
                    && let Some((_, ty)) = &scope.self_scalar
                {
                    return Some(*ty);
                }
                if let Some((_, _, ty)) = scope
                    .const_bindings
                    .iter()
                    .find(|(binding_name, _, _)| binding_name.as_ref() == name)
                {
                    return Some(*ty);
                }
                if let Some(formal_index) = scope.lookup_formal(name)
                    && let Some(scalar) = scope.formals[formal_index].value_type.scalar()
                {
                    return Some(scalar);
                }
                if let Some((_, _, record_id)) = &scope.self_structural
                    && let Some((_, field_ty)) =
                        lookup_record_or_sum_field(context, *record_id, name, scope.active_case)
                {
                    return field_ty.scalar();
                }
            }
            None
        }
        ExpressionNode::Float(spelling) => {
            let literal = spelling.literal(context.syntax)?;
            let (format, _) = super::super::context::float_constant(&literal, None);
            Some(ScalarType::IeeeFloat(format))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            infer_operand_scalar_hint(context, scope, unary.operand)
        }
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(*member_handle);
            let member_name = member.member.as_str(context.syntax);
            if member_name == "length"
                && resolve_structural_place(context, scope, member.receiver).is_some()
            {
                return Some(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
                ));
            }
            let (_, field_ty) =
                resolve_member_place(context, scope, member.receiver, &member.member)?;
            field_ty.scalar()
        }
        ExpressionNode::Indexed(indexed) => {
            let (_, element_type) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)?;
            element_type.scalar()
        }
        ExpressionNode::Boolean(_) => Some(ScalarType::UnsizedBoolean),
        _ => None,
    }
}

pub(super) fn lower_scalar_term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expr_handle: ExpressionHandle,
    expected_scalar: Option<ScalarType>,
) -> Checked<(ScalarTerm, ScalarType)> {
    if let Some((_, term)) = scope
        .layout_queries
        .iter()
        .find(|&&(handle, _)| handle == expr_handle)
    {
        let u64_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
        return Ok((term.clone(), u64_scalar));
    }
    let node = context.syntax.expressions.expression(expr_handle).clone();
    if matches!(node, ExpressionNode::Call(_))
        && let Some(value) = context.effective_expression_const(None, expr_handle)
        && let Some(term) = scalar_term_from_prepared_const(value, expected_scalar)
    {
        return Ok(term);
    }
    match node {
        ExpressionNode::Boolean(value) => Ok((
            ScalarTerm::Boolean(value),
            expected_scalar
                .filter(|scalar| scalar.is_boolean())
                .unwrap_or(ScalarType::UnsizedBoolean),
        )),
        ExpressionNode::Float(spelling) => {
            let literal = spelling.literal(context.syntax).ok_or_else(|| {
                Unserved::Expression("invalid float literal in contract clause")
                    .at_machine(scope.machine_id)
            })?;
            let (format, ieee) = super::super::context::float_constant(&literal, expected_scalar);
            Ok((
                ScalarTerm::IeeeFloatLiteral(ieee),
                ScalarType::IeeeFloat(format),
            ))
        }
        ExpressionNode::Integer(literal) => {
            let raw_bignum = literal.value_bignum().ok_or_else(|| {
                Unserved::Expression("invalid integer literal in contract")
                    .at_machine(scope.machine_id)
            })?;
            let int_ty = expected_scalar
                .and_then(|scalar| match scalar {
                    ScalarType::Integer(integer) => Some(integer),
                    _ => None,
                })
                .or_else(|| {
                    context
                        .effective_expression_type(None, expr_handle)
                        .and_then(|raw_ty| {
                            let concrete = substitute_generic_param_type(
                                context,
                                raw_ty,
                                scope.spec_type_args,
                            );
                            match scalar_type_from_type_id(context, concrete)? {
                                ScalarType::Integer(integer) => Some(integer),
                                _ => None,
                            }
                        })
                })
                .unwrap_or_else(|| {
                    let sign = if raw_bignum.is_negative() {
                        IntegerSign::Signed
                    } else {
                        IntegerSign::Unsigned
                    };
                    IntegerType::new(sign, 64).expect("default contract integer")
                });
            let term = ScalarTerm::integer_literal(int_ty, raw_bignum).map_err(|_| {
                Unserved::Expression("invalid integer literal in contract")
                    .at_machine(scope.machine_id)
            })?;
            Ok((term, ScalarType::Integer(int_ty)))
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return lower_scalar_term(context, &caller_scope, substituted, expected_scalar);
                }
            }
            if idents.len() == 2 {
                let type_name = idents[0].as_str(context.syntax);
                let bound_name = idents[1].as_str(context.syntax);
                if let Some((term, scalar_ty)) =
                    builtin_integer_bound_term(type_name, bound_name, expected_scalar)
                {
                    return Ok((term, scalar_ty));
                }
            }
            if let Some(symbol_id) = context.effective_expression_symbol(None, expr_handle) {
                if let Some(const_val) = context.prepared.symbol_const_value(symbol_id.raw())
                    && let Some(term_pair) =
                        scalar_term_from_prepared_const(const_val, expected_scalar)
                {
                    return Ok(term_pair);
                }
                if let Some(item_handle) = context.item_for_symbol(symbol_id.raw())
                    && let syntax_trees::item::Item::Const(const_def) =
                        context.syntax.items.item(item_handle)
                {
                    return lower_scalar_term(context, scope, const_def.value(), expected_scalar);
                }
            }
            if idents.len() != 1 {
                return Err(Unserved::Expression(
                    "multi-segment name in contract clause not supported",
                )
                .at_machine(scope.machine_id));
            }
            let name = idents[0].as_str(context.syntax);
            if name == "result"
                && let Some((result_id, result_scalar)) = scope.result_value
            {
                return Ok((ScalarTerm::value(result_id, result_scalar), result_scalar));
            }
            if name == "self"
                && let Some((ref self_term, self_scalar)) = scope.self_scalar
            {
                return Ok((self_term.clone(), self_scalar));
            }
            if let Some((_, term, ty)) = scope
                .const_bindings
                .iter()
                .find(|(binding_name, _, _)| binding_name.as_ref() == name)
            {
                return Ok((term.clone(), *ty));
            }
            if let Some((_, place_id, path, field_ty)) = scope
                .pattern_place_bindings
                .iter()
                .rev()
                .find(|(binding_name, _, _, _)| binding_name.as_ref() == name)
                && let Some(scalar_type) = field_ty.scalar()
            {
                return Ok((
                    scalar_field_term(scope.place_version, *place_id, path.clone(), scalar_type),
                    scalar_type,
                ));
            }
            if let Some(formal_index) = scope.lookup_formal(name) {
                let formal = &scope.formals[formal_index];
                if let Some(value_id) = formal.value
                    && let Some(scalar_type) = formal.value_type.scalar()
                {
                    return Ok((ScalarTerm::value(value_id, scalar_type), scalar_type));
                }
                if formal.is_borrowed
                    && let Some(place_id) = formal.place
                    && let Some(scalar_type) = formal.value_type.scalar()
                {
                    return Ok((
                        scalar_field_term(scope.place_version, place_id, Vec::new(), scalar_type),
                        scalar_type,
                    ));
                }
            }
            if let Some((self_place, ref self_path, record_id)) = scope.self_structural
                && let Some((extra_segments, field_ty)) =
                    lookup_record_or_sum_field(context, record_id, name, scope.active_case)
                && let Some(scalar_type) = field_ty.scalar()
            {
                let mut full_path = self_path.clone();
                full_path.extend(extra_segments);
                return Ok((
                    scalar_field_term(scope.place_version, self_place, full_path, scalar_type),
                    scalar_type,
                ));
            }
            Err(
                Unserved::Expression("unresolved identifier in contract clause")
                    .at_machine(scope.machine_id),
            )
        }
        ExpressionNode::Unary(unary) => match unary.operator {
            UnaryOperator::Dereference => {
                // `$slot` in `requires`/`ensures` refers to the borrowed formal's storage place.
                if let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(unary.operand)
                {
                    let idents = context.syntax.expressions.identifier_path_members(*members);
                    if idents.len() == 1 {
                        let name = idents[0].as_str(context.syntax);
                        if let Some((substituted, caller_scope)) =
                            scope.resolve_arg_substitution(name)
                        {
                            return lower_dereferenced_scalar_term(
                                context,
                                &caller_scope,
                                substituted,
                            );
                        }
                        if let Some(formal_index) = scope.lookup_formal(name) {
                            let formal = &scope.formals[formal_index];
                            if let Some(place_id) = formal.place
                                && let Some(scalar_type) = formal.value_type.scalar()
                            {
                                return Ok((
                                    scalar_field_term(
                                        scope.place_version,
                                        place_id,
                                        Vec::new(),
                                        scalar_type,
                                    ),
                                    scalar_type,
                                ));
                            }
                        }
                    }
                }
                lower_dereferenced_scalar_term(context, scope, unary.operand)
            }
            UnaryOperator::BitwiseNot => {
                // `ScalarTerm` has no dedicated unary complement node; lower `~x` as `x ^ all_ones`.
                let (operand, operand_ty) =
                    lower_scalar_term(context, scope, unary.operand, expected_scalar)?;
                if let ScalarType::Integer(int_ty) = operand_ty {
                    let all_ones = ScalarTerm::integer_literal(
                        int_ty,
                        if int_ty.sign() == IntegerSign::Signed {
                            bignum::BigInt::from(-1)
                        } else {
                            match int_ty.maximum_value() {
                                Some(IntegerValue::Unsigned(max)) => bignum::BigInt::from(max),
                                _ => bignum::BigInt::from(0),
                            }
                        },
                    )
                    .map_err(|_| {
                        Unserved::Expression("invalid bitwise not in contract clause")
                            .at_machine(scope.machine_id)
                    })?;
                    let inverted = ScalarTerm::integer_bitwise_xor(int_ty, operand, all_ones)
                        .map_err(|_| {
                            Unserved::Expression("invalid bitwise not in contract clause")
                                .at_machine(scope.machine_id)
                        })?;
                    Ok((inverted, ScalarType::Integer(int_ty)))
                } else {
                    Err(
                        Unserved::Expression("unsupported unary operator in contract clause")
                            .at_machine(scope.machine_id),
                    )
                }
            }
            _ => Err(
                Unserved::Expression("unsupported unary operator in contract clause")
                    .at_machine(scope.machine_id),
            ),
        },
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(member_handle);
            let member_name = member.member.as_str(context.syntax);
            // Erased record references have proof columns, never runtime places.
            if let ExpressionNode::Name { members, .. } =
                context.syntax.expressions.expression(member.receiver)
                && let [name] = context.syntax.expressions.identifier_path_members(*members)
                && let Some(position) = scope.lookup_formal(name.as_str(context.syntax))
                && scope.formals[position].is_borrowed
                && let Some(first) = scope.formals[position].value
                && let ValueType::Record(owner, ..) = scope.formals[position].value_type
                && let Some(record) = context.records.get(owner)
                && let StorageShape::Record(fields) = &record.shape
                && let Some(metadata) = context.record_metadata_for(owner)
                && let Some(offset) = metadata
                    .field_names
                    .iter()
                    .position(|name| name.as_ref() == member_name)
                && let Some(scalar) = fields
                    .get(offset)
                    .and_then(|field| field.value_type.scalar())
                && let Some(id) = first
                    .get()
                    .checked_add(offset as u64)
                    .and_then(ValueId::new)
            {
                return Ok((ScalarTerm::value(id, scalar), scalar));
            }
            if let Some(pair) = try_lower_composite_const_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(pair) = try_eval_carrier_or_bounds_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(pair) = try_lower_inline_call_struct_member(
                context,
                scope,
                member.receiver,
                member_name,
                expected_scalar,
            )? {
                return Ok(pair);
            }
            if member_name == "length"
                && let Some((root_place, path, owner_record)) =
                    resolve_structural_place(context, scope, member.receiver)
                && let Some(record) = context.records.get(owner_record)
            {
                let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                let u64_scalar = ScalarType::Integer(u64_int);
                match record.shape {
                    StorageShape::FixedArray {
                        length: ArrayExtent::Literal(length),
                        ..
                    } => {
                        let term =
                            ScalarTerm::integer_literal(u64_int, bignum::BigInt::from(length))
                                .map_err(|_| {
                                    Unserved::Expression(
                                        "invalid fixed array length in contract clause",
                                    )
                                    .at_machine(scope.machine_id)
                                })?;
                        return Ok((term, u64_scalar));
                    }
                    StorageShape::ElementView { .. } | StorageShape::ByteSequence(_) => {
                        return Ok((
                            ScalarTerm::ViewExtent {
                                root: root_place,
                                path,
                                scalar_type: u64_int,
                            },
                            u64_scalar,
                        ));
                    }
                    StorageShape::Opaque
                    | StorageShape::BorrowingOpaque { .. }
                    | StorageShape::Record(_)
                    | StorageShape::Sum(_)
                    | StorageShape::Reference { .. }
                    | StorageShape::FixedArray { .. }
                    | StorageShape::AtomicCell(..)
                    | StorageShape::PrimitiveScalar { .. } => {}
                }
            }
            let Some(((root_place, path), field_ty)) =
                resolve_member_place(context, scope, member.receiver, &member.member)
            else {
                if let Some(read) = try_lower_indexed_read(context, scope, expr_handle)? {
                    return Ok(read);
                }
                let mut error =
                    Unserved::Expression("unresolved member projection in contract clause")
                        .at_machine(scope.machine_id);
                error.source_span = Some(member.member.source_span());
                return Err(error);
            };
            let scalar_type = field_ty.scalar().ok_or_else(|| {
                let mut error =
                    Unserved::Expression("non-scalar member projection in contract clause")
                        .at_machine(scope.machine_id);
                error.source_span = Some(member.member.source_span());
                error
            })?;
            Ok((
                scalar_field_term(scope.place_version, root_place, path, scalar_type),
                scalar_type,
            ))
        }
        ExpressionNode::Indexed(indexed) => {
            if let Some(pair) = try_lower_composite_const_indexed(
                context,
                scope,
                indexed.collection,
                indexed.index,
                expected_scalar,
            ) {
                return Ok(pair);
            }
            if let Some(((root_place, path), elem_ty)) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)
            {
                let scalar_type = elem_ty.scalar().ok_or_else(|| {
                    Unserved::Expression("non-scalar indexed projection in contract clause")
                        .at_machine(scope.machine_id)
                })?;
                return Ok((
                    scalar_field_term(scope.place_version, root_place, path, scalar_type),
                    scalar_type,
                ));
            }
            if let Some((term, scalar_type)) = try_lower_indexed_read(context, scope, expr_handle)?
            {
                return Ok((term, scalar_type));
            }
            Err(
                Unserved::Expression("unresolved indexed projection in contract clause")
                    .at_machine(scope.machine_id),
            )
        }
        ExpressionNode::Binary(bin) => {
            if matches!(bin.operator, BinaryOperator::And | BinaryOperator::Or) {
                return Err(
                    Unserved::Expression("logical operator in scalar contract term")
                        .at_machine(scope.machine_id),
                );
            }
            let operation = super::super::bodies::lower_binary_operator(bin.operator);
            let is_shift = crate::policy::shifts(operation);
            // A shift count keeps its own carrier and cannot select the value's policy.
            let hint = expected_scalar
                .or_else(|| infer_operand_scalar_hint(context, scope, bin.left))
                .or_else(|| {
                    if is_shift {
                        None
                    } else {
                        infer_operand_scalar_hint(context, scope, bin.right)
                    }
                });
            let (left, left_type) = lower_scalar_term(context, scope, bin.left, hint)?;
            let right_hint = (!is_shift).then_some(left_type);
            let (right, _) = lower_scalar_term(context, scope, bin.right, right_hint)?;
            let ScalarType::Integer(carrier) = left_type else {
                return Err(
                    Unserved::Expression("non-integer binary term in contract clause")
                        .at_machine(scope.machine_id),
                );
            };
            let policy = match bin.operator {
                BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor => None,
                _ => binary_arithmetic_policy(context, scope, &bin),
            };
            let term =
                crate::policy::term(operation, policy, carrier, left, right).ok_or_else(|| {
                    Unserved::Expression("invalid integer arithmetic in contract clause")
                        .at_machine(scope.machine_id)
                })?;
            Ok((term, left_type))
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = context.syntax.expressions.cast(cast_handle);
            let explicit_target = context
                .type_reference_type(cast.target_type)
                .and_then(|raw_ty| {
                    let concrete =
                        substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
                    scalar_type_from_type_id(context, concrete)
                })
                .or(expected_scalar);
            if let Some(ScalarType::Integer(target_int)) = explicit_target {
                let exact_folded = context
                    .effective_expression_const(None, expr_handle)
                    .and_then(|const_val| match const_val {
                        prepared_source::side_table::PreparedConstValue::Uint(value) => {
                            Some(bignum::BigInt::from_u64(value))
                        }
                        prepared_source::side_table::PreparedConstValue::Int(value) => {
                            Some(bignum::BigInt::from_i64(value))
                        }
                        _ => None,
                    })
                    .or_else(|| {
                        fn eval_rational(
                            syntax: &syntax_trees::SyntaxTrees,
                            handle: ExpressionHandle,
                        ) -> Option<bignum::BigRational> {
                            match syntax.expressions.expression(handle) {
                                ExpressionNode::Integer(literal) => {
                                    if literal.landing().is_some() {
                                        return None;
                                    }
                                    Some(bignum::BigRational::from_integer(literal.value_bignum()?))
                                }
                                ExpressionNode::Float(spelling) => {
                                    let literal = spelling.literal(syntax)?;
                                    if literal.landing().is_some() {
                                        return None;
                                    }
                                    bignum::BigRational::from_decimal_str(literal.text())
                                }
                                ExpressionNode::Binary(binary) => {
                                    let left = eval_rational(syntax, binary.left)?;
                                    let right = eval_rational(syntax, binary.right)?;
                                    match binary.operator {
                                        BinaryOperator::Add => Some(left.add(&right)),
                                        BinaryOperator::Subtract => Some(left.sub(&right)),
                                        BinaryOperator::Multiply => Some(left.mul(&right)),
                                        BinaryOperator::Divide => left.div(&right),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            }
                        }
                        eval_rational(context.syntax, cast.value)
                            .and_then(|rational| rational.to_integer_exact())
                    });
                if let Some(big) = exact_folded
                    && let Ok(term) = ScalarTerm::integer_literal(target_int, big)
                {
                    return Ok((term, ScalarType::Integer(target_int)));
                }
            }
            let (operand, operand_ty) = lower_scalar_term(context, scope, cast.value, None)?;
            let target_scalar = explicit_target.unwrap_or(operand_ty);
            if let (ScalarType::Integer(source_int), ScalarType::Integer(target_int)) =
                (operand_ty, target_scalar)
            {
                if source_int == target_int {
                    return Ok((operand, ScalarType::Integer(target_int)));
                }
                let cast_term = ScalarTerm::integer_exact_cast(source_int, target_int, operand)
                    .map_err(|_| {
                        Unserved::Expression("invalid integer cast in contract clause")
                            .at_machine(scope.machine_id)
                    })?;
                Ok((cast_term, ScalarType::Integer(target_int)))
            } else if operand_ty == target_scalar {
                Ok((operand, target_scalar))
            } else {
                Err(Unserved::Expression("unsupported cast in contract clause")
                    .at_machine(scope.machine_id))
            }
        }
        ExpressionNode::Call(call) => {
            if let Some((_, term)) = scope
                .layout_queries
                .iter()
                .find(|&&(handle, _)| handle == expr_handle)
            {
                let u64_scalar =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
                return Ok((term.clone(), u64_scalar));
            }
            if let Some((terminal_psi::StorageLocationQuery::Alignment, operand)) =
                super::super::storage_location_operand(context, expr_handle, &call)
                && let Some((root, path, place_type)) =
                    resolve_contract_place(context, scope, operand)
            {
                let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                let scalar_type = ScalarType::Integer(integer);
                let mut path: Vec<_> = path.into_iter().map(ScalarReadProjection::from).collect();
                if let ValueType::Record(record, _, _) = place_type {
                    let owner = context.records.get(record).ok_or_else(|| {
                        Unserved::Expression("missing record for storage alignment")
                            .at_machine(scope.machine_id)
                    })?;
                    match owner.shape {
                        StorageShape::Reference { .. } => path.push(ScalarReadProjection::Referent),
                        StorageShape::ElementView { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                        ) => {
                            let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0))
                                .expect("0 fits in u64");
                            path.push(ScalarReadProjection::Index(Box::new(zero)));
                        }
                        StorageShape::Opaque
                        | StorageShape::BorrowingOpaque { .. }
                        | StorageShape::Record(_)
                        | StorageShape::Sum(_)
                        | StorageShape::ByteSequence(_)
                        | StorageShape::FixedArray { .. }
                        | StorageShape::AtomicCell(..)
                        | StorageShape::PrimitiveScalar { .. } => {}
                    }
                }
                path.push(ScalarReadProjection::Alignment);
                return Ok((
                    ScalarTerm::StructuralRead {
                        version: ContentPlaceVersion::Current,
                        root,
                        path,
                        scalar_type,
                    },
                    scalar_type,
                ));
            }
            if intrinsic_expression(context, expr_handle) == Some(IntrinsicDeclaration::Old) {
                if !scope.at_completion {
                    let mut error =
                        Unserved::Expression("old(...) is only allowed in ensures clauses")
                            .at_machine(scope.machine_id);
                    error.source_span = Some(call.target.source_span());
                    return Err(error);
                }
                let args = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments);
                if args.len() == 1 {
                    let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
                    return lower_scalar_term(context, &old_scope, args[0], expected_scalar);
                }
            }
            if let Some(pair) =
                try_inline_scalar_call(context, scope, expr_handle, &call, expected_scalar)?
            {
                return Ok(pair);
            }
            if let Some(prop) =
                try_lower_callback_contract_call(context, scope, expr_handle, &call)?
            {
                match prop {
                    Proposition::Truth => {
                        return Ok((
                            ScalarTerm::Boolean(true),
                            expected_scalar
                                .filter(|scalar| scalar.is_boolean())
                                .unwrap_or(ScalarType::UnsizedBoolean),
                        ));
                    }
                    Proposition::Falsehood => {
                        return Ok((
                            ScalarTerm::Boolean(false),
                            expected_scalar
                                .filter(|scalar| scalar.is_boolean())
                                .unwrap_or(ScalarType::UnsizedBoolean),
                        ));
                    }
                    Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            Err(
                Unserved::Expression("unsupported expression in contract scalar term")
                    .at_machine(scope.machine_id),
            )
        }
        ExpressionNode::Block(block) => {
            if !block.statements.is_empty() || !block.tail.is_valid() {
                return Err(
                    Unserved::Expression("unsupported expression in contract scalar term")
                        .at_machine(scope.machine_id),
                );
            }
            lower_scalar_term(context, scope, block.tail, expected_scalar)
        }
        _ => Err(
            Unserved::Expression("unsupported expression in contract scalar term")
                .at_machine(scope.machine_id),
        ),
    }
}

pub(super) fn binary_arithmetic_policy(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    binary: &syntax_trees::expression::TableBinaryExpression,
) -> Option<crate::body::Policy> {
    crate::body::Policy::of_domain(binary.policy)
        .or_else(|| infer_operand_arithmetic_policy(context, scope, binary.left))
        .or_else(|| match binary.operator {
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => None,
            _ => infer_operand_arithmetic_policy(context, scope, binary.right),
        })
}

pub(super) fn infer_operand_arithmetic_policy(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<crate::body::Policy> {
    if let Some(raw_ty) = context.effective_expression_type(None, expression_handle) {
        let concrete = substitute_generic_param_type(context, raw_ty, scope.spec_type_args);
        if let Some(row) = context.typed.type_pool.row(concrete)
            && row.kind == TypeKind::PolicyInteger
        {
            return match row.data_second {
                1 => Some(crate::body::Policy::Wrapping),
                2 => Some(crate::body::Policy::Saturating),
                _ => None,
            };
        }
    }
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return None;
            }
            let name = idents[0].as_str(context.syntax);
            if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                return infer_operand_arithmetic_policy(context, &caller_scope, substituted);
            }
            if name == "result" {
                return scope.result_policy;
            }
            if let Some(formal_index) = scope.lookup_formal(name)
                && let ValueType::Scalar(_, qual) = scope.formals[formal_index].value_type
            {
                return qual.policy;
            }
            if let Some((_, _, record_id)) = &scope.self_structural
                && let Some((_, ValueType::Scalar(_, qual))) =
                    lookup_record_or_sum_field(context, *record_id, name, scope.active_case)
            {
                return qual.policy;
            }
            None
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = context.syntax.expressions.cast(*cast_handle);
            match cast.domain {
                numerics::arithmetic::ArithmeticDomain::Wrapping => {
                    Some(crate::body::Policy::Wrapping)
                }
                numerics::arithmetic::ArithmeticDomain::Saturating => {
                    Some(crate::body::Policy::Saturating)
                }
                _ => super::super::declarations::policy_for_type_reference_qualified(
                    context,
                    cast.target_type,
                ),
            }
        }
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(*member_handle);
            let (_, field_type) =
                resolve_member_place(context, scope, member.receiver, &member.member)?;
            match field_type {
                ValueType::Scalar(_, qual) => qual.policy,
                _ => None,
            }
        }
        ExpressionNode::Binary(bin) => binary_arithmetic_policy(context, scope, bin),
        ExpressionNode::Unary(unary) => {
            infer_operand_arithmetic_policy(context, scope, unary.operand)
        }
        _ => None,
    }
}

pub(super) fn scalar_field_term(
    version: ContentPlaceVersion,
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar_type: ScalarType,
) -> ScalarTerm {
    match scalar_type {
        ScalarType::Integer(integer) => ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type: integer,
        },
        ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
            version,
            root,
            path,
            width,
        },
        ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
            version,
            root,
            path,
            format,
        },
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => ScalarTerm::BooleanField {
            version,
            root,
            path,
            width: semantic_vocabulary::BooleanWidth::BYTE,
        },
    }
}

pub(super) fn resolve_structural_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<(
    PlaceId,
    Vec<CanonicalStructuralPathSegment>,
    StructuralTypeId,
)> {
    let (root, path, ValueType::Record(record, _, _)) =
        resolve_contract_place(context, scope, expression_handle)?
    else {
        return None;
    };
    Some((root, path, record))
}

// A borrowed scalar has a place even when it has no record declaration.
// Keep its type through projections and let the observer choose what to read.
pub(super) fn resolve_contract_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<(PlaceId, Vec<CanonicalStructuralPathSegment>, ValueType)> {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                return None;
            }
            let name = idents[0].as_str(context.syntax);
            if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                return resolve_contract_place(context, &caller_scope, substituted);
            }
            if let Some((_, place_id, path, field_ty)) = scope
                .pattern_place_bindings
                .iter()
                .rev()
                .find(|(binding_name, _, _, _)| binding_name.as_ref() == name)
            {
                return Some((*place_id, path.clone(), *field_ty));
            }
            if name == "self"
                && let Some((place_id, ref path, record_id)) = scope.self_structural
            {
                Some((place_id, path.clone(), ValueType::record(record_id)))
            } else if name == "result"
                && let Some((place_id, record_id)) = scope.result_place
            {
                Some((place_id, Vec::new(), ValueType::record(record_id)))
            } else if let Some(formal_index) = scope.lookup_formal(name) {
                let formal = &scope.formals[formal_index];
                let place_id = formal.place?;
                Some((place_id, Vec::new(), formal.value_type))
            } else if let Some((self_place, ref self_path, owner_record)) = scope.self_structural
                && let Some((extra_segments, field_type)) =
                    lookup_record_or_sum_field(context, owner_record, name, scope.active_case)
            {
                let mut full_path = self_path.clone();
                full_path.extend(extra_segments);
                Some((self_place, full_path, field_type))
            } else {
                None
            }
        }
        ExpressionNode::Call(call)
            if intrinsic_expression(context, expression_handle)
                == Some(IntrinsicDeclaration::Old) =>
        {
            let arguments = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if arguments.len() == 1 {
                resolve_contract_place(context, scope, arguments[0])
            } else {
                None
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            let subject_expression = context
                .syntax
                .expressions
                .match_subject(saved.capture)
                .subject;
            resolve_contract_place(context, scope, subject_expression)
        }
        ExpressionNode::Borrow(borrow) => resolve_contract_place(context, scope, borrow.target),
        ExpressionNode::Member(inner_handle) => {
            let inner = context.syntax.expressions.member(*inner_handle);
            let ((root_place, inner_path), inner_ty) =
                resolve_member_place(context, scope, inner.receiver, &inner.member)?;
            Some((root_place, inner_path, inner_ty))
        }
        ExpressionNode::Indexed(indexed) => {
            if let ExpressionNode::Range(range) =
                context.syntax.expressions.expression(indexed.index)
                && !range.start.is_valid()
                && !range.end.is_valid()
            {
                return resolve_contract_place(context, scope, indexed.collection);
            }
            let ((root_place, inner_path), inner_ty) =
                resolve_indexed_place(context, scope, indexed.collection, indexed.index)?;
            Some((root_place, inner_path, inner_ty))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            resolve_contract_place(context, scope, unary.operand)
        }
        ExpressionNode::Call(call) => {
            let InlineBody {
                parameters,
                expression: body_expr,
                ..
            } = resolve_inline_callable_body(context, scope, expression_handle, call)?;
            let arguments = context
                .syntax
                .expressions
                .expression_handles(call.arguments);
            if parameters.len() != arguments.len() {
                return None;
            }
            let bindings = parameters
                .into_iter()
                .zip(arguments.iter().copied())
                .collect();
            let inlined_scope = scope.push_arg_substitutions(bindings)?;
            resolve_contract_place(context, &inlined_scope, body_expr)
        }
        _ => None,
    }
}

pub(super) fn resolve_indexed_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    collection_expression: ExpressionHandle,
    index_expression: ExpressionHandle,
) -> Option<((PlaceId, Vec<CanonicalStructuralPathSegment>), ValueType)> {
    let (root_place, mut path, owner_record) =
        resolve_structural_place(context, scope, collection_expression)?;
    let record = context.records.get(owner_record)?;
    if !matches!(record.shape, StorageShape::FixedArray { .. }) {
        return None;
    }
    let raw_index = match context.syntax.expressions.expression(index_expression) {
        ExpressionNode::Integer(literal) => literal.value_u64()?,
        _ => u64::try_from(try_eval_const_int_expr(context, scope, index_expression)?).ok()?,
    };
    path.push(CanonicalStructuralPathSegment::FixedIndex(raw_index));
    Some((
        (root_place, path),
        collection_element_type(context, &record.shape)?,
    ))
}

pub(super) fn collection_element_type(
    context: &SideTableContext<'_>,
    collection: &StorageShape,
) -> Option<ValueType> {
    let (element, qualification) = match *collection {
        StorageShape::FixedArray {
            element,
            qualification,
            ..
        }
        | StorageShape::ElementView {
            element,
            qualification,
            ..
        } => (element, qualification),
        StorageShape::ByteSequence(_) => {
            let byte = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
            return Some(ValueType::plain(ScalarType::Integer(byte)));
        }
        _ => return None,
    };
    match context.records.get(element)?.shape {
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: element_qualification,
        } => Some(ValueType::Scalar(
            scalar_type,
            if qualification.is_none() {
                element_qualification
            } else {
                qualification
            },
        )),
        _ => Some(ValueType::Record(element, qualification, Regions::NONE)),
    }
}

pub(super) fn resolve_member_place(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    object_expression: ExpressionHandle,
    field_ident: &Identifier,
) -> Option<((PlaceId, Vec<CanonicalStructuralPathSegment>), ValueType)> {
    let (root_place, mut path, owner_record) =
        resolve_structural_place(context, scope, object_expression)?;
    let field_type = project_member(
        context,
        scope,
        object_expression,
        field_ident,
        owner_record,
        &mut path,
    )?;
    Some(((root_place, path), field_type))
}

// Static places and indexed reads use the same field, case and borrow paths.
pub(super) fn project_member<Segment: From<CanonicalStructuralPathSegment>>(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    object_expression: ExpressionHandle,
    field_ident: &Identifier,
    owner_record: StructuralTypeId,
    path: &mut Vec<Segment>,
) -> Option<ValueType> {
    let field_name = field_ident.as_str(context.syntax);
    let owner_record = match context.records.get(owner_record)?.shape {
        StorageShape::Reference {
            referent,
            access:
                terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow,
        } => {
            path.push(Segment::from(CanonicalStructuralPathSegment::Referent));
            referent
        }
        _ => owner_record,
    };
    let effective_case = if let ExpressionNode::SavedSubject(saved) =
        context.syntax.expressions.expression(object_expression)
        && saved.pattern_head.is_valid()
        && let Some(StorageShape::Sum(cases)) = context
            .records
            .get(owner_record)
            .map(|record| &record.shape)
        && let Ok(case_index) = resolve_contract_match_case_index(
            context,
            scope.machine_id,
            owner_record,
            saved.pattern_head,
        )
        && let Some(case) = cases.get(case_index)
    {
        Some(case.id)
    } else {
        scope.active_case
    };
    let (extra_segments, field_type) =
        lookup_record_or_sum_field(context, owner_record, field_name, effective_case)?;
    path.extend(extra_segments.into_iter().map(Segment::from));
    Some(field_type)
}

pub(super) fn active_case_from_proposition(prop: &Proposition) -> Option<StructuralCaseId> {
    match prop {
        Proposition::StructuralCaseMembership { case, .. } => Some(*case),
        Proposition::Conjunction(parts) => parts.iter().find_map(active_case_from_proposition),
        _ => None,
    }
}

pub(in super::super) fn lookup_record_or_sum_field(
    context: &SideTableContext<'_>,
    record_id: StructuralTypeId,
    field_name: &str,
    active_case: Option<StructuralCaseId>,
) -> Option<(Vec<CanonicalStructuralPathSegment>, ValueType)> {
    let metadata = context.record_metadata_for(record_id)?;
    let record = context.records.get(record_id)?;
    match &record.shape {
        StorageShape::Record(fields) => {
            if let Some(field) = record.erased.iter().find(|field| {
                if let Some(ordinal) = field.value_parameter {
                    context
                        .value_parameter(record_id, ordinal)
                        .is_some_and(|parameter| {
                            parameter.name.as_str(context.syntax) == field_name
                        })
                } else {
                    field.identity.as_ref() == field_name
                }
            }) {
                return Some((
                    vec![CanonicalStructuralPathSegment::Field(field.id)],
                    field.value_type,
                ));
            }
            let field_index = metadata
                .field_names
                .iter()
                .position(|name| name.as_ref() == field_name)?;
            let field = fields.get(field_index)?;
            Some((
                vec![CanonicalStructuralPathSegment::Field(field.id)],
                field.value_type,
            ))
        }
        StorageShape::Sum(cases) => {
            if let Some(target_case_id) = active_case {
                for (case_index, case) in cases.iter().enumerate() {
                    if case.id == target_case_id
                        && let Some(case_fields) = metadata.case_field_names.get(case_index)
                        && let Some(field_index) = case_fields
                            .iter()
                            .position(|name| name.as_ref() == field_name)
                        && let Some(field) = case.fields.get(field_index)
                    {
                        return Some((
                            vec![
                                CanonicalStructuralPathSegment::Case(case.id),
                                CanonicalStructuralPathSegment::Field(field.id),
                            ],
                            field.value_type,
                        ));
                    }
                }
            }
            for (case_index, case_fields) in metadata.case_field_names.iter().enumerate() {
                if let Some(field_index) = case_fields
                    .iter()
                    .position(|name| name.as_ref() == field_name)
                    && let Some(case) = cases.get(case_index)
                    && let Some(field) = case.fields.get(field_index)
                {
                    return Some((
                        vec![
                            CanonicalStructuralPathSegment::Case(case.id),
                            CanonicalStructuralPathSegment::Field(field.id),
                        ],
                        field.value_type,
                    ));
                }
            }
            None
        }
        _ => None,
    }
}

pub(in super::super) fn scalar_type_from_type_id(
    context: &SideTableContext<'_>,
    type_id: TypeId,
) -> Option<ScalarType> {
    match type_id {
        TypeId::F32 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
        TypeId::F64 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        _ => {
            let row = context.typed.type_pool.row(type_id)?;
            match row.kind {
                typed_trees::side_table::TypeKind::Bool => context.boolean_scalar(type_id),
                typed_trees::side_table::TypeKind::Int => {
                    context.integer_type(type_id).map(ScalarType::Integer)
                }
                typed_trees::side_table::TypeKind::Float => {
                    let format = if row.data_first == 32 {
                        IeeeFloatFormat::Binary32
                    } else {
                        IeeeFloatFormat::Binary64
                    };
                    Some(ScalarType::IeeeFloat(format))
                }
                typed_trees::side_table::TypeKind::PolicyInteger
                | typed_trees::side_table::TypeKind::ConstInteger => {
                    let base = TypeId::new(row.data_first)?;
                    scalar_type_from_type_id(context, base)
                }
                typed_trees::side_table::TypeKind::Reference => {
                    let referent = TypeId::new(row.data_first)?;
                    scalar_type_from_type_id(context, referent)
                }
                _ => None,
            }
        }
    }
}

pub(super) fn push_flattened_conjunction(prop: Proposition, out: &mut Vec<Proposition>) {
    match &prop {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => {
            for part in parts {
                push_flattened_conjunction(part.clone(), out);
            }
        }
        _ => out.push(prop),
    }
}

pub(super) fn push_flattened_disjunction(prop: Proposition, out: &mut Vec<Proposition>) {
    match &prop {
        Proposition::Falsehood => {}
        Proposition::Disjunction(parts) => {
            for part in parts {
                push_flattened_disjunction(part.clone(), out);
            }
        }
        _ => out.push(prop),
    }
}

pub(super) fn crash_guard_from_clauses(
    mut clauses: Vec<Proposition>,
    machine_id: MachineId,
) -> Checked<terminal_psi::CrashRouteGuard> {
    if clauses.is_empty() {
        return Ok(terminal_psi::CrashRouteGuard::Truth);
    }
    let prop = if clauses.len() == 1 {
        clauses.pop().unwrap()
    } else {
        let mut flat = Vec::new();
        for clause in clauses {
            push_flattened_conjunction(clause, &mut flat);
        }
        crate::canonical::conjunction(flat, machine_id)?
    };
    match prop {
        Proposition::Truth => Ok(terminal_psi::CrashRouteGuard::Truth),
        other => Ok(terminal_psi::CrashRouteGuard::Predicate(
            terminal_psi::CrashPredicateTerm::new(other),
        )),
    }
}

pub(super) fn push_crash_route(
    routes: &mut Vec<terminal_psi::CrashRouteBucket>,
    cause: semantic_vocabulary::CrashCause,
    guard: terminal_psi::CrashRouteGuard,
) {
    if let Some(bucket) = routes.iter_mut().find(|bucket| bucket.cause == cause) {
        if !bucket.alternatives.contains(&guard) {
            bucket.alternatives.push(guard);
        }
    } else {
        routes.push(terminal_psi::CrashRouteBucket {
            cause,
            alternatives: vec![guard],
        });
    }
}

pub(super) fn try_eval_compile_time_contract_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
) -> Option<Proposition> {
    if intrinsic_expression(context, expression) == Some(IntrinsicDeclaration::FixedWidthInteger) {
        let is_fixed_int_scalar = |scalar: ScalarType| matches!(scalar, ScalarType::Integer(int_ty) if !int_ty.is_address() && int_ty.bits().is_some());
        let is_fixed_int = scope
            .self_scalar
            .as_ref()
            .is_some_and(|(_, scalar)| is_fixed_int_scalar(*scalar))
            || scope.spec_type_args.first().copied().is_some_and(|raw_ty| {
                TypeId::new(raw_ty).is_some_and(|type_id| {
                    scalar_type_from_type_id(context, type_id).is_some_and(is_fixed_int_scalar)
                })
            });
        return Some(if is_fixed_int {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    None
}

pub(super) fn const_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_arguments: &[u32],
) -> Vec<(Arc<str>, ScalarTerm, ScalarType)> {
    let mut bindings = Vec::new();
    let parameters = context.syntax.items.type_parameters(type_parameters);
    for (param_idx, (param, &raw_arg)) in parameters
        .iter()
        .zip(spec_type_arguments.iter())
        .enumerate()
    {
        // `TypeParameterKind::Value` binders are lowered as real runtime formals in
        // `declarations.rs` / `bodies.rs` / `ClauseScope::formal_names`, not compile-time literals.
        if matches!(param.kind, TypeParameterKind::Value { .. })
            || matches!(param.kind, TypeParameterKind::Const { type_reference }
                if context.service_implementation(raw_arg, type_reference).is_some())
        {
            continue;
        }
        let carrier_from_parameter = match param.kind {
            TypeParameterKind::Const { type_reference } => context
                .type_reference_type(type_reference)
                .and_then(|ty| scalar_type_from_type_id(context, ty)),
            _ => None,
        };
        if let Some(&(_, override_val)) = context
            .active_const_overrides
            .iter()
            .find(|&&(ci, _)| ci == param_idx)
        {
            let integer_type = match carrier_from_parameter {
                Some(ScalarType::Integer(ty)) => ty,
                _ => match IntegerType::new(IntegerSign::Unsigned, 64) {
                    Ok(ty) => ty,
                    Err(_) => continue,
                },
            };
            if let Ok(term) =
                ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(override_val))
            {
                bindings.push((
                    Arc::from(param.name.as_str(context.syntax)),
                    term,
                    ScalarType::Integer(integer_type),
                ));
            }
            continue;
        }
        if prepared_source::side_table::decode_spec_const_value(raw_arg).is_some() {
            if let Some(const_val) = context.resolve_spec_const_value(raw_arg)
                && let Some((term, scalar_ty)) =
                    scalar_term_from_prepared_const(const_val, carrier_from_parameter)
            {
                bindings.push((
                    Arc::from(param.name.as_str(context.syntax)),
                    term,
                    scalar_ty,
                ));
            }
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(row) = context.typed.type_pool.row(type_id)
            && row.kind == TypeKind::ConstInteger
        {
            let carrier_from_argument = TypeId::new(row.data_first)
                .and_then(|carrier_id| scalar_type_from_type_id(context, carrier_id));
            let Some(ScalarType::Integer(integer_type)) =
                carrier_from_argument.or(carrier_from_parameter)
            else {
                continue;
            };
            let raw_bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
            let value_big = if integer_type.sign() == IntegerSign::Signed {
                bignum::BigInt::from(raw_bits as i64)
            } else {
                bignum::BigInt::from(raw_bits)
            };
            if let Ok(term) = ScalarTerm::integer_literal(integer_type, value_big) {
                bindings.push((
                    Arc::from(param.name.as_str(context.syntax)),
                    term,
                    ScalarType::Integer(integer_type),
                ));
            }
            continue;
        }
        // Stage 04 encodes `const_literal` static arguments directly as `(value as u32).max(1)`
        // (never setting the 0x4000_0000 symbol-tag bit).
        if matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) && (raw_arg & 0x4000_0000) == 0
        {
            let integer_type = match carrier_from_parameter {
                Some(ScalarType::Integer(ty)) => ty,
                _ => match IntegerType::new(IntegerSign::Unsigned, 64) {
                    Ok(ty) => ty,
                    Err(_) => continue,
                },
            };
            if let Ok(term) =
                ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(raw_arg))
            {
                bindings.push((
                    Arc::from(param.name.as_str(context.syntax)),
                    term,
                    ScalarType::Integer(integer_type),
                ));
            }
        }
    }
    bindings
}

pub(super) fn composite_const_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_arguments: &[u32],
) -> Vec<(Arc<str>, prepared_source::side_table::ConstValueId)> {
    let mut bindings = Vec::new();
    let parameters = context.syntax.items.type_parameters(type_parameters);
    for (param, &raw_arg) in parameters.iter().zip(spec_type_arguments.iter()) {
        if !matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_arg)
            && matches!(
                context.prepared.const_value(const_id),
                Some(prepared_source::side_table::PreparedConstValue::EvaluatedRef { .. })
            )
        {
            bindings.push((Arc::from(param.name.as_str(context.syntax)), const_id));
        }
    }
    bindings
}

pub(super) fn try_lower_composite_const_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    if scope.composite_const_bindings.is_empty() || !receiver.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(receiver)
    else {
        return None;
    };
    let idents = context.syntax.expressions.identifier_path_members(*members);
    if idents.len() != 1 {
        return None;
    }
    let parameter_name = idents[0].as_str(context.syntax);
    let &(_, const_id) = scope
        .composite_const_bindings
        .iter()
        .find(|(name, _)| name.as_ref() == parameter_name)?;
    let field_val = context.prepared.const_record_field(const_id, member_name)?;
    scalar_term_from_prepared_const(field_val, expected_scalar)
}

pub(super) fn try_lower_composite_const_indexed(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    collection: ExpressionHandle,
    index_expression: ExpressionHandle,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    if scope.composite_const_bindings.is_empty()
        || !collection.is_valid()
        || !index_expression.is_valid()
    {
        return None;
    }
    let ExpressionNode::Name { members, .. } = context.syntax.expressions.expression(collection)
    else {
        return None;
    };
    let idents = context.syntax.expressions.identifier_path_members(*members);
    if idents.len() != 1 {
        return None;
    }
    let parameter_name = idents[0].as_str(context.syntax);
    let &(_, const_id) = scope
        .composite_const_bindings
        .iter()
        .find(|(name, _)| name.as_ref() == parameter_name)?;
    let index_val = match context.syntax.expressions.expression(index_expression) {
        ExpressionNode::Integer(lit) => lit
            .value_u64()
            .and_then(|index_value| usize::try_from(index_value).ok()),
        _ => None,
    }?;
    let elem_val = context.prepared.const_array_element(const_id, index_val)?;
    scalar_term_from_prepared_const(elem_val, expected_scalar)
}

pub(super) fn type_param_bindings_from_type_params(
    context: &SideTableContext<'_>,
    type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    spec_type_arguments: &[u32],
) -> Vec<(symbol_resolved_trees::side_table::SymbolId, TypeId)> {
    let mut bindings = Vec::new();
    let parameters = context.syntax.items.type_parameters(type_parameters);
    for (param, &raw_arg) in parameters.iter().zip(spec_type_arguments.iter()) {
        if matches!(param.kind, TypeParameterKind::Value { .. })
            || matches!(param.kind, TypeParameterKind::Const { type_reference }
                if (raw_arg & 0x4000_0000) == 0 && context.service_implementation(raw_arg, type_reference).is_none() && context.static_conformance(raw_arg).is_none())
        {
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(symbol) = context.resolved.parameter_symbol(param.name.source_span())
        {
            bindings.push((symbol, type_id));
        }
    }
    bindings
}

pub(in super::super) fn is_identity(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    intrinsic_expression(context, expression) == Some(IntrinsicDeclaration::Identity)
        || content::foundation_identity(context, call)
}

pub(in super::super) fn is_mere_call(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    let sym = context
        .resolved
        .expression_symbol(context.dense_index, expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })
                .flatten()
        });
    sym.is_some_and(|symbol| {
        context.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::IsMere)
    })
}

pub(super) fn is_address_bound_expr(
    context: &SideTableContext<'_>,
    expression_handle: ExpressionHandle,
) -> bool {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            idents.len() == 2
                && idents[0].as_str(context.syntax) == "address"
                && idents[1].as_str(context.syntax) == "Bound"
        }
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(*member_handle);
            if member.member.as_str(context.syntax) != "Bound" {
                return false;
            }
            if let ExpressionNode::Name { members, .. } =
                context.syntax.expressions.expression(member.receiver)
            {
                let idents = context.syntax.expressions.identifier_path_members(*members);
                return idents.len() == 1 && idents[0].as_str(context.syntax) == "address";
            }
            false
        }
        _ => false,
    }
}

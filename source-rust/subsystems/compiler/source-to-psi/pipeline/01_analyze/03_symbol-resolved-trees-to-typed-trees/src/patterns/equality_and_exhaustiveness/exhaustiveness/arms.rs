//! Transition-arm guard classification, boolean/domain matching, and uncovered-case naming.

use symbols::SymbolHandle;

use super::subjects::{
    flatten_binary, generic_base_symbol, same_coverage_subject, subject_data_index,
};
use super::{ArmShape, CaseClaim, DispatchScope, FiniteConstraint, LeafContribution};
use crate::source_resolved as resolved;
use crate::tables::resolved_expressions;
use resolved::SymbolResolvedTrees;
use resolved::data::{DataDefinition, DataMember, DataVariant};
use resolved::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use resolved::name::DiagnosticName;
use resolved::statement::TransitionGuardNode;

pub(super) fn boolean_value(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
) -> Option<bool> {
    use application_identity::const_value::{DecodedCanonicalConstValue, decode_declaration_value};
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => Some(*value),
        ExpressionNode::Name(path) => {
            let declaration = program.const_declaration(path.symbol)?;
            let encoding = declaration.evaluated_value.as_ref()?.encoding()?;
            match decode_declaration_value(encoding)? {
                DecodedCanonicalConstValue::Boolean(value) => Some(value),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn closed_boolean_guard(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
) -> Option<bool> {
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Equal => {
            Some(boolean_value(program, binary.left)? == boolean_value(program, binary.right)?)
        }
        _ => boolean_value(program, expression),
    }
}

pub(super) fn boolean_constraint(
    program: &SymbolResolvedTrees,
    binary: &resolved::expression::TableBinaryExpression,
) -> Option<FiniteConstraint> {
    if binary.operator != BinaryOperator::Equal {
        return None;
    }
    [(binary.left, binary.right), (binary.right, binary.left)]
        .into_iter()
        .find_map(|(subject, pattern)| {
            boolean_value(program, pattern).map(|value| FiniteConstraint::Bool {
                subject,
                epoch: 0,
                value,
            })
        })
}

fn classify_single_conjunct(scope: &DispatchScope<'_>, conjunct: ExpressionHandle) -> ArmShape {
    let program = scope.program;
    match program.tables.bodies.expressions.expression(conjunct) {
        ExpressionNode::Membership(_) => match classify_membership_union(scope, conjunct) {
            Some(claim) if claim.covered.is_some() => {
                ArmShape::Finite(vec![FiniteConstraint::Case(claim)])
            }
            Some(claim) => ArmShape::UncountedCase(claim),
            None => ArmShape::Opaque,
        },
        ExpressionNode::Boolean(value) => {
            if *value {
                ArmShape::Default
            } else {
                ArmShape::Opaque
            }
        }
        ExpressionNode::Name(_) => match boolean_value(program, conjunct) {
            Some(true) => ArmShape::Default,
            _ => ArmShape::Opaque,
        },
        ExpressionNode::Binary(binary) => match binary.operator {
            BinaryOperator::Or => match classify_membership_union(scope, conjunct) {
                Some(claim) if claim.covered.is_some() => {
                    ArmShape::Finite(vec![FiniteConstraint::Case(claim)])
                }
                Some(claim) => ArmShape::UncountedCase(claim),
                None => ArmShape::Opaque,
            },
            BinaryOperator::Equal => {
                if let (Some(left), Some(right)) = (
                    boolean_value(program, binary.left),
                    boolean_value(program, binary.right),
                ) {
                    return if left == right {
                        ArmShape::Default
                    } else {
                        ArmShape::Opaque
                    };
                }
                if let Some(constraint) = boolean_constraint(program, binary) {
                    return ArmShape::Finite(vec![constraint]);
                }
                ArmShape::Compare {
                    left: binary.left,
                    right: binary.right,
                    negated: false,
                }
            }
            BinaryOperator::NotEqual => ArmShape::Compare {
                left: binary.left,
                right: binary.right,
                negated: true,
            },
            _ => ArmShape::Opaque,
        },
        _ => ArmShape::Opaque,
    }
}

pub(super) fn classify_arm(scope: &DispatchScope<'_>, guard: &TransitionGuardNode) -> ArmShape {
    let program = scope.program;
    let TransitionGuardNode::When(expression) = guard else {
        return ArmShape::Default;
    };

    if !matches!(
        program.tables.bodies.expressions.expression(*expression),
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And
    ) {
        return classify_single_conjunct(scope, *expression);
    }

    let mut conjuncts = Vec::new();
    flatten_binary(program, *expression, BinaryOperator::And, &mut conjuncts);

    let mut constraints = Vec::new();
    let mut first_case_claim = None;
    let mut countable = true;
    for conjunct in conjuncts {
        if let Some(claim) = classify_membership_union(scope, conjunct) {
            if first_case_claim.is_none() {
                first_case_claim = Some(CaseClaim {
                    data_index: claim.data_index,
                    subject: claim.subject,
                    epoch: 0,
                    covered: None,
                });
            }
            if claim.covered.is_none() {
                countable = false;
            }
            constraints.push(FiniteConstraint::Case(claim));
            continue;
        }
        if boolean_value(program, conjunct) == Some(true) {
            continue;
        }
        if let ExpressionNode::Binary(binary) =
            program.tables.bodies.expressions.expression(conjunct)
            && let Some(constraint) = boolean_constraint(program, binary)
        {
            constraints.push(constraint);
        } else {
            countable = false;
        }
    }
    if countable && !constraints.is_empty() {
        ArmShape::Finite(constraints)
    } else if let Some(claim) = first_case_claim {
        ArmShape::UncountedCase(claim)
    } else {
        ArmShape::Opaque
    }
}

fn classify_membership_union(
    scope: &DispatchScope<'_>,
    expression: ExpressionHandle,
) -> Option<CaseClaim> {
    let program = scope.program;
    let expressions = &program.tables.bodies.expressions;
    match expressions.expression(expression) {
        ExpressionNode::Membership(membership) => {
            return match classify_membership_leaf(scope, membership) {
                LeafContribution::Tags {
                    data_index,
                    variants,
                } => Some(CaseClaim {
                    data_index,
                    subject: membership.value,
                    epoch: 0,
                    covered: Some(variants),
                }),
                LeafContribution::Predicate { data_index } => Some(CaseClaim {
                    data_index,
                    subject: membership.value,
                    epoch: 0,
                    covered: None,
                }),
                LeafContribution::NotCase => None,
            };
        }
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Or => {}
        _ => return None,
    }

    let mut leaves = Vec::new();
    flatten_binary(program, expression, BinaryOperator::Or, &mut leaves);

    let mut subject = ExpressionHandle::invalid();
    let mut data_index: Option<usize> = None;
    let mut variants: Vec<usize> = Vec::new();
    let mut countable = true;

    for leaf in leaves {
        let ExpressionNode::Membership(membership) = expressions.expression(leaf) else {
            return None;
        };

        if subject.is_valid() {
            if !same_coverage_subject(scope, subject, membership.value) {
                countable = false;
            }
        } else {
            subject = membership.value;
        }

        match classify_membership_leaf(scope, membership) {
            LeafContribution::Tags {
                data_index: leaf_data,
                variants: leaf_variants,
            } => match data_index {
                None => {
                    data_index = Some(leaf_data);
                    variants.extend(leaf_variants);
                }
                Some(existing) if existing == leaf_data => variants.extend(leaf_variants),
                Some(_) => countable = false,
            },
            LeafContribution::Predicate {
                data_index: leaf_data,
            } => {
                data_index.get_or_insert(leaf_data);
                countable = false;
            }
            LeafContribution::NotCase => countable = false,
        }
    }

    let data_index = data_index?;
    Some(CaseClaim {
        data_index,
        subject,
        epoch: 0,
        covered: countable.then_some(variants),
    })
}

fn classify_membership_leaf(
    scope: &DispatchScope<'_>,
    membership: &resolved::expression::TableMembershipExpression,
) -> LeafContribution {
    let program = scope.program;
    if membership.domain_symbol.is_valid() {
        return classify_declared_domain(scope, membership.domain_symbol);
    }

    let subject_data = subject_data_index(scope, membership.value);
    match find_case(program, subject_data, membership) {
        Some((data_index, variant)) => LeafContribution::Tags {
            data_index,
            variants: vec![variant],
        },
        None => LeafContribution::NotCase,
    }
}

fn classify_declared_domain(
    scope: &DispatchScope<'_>,
    domain_symbol: SymbolHandle,
) -> LeafContribution {
    let program = scope.program;
    let Some(domain) = program.domain_definition_by_symbol(domain_symbol) else {
        return LeafContribution::NotCase;
    };

    let resolved::types::TypeReference::Named {
        symbol: target,
        name,
        ..
    } = &domain.target_type
    else {
        return LeafContribution::NotCase;
    };
    let data_index = if target.is_valid() {
        program
            .data_definitions
            .position_by_symbol(*target)
            .map(|position| position as usize)
    } else {
        data_definition_index(program, name)
    };
    let Some(data_index) = data_index else {
        return LeafContribution::NotCase;
    };
    if case_count(program, &program.data_definitions[data_index]) == 0 {
        return LeafContribution::NotCase;
    }

    let [resolved::domain::ProofFact::Expression(case_union)] = program.proof_facts(domain.facts)
    else {
        return LeafContribution::Predicate { data_index };
    };

    let mut leaves = Vec::new();
    flatten_binary(program, *case_union, BinaryOperator::Or, &mut leaves);

    let expressions = &program.tables.bodies.expressions;
    let mut variants = Vec::new();
    for leaf in leaves {
        let ExpressionNode::Membership(leaf_membership) = expressions.expression(leaf) else {
            return LeafContribution::Predicate { data_index };
        };
        if !is_domain_subject(program, domain, leaf_membership.value) {
            return LeafContribution::Predicate { data_index };
        }
        if leaf_membership.domain_symbol.is_valid() {
            return LeafContribution::Predicate { data_index };
        }
        match find_case(program, Some(data_index), leaf_membership) {
            Some((leaf_data, variant)) if leaf_data == data_index => variants.push(variant),
            _ => return LeafContribution::Predicate { data_index },
        }
    }

    LeafContribution::Tags {
        data_index,
        variants,
    }
}

fn is_domain_subject(
    program: &SymbolResolvedTrees,
    domain: &resolved::domain::DomainDefinition,
    expression: ExpressionHandle,
) -> bool {
    matches!(
        program.tables.bodies.expressions.expression(expression),
        ExpressionNode::Name(path)
            if domain.subject_symbol.is_valid()
                && path.symbol == domain.subject_symbol
                && path.head_symbol == domain.subject_symbol
                && path.members.count() == 1
                && program.tables.bodies.expressions.name_path_member_symbols(path.member_symbols)
                    == [domain.subject_symbol]
    )
}

pub(super) fn find_case(
    program: &SymbolResolvedTrees,
    subject_data: Option<usize>,
    membership: &resolved::expression::TableMembershipExpression,
) -> Option<(usize, usize)> {
    let subject_index = |data_index| match subject_data {
        Some(subject_index)
            if generic_base_symbol(&program.data_definitions[subject_index])
                == Some(program.data_definitions[data_index].symbol) =>
        {
            subject_index
        }
        _ => data_index,
    };
    if membership.case_type_symbol.is_valid() {
        let data_index = program
            .data_definitions
            .position_by_symbol(membership.case_type_symbol)? as usize;
        let variant = variant_index(program, &program.data_definitions[data_index], |variant| {
            variant.symbol == membership.case_symbol
        })?;
        return Some((subject_index(data_index), variant));
    }
    let members = resolved_expressions(program).name_path_members(membership.domain);
    let [type_name, case_name] = members else {
        return None;
    };
    let data_index = data_definition_index(program, type_name)?;
    let variant = variant_index(program, &program.data_definitions[data_index], |variant| {
        variant.name.as_str() == case_name.as_str()
    })?;
    Some((subject_index(data_index), variant))
}

pub(crate) fn data_definition_index(
    program: &SymbolResolvedTrees,
    type_name: &DiagnosticName,
) -> Option<usize> {
    if type_name.is_source_backed() {
        let symbol = program
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                type_name.as_str(),
                &[symbols::SymbolKind::Data],
                type_name.source_span(),
            )?;
        return program
            .data_definitions
            .position_by_symbol(symbol)
            .map(|position| position as usize);
    }
    program
        .data_definitions
        .iter()
        .position(|definition| definition.name.as_str() == type_name.as_str())
}

pub(super) fn variant_index(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    matches: impl Fn(&DataVariant) -> bool,
) -> Option<usize> {
    program
        .data_members(definition.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant),
            DataMember::Field(_) => None,
        })
        .position(matches)
}

pub(super) fn case_count(program: &SymbolResolvedTrees, definition: &DataDefinition) -> usize {
    program
        .data_members(definition.members)
        .iter()
        .filter(|member| matches!(member, DataMember::Variant(_)))
        .count()
}

pub(super) fn uncovered_case_names(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    covered: &[bool],
) -> Vec<String> {
    program
        .data_members(definition.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant.name.as_str()),
            DataMember::Field(_) => None,
        })
        .zip(covered.iter())
        .filter(|&(_, covered)| !covered)
        .map(|(name, _)| name.to_owned())
        .collect()
}

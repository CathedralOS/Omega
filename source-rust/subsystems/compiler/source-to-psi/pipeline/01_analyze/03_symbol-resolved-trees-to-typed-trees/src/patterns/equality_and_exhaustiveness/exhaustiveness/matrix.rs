//! Finite coverage-axis construction, uninhabited-case pruning, and matrix search.

use symbols::SymbolHandle;

use super::subjects::{same_coverage_subject, subject_declared_type};
use super::{CaseClaim, DispatchScope, FiniteConstraint};
use crate::source_resolved as resolved;
use resolved::SymbolResolvedTrees;
use resolved::data::{DataDefinition, DataMember, DataVariant};
use resolved::expression::{ExpressionHandle, ExpressionNode};
use resolved::types::TypeReference;

pub(super) struct FiniteAxis {
    pub(super) subject: ExpressionHandle,
    pub(super) epoch: usize,
    pub(super) kind: FiniteAxisKind,
    pub(super) possible_cases: Vec<usize>,
}

#[derive(Clone, Copy)]
pub(super) enum FiniteAxisKind {
    Case { data_index: usize },
    Bool,
}

pub(super) enum MatrixCoverage {
    Complete,
    Uncovered(Vec<usize>),
    TooLarge,
}

pub(super) fn finite_axes(
    scope: &DispatchScope<'_>,
    arms: &[Vec<FiniteConstraint>],
    uncounted_claims: &[CaseClaim],
) -> Vec<FiniteAxis> {
    let mut axes = Vec::new();
    for constraint in arms.iter().flatten() {
        match constraint {
            FiniteConstraint::Case(claim) => push_axis(
                scope,
                &mut axes,
                claim.subject,
                claim.epoch,
                FiniteAxisKind::Case {
                    data_index: claim.data_index,
                },
            ),
            FiniteConstraint::Bool { subject, epoch, .. } => {
                push_axis(scope, &mut axes, *subject, *epoch, FiniteAxisKind::Bool)
            }
        }
    }
    for claim in uncounted_claims {
        push_axis(
            scope,
            &mut axes,
            claim.subject,
            claim.epoch,
            FiniteAxisKind::Case {
                data_index: claim.data_index,
            },
        );
    }
    axes
}

fn push_axis(
    scope: &DispatchScope<'_>,
    axes: &mut Vec<FiniteAxis>,
    subject: ExpressionHandle,
    epoch: usize,
    kind: FiniteAxisKind,
) {
    let program = scope.program;
    if axes.iter().any(|axis| {
        axis.epoch == epoch
            && axis_kinds_equal(axis.kind, kind)
            && same_coverage_subject(scope, axis.subject, subject)
    }) {
        return;
    }
    let possible_cases = match kind {
        FiniteAxisKind::Case { data_index } => {
            possible_case_indexes(scope, subject, &program.data_definitions[data_index])
        }
        FiniteAxisKind::Bool => Vec::new(),
    };
    axes.push(FiniteAxis {
        subject,
        epoch,
        kind,
        possible_cases,
    });
}

pub(super) fn possible_case_indexes(
    scope: &DispatchScope<'_>,
    subject: ExpressionHandle,
    definition: &DataDefinition,
) -> Vec<usize> {
    let program = scope.program;
    let bindings = subject_type_bindings(scope, subject, definition);
    let mut visiting = Vec::new();
    program
        .data_members(definition.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant),
            DataMember::Field(_) => None,
        })
        .enumerate()
        .filter_map(|(variant_index, variant)| {
            visiting.clear();
            (!variant_is_impossible(program, variant, &bindings, &mut visiting)
                && !default_domain_excludes(program, definition, variant, &bindings))
            .then_some(variant_index)
        })
        .collect()
}

/// Whether the data's default domain refutes `variant` at the subject's
/// closed type arguments. data_and_literals.md, "Case constraints": a
/// `requires` clause may tie case membership to a type equation, so on
/// `Value<bool>` the clause `((self in Value::Integer) && T == i32) ||
/// ((self in Value::Boolean) && T == bool)` leaves `Integer` impossible
/// and a dispatch need not name it. Only literal case tests on `self` and
/// equations between two closed named types are decided; any other term is
/// unknown, so the case stays possible.
fn default_domain_excludes(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    variant: &DataVariant,
    bindings: &[(SymbolHandle, TypeReference)],
) -> bool {
    program
        .proof_facts(definition.requires_facts)
        .iter()
        .any(|fact| match fact {
            resolved::domain::ProofFact::Expression(clause) => {
                clause_value(program, definition, variant, bindings, *clause) == Some(false)
            }
            resolved::domain::ProofFact::Membership(_) => false,
        })
}

/// The clause's truth for a value in `variant`, when the clause decides it.
fn clause_value(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    variant: &DataVariant,
    bindings: &[(SymbolHandle, TypeReference)],
    clause: ExpressionHandle,
) -> Option<bool> {
    use resolved::expression::BinaryOperator;
    let expressions = &program.tables.bodies.expressions;
    match expressions.expression(clause) {
        ExpressionNode::Boolean(value) => Some(*value),
        ExpressionNode::Binary(binary) => match binary.operator {
            BinaryOperator::And => {
                let left = clause_value(program, definition, variant, bindings, binary.left);
                if left == Some(false) {
                    return Some(false);
                }
                let right = clause_value(program, definition, variant, bindings, binary.right);
                match (left, right) {
                    (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                }
            }
            BinaryOperator::Or => {
                let left = clause_value(program, definition, variant, bindings, binary.left);
                if left == Some(true) {
                    return Some(true);
                }
                let right = clause_value(program, definition, variant, bindings, binary.right);
                match (left, right) {
                    (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                let left = closed_type_symbol(program, bindings, binary.left)?;
                let right = closed_type_symbol(program, bindings, binary.right)?;
                Some((left == right) == (binary.operator == BinaryOperator::Equal))
            }
            _ => None,
        },
        ExpressionNode::Membership(membership) => {
            let ExpressionNode::Name(path) = expressions.expression(membership.value) else {
                return None;
            };
            let is_self = matches!(
                expressions.name_path_members(path.members),
                [name] if name.as_str() == "self"
            );
            let case = membership.case_symbol;
            (is_self
                && case.is_valid()
                && program.symbols.get(case).kind == symbols::SymbolKind::Variant
                && program.symbols.get(case).parent == definition.symbol)
                .then_some(case == variant.symbol)
        }
        _ => None,
    }
}

/// The declaration a type operand of an equation names once the subject's
/// type arguments are substituted, when it is a closed builtin or data type
/// without arguments.
fn closed_type_symbol(
    program: &SymbolResolvedTrees,
    bindings: &[(SymbolHandle, TypeReference)],
    operand: ExpressionHandle,
) -> Option<SymbolHandle> {
    let named = |reference: &TypeReference| match reference {
        TypeReference::Named { symbol, .. } => Some(*symbol),
        _ => None,
    };
    let symbol = match program.tables.bodies.expressions.expression(operand) {
        ExpressionNode::TypeExpression(reference) => {
            named(program.child_type_reference(*reference))?
        }
        ExpressionNode::Name(path) => path.symbol,
        _ => return None,
    };
    let symbol = match bindings.iter().find(|(parameter, _)| *parameter == symbol) {
        Some((_, bound)) => named(bound)?,
        None => symbol,
    };
    (symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            symbols::SymbolKind::BuiltinType | symbols::SymbolKind::Data
        ))
    .then_some(symbol)
}

fn subject_type_bindings(
    scope: &DispatchScope<'_>,
    subject: ExpressionHandle,
    definition: &DataDefinition,
) -> Vec<(SymbolHandle, TypeReference)> {
    let program = scope.program;
    if program
        .data_type_parameters(definition.type_parameters)
        .is_empty()
    {
        return Vec::new();
    }
    let Some(declared) = subject_declared_type(scope, subject) else {
        return Vec::new();
    };
    let mut current = declared.as_ref();
    loop {
        match current {
            TypeReference::Reference(reference) => {
                current = program.child_type_reference(reference.referee);
            }
            TypeReference::Constrained(constrained) => {
                current = program.child_type_reference(constrained.base_type);
            }
            TypeReference::AliasUse { expansion, .. } => current = expansion,
            TypeReference::Generic(generic) if generic.base_symbol == definition.symbol => {
                return bind_type_parameters(
                    program,
                    definition,
                    program.child_type_references(generic.arguments),
                    &[],
                );
            }
            _ => return Vec::new(),
        }
    }
}

fn bind_type_parameters(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    arguments: &[TypeReference],
    outer: &[(SymbolHandle, TypeReference)],
) -> Vec<(SymbolHandle, TypeReference)> {
    let parameters = program.data_type_parameters(definition.type_parameters);
    if parameters.len() != arguments.len() {
        return Vec::new();
    }
    parameters
        .iter()
        .zip(arguments)
        .filter(|(parameter, _)| matches!(parameter.kind, resolved::data::TypeParameterKind::Type))
        .map(|(parameter, argument)| (parameter.symbol, substitute_type_reference(argument, outer)))
        .collect()
}

fn substitute_type_reference(
    reference: &TypeReference,
    bindings: &[(SymbolHandle, TypeReference)],
) -> TypeReference {
    if let TypeReference::Named { symbol, .. } = reference
        && let Some((_, bound)) = bindings.iter().find(|(param, _)| *param == *symbol)
    {
        return bound.clone();
    }
    reference.clone()
}

fn facts_contain_false(
    program: &SymbolResolvedTrees,
    facts: arena::HandleSpan<resolved::domain::ProofFact>,
) -> bool {
    program.proof_facts(facts).iter().any(|fact| match fact {
        resolved::domain::ProofFact::Expression(expression) => {
            match program.tables.bodies.expressions.expression(*expression) {
                ExpressionNode::Integer(literal) => literal.decimal_value_i128() == Some(0),
                ExpressionNode::Boolean(value) => !*value,
                _ => false,
            }
        }
        resolved::domain::ProofFact::Membership(_) => false,
    })
}

fn variant_is_impossible(
    program: &SymbolResolvedTrees,
    variant: &DataVariant,
    bindings: &[(SymbolHandle, TypeReference)],
    visiting: &mut Vec<SymbolHandle>,
) -> bool {
    if facts_contain_false(program, variant.requires_facts) {
        return true;
    }
    program
        .data_payload_fields(variant.payload)
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .any(|field| type_is_proved_uninhabited(program, &field.type_reference, bindings, visiting))
}

fn type_is_proved_uninhabited(
    program: &SymbolResolvedTrees,
    reference: &TypeReference,
    bindings: &[(SymbolHandle, TypeReference)],
    visiting: &mut Vec<SymbolHandle>,
) -> bool {
    match reference {
        TypeReference::AliasUse { expansion, .. } => {
            type_is_proved_uninhabited(program, expansion, bindings, visiting)
        }
        TypeReference::Constrained(constrained) => type_is_proved_uninhabited(
            program,
            program.child_type_reference(constrained.base_type),
            bindings,
            visiting,
        ),
        TypeReference::FixedArray(array) => {
            matches!(array.length, resolved::types::FixedArrayLength::Literal(n) if n > 0)
                && type_is_proved_uninhabited(
                    program,
                    program.child_type_reference(array.element_type),
                    bindings,
                    visiting,
                )
        }
        TypeReference::Named { symbol, .. } => {
            if let Some((_, bound)) = bindings.iter().find(|(param, _)| *param == *symbol) {
                return type_is_proved_uninhabited(program, bound, &[], visiting);
            }
            let Some(definition) = program.data_definition_by_symbol(*symbol) else {
                return false;
            };
            data_is_proved_uninhabited(program, definition, &[], visiting)
        }
        TypeReference::Generic(generic) => {
            let Some(definition) = program.data_definition_by_symbol(generic.base_symbol) else {
                return false;
            };
            let child_bindings = bind_type_parameters(
                program,
                definition,
                program.child_type_references(generic.arguments),
                bindings,
            );
            data_is_proved_uninhabited(program, definition, &child_bindings, visiting)
        }
        TypeReference::Reference(_)
        | TypeReference::Slice(_)
        | TypeReference::Callable { .. }
        | TypeReference::ConstExpression(_)
        | TypeReference::Unit => false,
    }
}

fn data_is_proved_uninhabited(
    program: &SymbolResolvedTrees,
    definition: &DataDefinition,
    bindings: &[(SymbolHandle, TypeReference)],
    visiting: &mut Vec<SymbolHandle>,
) -> bool {
    if facts_contain_false(program, definition.requires_facts) {
        return true;
    }
    if visiting.contains(&definition.symbol) {
        return false;
    }
    visiting.push(definition.symbol);
    let members = program.data_members(definition.members);
    let mut has_fields = false;
    let mut has_variants = false;
    let mut any_field_empty = false;
    let mut all_variants_empty = true;
    for member in members {
        match member {
            DataMember::Field(field) => {
                has_fields = true;
                if !field.relevance.is_erased()
                    && type_is_proved_uninhabited(
                        program,
                        &field.type_reference,
                        bindings,
                        visiting,
                    )
                {
                    any_field_empty = true;
                    break;
                }
            }
            DataMember::Variant(variant) => {
                has_variants = true;
                if all_variants_empty
                    && !variant_is_impossible(program, variant, bindings, visiting)
                {
                    all_variants_empty = false;
                }
            }
        }
    }
    visiting.pop();
    any_field_empty || (!has_fields && has_variants && all_variants_empty)
}

fn axis_kinds_equal(left: FiniteAxisKind, right: FiniteAxisKind) -> bool {
    match (left, right) {
        (FiniteAxisKind::Bool, FiniteAxisKind::Bool) => true,
        (FiniteAxisKind::Case { data_index: left }, FiniteAxisKind::Case { data_index: right }) => {
            left == right
        }
        _ => false,
    }
}

pub(super) fn first_uncovered_assignment(
    scope: &DispatchScope<'_>,
    axes: &[FiniteAxis],
    arms: &[Vec<FiniteConstraint>],
) -> MatrixCoverage {
    const MAX_MATRIX_WORK: usize = 65_536;
    let arities = axes
        .iter()
        .map(|axis| match axis.kind {
            FiniteAxisKind::Case { .. } => axis.possible_cases.len(),
            FiniteAxisKind::Bool => 2,
        })
        .collect::<Vec<_>>();
    if arities.contains(&0) {
        return MatrixCoverage::Complete;
    }
    // Bind each constraint to its exact subject/version once, before search.
    // A malformed/unbound arm contributes no coverage.
    let prepared = arms
        .iter()
        .filter_map(|arm| {
            arm.iter()
                .map(|constraint| {
                    constraint_axis(scope, axes, constraint).map(|axis| (axis, constraint))
                })
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Vec<_>>();
    let mut assignment = vec![usize::MAX; axes.len()];
    let mut depth = 0;
    let mut work = 0;
    loop {
        work += 1;
        if work > MAX_MATRIX_WORK {
            return MatrixCoverage::TooLarge;
        }
        let mut covered = false;
        let mut pending = false;
        for arm in &prepared {
            let mut possible = true;
            let mut decided = true;
            for (axis, constraint) in arm {
                work += 1;
                if work > MAX_MATRIX_WORK {
                    return MatrixCoverage::TooLarge;
                }
                let value = assignment[*axis];
                if value == usize::MAX {
                    decided = false;
                } else if !constraint_matches(&axes[*axis], value, constraint) {
                    possible = false;
                    break;
                }
            }
            if possible && decided {
                covered = true;
                break;
            }
            pending |= possible;
        }
        if !covered && !pending {
            // All arms are already impossible under this prefix, so any
            // completion is an actual uncovered assignment.
            for value in &mut assignment[depth..] {
                *value = 0;
            }
            return MatrixCoverage::Uncovered(assignment);
        }
        if !covered {
            assignment[depth] = 0;
            depth += 1;
            continue;
        }
        // A satisfied arm covers every completion of this prefix. Explicit
        // work frames avoid enumerating later storage epochs (or using the
        // host stack) once an earlier dispatch prefix is already exhaustive.
        loop {
            if depth == 0 {
                return MatrixCoverage::Complete;
            }
            depth -= 1;
            assignment[depth] += 1;
            if assignment[depth] < arities[depth] {
                depth += 1;
                break;
            }
            assignment[depth] = usize::MAX;
        }
    }
}

fn constraint_axis(
    scope: &DispatchScope<'_>,
    axes: &[FiniteAxis],
    constraint: &FiniteConstraint,
) -> Option<usize> {
    let (subject, epoch, kind) = match constraint {
        FiniteConstraint::Case(claim) => (
            claim.subject,
            claim.epoch,
            FiniteAxisKind::Case {
                data_index: claim.data_index,
            },
        ),
        FiniteConstraint::Bool { subject, epoch, .. } => (*subject, *epoch, FiniteAxisKind::Bool),
    };
    axes.iter().position(|axis| {
        axis.epoch == epoch
            && axis_kinds_equal(axis.kind, kind)
            && same_coverage_subject(scope, axis.subject, subject)
    })
}

fn constraint_matches(axis: &FiniteAxis, value: usize, constraint: &FiniteConstraint) -> bool {
    match constraint {
        FiniteConstraint::Case(claim) => claim
            .covered
            .as_ref()
            .is_some_and(|variants| variants.contains(&axis.possible_cases[value])),
        FiniteConstraint::Bool {
            value: expected, ..
        } => value == usize::from(*expected),
    }
}

pub(super) fn format_assignment(
    program: &SymbolResolvedTrees,
    axes: &[FiniteAxis],
    assignment: &[usize],
) -> String {
    let cells = axes
        .iter()
        .zip(assignment)
        .map(|(axis, value)| match axis.kind {
            FiniteAxisKind::Bool => format!("`{}`", value != &0),
            FiniteAxisKind::Case { data_index } => {
                let definition = &program.data_definitions[data_index];
                let variant = axis.possible_cases.get(*value).copied().unwrap_or(*value);
                let case = program
                    .data_members(definition.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Variant(variant) => Some(variant.name.as_str()),
                        DataMember::Field(_) => None,
                    })
                    .nth(variant)
                    .unwrap_or("<unknown>");
                format!("`{}::{case}`", definition.name.as_str())
            }
        })
        .collect::<Vec<_>>();
    if cells.len() == 1 {
        cells[0].clone()
    } else {
        format!("({})", cells.join(", "))
    }
}

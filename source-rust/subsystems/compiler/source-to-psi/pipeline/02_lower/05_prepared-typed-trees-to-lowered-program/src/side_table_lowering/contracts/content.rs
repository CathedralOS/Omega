// Translates closed content projections (`CountedQuantity`, `IntervalSet`) and conservation identities into Stage 06 `ContentEquation` obligations.
use super::*;
use crate::body::{ContentEquation, ProjectedContent};
use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentPlaceSegment,
    ContentProjectionExpression as Projection, ContentProjectionScalar as Scalar,
    ContentStructuralPlace,
};

pub(crate) type Definition = (ContentAlgebra, Projection);

pub(super) fn foundation_identity(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    if !call.callee.is_valid() {
        return false;
    }
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return false;
    };
    super::super::access::library_member(
        context,
        expressions.identifier_path_members(*members),
        &["language", "core", "proof", "foundation"],
        "Identity",
    )
}

fn natural(
    context: &SideTableContext<'_>,
    subject: &str,
    value: ExpressionHandle,
    depth: u32,
) -> Option<Scalar> {
    if depth > 64 {
        return None;
    }
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let nested = |expression| natural(context, subject, expression, depth + 1);
    match expressions.expression(value) {
        ExpressionNode::Name { .. }
            if intrinsic_expression(context, value) == Some(IntrinsicDeclaration::NaturalZero) =>
        {
            Some(Scalar::Natural("0".to_owned()))
        }
        ExpressionNode::StructLiteral(literal)
            if intrinsic_expression(context, value)
                == Some(IntrinsicDeclaration::NaturalSuccessor) =>
        {
            let [previous] = expressions.struct_fields(literal.fields) else {
                return None;
            };
            (previous.name.as_str(syntax) == "prev")
                .then(|| nested(previous.value).map(Box::new).map(Scalar::Successor))?
        }
        ExpressionNode::Cast(cast)
            if context
                .resolved
                .type_symbol(context.dense_index, cast.target_type)
                .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
                == Some(IntrinsicDeclaration::Natural) =>
        {
            nested(cast.value)
        }
        ExpressionNode::Call(call)
            if intrinsic_expression(context, value) == Some(IntrinsicDeclaration::Embed) =>
        {
            let [argument] = expressions.expression_handles(call.arguments) else {
                return None;
            };
            let ExpressionNode::Member(field) = expressions.expression(*argument) else {
                return None;
            };
            let ExpressionNode::Name { members, .. } = expressions.expression(field.receiver)
            else {
                return None;
            };
            let [root] = expressions.identifier_path_members(*members) else {
                return None;
            };
            if root.as_str(syntax) != subject {
                return None;
            }
            Some(Scalar::RuntimeScalarEmbedding(vec![
                field.member.as_str(syntax).to_owned(),
            ]))
        }
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Add => {
            Some(Scalar::Add(
                Box::new(nested(binary.left)?),
                Box::new(nested(binary.right)?),
            ))
        }
        _ => None,
    }
}

fn carrier_types_match(
    context: &SideTableContext<'_>,
    carrier: syntax_trees::types::TypeReferenceHandle,
    target: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    let (Some(carrier_ty), Some(target_ty)) = (
        context.type_reference_type(carrier),
        context.type_reference_type(target),
    ) else {
        return false;
    };
    if carrier_ty == target_ty {
        return true;
    }
    let (Some(carrier_row), Some(target_row)) = (
        context.typed.type_pool.row(carrier_ty),
        context.typed.type_pool.row(target_ty),
    ) else {
        return false;
    };
    // Stage 03 can intern a zero-argument data reference as either `Data` or a
    // zero-arity `GenericInstance` sharing `data_first`; treat both as the same carrier.
    carrier_row.data_first == target_row.data_first
        && matches!(
            (carrier_row.kind, target_row.kind),
            (TypeKind::GenericInstance, TypeKind::Data)
                | (TypeKind::Data, TypeKind::GenericInstance)
        )
        && (carrier_row.kind != TypeKind::GenericInstance || carrier_row.data_third == 0)
        && (target_row.kind != TypeKind::GenericInstance || target_row.data_third == 0)
}

fn read_projection(
    context: &SideTableContext<'_>,
    machine: &Machine,
    domain: &DomainDefinition,
) -> Option<Definition> {
    let syntax = context.syntax;
    let items = &syntax.items;
    let [state] = items.state_handles(machine.states) else {
        return None;
    };
    let state = items.state(*state);
    let [parameter] = items.state_parameters(state.parameters) else {
        return None;
    };
    let parameter = items.state_parameter(*parameter);
    if !machine.contracts.is_empty()
        || !state.contracts.is_empty()
        || !machine.type_parameters.is_empty()
        || !matches!(
            syntax
                .type_references
                .type_reference(parameter.type_reference),
            syntax_trees::types::TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::Shared,
                ..
            }
        )
        || carrier_name_for_type_reference(context, parameter.type_reference)?
            != carrier_name_for_type_reference(context, domain.target_type)?
    {
        return None;
    }
    let [statement] = items.statements(state.statements) else {
        return None;
    };
    let value = match syntax.statements.statement(*statement) {
        StatementNode::Expression(value) => *value,
        StatementNode::Transition(transition) => {
            match syntax.statements.transition_target(transition.target) {
                TransitionTargetNode::Value(value) => *value,
                _ => return None,
            }
        }
        _ => return None,
    };
    let ExpressionNode::StructLiteral(literal) = syntax.expressions.expression(value) else {
        return None;
    };
    let fields = syntax.expressions.struct_fields(literal.fields);
    let field = |name| {
        natural(
            context,
            parameter.name.as_str(syntax),
            fields
                .iter()
                .find(|field| field.name.as_str(syntax) == name)?
                .value,
            0,
        )
    };
    let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
        syntax.type_references.type_reference(state.return_type)
    else {
        return None;
    };
    let [unit] = syntax.type_references.type_reference_handles(*arguments) else {
        return None;
    };
    let parameter = carrier_name_for_type_reference(context, *unit)?;
    let symbol = context
        .resolved
        .type_symbol(context.dense_index, state.return_type)?;
    let constructor = context.resolved.intrinsic(symbol.raw())?;
    if context
        .resolved
        .expression_symbol(context.dense_index, value)
        != Some(symbol)
        || literal.zero_omitted_fields
    {
        return None;
    }
    let [clause] = items.satisfies_clauses(machine.satisfies) else {
        return None;
    };
    let [carrier, output] = syntax
        .type_references
        .type_reference_handles(clause.arguments)
    else {
        return None;
    };
    if !carrier_types_match(context, *carrier, domain.target_type)
        || context.type_reference_type(*output)?
            != context.type_reference_type(state.return_type)?
    {
        return None;
    }
    let (kind, expression) = match constructor {
        IntrinsicDeclaration::CountedQuantity if fields.len() == 1 => (
            ContentAlgebraKind::CountedQuantity,
            Projection::CountedQuantity(field("magnitude")?),
        ),
        IntrinsicDeclaration::IntervalSet if fields.len() == 2 => {
            let lower = field("start")?;
            let upper = field("end")?;
            // A degenerate `[x, x)` interval represents empty content, so normalize it to `[]`.
            (
                ContentAlgebraKind::IntervalSet,
                Projection::IntervalSet(if lower == upper {
                    Vec::new()
                } else {
                    vec![(lower, upper)]
                }),
            )
        }
        _ => return None,
    };
    Some((ContentAlgebra { kind, parameter }, expression))
}

pub(crate) fn is_projection(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    is_projection_in_syntax(context.syntax, context.sources, machine)
}

pub(crate) fn is_projection_in_syntax(
    syntax: &syntax_trees::SyntaxTrees,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    machine: &Machine,
) -> bool {
    syntax
        .items
        .satisfies_clauses(machine.satisfies)
        .iter()
        .any(|clause| {
            super::super::access::library_member_in_syntax(
                syntax,
                sources,
                std::slice::from_ref(&clause.trait_name),
                &["language", "core", "memory", "content"],
                "Content",
            ) && clause
                .requirement
                .as_ref()
                .is_some_and(|requirement| requirement.as_str(syntax) == "project")
        })
}

pub(crate) fn has_projection(context: &SideTableContext<'_>, domain: &DomainDefinition) -> bool {
    context.content_projectors.iter().any(|(_, owner, _)| {
        Some(owner.raw()) == super::super::access::domain_symbol(context, domain)
    })
}

pub(crate) fn projection(
    context: &SideTableContext<'_>,
    domain: &DomainDefinition,
    machine_id: MachineId,
) -> Checked<Option<Definition>> {
    let mut result = None;
    let symbol = super::super::access::domain_symbol(context, domain);
    for &(_, owner, machine) in &context.content_projectors {
        if Some(owner.raw()) != symbol {
            continue;
        }
        if result.is_some() {
            return Err(super::super::access::unsupported(machine_id));
        }
        result = Some(read_projection(context, machine, domain).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("unresolved content projection body"),
            )
        })?);
    }
    Ok(result)
}

fn term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    handle: ExpressionHandle,
    depth: u32,
) -> Option<(ContentAlgebra, ProjectedContent)> {
    if depth > 32 {
        return None;
    }
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let ExpressionNode::Call(call) = expressions.expression(handle) else {
        return None;
    };
    let arguments = expressions.expression_handles(call.arguments);
    if intrinsic_expression(context, handle) == Some(IntrinsicDeclaration::Snapshot) {
        let [first, rest @ ..] = arguments else {
            return None;
        };
        let (algebra, first) = term(context, scope, *first, depth + 1)?;
        let mut parts = vec![first];
        for &argument in rest {
            let (other, part) = term(context, scope, argument, depth + 1)?;
            (algebra == other).then_some(())?;
            parts.push(part);
        }
        return (parts.len() >= 2).then_some((algebra, ProjectedContent::Separate(parts)));
    }
    let selected = context.effective_expression_symbol(None, handle)?;
    let &(_, owner, _) = context
        .content_projectors
        .iter()
        .find(|(symbol, _, _)| *symbol == selected)?;
    let Item::Domain(definition) = syntax.items.item(context.item_for_symbol(owner.raw())?) else {
        return None;
    };
    let (algebra, expression) = projection(context, definition, scope.machine_id).ok()??;
    let [subject] = arguments else { return None };
    let (version, source) = match expressions.expression(*subject) {
        ExpressionNode::Call(old)
            if intrinsic_expression(context, *subject) == Some(IntrinsicDeclaration::Old) =>
        {
            let [value] = expressions.expression_handles(old.arguments) else {
                return None;
            };
            (ContentPlaceVersion::Entry, *value)
        }
        _ => (ContentPlaceVersion::Current, *subject),
    };
    let (root, path, carrier) = resolve_structural_place(context, scope, source)?;
    let mut segments = Vec::new();
    for step in path {
        let CanonicalStructuralPathSegment::Field(field) = step else {
            return None;
        };
        let name = context
            .records
            .iter()
            .find_map(|(_, record)| match &record.shape {
                StorageShape::Record(fields) => fields
                    .iter()
                    .find(|candidate| candidate.id == field)
                    .map(|candidate| candidate.identity.clone()),
                _ => None,
            })?;
        segments.push(ContentPlaceSegment::Field(name));
    }
    let subject = ContentStructuralPlace {
        version,
        root,
        segments,
    };
    Some((
        algebra,
        ProjectedContent::Projection {
            domain: super::super::access::instance(context, definition, scope.machine_id).ok()?,
            carrier,
            expression,
            subject,
        },
    ))
}

pub(super) fn equation(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    handle: ExpressionHandle,
) -> Option<ContentEquation> {
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(handle) else {
        return None;
    };
    if !foundation_identity(context, call) {
        return None;
    }
    let [left, right] = context
        .syntax
        .expressions
        .expression_handles(call.arguments)
    else {
        return None;
    };
    // residual(whole, kept) = rest iff whole = separate(kept, rest).
    // The existing conservation obligation proves containment and disjointness.
    let mut left = *left;
    let mut right = *right;
    let mut kept = None;
    for (candidate, opposite) in [(left, right), (right, left)] {
        if let ExpressionNode::Call(residual) = context.syntax.expressions.expression(candidate)
            && intrinsic_expression(context, candidate) == Some(IntrinsicDeclaration::Residual)
        {
            let [whole, part] = context
                .syntax
                .expressions
                .expression_handles(residual.arguments)
            else {
                return None;
            };
            left = *whole;
            right = opposite;
            kept = Some(*part);
            break;
        }
    }
    let (algebra, left) = term(context, scope, left, 0)?;
    let (other, mut right) = term(context, scope, right, 0)?;
    if let Some(part) = kept {
        let (unit, part) = term(context, scope, part, 0)?;
        (unit == algebra).then_some(())?;
        right = ProjectedContent::Separate(vec![part, right]);
    }
    (algebra == other).then_some(ContentEquation {
        algebra,
        left,
        right,
        text: crate::ClauseText {
            source: crate::SourceOrigin::of(context.syntax.expressions.source_span(handle)).span(),
            ..Default::default()
        },
    })
}

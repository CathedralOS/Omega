//! Translate closed content projections into Stage 06's conservation obligations.
use super::*;
use crate::body::{ContentEquation, ProjectedContent};
use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentPlaceSegment,
    ContentProjectionExpression as Projection, ContentProjectionScalar as Scalar,
    ContentStructuralPlace,
};

pub(crate) type Definition = (ContentAlgebra, Projection);

const CONTENT: &[&str] = &["language", "core", "memory", "content"];

pub(super) fn intrinsic(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
    name: &str,
) -> bool {
    if !call.callee.is_valid() {
        return false;
    }
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return false;
    };
    let path = expressions.identifier_path_members(*members);
    if name == "Identity" {
        return super::super::access::library_member(
            context,
            path,
            &["language", "core", "proof", "foundation"],
            name,
        );
    }
    let [identifier] = path else { return false };
    identifier.as_str(context.syntax) == name
        && !context.syntax.root_items().any(|item| {
            matches!(item,Item::Machine(machine)
            if machine.name.source_span().source_id==identifier.source_span().source_id
            && machine.name.as_str(context.syntax)==name)
        })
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
        ExpressionNode::Name { members, .. }
            if expressions
                .identifier_path_members(*members)
                .iter()
                .map(|member| member.as_str(syntax))
                .eq(["Nat", "Zero"]) =>
        {
            Some(Scalar::Natural("0".to_owned()))
        }
        ExpressionNode::StructLiteral(literal)
            if literal.constructor_name.as_str(syntax) == "Nat::Succ" =>
        {
            let [previous] = expressions.struct_fields(literal.fields) else {
                return None;
            };
            (previous.name.as_str(syntax) == "prev")
                .then(|| nested(previous.value).map(Box::new).map(Scalar::Successor))?
        }
        ExpressionNode::Cast(cast)
            if carrier_name_for_type_reference(context, cast.target_type).as_deref()
                == Some("Nat") =>
        {
            nested(cast.value)
        }
        ExpressionNode::Call(call) if intrinsic(context, call, "embed") => {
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
    let syntax_trees::types::TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = syntax.type_references.type_reference(state.return_type)
    else {
        return None;
    };
    let [unit] = syntax.type_references.type_reference_handles(*arguments) else {
        return None;
    };
    let parameter = carrier_name_for_type_reference(context, *unit)?;
    let constructor = base_name.as_str(syntax).rsplit("::").next()?;
    if !super::super::access::library_member(
        context,
        std::slice::from_ref(base_name),
        CONTENT,
        constructor,
    ) || literal.constructor_name.as_str(syntax) != base_name.as_str(syntax)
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
    if context.format_schema_type_reference(*carrier)
        != context.format_schema_type_reference(domain.target_type)
        || context.format_schema_type_reference(*output)
            != context.format_schema_type_reference(state.return_type)
    {
        return None;
    }
    let (kind, expression) = match base_name.as_str(syntax).rsplit("::").next()? {
        "CountedQuantity" if fields.len() == 1 => (
            ContentAlgebraKind::CountedQuantity,
            Projection::CountedQuantity(field("magnitude")?),
        ),
        "IntervalSet" if fields.len() == 2 => {
            let lower = field("start")?;
            let upper = field("end")?;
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
    let syntax = context.syntax;
    syntax
        .items
        .satisfies_clauses(machine.satisfies)
        .iter()
        .any(|clause| {
            super::super::access::library_member(
                context,
                std::slice::from_ref(&clause.trait_name),
                &["language", "core", "memory", "content"],
                "Content",
            ) && clause
                .requirement
                .as_ref()
                .is_some_and(|requirement| requirement.as_str(syntax) == "project")
        })
}

fn projector<'a>(
    context: &SideTableContext<'a>,
    domain: &DomainDefinition,
    machine: &'a Machine,
) -> Option<&'a str> {
    let syntax = context.syntax;
    let (owner, member) = machine.name.as_str(syntax).rsplit_once("::")?;
    let name = domain.name.as_str(syntax);
    (machine.name.source_span().source_id == domain.name.source_span().source_id
        && (owner == name || Some(owner) == name.rsplit("::").next()))
    .then_some(member)
}

pub(crate) fn has_projection(context: &SideTableContext<'_>, domain: &DomainDefinition) -> bool {
    context
        .content_projectors
        .iter()
        .any(|machine| projector(context, domain, machine).is_some())
}

pub(crate) fn projection(
    context: &SideTableContext<'_>,
    domain: &DomainDefinition,
    machine_id: MachineId,
) -> Checked<Option<Definition>> {
    let mut result = None;
    for machine in &context.content_projectors {
        if projector(context, domain, machine).is_none() {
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
    if intrinsic(context, call, "separate") {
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
    if !call.callee.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return None;
    };
    let [owner, member] = expressions.identifier_path_members(*members) else {
        return None;
    };
    let definition = context.domain_definition_by_name(owner.as_str(syntax))?;
    let (algebra, expression) = projection(context, definition, scope.machine_id).ok()??;
    if !context
        .content_projectors
        .iter()
        .any(|machine| projector(context, definition, machine) == Some(member.as_str(syntax)))
    {
        return None;
    }
    let [subject] = arguments else { return None };
    let (version, source) = match expressions.expression(*subject) {
        ExpressionNode::Call(old) if intrinsic(context, old, "old") => {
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
    if !intrinsic(context, call, "Identity") {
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
            && intrinsic(context, residual, "residual")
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

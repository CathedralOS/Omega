// Translates closed content projections (`Quantity`, `IntervalSet`) and conservation identities into Stage 06 `ContentEquation` obligations.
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
    value_parameters: &[&str],
    value: ExpressionHandle,
    depth: u32,
) -> Result<Scalar, &'static str> {
    if depth > 64 {
        return Err("unresolved content projection body");
    }
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let nested = |expression| natural(context, subject, value_parameters, expression, depth + 1);
    match expressions.expression(value) {
        ExpressionNode::Name { .. }
            if intrinsic_expression(context, value) == Some(IntrinsicDeclaration::NaturalZero) =>
        {
            Ok(Scalar::Natural("0".into()))
        }
        ExpressionNode::StructLiteral(literal_handle)
            if intrinsic_expression(context, value)
                == Some(IntrinsicDeclaration::NaturalSuccessor) =>
        {
            let literal = expressions.struct_literal(*literal_handle);
            let [previous] = expressions.struct_fields(literal.fields) else {
                return Err("unresolved content projection body");
            };
            if previous.name.as_str(syntax) != "prev" {
                return Err("unresolved content projection body");
            }
            Ok(Scalar::Successor(Box::new(nested(previous.value)?)))
        }
        ExpressionNode::Cast(cast_handle)
            if context
                .resolved
                .type_symbol(
                    context.dense_index,
                    expressions.cast(*cast_handle).target_type,
                )
                .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
                == Some(IntrinsicDeclaration::Natural) =>
        {
            nested(expressions.cast(*cast_handle).value)
        }
        ExpressionNode::Call(call)
            if intrinsic_expression(context, value) == Some(IntrinsicDeclaration::Embed) =>
        {
            let [argument] = expressions.expression_handles(call.arguments) else {
                return Err("content projection embed requires a subject field");
            };
            match expressions.expression(*argument) {
                ExpressionNode::Member(field_handle) => {
                    let field = expressions.member(*field_handle);
                    let ExpressionNode::Name { members, .. } =
                        expressions.expression(field.receiver)
                    else {
                        return Err("content projection embed requires a subject field");
                    };
                    let [root] = expressions.identifier_path_members(*members) else {
                        return Err("content projection embed requires a subject field");
                    };
                    if root.as_str(syntax) != subject {
                        return Err("content projection embed requires a subject field");
                    }
                    let member_name = field.member.as_str(syntax);
                    if value_parameters.contains(&member_name) {
                        Ok(Scalar::RuntimeScalarEmbedding(vec![
                            format!("value_index::{member_name}").into(),
                        ]))
                    } else {
                        Ok(Scalar::RuntimeScalarEmbedding(vec![member_name.into()]))
                    }
                }
                ExpressionNode::Name { members, .. } => {
                    let [param_name] = expressions.identifier_path_members(*members) else {
                        return Err("content projection embed requires a subject field");
                    };
                    let spelling = param_name.as_str(syntax);
                    if value_parameters.contains(&spelling) {
                        Ok(Scalar::RuntimeScalarEmbedding(vec![
                            format!("value_index::{spelling}").into(),
                        ]))
                    } else {
                        Err("content projection embed requires a subject field")
                    }
                }
                _ => Err("content projection embed requires a subject field"),
            }
        }
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Add => {
            Ok(Scalar::Add(
                Box::new(nested(binary.left)?),
                Box::new(nested(binary.right)?),
            ))
        }
        _ => Err("unresolved content projection body"),
    }
}

fn type_reference_lifetimes(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Vec<&str> {
    match syntax.type_references.type_reference(handle) {
        syntax_trees::types::TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } => lifetime_arguments
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect(),
        syntax_trees::types::TypeReferenceNode::StaticSelection(selection)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(selection) => selection
            .application
            .as_ref()
            .map(|app| {
                app.lifetime_arguments
                    .iter()
                    .map(|ident| ident.as_str(syntax))
                    .collect()
            })
            .unwrap_or_default(),
        _ => Vec::new(),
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
    if carrier_row.data_first != target_row.data_first {
        return false;
    }
    // Generic carriers declared on `domain Region<...>::Backed` and generic
    // `Measure::project` machines share the same owner symbol and arity even
    // though their parameter symbols are distinct.
    if carrier_row.kind == TypeKind::GenericInstance
        && target_row.kind == TypeKind::GenericInstance
        && carrier_row.data_third == target_row.data_third
    {
        return true;
    }
    // Stage 03 can intern a zero-argument data reference as either `Data` or a
    // zero-arity `GenericInstance` sharing `data_first`; treat both as the same carrier.
    matches!(
        (carrier_row.kind, target_row.kind),
        (TypeKind::GenericInstance, TypeKind::Data) | (TypeKind::Data, TypeKind::GenericInstance)
    ) && (carrier_row.kind != TypeKind::GenericInstance || carrier_row.data_third == 0)
        && (target_row.kind != TypeKind::GenericInstance || target_row.data_third == 0)
}

fn generic_carrier_base_matches(
    context: &SideTableContext<'_>,
    subject_ref: syntax_trees::types::TypeReferenceHandle,
    domain_target: syntax_trees::types::TypeReferenceHandle,
) -> bool {
    if let (Some(subject_name), Some(target_name)) = (
        carrier_name_for_type_reference(context, subject_ref),
        carrier_name_for_type_reference(context, domain_target),
    ) && subject_name == target_name
    {
        return true;
    }
    carrier_types_match(context, subject_ref, domain_target)
}

fn format_canonical_generic_arg(
    context: &SideTableContext<'_>,
    argument: &super::super::context::CanonicalGenericArg,
) -> Option<String> {
    let symbol_name = |symbol: u32| {
        let name = context
            .item_for_symbol(symbol)
            .and_then(|handle| match context.syntax.items.item(handle) {
                syntax_trees::item::Item::Data(def) => {
                    Some(def.name.as_str(context.syntax).to_owned())
                }
                _ => None,
            })
            .unwrap_or_else(|| format!("type#{symbol}"));
        format!("{name}#{symbol}")
    };
    match argument {
        super::super::context::CanonicalGenericArg::Raw(raw) => {
            let value_type = typed_trees::TypeId::new(*raw)?;
            let row = context.typed.type_pool.row(value_type)?;
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                .then(|| symbol_name(row.data_first))
        }
        super::super::context::CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
            let head = symbol_name(*owner_symbol);
            if args.is_empty() {
                Some(head)
            } else {
                let mut rendered = Vec::with_capacity(args.len());
                for nested in args.iter() {
                    rendered.push(format_canonical_generic_arg(context, nested)?);
                }
                Some(format!("{head}<{}>", rendered.join(",")))
            }
        }
        super::super::context::CanonicalGenericArg::ConstU64(value) => Some(value.to_string()),
        super::super::context::CanonicalGenericArg::ConstBool(value) => Some(value.to_string()),
        _ => None,
    }
}

fn concrete_algebra_parameter(
    context: &SideTableContext<'_>,
    concrete_carrier: Option<StructuralTypeId>,
    parameter_index: usize,
) -> Option<String> {
    let record_id = concrete_carrier?;
    let (_, arguments) = context.data_instances.find_by_record(record_id)?;
    let argument = arguments.get(parameter_index)?;
    format_canonical_generic_arg(context, argument)
}

fn resolve_algebra_parameter(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    machine_type_parameters: &[syntax_trees::item::TypeParameter],
    concrete_carrier: Option<StructuralTypeId>,
) -> Option<String> {
    let syntax = context.syntax;
    match syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let head =
                if let Some(symbol) = context.resolved.type_symbol(context.dense_index, type_ref) {
                    format!("{}#{}", base_name.as_str(syntax), symbol.raw())
                } else {
                    base_name.as_str(syntax).to_owned()
                };
            let argument_handles = syntax.type_references.type_reference_handles(*arguments);
            if argument_handles.is_empty() {
                return Some(head);
            }
            let mut rendered = Vec::with_capacity(argument_handles.len());
            for argument in argument_handles {
                rendered.push(resolve_algebra_parameter(
                    context,
                    *argument,
                    machine_type_parameters,
                    concrete_carrier,
                )?);
            }
            Some(format!("{head}<{}>", rendered.join(",")))
        }
        _ => {
            let raw_name = carrier_name_for_type_reference(context, type_ref)?;
            if let Some(param_pos) = machine_type_parameters
                .iter()
                .position(|param| param.name.as_str(syntax) == raw_name)
            {
                Some(
                    concrete_algebra_parameter(context, concrete_carrier, param_pos)
                        .unwrap_or(raw_name),
                )
            } else {
                Some(raw_name)
            }
        }
    }
}

fn read_projection(
    context: &SideTableContext<'_>,
    machine: &Machine,
    domain: &DomainDefinition,
    concrete_carrier: Option<StructuralTypeId>,
) -> Result<Definition, &'static str> {
    let syntax = context.syntax;
    let items = &syntax.items;
    let [state] = items.state_handles(machine.states) else {
        return Err("content projection signature must match its declaring carrier");
    };
    let state = items.state(*state);
    let [parameter] = items.state_parameters(state.parameters) else {
        return Err("content projection signature must match its declaring carrier");
    };
    let parameter = items.state_parameter(*parameter);
    let syntax_trees::types::TypeReferenceNode::Reference {
        access: language_core::ReferenceAccess::Shared,
        referee: subject_inner,
        ..
    } = syntax
        .type_references
        .type_reference(parameter.type_reference)
    else {
        return Err("content projection signature must match its declaring carrier");
    };
    if !machine.contracts.is_empty()
        || !state.contracts.is_empty()
        || !generic_carrier_base_matches(context, *subject_inner, domain.target_type)
    {
        return Err("content projection signature must match its declaring carrier");
    }
    let machine_type_parameters = items.type_parameters(machine.type_parameters);
    let value_parameters: Vec<&str> = machine_type_parameters
        .iter()
        .filter(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            )
        })
        .map(|param| param.name.as_str(syntax))
        .collect();
    let [clause] = items.satisfies_clauses(machine.satisfies) else {
        return Err("content projection signature must match its declaring carrier");
    };
    let [carrier, output] = syntax
        .type_references
        .type_reference_handles(clause.arguments)
    else {
        return Err("content projection signature must match its declaring carrier");
    };
    if !carrier_types_match(context, *carrier, domain.target_type)
        || context.type_reference_type(*output) != context.type_reference_type(state.return_type)
    {
        return Err("content projection signature must match its declaring carrier");
    }
    if let Some(target_sym) = context
        .resolved
        .type_symbol(context.dense_index, domain.target_type)
        && let Some(target_item) = context.item_for_symbol(target_sym.raw())
        && let syntax_trees::item::Item::Data(data_def) = items.item(target_item)
    {
        if !machine_type_parameters.is_empty() {
            let expected_params = items.type_parameters(data_def.type_parameters);
            if machine_type_parameters.len() != expected_params.len() {
                return Err("content projection signature must match its declaring carrier");
            }
        }
        let expected_lifetimes = data_def.lifetime_parameters.len();
        let subject_lifetimes = type_reference_lifetimes(syntax, *subject_inner);
        let clause_lifetimes = type_reference_lifetimes(syntax, *carrier);
        let declared_machine_lifetimes: Vec<&str> = machine
            .lifetime_parameters
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect();
        let all_distinct = (0..subject_lifetimes.len())
            .all(|index| !subject_lifetimes[index + 1..].contains(&subject_lifetimes[index]));
        let all_declared = subject_lifetimes
            .iter()
            .all(|life| declared_machine_lifetimes.contains(life));
        if subject_lifetimes.len() != expected_lifetimes
            || clause_lifetimes != subject_lifetimes
            || !all_distinct
            || !all_declared
        {
            return Err("content projection signature must match its declaring carrier");
        }
    }
    let symbol = context
        .resolved
        .type_symbol(context.dense_index, state.return_type)
        .ok_or("core Measure requires IntervalSet<Space> or Quantity<Unit>")?;
    let constructor = context
        .resolved
        .intrinsic(symbol.raw())
        .filter(|intrinsic| {
            matches!(
                intrinsic,
                IntrinsicDeclaration::Quantity | IntrinsicDeclaration::IntervalSet
            )
        })
        .ok_or("core Measure requires IntervalSet<Space> or Quantity<Unit>")?;
    let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
        syntax.type_references.type_reference(state.return_type)
    else {
        return Err("core Measure requires IntervalSet<Space> or Quantity<Unit>");
    };
    let [unit] = syntax.type_references.type_reference_handles(*arguments) else {
        return Err("core Measure requires IntervalSet<Space> or Quantity<Unit>");
    };
    let algebra_parameter =
        resolve_algebra_parameter(context, *unit, machine_type_parameters, concrete_carrier)
            .ok_or("core Measure requires IntervalSet<Space> or Quantity<Unit>")?;
    let [statement] = items.statements(state.statements) else {
        return Err("unresolved content projection body");
    };
    let value = match syntax.statements.statement(*statement) {
        StatementNode::Expression(value) => *value,
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            match syntax.statements.transition_target(transition.target) {
                TransitionTargetNode::Value(value) => *value,
                _ => return Err("unresolved content projection body"),
            }
        }
        _ => return Err("unresolved content projection body"),
    };
    let ExpressionNode::StructLiteral(literal_handle) = syntax.expressions.expression(value) else {
        return Err("unresolved content projection body");
    };
    let literal = syntax.expressions.struct_literal(*literal_handle);
    let fields = syntax.expressions.struct_fields(literal.fields);
    let field = |name| {
        let entry = fields
            .iter()
            .find(|field| field.name.as_str(syntax) == name)
            .ok_or("unresolved content projection body")?;
        natural(
            context,
            parameter.name.as_str(syntax),
            &value_parameters,
            entry.value,
            0,
        )
    };
    if context
        .resolved
        .expression_symbol(context.dense_index, value)
        != Some(symbol)
        || literal.zero_omitted_fields
    {
        return Err("unresolved content projection body");
    }
    let (kind, expression) = match constructor {
        IntrinsicDeclaration::Quantity if fields.len() == 1 => (
            ContentAlgebraKind::Quantity,
            Projection::Quantity(field("magnitude")?),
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
        _ => return Err("unresolved content projection body"),
    };
    Ok((
        ContentAlgebra {
            kind,
            parameter: algebra_parameter.into(),
        },
        expression,
    ))
}

pub(crate) fn is_projection(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    is_projection_in_resolved(context.syntax, context.resolved, machine)
}

pub(crate) fn is_projection_in_resolved(
    syntax: &syntax_trees::SyntaxTrees,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    machine: &Machine,
) -> bool {
    syntax
        .items
        .satisfies_clauses(machine.satisfies)
        .iter()
        .any(|clause| {
            super::super::access::library_member_in_resolved(
                syntax,
                resolved,
                std::slice::from_ref(&clause.trait_name),
                &["language", "core", "memory", "measure"],
                "Measure",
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
    concrete_carrier: Option<StructuralTypeId>,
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
        result = Some(
            read_projection(context, machine, domain, concrete_carrier)
                .map_err(|reason| Unserved::Contract(reason).at_machine(machine_id))?,
        );
    }
    Ok(result)
}

fn term(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    handle: ExpressionHandle,
    depth: u32,
) -> Checked<Option<(ContentAlgebra, ProjectedContent)>> {
    if depth > 32 {
        return Ok(None);
    }
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let ExpressionNode::Call(call) = expressions.expression(handle) else {
        return Ok(None);
    };
    let arguments = expressions.expression_handles(call.arguments);
    if intrinsic_expression(context, handle) == Some(IntrinsicDeclaration::Remainder) {
        return Err(crate::reject(
            scope.machine_id,
            crate::SourceOrigin::of(expressions.source_span(handle)),
            "nested remainder requires an independent containment proof",
        ));
    }
    if intrinsic_expression(context, handle) == Some(IntrinsicDeclaration::Snapshot) {
        let [first, rest @ ..] = arguments else {
            return Ok(None);
        };
        let Some((algebra, first)) = term(context, scope, *first, depth + 1)? else {
            return Ok(None);
        };
        let mut parts = vec![first];
        for &argument in rest {
            let Some((other, part)) = term(context, scope, argument, depth + 1)? else {
                return Ok(None);
            };
            if algebra != other {
                return Ok(None);
            }
            parts.push(part);
        }
        return Ok((parts.len() >= 2).then_some((
            algebra,
            ProjectedContent::Separate(std::sync::Arc::from(parts)),
        )));
    }
    let Some(selected) = context.effective_expression_symbol(None, handle) else {
        return Ok(None);
    };
    let Some(&(_, owner, _)) = context
        .content_projectors
        .iter()
        .find(|(symbol, _, _)| *symbol == selected)
    else {
        return Ok(None);
    };
    let Some(item_handle) = context.item_for_symbol(owner.raw()) else {
        return Ok(None);
    };
    let Item::Domain(definition) = syntax.items.item(item_handle) else {
        return Ok(None);
    };
    let [subject] = arguments else {
        return Ok(None);
    };
    let (version, source) = match expressions.expression(*subject) {
        ExpressionNode::Call(old)
            if intrinsic_expression(context, *subject) == Some(IntrinsicDeclaration::Old) =>
        {
            let [value] = expressions.expression_handles(old.arguments) else {
                return Ok(None);
            };
            (ContentPlaceVersion::Entry, *value)
        }
        _ => (ContentPlaceVersion::Current, *subject),
    };
    let Some((root, path, carrier)) = resolve_structural_place(context, scope, source) else {
        return Ok(None);
    };
    let Some((algebra, expression)) =
        projection(context, definition, Some(carrier), scope.machine_id)?
    else {
        return Ok(None);
    };
    if version == ContentPlaceVersion::Entry
        && scope
            .result_place
            .is_some_and(|(result_root, _)| result_root == root)
    {
        return Err(crate::reject(
            scope.machine_id,
            crate::SourceOrigin::of(expressions.source_span(*subject)),
            "result has no entry content",
        ));
    }
    let mut segments = Vec::new();
    for step in path {
        let CanonicalStructuralPathSegment::Field(field) = step else {
            return Ok(None);
        };
        let Some(name) = context
            .records
            .iter()
            .find_map(|(_, record)| match &record.shape {
                StorageShape::Record(fields) => fields
                    .iter()
                    .find(|candidate| candidate.id == field)
                    .map(|candidate| candidate.identity.clone()),
                _ => None,
            })
        else {
            return Ok(None);
        };
        segments.push(ContentPlaceSegment::Field(name));
    }
    let subject = ContentStructuralPlace {
        version,
        root,
        segments,
    };
    let Ok(domain) = super::super::access::instance(context, definition, scope.machine_id) else {
        return Ok(None);
    };
    Ok(Some((
        algebra,
        ProjectedContent::Projection {
            domain,
            carrier,
            expression,
            subject,
        },
    )))
}

pub(super) fn equation(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    handle: ExpressionHandle,
) -> Checked<Option<ContentEquation>> {
    let Some(call) = context.syntax.expressions.call_if_present(handle) else {
        return Ok(None);
    };
    if !foundation_identity(context, call) {
        return Ok(None);
    }
    let [left, right] = context
        .syntax
        .expressions
        .expression_handles(call.arguments)
    else {
        return Ok(None);
    };
    // remainder(whole, kept) = rest iff whole = separate(kept, rest), and
    // nested remainder(remainder(whole, a), b) = c iff whole = separate(a, b, c).
    // The existing conservation obligation proves containment and disjointness.
    let mut left = *left;
    let mut right = *right;
    let is_remainder = |expr: ExpressionHandle| {
        matches!(
            context.syntax.expressions.expression(expr),
            ExpressionNode::Call(_)
        ) && intrinsic_expression(context, expr) == Some(IntrinsicDeclaration::Remainder)
    };
    if !is_remainder(left) && is_remainder(right) {
        std::mem::swap(&mut left, &mut right);
    }
    let mut kept_parts = Vec::new();
    while is_remainder(left) {
        let Some(remainder) = context.syntax.expressions.call_if_present(left) else {
            break;
        };
        let [whole, part] = context
            .syntax
            .expressions
            .expression_handles(remainder.arguments)
        else {
            return Ok(None);
        };
        left = *whole;
        kept_parts.push(*part);
    }
    if !kept_parts.is_empty() && is_remainder(right) {
        return Err(crate::reject(
            scope.machine_id,
            crate::SourceOrigin::of(context.syntax.expressions.source_span(handle)),
            "remainder on both sides requires an independent containment proof",
        ));
    }
    let Some((algebra, left)) = term(context, scope, left, 0)? else {
        return Ok(None);
    };
    let Some((other, mut right)) = term(context, scope, right, 0)? else {
        return Ok(None);
    };
    if !kept_parts.is_empty() {
        let mut separate_parts = Vec::with_capacity(kept_parts.len() + 1);
        for part_handle in kept_parts.into_iter().rev() {
            let Some((unit, part)) = term(context, scope, part_handle, 0)? else {
                return Ok(None);
            };
            if unit != algebra {
                return Ok(None);
            }
            separate_parts.push(part);
        }
        separate_parts.push(right);
        right = ProjectedContent::Separate(std::sync::Arc::from(separate_parts));
    }
    Ok((algebra == other).then_some(ContentEquation {
        algebra,
        left,
        right,
        text: {
            let mut text = crate::ClauseText::default();
            text.source =
                crate::SourceOrigin::of(context.syntax.expressions.source_span(handle)).span();
            text
        },
    }))
}

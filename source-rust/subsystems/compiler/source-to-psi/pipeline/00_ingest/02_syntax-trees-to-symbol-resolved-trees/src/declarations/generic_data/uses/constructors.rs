/* Constructor relabeling against an exact expected type. */
use super::super::{
    DataMember, ExpressionHandle, ExpressionNode, HandleSpan, Identifier, Item, SyntaxTrees,
    TypeReferenceHandle, TypeReferenceNode,
};
use crate::declarations::generic_data::ClosedArgumentIdentity;
use crate::declarations::generic_data::uses::{ConstructorFrontier, closed_sum_path};
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use syntax_trees::identifier::JoinedSyntaxPath;

use crate::declarations::generic_data::Instantiation;
use crate::declarations::generic_data::closed_argument_identity;

use crate::declarations::declaration_selection;
use crate::declarations::generic_data::selected_data_item;

/*
    Copied type references retain their original application. Reuse that exact
    template/argument identity rather than indexing generated display spellings.
*/
pub(in crate::declarations::generic_data) fn expected_instance<'a>(
    syntax: &SyntaxTrees,
    instances: &'a [Instantiation],
    selection: Option<&declaration_selection::ConstantSelection>,
    expected: TypeReferenceHandle,
) -> Option<&'a Instantiation> {
    let expected = match syntax.type_references.type_reference(expected) {
        TypeReferenceNode::Constrained { base_type, .. } => *base_type,
        _ => expected,
    };
    let ClosedArgumentIdentity::Instance(template, arguments) =
        closed_argument_identity(syntax, selection, expected, false)?
    else {
        return None;
    };
    let mut candidates = instances.iter().filter(|instance| {
        instance.template == template && instance.argument_identity == arguments
    });
    let instance = candidates.next()?;
    candidates.next().is_none().then_some(instance)
}

pub(in crate::declarations::generic_data) fn selected_constructor(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
) -> Option<(syntax_trees::item::ItemHandle, Option<Identifier>)> {
    if let Some(selection) = selection {
        let (definition, case) = selection.constructor(syntax, name).ok()?;
        let owner = syntax.root_item_handles().iter().copied().find(|handle|
        matches!(syntax.root_item(*handle), Item::Data(data) if std::ptr::eq(data, definition)))?;
        return Some((owner, case));
    }
    if let Some(owner) = selected_data_item(syntax, None, name) {
        return Some((owner, None));
    }
    let (carrier, case) = name.as_str(syntax).rsplit_once("::")?;
    let owner = selected_data_item(syntax, None, &Identifier::new(carrier, name.source_span()))?;
    let data = syntax.root_item(owner).as_data()?;
    syntax.items.data_members(data.members).iter().any(|member|
    matches!(member, DataMember::Variant(variant) if variant.name.as_str(syntax) == case))
    .then(|| {
        (owner, Some(Identifier::new(case, name.trailing_span(case.len()))))
    })
}

pub(in crate::declarations::generic_data) fn selected_case_value(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
) -> Option<(syntax_trees::item::ItemHandle, Option<Identifier>)> {
    if let Some(selection) = selection {
        let (definition, case) = selection.qualified_payload_free_case(syntax, name).ok()??;
        let owner = syntax.root_item_handles().iter().copied().find(|handle|
        matches!(syntax.root_item(*handle), Item::Data(data) if std::ptr::eq(data, definition)))?;
        return Some((owner, Some(case)));
    }
    let (prefix, _) = name.as_str(syntax).split_once("::")?;
    if syntax.root_items().any(|item| matches!(item, Item::Const(constant) if crate::constants::semantic_const_name(syntax, constant) == prefix)) {
    return None;
}
    selected_constructor(syntax, None, name)
}

pub(in crate::declarations::generic_data) fn constructor_path_name(
    syntax: &SyntaxTrees,
    path: HandleSpan<Identifier>,
) -> Option<Identifier> {
    let members = syntax.expressions.identifier_path_members(path);
    let first = members.first()?;
    let last = members.last()?;
    let mut span = first.source_span();
    span.span.end = last.source_span().span.end;
    Some(Identifier::new(members.joined_path_in(syntax), span))
}

/*
    Keep the authored carrier occurrence separate from the generated lookup
    spelling and final case. Qualified carriers retain their complete prefix.
*/
pub(in crate::declarations::generic_data) fn constructor_carrier_span(
    syntax: &SyntaxTrees,
    path: HandleSpan<Identifier>,
) -> Option<source_text::SourceSpan> {
    let members = syntax.expressions.identifier_path_members(path);
    let (_, carrier) = members.split_last()?;
    let mut span = carrier.first()?.source_span();
    span.span.end = carrier.last()?.source_span().span.end;
    Some(span)
}

/*
    Derive lookup metadata in the constructor's own source context, after its
    authored template has been selected. The roster remains the identity owner.
*/
pub(in crate::declarations::generic_data) fn closed_constructor_carrier(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    instance: &Instantiation,
    constructor: &Identifier,
    has_case: bool,
) -> Option<Identifier> {
    let carrier = if has_case {
        constructor.as_str(syntax).rsplit_once("::")?.0
    } else {
        constructor.as_str(syntax)
    };
    let carrier = Identifier::new(carrier, constructor.source_span());
    let lookup = if let Some(selection) = selection {
        let path = selection.data_lookup_path(syntax, &carrier)?;
        path.rsplit_once("::").map_or_else(
            || instance.synthetic_name.clone(),
            |(prefix, _)| format!("{prefix}::{}", instance.synthetic_name),
        )
    } else {
        instance.synthetic_name.clone()
    };
    Some(Identifier::new(lookup, constructor.source_span()))
}

pub(in crate::declarations::generic_data) fn relabel_data_literal_for_expected_type(
    syntax: &mut SyntaxTrees,
    mut expression: ExpressionHandle,
    expected_type: TypeReferenceHandle,
    instances: &[Instantiation],
    selection: Option<&declaration_selection::ConstantSelection>,
    frontier: &ConstructorFrontier<'_>,
) {
    // A block arm's value is its final expression.
    while let ExpressionNode::Block(block) = syntax.expressions.expression(expression) {
        let tail = block.tail;
        if !tail.is_valid() {
            return;
        }
        expression = tail;
    }
    if let ExpressionNode::Match(dispatch) = syntax.expressions.expression(expression) {
        let arms_span = dispatch.arms;
        for offset in 0..arms_span.len() {
            let arm_value = syntax.expressions.match_arms(arms_span)[offset].value;
            relabel_data_literal_for_expected_type(
                syntax,
                arm_value,
                expected_type,
                instances,
                selection,
                frontier,
            );
        }
        return;
    }
    let expected_type = match syntax.type_references.type_reference(expected_type) {
        TypeReferenceNode::Constrained { base_type, .. } => *base_type,
        _ => expected_type,
    };
    if let ExpressionNode::ArrayLiteral(elements_span) = syntax.expressions.expression(expression) {
        let elements_span = *elements_span;
        if let TypeReferenceNode::FixedArray { element_type, .. } =
            syntax.type_references.type_reference(expected_type)
        {
            let element_type = *element_type;
            for offset in 0..elements_span.len() {
                let element = syntax.expressions.expression_handles(elements_span)[offset];
                relabel_data_literal_for_expected_type(
                    syntax,
                    element,
                    element_type,
                    instances,
                    selection,
                    frontier,
                );
            }
        }
        return;
    }
    let (authored_name, payload_free) = match syntax.expressions.expression(expression) {
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            if frontier.captures(syntax, *path) {
                return;
            }
            let Some(authored_name) = constructor_path_name(syntax, *path) else {
                return;
            };
            (authored_name, true)
        }
        ExpressionNode::StructLiteral(literal) => (literal.constructor_name.clone(), false),
        _ => return,
    };
    let instance = expected_instance(syntax, instances, selection, expected_type);
    let expected_owner = if let Some(instance) = instance {
        instance.declaration
    } else {
        let Some(name) = syntax_type_references(syntax)
            .type_reference(expected_type)
            .as_named()
        else {
            return;
        };
        let Some(owner) = selected_data_item(syntax, selection, name) else {
            return;
        };
        owner
    };
    let Some(definition) = syntax.root_item(expected_owner).as_data() else {
        return;
    };
    let definition_members = definition.members;
    let alias = instance.and_then(|instance| {
        super::alias_constructors::select(
            syntax,
            selection,
            expected_type,
            instance,
            &authored_name,
            payload_free,
        )
    });
    let selected = alias
        .as_ref()
        .map(|alias| (alias.template, alias.case.clone()))
        .or_else(|| {
            if payload_free {
                selected_case_value(syntax, selection, &authored_name)
            } else {
                selected_constructor(syntax, selection, &authored_name)
            }
        });
    let Some((owner, case)) = selected else {
        return;
    };
    if owner != instance.map_or(expected_owner, |instance| instance.template) {
        return;
    }
    let closed = if let Some(alias) = &alias {
        alias.carrier.clone()
    } else if let Some(instance) = instance {
        let Some(closed) =
            closed_constructor_carrier(syntax, selection, instance, &authored_name, case.is_some())
        else {
            return;
        };
        closed
    } else {
        let definition_name = syntax
            .root_item(expected_owner)
            .as_data()
            .expect("expected data owner")
            .name
            .as_str(syntax);
        Identifier::new(definition_name, authored_name.source_span())
    };
    if payload_free {
        if let Some(alias) = &alias
            && let Some(case) = &case
        {
            let name = format!("{}::{}", closed.as_str(syntax), case.as_str(syntax));
            syntax.expressions.replace_expression(
                expression,
                ExpressionNode::StructLiteral(syntax_trees::expression::TableStructLiteral {
                    zero_omitted_fields: false,
                    application_type: alias.application,
                    constructor_name: Identifier::new(name, authored_name.source_span()),
                    fields: HandleSpan::empty(),
                }),
            );
            return;
        }
        if let ExpressionNode::Name { members: path, .. } =
            syntax.expressions.expression(expression)
            && instance.is_some()
            && let Some(case) = case
            && let Some(carrier_span) = constructor_carrier_span(syntax, *path)
        {
            let path = closed_sum_path(syntax, closed, carrier_span, case);
            syntax.expressions.replace_expression(
                expression,
                ExpressionNode::Name {
                    members: path,
                    application: None,
                },
            );
        }
        return;
    }
    let (zero_omitted_fields, original_application_type, literal_fields) =
        match syntax.expressions.expression(expression) {
            ExpressionNode::StructLiteral(literal) => (
                literal.zero_omitted_fields,
                literal.application_type,
                literal.fields,
            ),
            _ => return,
        };
    if instance.is_some() {
        let application_type = alias
            .as_ref()
            .map_or(original_application_type, |alias| alias.application);
        let name = case.as_ref().map_or_else(
            || closed.as_str(syntax).to_owned(),
            |case| {
                format!(
                    "{closed}::{case}",
                    closed = closed.as_str(syntax),
                    case = case.as_str(syntax)
                )
            },
        );
        syntax.expressions.replace_expression(
            expression,
            ExpressionNode::StructLiteral(syntax_trees::expression::TableStructLiteral {
                zero_omitted_fields,
                application_type,
                constructor_name: Identifier::new(name, authored_name.source_span()),
                fields: literal_fields,
            }),
        );
    }

    if literal_fields.is_empty() {
        return;
    }
    let variant_payload = case.as_ref().and_then(|case| {
        let case_str = case.as_str(syntax);
        syntax_items(syntax)
            .data_members(definition_members)
            .iter()
            .find_map(|member| match member {
                DataMember::Variant(variant) if variant.name.as_str(syntax) == case_str => {
                    Some(variant.payload)
                }
                _ => None,
            })
    });
    for offset in 0..literal_fields.len() {
        let (field_type, field_value) = {
            let field = &syntax.expressions.struct_fields(literal_fields)[offset];
            let field_name = field.name.as_str(syntax);
            let field_type = syntax_items(syntax)
                .data_members(definition_members)
                .iter()
                .find_map(|member| match member {
                    DataMember::Field(declared) if declared.name.as_str(syntax) == field_name => {
                        Some(declared.type_reference)
                    }
                    _ => None,
                })
                .or_else(|| {
                    variant_payload.and_then(|payload| {
                        syntax_items(syntax)
                            .data_payload_fields(payload)
                            .iter()
                            .find_map(|declared| {
                                (declared.name.as_str(syntax) == field_name)
                                    .then_some(declared.type_reference)
                            })
                    })
                });
            (field_type, field.value)
        };
        let Some(field_type) = field_type else {
            continue;
        };
        relabel_data_literal_for_expected_type(
            syntax,
            field_value,
            field_type,
            instances,
            selection,
            frontier,
        );
    }
}

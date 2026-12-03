//! Canonicalize const expressions, data constructors, named fields, and
//! integer/rational budget checks.

use super::super::BigInt;
use super::identity::{
    generic_application_label, selected_constructor, selected_data, selected_synthesized_instance,
    selected_type_label, synthesized_instance,
};
use super::validation::{
    ConstPredicateAdmission, declared_fixed_array_length, representation_semantic_type,
};
use super::{CanonicalConstNode, MAXIMUM_CONST_INTEGER_BITS};
use crate::declarations::declaration_selection::{
    ConstantSelection, GenericApplicationSubstitution, resolved_generic_argument,
};
use crate::declarations::generic_data::{
    DataDefinition, DataMember, ExpressionHandle, ExpressionNode, HandleSpan, Identifier,
    SyntaxTrees, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode, integer_literal_value,
};
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use numeric_literals::LandedIntegerType;
use syntax_trees::identifier::JoinedSyntaxPath;

pub(in crate::declarations::generic_data) fn canonicalize_const_expression(
    syntax: &SyntaxTrees,
    expected_type: TypeReferenceHandle,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<CanonicalConstNode, String> {
    canonicalize_const_expression_with_admission(
        syntax,
        expected_type,
        expression,
        selection,
        substitution,
        ConstPredicateAdmission::RefuseUncheckedPredicates,
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_const_expression_with_admission(
    syntax: &SyntaxTrees,
    expected_type: TypeReferenceHandle,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
    admission: ConstPredicateAdmission,
) -> Result<CanonicalConstNode, String> {
    if let Some(name) = syntax_type_references(syntax)
        .type_reference(expected_type)
        .as_named()
        && let Some(argument) = substitution.get(name.as_str(syntax))
    {
        return canonicalize_const_expression_with_admission(
            syntax,
            *argument,
            expression,
            selection,
            &GenericApplicationSubstitution::new(),
            admission,
        );
    }
    let origin = syntax_type_references(syntax).generic_application_origin(expected_type);
    if origin.is_valid() && origin != expected_type {
        return canonicalize_const_expression_with_admission(
            syntax,
            origin,
            expression,
            selection,
            substitution,
            admission,
        );
    }
    if let Some(semantic_type) = representation_semantic_type(syntax, expected_type, selection)? {
        return canonicalize_const_expression_with_admission(
            syntax,
            semantic_type,
            expression,
            selection,
            substitution,
            admission,
        );
    }
    match syntax.tables.type_references.type_reference(expected_type) {
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let node = canonicalize_const_expression_with_admission(
                syntax,
                *base_type,
                expression,
                selection,
                substitution,
                admission,
            )?;
            if admission == ConstPredicateAdmission::RefuseUncheckedPredicates
                && syntax
                    .tables
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .any(|constraint| matches!(constraint, TypeConstraintNode::Domain(_)))
            {
                return Err(
                    "domain-qualified const value requires ordinary checked evaluation".to_owned(),
                );
            }
            Ok(node)
        }
        TypeReferenceNode::Named(type_name)
            if super::super::arguments::const_integer_type(syntax, expected_type, selection)
                .is_some() =>
        {
            let integer_type =
                super::super::arguments::const_integer_type(syntax, expected_type, selection)
                    .ok_or("integer constant lost its selected carrier")?;
            let ExpressionNode::Integer(literal) = syntax.expressions.expression(expression) else {
                return Err(format!(
                    "expected an integer literal for `{type_name}`",
                    type_name = type_name.as_str(syntax)
                ));
            };
            if literal.landing().is_some_and(|landing| {
                landing.landed_type != integer_type
                    || landing.domain != numerics::arithmetic::ArithmeticDomain::Exact
            }) {
                return Err(format!(
                    "integer literal landing conflicts with declared const component `{type_name}`",
                    type_name = type_name.as_str(syntax)
                ));
            }
            let value = integer_literal_value(literal)
                .ok_or_else(|| "integer literal has no exact const value".to_owned())?;
            super::super::arguments::validate_declared_integer(integer_type, &value)?;
            Ok(CanonicalConstNode::Integer {
                integer_type,
                value,
            })
        }
        TypeReferenceNode::Named(type_name) if type_name.as_str(syntax) == "bool" => {
            let ExpressionNode::Boolean(value) = syntax.expressions.expression(expression) else {
                return Err("expected a boolean literal for `bool`".to_owned());
            };
            Ok(CanonicalConstNode::Boolean(*value))
        }
        TypeReferenceNode::Named(type_name)
            if matches!(type_name.as_str(syntax), "f32" | "f64") =>
        {
            use numeric_literals::{FloatFormat, FloatLiteral};
            let format = if type_name.as_str(syntax) == "f32" {
                FloatFormat::F32
            } else {
                FloatFormat::F64
            };
            let literal = match syntax.expressions.expression(expression) {
                ExpressionNode::Float(text) => text.literal(syntax),
                ExpressionNode::Integer(integer) if integer.landing().is_none() => integer
                    .value_bignum()
                    .and_then(|value| FloatLiteral::parse(&value.to_string())),
                _ => None,
            }
            .ok_or_else(|| {
                format!(
                    "initializer conflicts with declared floating carrier `{type_name}`",
                    type_name = type_name.as_str(syntax)
                )
            })?;
            if literal.landing().is_some_and(|landing| landing != format) {
                return Err(format!(
                    "initializer conflicts with declared floating carrier `{type_name}`",
                    type_name = type_name.as_str(syntax)
                ));
            }
            let bits = match format {
                FloatFormat::F32
                    if literal.presented_bits().is_some() || !literal.value_f32().is_nan() =>
                {
                    u64::from(literal.value_f32().to_bits())
                }
                FloatFormat::F64
                    if literal.presented_bits().is_some() || !literal.value_f64().is_nan() =>
                {
                    literal.value_f64().to_bits()
                }
                _ => {
                    return Err(
                        "floating declaration identity requires explicit NaN representation bits"
                            .into(),
                    );
                }
            };
            Ok(CanonicalConstNode::Float { format, bits })
        }
        TypeReferenceNode::Named(type_name) => canonicalize_data_const_expression_with_admission(
            syntax, type_name, expression, selection, admission,
        ),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let argument_handles = syntax_type_references(syntax)
                .type_reference_handles(*arguments)
                .to_vec();
            if argument_handles.is_empty() {
                let definition = selected_synthesized_instance(syntax, base_name)?;
                return canonicalize_selected_data_const_expression_with_admission(
                    syntax,
                    definition,
                    definition.name.as_str(syntax),
                    expression,
                    selection,
                    &GenericApplicationSubstitution::new(),
                    admission,
                );
            }
            let definition = selected_data(syntax, base_name, selection)?;
            let parameters = syntax.items.type_parameters(definition.type_parameters);
            if !lifetime_arguments.is_empty()
                || !definition.lifetime_parameters.is_empty()
                || argument_handles.len() != arguments.len()
                || parameters.len() != definition.type_parameters.len()
                || parameters.len() != argument_handles.len()
            {
                return Err(
                    "generic const carrier is not a closed monomorphizable application".to_owned(),
                );
            }
            let mut next_substitution = GenericApplicationSubstitution::new();
            let mut resolved_arguments = Vec::with_capacity(argument_handles.len());
            for (parameter, argument) in parameters.iter().zip(argument_handles.iter()) {
                let resolved = resolved_generic_argument(syntax, *argument, substitution)?;
                next_substitution.insert(parameter.name.as_str(syntax).to_owned(), resolved);
                resolved_arguments.push(resolved);
            }
            let label =
                generic_application_label(syntax, definition, &resolved_arguments, selection)?;
            if let Some(instance) =
                synthesized_instance(syntax, selection, definition, &resolved_arguments)
            {
                return canonicalize_selected_data_const_expression_with_admission(
                    syntax,
                    instance,
                    &label,
                    expression,
                    selection,
                    &GenericApplicationSubstitution::new(),
                    admission,
                );
            }
            canonicalize_selected_data_const_expression_with_admission(
                syntax,
                definition,
                &label,
                expression,
                selection,
                &next_substitution,
                admission,
            )
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let length = declared_fixed_array_length(syntax, length, substitution, selection)?;
            let ExpressionNode::ArrayLiteral(values) = syntax.expressions.expression(expression)
            else {
                return Err("expected an array literal for fixed-array const value".to_owned());
            };
            let values = syntax.expressions.expression_handles(*values);
            if values.len() != length {
                return Err(format!(
                    "fixed-array const value requires {length} elements but has {}",
                    values.len()
                ));
            }
            let values = values
                .iter()
                .map(|value| {
                    canonicalize_const_expression_with_admission(
                        syntax,
                        *element_type,
                        *value,
                        selection,
                        substitution,
                        admission,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(CanonicalConstNode::Array {
                type_name: substituted_type_label(syntax, expected_type, substitution, selection)?,
                values,
            })
        }
        TypeReferenceNode::Unit => Err(
            "unit const values do not yet have a source literal; use an empty declared record"
                .to_owned(),
        ),
        _ => Err("const value expression has an ineligible parameter type".to_owned()),
    }
}

/*
    The canonical carrier label after the enclosing application's bindings have
    been applied: a member spelled `T` or `Pair<T>` labels as its resolved
    closed carrier, never its template spelling.
*/
pub(super) fn substituted_type_label(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    substitution: &GenericApplicationSubstitution,
    selection: Option<&ConstantSelection>,
) -> Result<String, String> {
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) if substitution.contains_key(name.as_str(syntax)) => {
            selected_type_label(syntax, substitution[name.as_str(syntax)], selection)
        }
        TypeReferenceNode::Named(_)
            if syntax_type_references(syntax)
                .generic_application_origin(reference)
                .is_valid() =>
        {
            selected_type_label(
                syntax,
                syntax.type_references.generic_application_origin(reference),
                selection,
            )
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let argument_handles = syntax_type_references(syntax)
                .type_reference_handles(*arguments)
                .to_vec();
            if argument_handles.is_empty() {
                return selected_type_label(syntax, reference, selection);
            }
            let definition = selected_data(syntax, base_name, selection)?;
            let resolved = argument_handles
                .iter()
                .map(|argument| resolved_generic_argument(syntax, *argument, substitution))
                .collect::<Result<Vec<_>, _>>()?;
            generic_application_label(syntax, definition, &resolved, selection)
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let length = declared_fixed_array_length(syntax, length, substitution, selection)?;
            Ok(format!(
                "[{}; {length}]",
                substituted_type_label(syntax, *element_type, substitution, selection)?
            ))
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            substituted_type_label(syntax, *base_type, substitution, selection)
        }
        _ => selected_type_label(syntax, reference, selection),
    }
}

pub(in crate::declarations::generic_data) fn canonicalize_data_const_expression_with_admission(
    syntax: &SyntaxTrees,
    type_name: &Identifier,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
    admission: ConstPredicateAdmission,
) -> Result<CanonicalConstNode, String> {
    let definition = selected_data(syntax, type_name, selection)?;
    canonicalize_selected_data_const_expression_with_admission(
        syntax,
        definition,
        definition.name.as_str(syntax),
        expression,
        selection,
        &GenericApplicationSubstitution::new(),
        admission,
    )
}

fn canonicalize_selected_data_const_expression_with_admission(
    syntax: &SyntaxTrees,
    definition: &DataDefinition,
    type_name: &str,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
    admission: ConstPredicateAdmission,
) -> Result<CanonicalConstNode, String> {
    let value = match syntax.expressions.expression(expression) {
        ExpressionNode::StructLiteral(literal) => {
            let (constructed, case_name) =
                selected_constructor(syntax, &literal.constructor_name, selection)?;
            if !std::ptr::eq(constructed, definition) {
                let instance_template = definition
                    .generic_instance
                    .and_then(
                        |origin| match syntax.type_references.type_reference(origin) {
                            TypeReferenceNode::Generic { base_name, .. } => Some(base_name.clone()),
                            _ => None,
                        },
                    )
                    .and_then(|base_name| selected_data(syntax, &base_name, selection).ok());
                if !instance_template.is_some_and(|template| std::ptr::eq(template, constructed)) {
                    return Err(format!(
                        "const constructor `{}` selects a different nominal carrier than `{type_name}`",
                        literal.constructor_name.as_str(syntax)
                    ));
                }
            }
            if let Some(case_name) = &case_name {
                let variant = syntax_items(syntax)
                    .data_members(definition.members)
                    .iter()
                    .find_map(|member| match member {
                        DataMember::Variant(variant)
                            if variant.name.as_str(syntax) == case_name.as_str(syntax) =>
                        {
                            Some(variant)
                        }
                        _ => None,
                    })
                    .ok_or_else(|| {
                        format!("`{type_name}` has no case `{}`", case_name.as_str(syntax))
                    })?;
                let declared_fields = syntax_items(syntax)
                    .data_payload_fields(variant.payload)
                    .iter()
                    .collect::<Vec<_>>();
                let common_fields = syntax
                    .tables
                    .items
                    .data_members(definition.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Field(field) => Some(field),
                        _ => None,
                    });
                let declared_fields = common_fields.chain(declared_fields).collect::<Vec<_>>();
                let fields = canonicalize_named_fields_with_admission(
                    syntax,
                    &declared_fields,
                    literal.fields,
                    selection,
                    substitution,
                    admission,
                )?;
                Ok(CanonicalConstNode::Variant {
                    type_name: type_name.to_owned(),
                    properties: definition.properties,
                    case_name: case_name.as_str(syntax).to_owned(),
                    fields,
                })
            } else {
                if syntax_items(syntax)
                    .data_members(definition.members)
                    .iter()
                    .any(|member| matches!(member, DataMember::Variant(_)))
                {
                    return Err(format!(
                        "`{type_name}` is case data; its const value must name one case"
                    ));
                }
                let declared_fields = syntax_items(syntax)
                    .data_members(definition.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Field(field) => Some(field),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                let fields = canonicalize_named_fields_with_admission(
                    syntax,
                    &declared_fields,
                    literal.fields,
                    selection,
                    substitution,
                    admission,
                )?;
                Ok(CanonicalConstNode::Record {
                    type_name: type_name.to_owned(),
                    properties: definition.properties,
                    fields,
                })
            }
        }
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            let path = syntax.expressions.identifier_path_members(path.to_owned());
            let Some((case_name, owner)) = path.split_last() else {
                return Err(format!("expected a `{type_name}` structural literal"));
            };
            let Some(first) = owner.first() else {
                return Err(format!("expected a `{type_name}` case owner"));
            };
            let head = Identifier::new(owner.joined_path_in(syntax), first.source_span());
            let selected = selected_data(syntax, &head, selection).or_else(|reason| {
                selection
                    .and_then(|selection| selection.data_through_aliases(syntax, &head).ok())
                    .ok_or(reason)
            })?;
            let same_carrier = std::ptr::eq(selected, definition)
                || definition
                    .generic_instance
                    .and_then(
                        |origin| match syntax.type_references.type_reference(origin) {
                            TypeReferenceNode::Generic { base_name, .. } => Some(base_name.clone()),
                            _ => None,
                        },
                    )
                    .and_then(|base_name| selected_data(syntax, &base_name, selection).ok())
                    .is_some_and(|template| std::ptr::eq(template, selected));
            if !same_carrier {
                return Err(format!(
                    "expected a `{type_name}` value, got `{}`",
                    head.as_str(syntax)
                ));
            }
            let variant = syntax_items(syntax)
                .data_members(definition.members)
                .iter()
                .find_map(|member| match member {
                    DataMember::Variant(variant)
                        if variant.name.as_str(syntax) == case_name.as_str(syntax) =>
                    {
                        Some(variant)
                    }
                    _ => None,
                })
                .ok_or_else(|| {
                    format!(
                        "`{type_name}` has no case `{case_name}`",
                        case_name = case_name.as_str(syntax)
                    )
                })?;
            if !variant.payload.is_empty() {
                return Err(format!(
                    "case `{type_name}::{case_name}` requires named payload fields",
                    case_name = case_name.as_str(syntax)
                ));
            }
            Ok(CanonicalConstNode::Variant {
                type_name: type_name.to_owned(),
                properties: definition.properties,
                case_name: case_name.as_str(syntax).to_owned(),
                fields: Vec::new(),
            })
        }
        _ => Err(format!("expected a `{type_name}` structural literal")),
    }?;
    if admission == ConstPredicateAdmission::RefuseUncheckedPredicates {
        let active_variant_requires = match &value {
            CanonicalConstNode::Variant { case_name, .. } => syntax_items(syntax)
                .data_members(definition.members)
                .iter()
                .any(|member| {
                    matches!(
                        member,
                        DataMember::Variant(variant)
                            if variant.name.as_str(syntax) == case_name
                                && !variant.requires_facts.is_empty()
                    )
                }),
            _ => false,
        };
        if !definition.requires_facts.is_empty() || active_variant_requires {
            return Err(format!(
                "data constant `{}` requires ordinary checked evaluation for its predicates",
                definition.name.as_str(syntax)
            ));
        }
    }
    Ok(value)
}

fn canonicalize_named_fields_with_admission(
    syntax: &SyntaxTrees,
    declared_fields: &[&syntax_trees::item::DataField],
    literal_fields: HandleSpan<syntax_trees::expression::TableStructLiteralField>,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
    admission: ConstPredicateAdmission,
) -> Result<Vec<(String, CanonicalConstNode)>, String> {
    let authored = syntax.expressions.struct_fields(literal_fields);
    for declared in declared_fields {
        let matches = authored
            .iter()
            .filter(|field| field.name.as_str(syntax) == declared.name.as_str(syntax))
            .count();
        if matches != 1 {
            return Err(if matches == 0 {
                format!("missing const field `{}`", declared.name.as_str(syntax))
            } else {
                format!("duplicate const field `{}`", declared.name.as_str(syntax))
            });
        }
    }
    let selected_fields = authored
        .iter()
        .map(|field| {
            declared_fields
                .iter()
                .enumerate()
                .find(|(_, declared)| declared.name.as_str(syntax) == field.name.as_str(syntax))
                .map(|(position, declared)| (position, *declared, field))
                .ok_or_else(|| format!("unknown const field `{}`", field.name.as_str(syntax)))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut canonical = vec![None; declared_fields.len()];
    for (position, declared, field) in selected_fields {
        canonical[position] = Some((
            declared.name.as_str(syntax).to_owned(),
            canonicalize_const_expression_with_admission(
                syntax,
                declared.type_reference,
                field.value,
                selection,
                substitution,
                admission,
            )?,
        ));
    }
    canonical
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "const construction lost a validated active field".to_owned())
}

pub(in crate::declarations::generic_data) fn validate_syntax_integer_range(
    integer_type: LandedIntegerType,
    value: &BigInt,
) -> Result<(), String> {
    if !integer_type.admits(value) {
        Err(format!(
            "const value `{value}` does not fit `{integer_type}`"
        ))
    } else {
        Ok(())
    }
}

pub(in crate::declarations::generic_data) fn validate_canonical_rat(
    value: &CanonicalConstNode,
) -> Result<(), String> {
    let CanonicalConstNode::Record { fields, .. } = value else {
        return Err("`Rat` index value must be a structural record".to_owned());
    };
    let numerator = fields
        .iter()
        .find(|(name, _)| name == "num")
        .map(|(_, value)| value)
        .ok_or_else(|| "`Rat` index value is missing `num`".to_owned())?;
    let denominator = fields
        .iter()
        .find(|(name, _)| name == "den")
        .map(|(_, value)| nat_value(value))
        .transpose()?
        .ok_or_else(|| "`Rat` index value is missing `den`".to_owned())?;
    let CanonicalConstNode::Record { fields, .. } = numerator else {
        return Err("`Rat.num` must be an `IntPair` record".to_owned());
    };
    let negative = fields
        .iter()
        .find(|(name, _)| name == "neg")
        .map(|(_, value)| nat_value(value))
        .transpose()?
        .ok_or_else(|| "`Rat.num` is missing `neg`".to_owned())?;
    let positive = fields
        .iter()
        .find(|(name, _)| name == "pos")
        .map(|(_, value)| nat_value(value))
        .transpose()?
        .ok_or_else(|| "`Rat.num` is missing `pos`".to_owned())?;
    if denominator == 0 {
        return Err("`Rat` index denominator must be positive".to_owned());
    }
    if negative != 0 && positive != 0 {
        return Err(
           "`Rat` index signed coordinates must be cancelled (at least one of `num.neg` and `num.pos` must be zero)"
               .to_owned(),
       );
    }
    let magnitude = negative.max(positive);
    if gcd_usize(magnitude, denominator) != 1 {
        return Err(
            "`Rat` index numerator magnitude and denominator must be gcd-reduced".to_owned(),
        );
    }
    Ok(())
}

pub(in crate::declarations::generic_data) fn nat_value(
    value: &CanonicalConstNode,
) -> Result<usize, String> {
    match value {
        CanonicalConstNode::Variant {
            type_name,
            case_name,
            fields,
            ..
        } if type_name == "Nat" && case_name == "Zero" && fields.is_empty() => Ok(0),
        CanonicalConstNode::Variant {
            type_name,
            case_name,
            fields,
            ..
        } if type_name == "Nat" && case_name == "Succ" => {
            let previous = fields
                .iter()
                .find(|(name, _)| name == "prev")
                .map(|(_, value)| nat_value(value))
                .transpose()?
                .ok_or_else(|| "`Nat::Succ` is missing `prev`".to_owned())?;
            previous
                .checked_add(1)
                .ok_or_else(|| "`Nat` const value is too large".to_owned())
        }
        _ => Err("`Rat` canonicality requires structural core `Nat` fields".to_owned()),
    }
}

pub(in crate::declarations::generic_data) fn gcd_usize(mut left: usize, mut right: usize) -> usize {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

pub(in crate::declarations::generic_data) fn const_integer_within_budget(
    value: BigInt,
) -> Option<BigInt> {
    (value.bit_length() <= MAXIMUM_CONST_INTEGER_BITS).then_some(value)
}

use super::BigInt;
// Four bits per canonical decimal byte is a conservative work ceiling for
// every encodable integer. It limits evaluation allocation, not carrier width.
pub(super) const MAXIMUM_CONST_INTEGER_BITS: usize =
    application_identity::const_value::CanonicalConstValue::MAXIMUM_ENCODING_BYTES * 4;
/*
    Structural const values under exact declaration-site carrier selection.

    The header resolver selects each nominal type and constructor in its own
    authored source, including nested field carriers. Compare those declarations
    before erasing names into the existing canonical atom. Field order and leaf
    landing still determine the encoded value; final resolution independently
    checks the receiving parameter's nominal carrier.

    Structural encoding recursively lands anonymous scalar leaves at the declared
    component type. A suffixed leaf has already landed: erasing that carrier or
    arithmetic domain would equate a differently typed value with this component,
    even when its numeric payload fits. Check the landing before encoding it.
    Array eligibility, element rosters and encoded carrier labels close geometry
    through one source-selected integer extent. Generic bindings retain priority;
    a completed named constant is read from its declaration, never a root-name map.
    Ordinary declaration materialization does not request const-index eligibility.
    Its recursively selected data and active-case predicates still discharge over
    the completed value before encoding. Index requests share that membership
    proof while retaining their stronger structural/canonical carrier judgment.
*/
mod expressions;
mod identity;
mod validation;

use expressions::substituted_type_label;
pub(in crate::declarations::generic_data) use expressions::{
    canonicalize_const_expression, const_integer_within_budget, validate_syntax_integer_range,
};
pub(in crate::declarations::generic_data::const_evaluation) use identity::selected_data;
use identity::{canonical_const_result_in_application, same_carrier_in_application};
pub(crate) use validation::closed_fixed_array_length;
pub(in crate::declarations::generic_data::const_evaluation) use validation::validate_selected_const_index_type;
pub(in crate::declarations::generic_data) use validation::{
    ConstPredicateAdmission, canonicalize_selected_declaration_value,
    canonicalize_selected_declaration_value_with_admission,
};

use super::super::{
    CanonicalConstValue, ConstDefinition, ExpressionHandle, FixedArrayLength, SyntaxTrees,
    TypeReferenceHandle, TypeReferenceNode,
};
use crate::declarations::declaration_selection::{
    ConstantSelection, GenericApplicationSubstitution,
};
use crate::declarations::generic_data::qualified_const_name;
use crate::tables::syntax_type_references;
use numeric_literals::LandedIntegerType;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::declarations::generic_data) enum CanonicalConstNode {
    Integer {
        integer_type: LandedIntegerType,
        value: BigInt,
    },
    Boolean(bool),
    Float {
        format: numeric_literals::FloatFormat,
        bits: u64,
    },
    Array {
        type_name: String,
        values: Vec<CanonicalConstNode>,
    },
    /*
        `properties` are the selected nominal declaration's authored data
        properties, carried with the value so carrier-bound checks rejoin the
        declaration that owns it instead of reselecting by `type_name`.
    */
    Record {
        type_name: String,
        properties: syntax_trees::item::DataProperties,
        fields: Vec<(String, CanonicalConstNode)>,
    },
    Variant {
        type_name: String,
        properties: syntax_trees::item::DataProperties,
        case_name: String,
        fields: Vec<(String, CanonicalConstNode)>,
    },
}

impl CanonicalConstNode {
    pub(in crate::declarations::generic_data) fn encoding(&self) -> String {
        match self {
            Self::Integer {
                integer_type,
                value,
            } => framed("integer", [integer_type.name(), value.to_string()]),
            Self::Boolean(value) => framed("boolean", [if *value { "true" } else { "false" }]),
            Self::Float { format, bits } => match format {
                numeric_literals::FloatFormat::F32 => format!("float:f32:{bits:08x}"),
                numeric_literals::FloatFormat::F64 => format!("float:f64:{bits:016x}"),
            },
            Self::Array { type_name, values } => framed(
                "array",
                std::iter::once(type_name.as_str().to_owned())
                    .chain(values.iter().map(Self::encoding)),
            ),
            Self::Record {
                type_name, fields, ..
            } => framed(
                "record",
                std::iter::once(type_name.clone()).chain(
                    fields
                        .iter()
                        .flat_map(|(name, value)| [name.clone(), value.encoding()]),
                ),
            ),
            Self::Variant {
                type_name,
                case_name,
                fields,
                ..
            } => framed(
                "variant",
                [type_name.clone(), case_name.clone()].into_iter().chain(
                    fields
                        .iter()
                        .flat_map(|(name, value)| [name.clone(), value.encoding()]),
                ),
            ),
        }
    }

    pub(in crate::declarations::generic_data) fn display(&self) -> String {
        match self {
            Self::Integer { value, .. } => value.to_string(),
            Self::Boolean(value) => value.to_string(),
            Self::Float { format, bits } => match format {
                numeric_literals::FloatFormat::F32 => {
                    format!("{:?}f32", f32::from_bits(*bits as u32))
                }
                numeric_literals::FloatFormat::F64 => {
                    format!("{:?}f64", f64::from_bits(*bits))
                }
            },
            Self::Array { values, .. } => format!(
                "[{}]",
                values
                    .iter()
                    .map(Self::display)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Record {
                type_name, fields, ..
            } => format!(
                "{type_name} {{ {} }}",
                fields
                    .iter()
                    .map(|(name, value)| format!("{name}: {}", value.display()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Variant {
                type_name,
                case_name,
                fields,
                ..
            } if fields.is_empty() => format!("{type_name}::{case_name}"),
            Self::Variant {
                type_name,
                case_name,
                fields,
                ..
            } => format!(
                "{type_name}::{case_name} {{ {} }}",
                fields
                    .iter()
                    .map(|(name, value)| format!("{name}: {}", value.display()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

pub(in crate::declarations::generic_data) fn framed(
    tag: &str,
    pieces: impl IntoIterator<Item = impl AsRef<str>>,
) -> String {
    let mut encoded = tag.to_owned();
    for piece in pieces {
        let piece = piece.as_ref();
        encoded.push_str(&piece.len().to_string());
        encoded.push(':');
        encoded.push_str(piece);
    }
    encoded
}

pub(in crate::declarations) fn canonicalize_selected_const_definition(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    parameter_type: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    canonicalize_selected_const_definition_in_application(
        syntax,
        definition,
        parameter_type,
        selection,
        &GenericApplicationSubstitution::new(),
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_selected_const_definition_in_application(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    parameter_type: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<CanonicalConstValue, String> {
    if !definition.type_reference.is_valid() {
        return Err("unannotated constant type is inferred during typing".to_owned());
    }
    let declared = syntax_type_identity(syntax, definition.type_reference)?;
    let required = substituted_type_label(syntax, parameter_type, substitution, selection)?;
    if !same_carrier_in_application(
        syntax,
        definition.type_reference,
        parameter_type,
        selection,
        substitution,
    )? {
        return Err(format!(
            "const `{}` declares type `{declared}`, but the parameter requires `{required}`",
            qualified_const_name(syntax, definition)
        ));
    }
    canonicalize_scoped_index_expression(
        syntax,
        definition.type_reference,
        &GenericApplicationSubstitution::new(),
        parameter_type,
        substitution,
        definition.value(),
        selection,
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_selected_index_expression(
    syntax: &SyntaxTrees,
    value_type: TypeReferenceHandle,
    parameter_type: TypeReferenceHandle,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    canonicalize_scoped_index_expression(
        syntax,
        value_type,
        &GenericApplicationSubstitution::new(),
        parameter_type,
        &GenericApplicationSubstitution::new(),
        expression,
        selection,
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_selected_index_expression_in_application(
    syntax: &SyntaxTrees,
    parameter_type: TypeReferenceHandle,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<CanonicalConstValue, String> {
    canonicalize_scoped_index_expression(
        syntax,
        parameter_type,
        substitution,
        parameter_type,
        substitution,
        expression,
        selection,
    )
}

fn canonicalize_scoped_index_expression(
    syntax: &SyntaxTrees,
    value_type: TypeReferenceHandle,
    value_scope: &GenericApplicationSubstitution,
    parameter_type: TypeReferenceHandle,
    parameter_scope: &GenericApplicationSubstitution,
    expression: ExpressionHandle,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    validate_selected_const_index_type(
        syntax,
        parameter_type,
        &mut Vec::new(),
        selection,
        parameter_scope,
    )?;
    let node =
        canonicalize_const_expression(syntax, value_type, expression, selection, value_scope)?;
    canonical_const_result_in_application(syntax, parameter_type, node, selection, parameter_scope)
}

pub(in crate::declarations::generic_data) fn syntax_type_identity(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
) -> Result<String, String> {
    Ok(
        match syntax.tables.type_references.type_reference(type_reference) {
            TypeReferenceNode::Named(name) => name.as_str(syntax).to_owned(),
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(length),
            } => format!(
                "[{}; {length}]",
                syntax_type_identity(syntax, *element_type)?
            ),
            TypeReferenceNode::Constrained { base_type, .. } => {
                syntax_type_identity(syntax, *base_type)?
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let argument_handles =
                    syntax_type_references(syntax).type_reference_handles(*arguments);
                if argument_handles.is_empty() {
                    base_name.as_str(syntax).to_owned()
                } else {
                    let mut parts = Vec::with_capacity(argument_handles.len());
                    for argument in argument_handles {
                        parts.push(syntax_type_identity(syntax, *argument)?);
                    }
                    format!("{}<{}>", base_name.as_str(syntax), parts.join(", "))
                }
            }
            TypeReferenceNode::Unit => "()".to_owned(),
            TypeReferenceNode::ConstExpression(expression) => {
                match syntax.expressions.expression(*expression) {
                    syntax_trees::expression::ExpressionNode::Integer(literal) => {
                        super::integer_literal_value(literal)
                            .map(|value| value.to_string())
                            .ok_or_else(|| "integer literal has no exact const value".to_owned())?
                    }
                    syntax_trees::expression::ExpressionNode::Name {
                        members: path,
                        application: path_application,
                    } if path_application.is_none() => {
                        let [member] = syntax.expressions.identifier_path_members(path.to_owned())
                        else {
                            return Err("unsupported path in const expression".to_owned());
                        };
                        member.as_str(syntax).to_owned()
                    }
                    _ => {
                        return Err(
                           "structured const parameter types must be a canonical scalar, fixed array, or declared data value"
                               .to_owned(),
                       );
                    }
                }
            }
            _ => {
                return Err(
               "structured const parameter types must be a canonical scalar, fixed array, or declared data value"
                   .to_owned(),
           );
            }
        },
    )
}

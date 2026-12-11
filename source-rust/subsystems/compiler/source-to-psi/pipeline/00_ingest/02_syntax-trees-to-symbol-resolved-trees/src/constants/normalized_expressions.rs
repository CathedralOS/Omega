/* Validation of normalized expressions and const arguments. */

use crate::tables::syntax_expressions;
use diagnostics::{Diagnostic, ResolutionRefusalKind};

/*
    Named origins already retain their selected declaration's value. Direct
    structured atoms instead require the original constructor expression, even
    when a malformed input clears its handle.
*/
pub(crate) fn normalization_requires_expression(
    normalization: &syntax_trees::types::ConstArgumentNormalization,
) -> bool {
    use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
    normalization.authored_expression.is_valid()
        || (normalization.selections.is_empty()
            && matches!(
                CanonicalConstValue::new("", &normalization.canonical_result_encoding, "")
                    .decode_encoding(),
                Some(
                    DecodedCanonicalConstValue::Array { .. }
                        | DecodedCanonicalConstValue::Record { .. }
                        | DecodedCanonicalConstValue::Variant { .. }
                )
            ))
}

pub(crate) fn validate_normalized_expression(
    syntax: &syntax_trees::SyntaxTrees,
    normalization: &syntax_trees::types::ConstArgumentNormalization,
) -> Result<(), Diagnostic> {
    if normalization.materialized_expression.is_valid()
        && (!normalization.authored_expression.is_valid()
            || !syntax
                .expressions
                .contains_expression(normalization.materialized_expression)
            || syntax_expressions(syntax).source_span(normalization.materialized_expression)
                != normalization.reference)
    {
        return Err(Diagnostic::error(
            "constant argument lost its exact materialized result expression",
        )
        .with_source_span(normalization.reference)
        .with_refusal_kind(ResolutionRefusalKind::ConstantCustodyInvalid));
    }
    if normalization_requires_expression(normalization)
        && (!syntax
            .expressions
            .contains_expression(normalization.authored_expression)
            || syntax_expressions(syntax).source_span(normalization.authored_expression)
                != normalization.reference)
    {
        return Err(Diagnostic::error(
            "direct constant argument lost its exact authored expression",
        )
        .with_source_span(normalization.reference)
        .with_refusal_kind(ResolutionRefusalKind::ConstantCustodyInvalid));
    }
    Ok(())
}

/*
    Check the rewritten payload against its captured canonical value before
    binding the selected declaration to a final symbol.
*/
pub(crate) fn validate_normalized_const_argument(
    syntax_trees: &syntax_trees::SyntaxTrees,
    argument: &syntax_trees::types::TypeReferenceNode,
    normalization: &syntax_trees::types::ConstArgumentNormalization,
) -> Result<(), Diagnostic> {
    use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
    let encoded = CanonicalConstValue::new("", &normalization.canonical_result_encoding, "");
    let matches = match (argument, encoded.decode_encoding()) {
        (
            syntax_trees::types::TypeReferenceNode::Named(name),
            Some(DecodedCanonicalConstValue::Integer { value, .. }),
        ) => name.as_str(syntax_trees) == value.to_string(),
        (syntax_trees::types::TypeReferenceNode::Named(name), Some(decoded)) => {
            CanonicalConstValue::from_atom(name.as_str(syntax_trees)).is_some_and(|value| {
                if value.encoding != normalization.canonical_result_encoding {
                    return false;
                }
                match &decoded {
                    DecodedCanonicalConstValue::Float { .. }
                    | DecodedCanonicalConstValue::StaticCallable { .. } => false,
                    DecodedCanonicalConstValue::Boolean(_) => value.type_name == "bool",
                    DecodedCanonicalConstValue::Integer { integer_type, .. } => {
                        value.type_name == integer_type.name()
                    }
                    DecodedCanonicalConstValue::Array { type_name, .. }
                    | DecodedCanonicalConstValue::Record { type_name, .. }
                    | DecodedCanonicalConstValue::Variant { type_name, .. } => {
                        value.type_name == *type_name
                    }
                }
            })
        }
        _ => false,
    };
    matches.then_some(()).ok_or_else(|| {
        Diagnostic::error(
            "normalized constant argument value drifted from its retained canonical result",
        )
        .with_source_span(normalization.reference)
        .with_refusal_kind(ResolutionRefusalKind::ConstantCustodyInvalid)
    })
}

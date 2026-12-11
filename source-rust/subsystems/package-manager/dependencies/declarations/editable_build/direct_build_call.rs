// Validates the canonical direct `Build::<operation>(builder, ...)` call shape
// for editable dependency registrations: a static `Build` owner whose
// explicit first operand names the root entry's Build parameter, with no
// generic, evidence, or operational modifiers.

use package_compilation::build_declarations::BUILD_MODULE_NAME;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, TableCallExpression};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DirectBuildCallError {
    /// The static owner or entry receiver differs from the registered operation.
    WrongReceiver,
    /// The call has modifiers or is missing its receiver.
    WrongArguments,
}

pub(crate) fn direct_build_call_operands<'syntax>(
    syntax_trees: &'syntax SyntaxTrees,
    call: &TableCallExpression,
    receiver_name: &str,
) -> Result<&'syntax [ExpressionHandle], DirectBuildCallError> {
    if !call.target_is_static
        || super::expression_owner(syntax_trees, call.receiver) != Some(BUILD_MODULE_NAME)
    {
        return Err(DirectBuildCallError::WrongReceiver);
    }
    if !call.machine_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || call.operational_acknowledgement != Default::default()
    {
        return Err(DirectBuildCallError::WrongArguments);
    }
    let operands = syntax_trees.expressions.expression_handles(call.arguments);
    let Some((builder, operands)) = operands.split_first() else {
        return Err(DirectBuildCallError::WrongArguments);
    };
    if super::expression_owner(syntax_trees, *builder) != Some(receiver_name) {
        return Err(DirectBuildCallError::WrongReceiver);
    }
    Ok(operands)
}

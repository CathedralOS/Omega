use super::arguments::lower_statement_expression;
use crate::declaration_selection::BuildSelectionRequest;
use crate::declaration_selection::RootBindingOperand;
use crate::declaration_selection::RootBindingRequest;
use crate::lowerer::Lowerer;
use crate::source_state::statement::StatementNode;
use diagnostics::Diagnostic;

pub(crate) fn lower(
    lowerer: &mut Lowerer,
    binding: &crate::source_resolved::statement::RootBinding,
) -> Result<StatementNode, Diagnostic> {
    let described = binding.implementation_operand.is_valid();
    let mut arguments = vec![lower_statement_expression(lowerer, binding.receiver)?];
    let implementation = if described {
        arguments.push(lower_statement_expression(
            lowerer,
            binding.implementation_operand,
        )?);
        RootBindingOperand::Description
    } else {
        RootBindingOperand::AuthoredPath(product_path(&binding.implementation))
    };
    let expression = crate::expressions::build_selections::lower(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        BuildSelectionRequest::Entry(RootBindingRequest {
            source_span: binding.source_span,
            slot: product_path(&binding.slot),
            implementation,
        }),
        Vec::new(),
        lowerer.source_owner,
        arguments,
        Default::default(),
    )?;
    Ok(StatementNode::Expression(expression))
}

fn product_path(members: &[crate::source_resolved::name::DiagnosticName]) -> String {
    let mut path = String::new();
    for member in members {
        if !path.is_empty() {
            path.push_str("::");
        }
        path.push_str(member.as_str());
    }
    path
}

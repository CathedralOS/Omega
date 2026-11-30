use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::OperatorDefinition;

pub fn boundary_operator_requirement_identity(
    program: &TypedTrees,
    operator: &OperatorDefinition,
) -> String {
    if let Some(requirement) = program.machine(operator.symbol) {
        return program
            .machine_callable_identity_text(requirement)
            .unwrap_or_default();
    }
    let path = program.operator_path_string(operator.name);
    let parameters = program
        .operator_parameters(operator)
        .iter()
        .map(|parameter| program.normalized_type_identity_text(parameter.type_reference))
        .collect::<Vec<_>>()
        .join(",");
    let result = operator
        .return_type
        .is_valid()
        .then(|| program.normalized_type_identity_text(operator.return_type));
    format!(
        "operator::{path}({parameters})->{}",
        result.as_deref().unwrap_or("unit")
    )
}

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
    let mut identity = String::from("operator::");
    for (index, member) in program
        .operator_path_members(operator.name)
        .iter()
        .enumerate()
    {
        if index > 0 {
            identity.push_str("::");
        }
        identity.push_str(member.as_str());
    }
    identity.push('(');
    for (index, parameter) in program.operator_parameters(operator).iter().enumerate() {
        if index > 0 {
            identity.push(',');
        }
        identity.push_str(&program.normalized_type_identity_text(parameter.type_reference));
    }
    identity.push_str(")->");
    if operator.return_type.is_valid() {
        identity.push_str(&program.normalized_type_identity_text(operator.return_type));
    } else {
        identity.push_str("unit");
    }
    identity
}

use crate::lowerer::Lowerer;
use crate::signatures::parameters::lower_state_parameter;
use crate::source_resolved as resolved;
use crate::source_state as typed;

fn domain_constraints(
    program: &typed::TypedTrees,
    mut reference: typed::types::TypeReferenceHandle,
) -> Vec<(
    symbols::SymbolHandle,
    String,
    Vec<typed::types::TypeReferenceHandle>,
)> {
    use typed::types::{TypeConstraintNode, TypeReferenceNode};
    let mut domains = Vec::new();
    loop {
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => reference = *referee,
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in program.type_reference_table.constraints(*constraints) {
                    let TypeConstraintNode::Domain(domain) = constraint else {
                        continue;
                    };
                    if let Some(definition) = program.domain_definition(domain.symbol) {
                        domains.push((
                            domain.symbol,
                            definition.name.as_str().to_owned(),
                            domain.arguments.clone(),
                        ));
                    }
                }
                reference = *base_type;
            }
            TypeReferenceNode::Generic { .. } => {
                if let Some(storage) = program.layout_storage_arguments(reference) {
                    reference = storage.semantic_type;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    domains
}

pub(crate) type DomainConstrainedParameter = (
    symbols::SymbolHandle,
    typed::name::Identifier,
    symbols::SymbolHandle,
    String,
    Vec<typed::types::TypeReferenceHandle>,
);

pub(crate) fn lower_state_parameters_collecting_domain_constraints(
    lowerer: &mut Lowerer,
    parameters: arena::HandleSpan<resolved::signature::StateParameter>,
    mut push_parameter: impl FnMut(&mut typed::TypedTrees, typed::signature::StateParameter),
) -> Result<Vec<DomainConstrainedParameter>, diagnostics::Diagnostic> {
    let mut domain_constrained_parameters: Vec<DomainConstrainedParameter> = Vec::new();
    for parameter in lowerer.source_trees.state_parameters(parameters) {
        let parameter = lower_state_parameter(lowerer, parameter)?;
        for (domain_symbol, domain_full_name, domain_arguments) in
            domain_constraints(&lowerer.typed_trees, parameter.type_reference)
        {
            domain_constrained_parameters.push((
                parameter.symbol,
                parameter.name.clone(),
                domain_symbol,
                domain_full_name,
                domain_arguments,
            ));
        }
        push_parameter(&mut lowerer.typed_trees, parameter);
    }
    Ok(domain_constrained_parameters)
}

pub(crate) fn push_domain_membership_contracts(
    lowerer: &mut Lowerer,
    domain_constrained_parameters: Vec<DomainConstrainedParameter>,
    mut push_contract: impl FnMut(&mut typed::TypedTrees, typed::signature::SignatureContract),
) {
    for (param_symbol, param_name, domain_symbol, domain_full_name, domain_arguments) in
        domain_constrained_parameters
    {
        let contract = lowerer.typed_trees.parameter_domain_membership_contract(
            param_symbol,
            param_name,
            domain_symbol,
            &domain_full_name,
            domain_arguments,
        );
        push_contract(&mut lowerer.typed_trees, contract);
    }
}

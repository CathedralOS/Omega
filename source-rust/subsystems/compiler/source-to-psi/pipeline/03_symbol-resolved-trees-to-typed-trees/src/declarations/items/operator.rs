use crate::lowerer::Lowerer;
use crate::lowerer::name::{lower_name, lower_names};
use crate::signatures::parameters::state_parameter;
use crate::signatures::type_parameters::lower_type_parameters;
use crate::types::type_reference::lower_type_reference_into_table;
use diagnostics::Diagnostic;

pub(crate) fn lower_operator_definition(
    lowerer: &mut Lowerer,
    operator: &crate::source_resolved::operator::OperatorDefinition,
) -> Result<crate::source_state::operator::OperatorDefinition, Diagnostic> {
    let mut typed_operator = crate::source_state::operator::OperatorDefinition {
        is_public: operator.is_public,
        is_boundary: operator.is_boundary,
        symbol: operator.symbol,
        name: Default::default(),
        lifetime_parameters: lower_names(&operator.lifetime_parameters),
        type_parameters: Default::default(),
        parameters: Default::default(),
        return_type: crate::types::type_reference::lower_return_type(
            lowerer,
            &operator.return_type,
        )?,
        contracts: Default::default(),
        spelling: operator.spelling,
        token_count: operator.token_count,
        home_domain: symbols::SymbolHandle::invalid(),
    };

    for member in lowerer.source_trees.operator_path_members(operator.name) {
        lowerer
            .typed_trees
            .push_operator_path_member(&mut typed_operator, lower_name(member));
    }

    typed_operator.type_parameters = lower_type_parameters(lowerer, operator.type_parameters)?;

    for parameter in lowerer.source_trees.state_parameters(operator.parameters) {
        let type_reference = lower_type_reference_into_table(lowerer, &parameter.type_reference)?;
        lowerer.typed_trees.push_operator_parameter(
            &mut typed_operator,
            state_parameter(parameter, type_reference),
        );
    }

    for contract in lowerer.source_trees.signature_contracts(operator.contracts) {
        let contract = crate::contracts::proof_facts::lower_signature_contract(lowerer, contract)?;
        lowerer
            .typed_trees
            .push_operator_contract(&mut typed_operator, contract);
    }

    Ok(typed_operator)
}

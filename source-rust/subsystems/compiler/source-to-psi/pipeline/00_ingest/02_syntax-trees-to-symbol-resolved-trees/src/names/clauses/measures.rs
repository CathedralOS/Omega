use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::SymbolHandle;

use crate::names::expressions::assign_expression_span_symbols;
use crate::names::scopes::MachineScope;

pub(in crate::names) fn assign_measure_expression_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    declaration_scopes: &crate::names::scopes::DeclarationScopeIndex,
    measures_start: usize,
) {
    if measures_start >= program.roots.measures.len() {
        return;
    }
    let attached_machines = &declaration_scopes.attached_machines;
    let binder_roles = &declaration_scopes.binder_roles;
    let declarations = &mut program.tables.declarations;
    let expressions = &mut program.tables.bodies.expressions;
    for measure in program.roots.measures.iter().skip(measures_start) {
        let parameters = measure.parameter.as_slice();
        let scope = MachineScope {
            attached_machines,
            binder_roles,
            symbol: SymbolHandle::invalid(),
            lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
            type_parameters: &[],
            attached_data_symbol: SymbolHandle::invalid(),
            inherited_data_members: None,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: &program.roots.data_definitions,
            type_aliases: &program.roots.type_aliases,
            conformances: &program.roots.conformances,
            traits: &program.roots.traits,
            operand_owners: &program.tables.types.operand_lifetime_owners,
            data_members: &declarations.data_members,
            data_type_parameters: &declarations.data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints: &program.tables.types.constraints,
        };
        assign_expression_span_symbols(
            symbols,
            &scope,
            parameters,
            measure.symbol,
            expressions,
            &mut declarations.child_type_references,
            measure.body,
        );
    }
}

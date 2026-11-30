/*
    Symbol assignment for type references: nominal bounds, trait binder
    arguments, cast targets and the value expressions embedded in types resolve
    in the same lexical declaration scopes as signatures and bodies.
*/

mod assignment;
mod queries;
mod value_expressions;

pub(in crate::resolution::names) use value_expressions::{
    assign_declaration_type_value_expression_symbols, assign_domain_index_values,
    assign_type_argument_value_expression_symbols, assign_type_value_expression_symbols,
    bind_binder_value_arguments, bind_named_slot_arguments, reassign_type_reference_symbols,
    reassign_type_reference_symbols_and_values, resolve_non_value_slot_argument,
};

pub(in crate::resolution::names) use assignment::{
    assign_generic_application_origin_symbols,
    assign_machine_declaration_identity_argument_symbols,
    assign_proposition_family_argument_symbols, assign_trait_bound_slot_argument_symbols,
    assign_trait_implementation_argument_symbols,
    assign_type_reference_argument_symbols_with_constraints,
    assign_type_reference_symbol_with_locals_and_constraints, assign_type_reference_symbols,
    assign_type_reference_with_definitions, introduces_type, resolve_value_in_type_symbol,
};
pub(in crate::resolution::names) use queries::call_target_for_type_reference;

pub(crate) use assignment::{
    assign_nominal_machine_requirement_arguments, bind_service_application_arguments,
};

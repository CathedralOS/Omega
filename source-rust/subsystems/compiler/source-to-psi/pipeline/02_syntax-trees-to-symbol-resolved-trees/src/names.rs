/*
    Symbol table construction and identity assignment.

    `assignment` orchestrates declaration and body symbol assignment over the
    table built by `symbol_table` and the spelled integer carriers collected by
    `spelled_integers`. The five domain folders own lookup and namespace rules
    (`namespaces`), declaration/target binding (`declarations`), type and
    callable-type symbol assignment (`types`), contract/fact/proposition passes
    (`clauses`), and machine body resolution (`bodies`).
*/

mod assignment;
pub(crate) mod bodies;
pub(crate) mod clauses;
pub(crate) mod declarations;
pub(crate) mod namespaces;
mod spelled_integers;
#[path = "names/symbol_table/symbol_table.rs"]
mod symbol_table;
pub(crate) mod types;

pub(crate) use assignment::{
    assign_body_symbols, assign_constant_expression_symbols, assign_declarations,
};
pub(crate) use bodies::{
    expression_paths, expressions, qualified_calls, recursive_tail_calls, repeated_locals,
};
pub(crate) use clauses::{mathematical, propositions};
pub(crate) use declarations::targets::machine_entry_symbol;
pub(crate) use declarations::{domain_attachments, targets, top_level};
pub(crate) use namespaces::file_imports::{NamespaceDeclarations, select_machine_entry};
pub(crate) use namespaces::lookup::{
    DomainMembership, MembershipSelection, builtin_type_atom_by_symbol_name, constructor_type,
    constructor_type_through_aliases, data_declares_case, domain_name_reaches,
    membership_domain_lookup, membership_selection, qualified_payload_free_case_type,
    qualified_payload_free_case_type_through_aliases,
};
pub(crate) use namespaces::paths::qualified_declaration_owners;
pub(crate) use namespaces::scopes::{owned_conformance_namespace, owned_conformance_realization};
pub(crate) use namespaces::{
    lookup, member_namespaces, paths, public_interfaces, requirement_namespaces, scopes,
};
pub(crate) use spelled_integers::spelled_integers;
pub(crate) use types::type_references::{
    assign_nominal_machine_requirement_arguments, bind_service_application_arguments,
};
pub(crate) use types::{
    runtime_callable_scopes, runtime_callable_types, type_predicates, type_references,
};

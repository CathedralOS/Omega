// We assemble the end-to-end generics integration test binary here from three focused submodule
// groups: static argument passing and forwarding (`arguments/`), generic data shapes and layouts
// (`data/`), and generic operations, casts, and carrier families (`operations/`). Each submodule
// drives the compiled `omega` CLI through `program` and `support` so positive programs are
// verified in both Psi interpretation and native execution, while negative twins are checked
// against `--check` diagnostics.

// This binary stays strictly on end-to-end CLI-level generics behavior; stage-internal unit
// checks belong in the individual compiler crates under `source-rust/subsystems/compiler/`.

#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

#[path = "arguments/binder_contract_dependencies.rs"]
mod binder_contract_dependencies;
#[path = "arguments/generic_parameter_ownership.rs"]
mod generic_parameter_ownership;
#[path = "arguments/mixed_static_arguments.rs"]
mod mixed_static_arguments;
#[path = "arguments/nested_data_arguments.rs"]
mod nested_data_arguments;

#[path = "data/applied_constructors.rs"]
mod applied_constructors;
#[path = "data/declaration_copy_layout.rs"]
mod declaration_copy_layout;
#[path = "data/generic_case_payloads.rs"]
mod generic_case_payloads;
#[path = "data/generic_record_fields.rs"]
mod generic_record_fields;
#[path = "data/numbered_and_opaque_declarations.rs"]
mod numbered_and_opaque_declarations;
#[path = "data/ranked_nested_slice.rs"]
mod ranked_nested_slice;
#[path = "data/structural_generic_matching.rs"]
mod structural_generic_matching;

#[path = "operations/generic_callable_families.rs"]
mod generic_callable_families;
#[path = "operations/indexed_casts.rs"]
mod indexed_casts;
#[path = "operations/inherited_static_siblings.rs"]
mod inherited_static_siblings;
#[path = "operations/integer_carrier_families.rs"]
mod integer_carrier_families;
#[path = "operations/relation_parameter_statements.rs"]
mod relation_parameter_statements;
#[path = "operations/width_operators.rs"]
mod width_operators;

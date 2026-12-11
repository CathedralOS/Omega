/*
We own the typed declaration storage tables (`declaration_tables`,
`trait_and_machine_tables`, `data_definitions`, `machine_declarations`,
`spelled_declarations`, `type_parameters`, `table_reads`), relationship indexes
(`declaration_index`), parameter signature queries (`machine_parameter_signatures`),
and type-reference queries (`type_reference_queries`) on `TypedTrees`.
*/

pub(crate) mod const_declarations;

pub(crate) mod data_definitions;

pub mod declaration_index;

pub(crate) mod declaration_tables;

pub(crate) mod flat_handle_index;

pub(crate) mod machine_declarations;

pub(crate) mod machine_parameter_signatures;

pub(crate) mod spelled_declarations;

pub(crate) mod symbol_declarations;

pub(crate) mod table_reads;

pub(crate) mod trait_and_machine_tables;

pub(crate) mod trait_declarations;

pub(crate) mod type_parameters;

pub(crate) mod type_reference_queries;

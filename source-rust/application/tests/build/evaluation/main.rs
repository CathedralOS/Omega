// Integration test entry point for Build evaluation, staging, and product configuration.
//
// Groups end-to-end CLI tests covering behavior exclusions, carried types,
// configuration views, computed const arguments, constant settlement, entry
// preconditions, prelude operation calls, static arguments, CPU feature
// policies, named build entries, product boundaries, profiles, and staged build
// entries, all sharing the `support/project.rs` and `support/build_manifest.rs` helpers.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

mod behavior_exclusions;
mod build_carried_type;
mod build_configuration_views;
mod build_const_argument_calls;
mod build_constant_settlement;
mod build_entry_preconditions;
mod build_prelude_operation_calls;
mod build_static_arguments;
mod cpu_features;
mod foreign_boundaries;
mod named_build_entry;
mod product_boundaries;
mod profiles;
mod staged_build_entries;

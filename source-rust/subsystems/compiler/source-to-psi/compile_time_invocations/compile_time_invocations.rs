// Evaluates demanded compile-time values — named constants, fixed-layout
// policies, domain access plans, and closed compile-time calls — over frozen
// syntax and Stage 02–04 additive side-tables. Each submodule (`constants`,
// `fixed_layouts`, `domain_access_plans`, `calls`) discovers demands and
// validates returned values, while `side_table.rs` schedules them in
// topological dependency rounds through Stage 05 lowering, Stage 06 checking,
// Stage 07 publication, and `terminal_interpreter`, installing settled
// constants back into `PreparedSideTable` before the next round runs.

// We deliberately keep this module scoped to pure compile-time demands whose
// specializations already live in `PreparedSideTable`. Build-script host
// effects, runtime program execution, and native codegen belong to the driver
// and downstream stages, not here.
pub(crate) use build_model::values::BuildTimeValue;
pub use source_completion_accounting::{PureEvaluationRecord, SourceCompletionAccounting};
pub use source_symbol_table::source_inputs::InvocationSourceConsent;
#[path = "constants/constants.rs"]
mod constants;
#[path = "domain_access_plans/domain_access_plans.rs"]
mod domain_access_plans;
#[path = "fixed_layouts/fixed_layouts.rs"]
mod fixed_layouts;

#[path = "calls/calls.rs"]
mod calls;
pub(crate) use self::calls::side_table::{evaluate_provider_constant_fields, execute_initializer};
pub(crate) mod side_table;
pub use side_table::{
    ConstantProviderInputs, DemandedLayoutStorage, SideTableContext, SideTableEvaluatedValues,
    SideTableExecutionRequest, SideTableSettledValues, build_time_value_to_prepared_const,
    decode_access_plan_from_side_tables, evaluate_demanded_values_from_side_tables,
    execute_invocation_from_side_tables, layout_storage_data_name,
    lower_invocation_from_side_tables, prepare_constants_from_side_tables,
    prepare_constants_from_side_tables_with_providers,
    prepare_domain_access_plans_from_side_tables, prepare_fixed_layouts_from_side_tables,
    settle_demanded_layout_storage_plans_for_target_from_side_tables,
    settle_demanded_layout_storage_plans_from_side_tables,
    settle_layout_storage_plans_from_side_tables, settle_side_table_demands,
    validate_layout_from_side_tables, validate_layout_storage_applications_from_side_tables,
};

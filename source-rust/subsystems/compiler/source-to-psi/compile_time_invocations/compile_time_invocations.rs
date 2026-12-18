//! Evaluate demanded source values. Layouts, access plans and constants select
//! observations and operands. Nested invocations use the same typed caller,
//! checking path and interpreter, then return their value to the waiting stage.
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
pub(crate) mod side_table;
pub use side_table::{
    SideTableContext, SideTableEvaluatedValues, SideTableExecutionRequest, SideTableSettledValues,
    build_time_value_to_prepared_const, decode_access_plan_from_side_tables,
    evaluate_demanded_values_from_side_tables, execute_invocation_from_side_tables,
    lower_invocation_from_side_tables, prepare_constants_from_side_tables,
    prepare_domain_access_plans_from_side_tables, prepare_fixed_layouts_from_side_tables,
    settle_layout_storage_plans_from_side_tables, settle_side_table_demands,
    validate_layout_from_side_tables,
};

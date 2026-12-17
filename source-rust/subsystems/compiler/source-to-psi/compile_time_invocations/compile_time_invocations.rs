//! Evaluate demanded source values. Layouts, access plans and constants select
//! observations and operands. Nested invocations use the same typed caller,
//! checking path and interpreter, then return their value to the waiting stage.
pub(crate) use crate::compile_product::source_targets::FixedLayoutTargetScope;
pub(crate) use build_model::values::BuildTimeValue;
pub use source_completion_accounting::{PureEvaluationRecord, SourceCompletionAccounting};
pub(crate) use source_completion_accounting::{
    PureTerminalEvaluationOutcome, PureTerminalEvaluationReceipt,
};
pub use source_symbol_table::source_inputs::InvocationSourceConsent;
#[cfg(feature = "legacy-typed-trees")]
mod demand_order;
#[cfg(feature = "legacy-typed-trees")]
mod demanded_values;
#[cfg(all(test, feature = "legacy-typed-trees"))]
pub(crate) use demanded_values::EvaluatedValues;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use demanded_values::{ConstantProviderInputs, ValueDemand};
#[path = "domain_access_plans/domain_access_plans.rs"]
mod domain_access_plans;
#[path = "fixed_layouts/fixed_layouts.rs"]
mod fixed_layouts;
mod frontier;
pub(crate) use frontier::{DeferredRequestFrontier, PreCheckEvaluation};

#[cfg(feature = "legacy-typed-trees")]
mod demands;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use demands::{demanded_declarations, from_supplied_roots};

#[path = "constants/constants.rs"]
mod constants;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use constants::validate_constant_evaluations;

#[path = "calls/calls.rs"]
mod calls;
pub(crate) mod side_table;
#[cfg(feature = "legacy-typed-trees")]
mod typed_invocation;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use calls::{
    InvocationTarget, PlannedCall, PreparedBuildMachineEntry, PreparedBuildMachineProgram,
};
pub use side_table::{
    SideTableContext, SideTableEvaluatedValues, SideTableExecutionRequest, SideTableSettledValues,
    build_time_value_to_prepared_const, decode_access_plan_from_side_tables,
    evaluate_demanded_values_from_side_tables, execute_invocation_from_side_tables,
    lower_invocation_from_side_tables, prepare_constants_from_side_tables,
    prepare_domain_access_plans_from_side_tables, prepare_fixed_layouts_from_side_tables,
    settle_side_table_demands, validate_layout_from_side_tables,
};

#[cfg(feature = "legacy-typed-trees")]
pub(crate) use calls::invocation_error;

#[cfg(all(test, feature = "legacy-typed-trees"))]
pub(crate) use demanded_values::evaluate_demanded_values;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use demanded_values::{LayoutStorageCandidates, reflect_callable_targets};
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use demanded_values::{
    evaluate_demanded_values_with_timings, evaluate_specialized_const_arguments,
    evaluate_specialized_layouts,
};

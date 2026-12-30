// We are the crate entry point for target lowering. `lower_abstract_body_in`
// first calls `abstract_input::admit_abstract_body` to verify producer trust,
// validate obligation evidence seals, and build the unoptimized
// `PsiOptimizationUnit`, then hands that unit and the admitted lowering facts
// to `target_lowering::lower_native_body` to produce the sealed
// `NativeBodyPlan` consumed by instruction selection.
//
// We keep our internal lowering, preparation, and replay modules private and
// never re-export `NativeBodyPlan`: callers import `NativeBodyPlan` directly
// from its representation crate, and optional correspondence replay inputs
// live beside the plan in `TargetLoweringOutput::replay` rather than being
// threaded through downstream stages.

//! Lower optimized abstract operations, prepare their target instructions and
//! publish the facts needed by emission through [`lower_abstract_body_in`].
//!
//! Callers import [`native_body_plan::NativeBodyPlan`] directly from its
//! owning representation crate rather than through Stage 04, and Stage 04's
//! internal lowering/preparation modules and test-only replay helpers are not
//! part of its production surface:
//!
//! ```compile_fail,E0432
//! use abstract_operations_to_target_operations::NativeBodyPlan;
//! ```
//!
//! ```compile_fail,E0432
//! use abstract_operations_to_target_operations::replay::BoundaryOriginFacts;
//! ```
//!
//! ```compile_fail,E0432
//! use abstract_operations_to_target_operations::replay::verify_target_operation_plan_with_closed_module;
//! ```
//!
//! ```compile_fail,E0603
//! use abstract_operations_to_target_operations::abstract_input;
//! ```
//!
//! ```compile_fail,E0603
//! use abstract_operations_to_target_operations::preparation;
//! ```
//!
//! ```compile_fail,E0603
//! use abstract_operations_to_target_operations::target_lowering;
//! ```
//!
//! ```compile_fail,E0603
//! use abstract_operations_to_target_operations::target_replay;
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../graph_scratch.rs"]
mod graph_scratch;

mod abstract_inlining;
mod abstract_input;
use verified_optimization_input::descriptor_input;
mod emission_facts;
mod preparation;
pub mod stack;
#[path = "target_lowering/target_lowering.rs"]
mod target_lowering;
mod target_replay;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
pub use abstract_input::AbstractInputError;
pub use target_lowering::{LoweringError, OptimizedTargetLoweringRequest};
pub use target_replay::RetainedTargetOperations;

#[derive(Debug)]
pub enum NativeBodyPlanningError {
    AbstractInput(AbstractInputError),
    Target(LoweringError),
}

/// Stage 04 publishes the prepared body plan and, when requested for explicit
/// target correspondence replay, keeps the archived inputs beside it rather
/// than threading them through downstream stages.
pub struct TargetLoweringOutput {
    pub plan: native_body_plan::NativeBodyPlan,
    pub replay: Option<RetainedTargetOperations>,
}

impl TargetLoweringOutput {
    pub fn release_replay(&mut self) {
        self.replay = None;
        self.plan.release_audit_token();
    }
}

/// Admit Stage 02's verified abstract program, lower it to target operations,
/// and publish the sealed `NativeBodyPlan` for instruction selection.
pub fn lower_abstract_body_in<Workers: legalized_operations::function_ranges::FunctionRanges>(
    input: verified_optimization_input::VerifiedPsiOptimizationInput,
    selections: &optimization_core::OptimizationSelections,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
    request: OptimizedTargetLoweringRequest<'_>,
    retain_original: bool,
) -> Result<TargetLoweringOutput, NativeBodyPlanningError> {
    use optimization_core::Optimization::{
        SelectedAcyclicCallInlining, SelectedPackedVectorPromotion,
    };
    use std::sync::Arc;

    let admitted = abstract_input::admit_abstract_body::<Workers>(input, request.target)
        .map_err(NativeBodyPlanningError::AbstractInput)?;
    let promote_vectors = selections.contains(SelectedPackedVectorPromotion);
    let inline = admitted.plan.functions.len() >= 2
        && (promote_vectors || selections.contains(SelectedAcyclicCallInlining));
    // Inlining mutably borrows both the plan and unit. Only then retain a
    // shared catalog handle, and override the vector flag on the view so
    // changing it never copies the catalog's layout facts here.
    let catalog = inline.then(|| admitted.plan.structural_types.clone());
    let inlining_layouts = catalog
        .as_ref()
        .map(|catalog| structural_layouts(catalog, promote_vectors))
        .transpose()?;
    let (optimized, lowering_facts, modified_machines) =
        abstract_input::finish_abstract_body::<Workers>(
            admitted,
            request.target,
            selections,
            budget_per_pass,
            retain_original,
            inlining_layouts.as_deref(),
        )
        .map_err(NativeBodyPlanningError::AbstractInput)?;
    let plan;
    let layouts = match inlining_layouts {
        Some(layouts) => layouts,
        None => {
            plan = Arc::clone(&optimized.plan);
            structural_layouts(&plan.structural_types, promote_vectors)?
        }
    };
    target_lowering::lower_native_body_admitted::<Workers>(
        optimized,
        lowering_facts,
        request,
        retain_original,
        &modified_machines,
        layouts,
    )
    .map_err(NativeBodyPlanningError::Target)
}

fn structural_layouts(
    catalog: &abstract_operations::StructuralTypeCatalog,
    promote_vectors: bool,
) -> Result<
    std::sync::Arc<calling_conventions::terminal_layout::StructuralLayouts<'_>>,
    NativeBodyPlanningError,
> {
    let mut inputs = catalog.storage_inputs();
    inputs.disable_x86_64_internal_vector128 |= !promote_vectors;
    calling_conventions::terminal_layout::StructuralLayouts::with_storage_inputs(
        catalog.iter(),
        inputs,
    )
    .map(std::sync::Arc::new)
    .map_err(|error| NativeBodyPlanningError::Target(LoweringError::NonDenseStructuralTypes(error)))
}

/// Partition the current graph once per roster. Inlining can change both the
/// machine set and the cost of each surviving machine.
fn operation_ranges<Workers: optimization_core::function_ranges::FunctionRanges>(
    unit: &optimization_unit::PsiOptimizationUnit,
) -> Vec<std::ops::Range<usize>> {
    optimization_core::function_ranges::instruction_ranges(
        unit.functions
            .iter()
            .map(|function| function.operation_count().max(1)),
        Workers::workers(),
    )
    .into_iter()
    .map(|(range, _)| range)
    .collect()
}

pub mod replay {
    pub use crate::preparation::{TargetOperationAuditError, verify_execution_plan};
    pub use crate::target_lowering::require_lowering_context;
    pub use crate::target_replay::TargetOperationsForReplay;
}

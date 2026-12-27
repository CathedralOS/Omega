// We drive target instruction selection (`select_bound_instructions`) for a
// prepared execution plan.
//
// Given a `BoundExecutionPlan` and a `ValidatedTargetRegisterEnvironment`, we
// read the target constraint keys, delegate per-function
// lowering (scalar graph, structural places, call ABI, edge transfers, and
// post-selection cleanup/fusion) to `construction::build_plan`, and seal the
// resulting `SelectedInstructionPlan` with a `SelectedInstructionValidationReceipt`
// computed by `identity::receipt`.

// Selection never reads the source module, abstract program, or optimization
// unit directly: every semantic fact and layout decision it needs arrives
// pre-bound inside `BoundExecutionPlan`. Register allocation and machine-code
// emission happen in later stages.

pub(crate) mod bytes;
#[path = "call_abi/call_abi.rs"]
pub(crate) mod call_abi;
pub(crate) mod constraints;
pub(crate) mod construction;
#[path = "edge_transfers/edge_transfers.rs"]
pub(crate) mod edge_transfers;
pub(crate) mod identity;
pub(crate) mod inputs;
pub(crate) mod model;
pub(crate) mod residency_verifier;
#[path = "scalar_graph/scalar_graph.rs"]
pub(crate) mod scalar_graph;
#[path = "structural/structural.rs"]
pub(crate) mod structural;
pub(crate) mod transport;

pub(crate) use bytes::{byte_view_homes, element_view_homes, extent_copy, field_bytes};
pub(crate) use call_abi as scalar_call_abi;
pub(crate) use inputs::{
    activation_storage_input, address_join_input, aggregate_result_input, arrival_parameter_input,
    byte_concatenation_input, byte_owner_input, established_view_input, native_code_layout_input,
    owned_block_home_input, primitive_local_input, record_input, reference_input,
    scalar_array_input, storage_origin_input, structural_array_input, structural_local_input,
    zeroed_structural_input,
};
pub(crate) use transport::{
    block_order, foreign_scalar_backings, jump_contraction, parameter_use, place_declaration,
    shared_parameters, shifted_alu_fusion, value_transport, view_descriptor_loads,
};

/// Edges in target order, including each arm of a structural case.
pub(in crate::instruction_selection::selection) fn structural_successors(
    terminator: &legalized_operations::LegalizedScalarTerminator,
) -> impl Iterator<
    Item = (
        semantic_vocabulary::BlockId,
        &[legalized_operations::LegalizedStructuralBinding],
    ),
> {
    use legalized_operations::LegalizedScalarTerminator as Terminator;
    let (ordinary, cases) = match terminator {
        Terminator::Jump { successor, .. } => ([Some(successor), None], &[][..]),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => ([Some(when_true), Some(when_false)], &[][..]),
        Terminator::StructuralCase { cases, .. } => ([None, None], cases.as_ref()),
        Terminator::EliminateEmpty { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Return(_)
        | Terminator::ReturnCleanup { .. } => ([None, None], &[][..]),
    };
    ordinary
        .into_iter()
        .flatten()
        .map(|edge| (edge.target, edge.structural_bindings.as_slice()))
        .chain(
            cases
                .iter()
                .map(|arm| (arm.target, arm.structural_bindings.as_ref())),
        )
}

pub(crate) use model::SelectedInstructionError;
#[cfg(feature = "test-support")]
pub use model::ValidatedSelectedInstructions;

pub(crate) use crate::input::BoundExecutionPlan;

/// Selection reads the prepared plan and the target's register environment.
/// Nothing from the source module, the abstract program or the optimization
/// unit is passed here; the plan carries what selection needs.
#[cfg(feature = "test-support")]
pub(crate) fn select_bound_instructions(
    legalized: &BoundExecutionPlan<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<ValidatedSelectedInstructions, SelectedInstructionError> {
    let (plan, _) = construction::build_plan_with_deferral::<crate::SingleRange>(
        legalized,
        environment,
        false,
    )?;
    let receipt = identity::receipt(legalized);
    Ok(ValidatedSelectedInstructions {
        plan: plan.into(),
        receipt,
    })
}

pub(crate) fn select_bound_instructions_deferring<Workers: crate::FunctionRanges>(
    legalized: &BoundExecutionPlan<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    allow_defer_contracts: bool,
) -> Result<
    (
        selected_instructions::SelectedInstructionPlan,
        model::SelectedInstructionValidationReceipt,
        scalar_graph::ContractDeferral,
    ),
    SelectedInstructionError,
> {
    let (plan, deferred) = construction::build_plan_with_deferral::<Workers>(
        legalized,
        environment,
        allow_defer_contracts,
    )?;
    let receipt = identity::receipt(legalized);
    Ok((plan, receipt, deferred))
}

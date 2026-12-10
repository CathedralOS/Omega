/*
We drive instruction selection (`select_instructions`), validating target
register constraint keys, preparing foreign scalar backings and installed
interrupt helpers, and sealing the constructed `SelectedInstructionPlan` with
its `SelectedInstructionValidationReceipt`.
*/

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
    auto_vectorize, block_order, foreign_scalar_backings, jump_contraction, parameter_use,
    place_declaration, shared_parameters, shifted_alu_fusion, value_transport,
    view_descriptor_loads,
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
        Terminator::StructuralCase { cases, .. } => ([None, None], cases.as_slice()),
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
                .map(|arm| (arm.target, arm.structural_bindings.as_slice())),
        )
}

pub(crate) use model::SelectedInstructionError;
pub use model::ValidatedSelectedInstructions;

pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use construction::build_plan;

/// Selection reads the prepared plan and the target's register environment.
/// Nothing from the source module, the abstract program or the optimization
/// unit is passed here; the plan carries what selection needs.
pub(crate) fn select_bound_instructions(
    legalized: &BoundExecutionPlan<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<ValidatedSelectedInstructions, SelectedInstructionError> {
    let constraints = super::register_constraints::selection_constraints(legalized, environment);
    let plan = build_plan(legalized, &constraints, environment)?;
    let receipt = identity::receipt(legalized);
    Ok(ValidatedSelectedInstructions {
        plan: plan.into(),
        receipt,
    })
}

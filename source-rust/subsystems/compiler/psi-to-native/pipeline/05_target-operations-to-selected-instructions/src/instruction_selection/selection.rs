/*
We drive instruction selection (`select_instructions`), validating target
register constraint keys, preparing foreign scalar backings and installed
interrupt helpers, and sealing the constructed `SelectedInstructionPlan` with
its `SelectedInstructionValidationReceipt`.
*/

pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::activation_storage_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::address_join_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::aggregate_result_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::arrival_parameter_input;
pub(crate) mod atomic_access;
/// Edges in target order, including each arm of a structural case.
fn structural_successors(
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

pub(crate) mod block_order;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::byte_concatenation_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::byte_owner_input;
pub(crate) mod byte_view_homes;
pub(crate) mod constraints;
pub(crate) mod construction;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_edge_transfers as edge_transfers;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_shared_parameters as shared_parameters;
pub(crate) mod element_view_homes;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::established_view_input;
pub(crate) mod extent_copy;
pub(crate) mod field_bytes;
pub(crate) mod foreign_scalar_backings;
pub(crate) mod identity;
pub(crate) mod integer_conversion;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::literal_compare_input;
pub(crate) mod model;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::native_code_layout_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::owned_block_home_input;
pub(crate) mod parameter_use;
pub(crate) mod place_declaration;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_call_abi as scalar_call_abi;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::primitive_local_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::record_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::reference_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::scalar_array_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::storage_origin_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::structural_array_input;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::structural_local_input;
pub(crate) mod value_transport;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_inputs::zeroed_structural_input;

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

// Validates owned structural call arguments against their producer homes,
// block-parameter arrivals, and incoming parameter placements.

use crate::instruction_selection::selection::place_declaration::{
    arrivals, declares_block_parameter,
};
use crate::instruction_selection::structural_inputs::structural_reference_input::runtime_projection;

use super::{LegalizedScalarArgument, LegalizedScalarCall, StructuralAccess};
use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn validate_owned_arguments(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &LegalizedScalarCall,
    site: semantic_vocabulary::InvocationSite,
) -> Option<()> {
    let used = super::input_site::use_cut(source, site)?;
    for argument in call.arguments.iter() {
        let LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
            ..
        } = argument
        else {
            continue;
        };
        if semantic.access != StructuralAccess::Owned {
            continue;
        }
        let shape =
            super::owned_transport_shape(source, target.structural_type, call.call_plan.policy)?;
        let types = source.geometry();
        let (selected, offset, elements) =
            runtime_projection(target.root_structural_type, &semantic.path, types)?;
        if target.derivation != target_vocabulary::StructuralArgumentDerivation::Owned
            || target.place != semantic.place
            || target.access != semantic.access
            || target.path.as_ref() != semantic.path.as_slice()
            || selected != target.structural_type
            || target.shape != shape
            || target.destination.shape != shape
            || target.source_byte_offset != offset
            || !crate::instruction_selection::structural_inputs::runtime_indices_match(indices, &elements)
            || target.indices.len() != indices.len()
            || target
                .indices
                .iter()
                .zip(indices.iter())
                .any(|(target, selected)| !selected.matches_target(target))
            || target.fixed_array_length.is_some()
            || target.element_stride.is_some()
            || !crate::instruction_selection::selection::aggregate_result_input::owned_argument_placement(
                &target.destination,
            )
        {
            return None;
        }
        match target.source {
            target_vocabulary::TargetStructuralArgumentSource::StructuralHome { psi_operation } => {
                let (_, _, producer) =
                    super::input_site::producer_before_cut(source, psi_operation, used)?;
                // Zero-sized trivial affine locals have no materialized
                // operation-result storage home; verify the whole zero-size
                // binding directly and skip the `operation_result` lookup.
                if let LegalizedScalarInstructionKind::EstablishTrivialAffineLocal {
                    place,
                    structural_type,
                } = &*producer.kind()
                {
                    if place.id != semantic.place
                        || structural_type.id != target.root_structural_type
                        || !semantic.path.is_empty()
                        || shape.byte_size != 0
                    {
                        return None;
                    }
                    continue;
                }
                let (actual_producer, result) =
                    crate::instruction_selection::selection::aggregate_result_input::operation_result(
                        source,
                        semantic.place,
                    )?;
                if actual_producer != psi_operation
                    || result.place != semantic.place
                    || result.structural_type != target.root_structural_type
                {
                    return None;
                }
            }
            target_vocabulary::TargetStructuralArgumentSource::BlockParameter { block, place } => {
                let mut parameters = arrivals(source, place);
                let (owner, parameter) = parameters.next()?;
                if parameters.next().is_some()
                    || block != owner
                    || block == source.entry_block
                    || place != semantic.place
                    || parameter.access != StructuralAccess::Owned
                    || parameter.structural_type != target.root_structural_type
                    || (!semantic.path.is_empty() && !parameter.qualifications.is_empty())
                    || !declares_block_parameter(
                        source.structural.as_ref()?,
                        place,
                        block,
                        parameter.position,
                    )
                {
                    return None;
                }
            }
            target_vocabulary::TargetStructuralArgumentSource::Placement(ref placement) => {
                let parameter = source
                    .structural
                    .as_ref()?
                    .parameters
                    .iter()
                    .find(|parameter| parameter.semantic.place == semantic.place)?;
                let root_shape = super::owned_value_shape(source, target.root_structural_type)?;
                if parameter.semantic.access != StructuralAccess::Owned
                    || parameter.semantic.structural_type != target.root_structural_type
                    || placement != &parameter.target.placement
                    || placement.shape != root_shape
                    || !crate::instruction_selection::selection::aggregate_result_input::owned_argument_placement(
                        placement,
                    )
                {
                    return None;
                }
            }
            target_vocabulary::TargetStructuralArgumentSource::EstablishedPrimitiveLocal {
                ..
            }
            | target_vocabulary::TargetStructuralArgumentSource::EstablishedByteView { .. }
            | target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView {
                ..
            } => return None,
        }
    }
    call.stored_plan_placements(source.call_plan.policy)
}

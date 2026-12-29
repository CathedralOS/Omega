// Validates bounded byte-owner arguments passed as borrowed descriptors at
// call sites and returns their source byte offset and capacity.

use crate::instruction_selection::selection::place_declaration::declares_block_parameter;

use std::borrow::Cow;
use terminal_psi::{StructuralAccess, StructuralMultiplicity};

pub(crate) fn view_argument_at(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    site: semantic_vocabulary::InvocationSite,
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Option<(u32, u64)> {
    function.structural.as_ref()?;
    if !matches!(
        semantic.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) || target.place != semantic.place
        || target.access != semantic.access
        || target.path.as_ref() != semantic.path.as_slice()
        // A borrowed byte-sequence descriptor is always a 16-byte, 8-byte-aligned
        // pointer+length pair with no fixed-array length or element stride.
        || target.fixed_array_length.is_some()
        || target.element_stride.is_some()
        || target.shape != calling_conventions::ValueShape::borrowed_reference(16, 8)
        || !function
            .geometry()
            .declaration(target.structural_type)
            .ok()
            .is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                    )
                )
            })
    {
        return None;
    }
    let used = crate::instruction_selection::selection::scalar_call_abi::input_site::use_cut(
        function, site,
    )?;
    let source = source_declaration(function, used, semantic, target)?;
    if target.root_structural_type != source.structural_type {
        return None;
    }
    let geometry = crate::instruction_selection::structural_inputs::structural_reference_input::bounded_byte_view(
        &source,
        semantic,
        target.structural_type,
        function.geometry(),
    )?;
    (target.source_byte_offset == geometry.offset
        && crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
        && target.indices.len() == indices.len()
        && target
            .indices
            .iter()
            .zip(indices)
            .all(|(target, index)| index.matches_target(target)))
    .then_some((geometry.offset, geometry.capacity))
}

fn source_declaration<'a>(
    function: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    used: (semantic_vocabulary::BlockId, usize),
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
) -> Option<Cow<'a, terminal_psi::StructuralParameterDeclaration>> {
    let signature = function.structural.as_ref()?;
    match &target.source {
        target_vocabulary::TargetStructuralArgumentSource::Placement(placement) => {
            let mut matching = signature
                .parameters
                .iter()
                .filter(|parameter| parameter.semantic.place == semantic.place);
            let parameter = matching.next()?;
            if matching.next().is_some()
                || parameter.target.placement != *placement
                || parameter.semantic.multiplicity != StructuralMultiplicity::Unrestricted
                || !matches!(
                    parameter.semantic.access,
                    StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
                )
            {
                return None;
            }
            Some(Cow::Borrowed(&parameter.semantic))
        }
        target_vocabulary::TargetStructuralArgumentSource::BlockParameter { block, place } => {
            if *place != semantic.place || *block == function.entry_block {
                return None;
            }
            let mut matching = function.blocks.iter().flat_map(|candidate| {
                candidate
                    .structural_parameters
                    .iter()
                    .filter(|parameter| parameter.place == semantic.place)
                    .map(move |parameter| (candidate.id, parameter))
            });
            let (owner, parameter) = matching.next()?;
            if matching.next().is_some()
                || owner != *block
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || !matches!(
                    parameter.access,
                    StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
                )
                || !declares_block_parameter(signature, *place, *block, parameter.position)
                || (parameter.access == StructuralAccess::Owned
                    && crate::instruction_selection::selection::aggregate_result_input::block_home(
                        function, *place,
                    ) != Some((*block, parameter)))
                || (parameter.access != StructuralAccess::Owned
                    && crate::instruction_selection::selection::address_join_input::join(
                        function, *place,
                    ) != Some((*block, parameter)))
            {
                return None;
            }
            Some(Cow::Borrowed(parameter))
        }
        target_vocabulary::TargetStructuralArgumentSource::StructuralHome { psi_operation } => {
            let (producer, result) =
                crate::instruction_selection::selection::aggregate_result_input::home(
                    function,
                    semantic.place,
                )?;
            if producer != *psi_operation
                || crate::instruction_selection::selection::scalar_call_abi::input_site::producer_before_cut(
                    function, producer, used,
                )
                .is_none()
                || result.multiplicity != StructuralMultiplicity::Unrestricted
                || !result.projected_qualifications.is_empty()
            {
                return None;
            }
            Some(Cow::Owned(terminal_psi::StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                multiplicity: result.multiplicity,
                access: StructuralAccess::Owned,
                qualifications: result.qualifications.clone(),
                projected_qualifications: terminal_psi::ThinList::new(),
                additional_input_qualifications: result.additional_input_qualifications.clone(),
            }))
        }
        target_vocabulary::TargetStructuralArgumentSource::EstablishedPrimitiveLocal { .. }
        | target_vocabulary::TargetStructuralArgumentSource::EstablishedByteView { .. }
        | target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView { .. } => None,
    }
}

// Validate the single argument derivation selected by target lowering.
// The source identifies the storage owner independently of its presentation.
use super::function_tables::FunctionCallTables;
use super::{LegalizedScalarArgument, LegalizedScalarCall, StructuralAccess, ValueShape};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::{
    address_join_input, aggregate_result_input, byte_owner_input, established_view_input,
    place_declaration, primitive_local_input, reference_input,
};
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    fixed_byte_array_view, fixed_element_array_view, internal_borrow_shape,
};
use semantic_vocabulary::InvocationSite;
use std::borrow::Cow;
use target_vocabulary::{
    StructuralArgumentDerivation as Derivation, TargetStructuralArgument,
    TargetStructuralArgumentSource as Source,
};
use terminal_psi::{StructuralArgument, StructuralParameterDeclaration};

pub(crate) fn validate_borrowed_argument(
    source: &NativeFunction<'_>,
    call: &LegalizedScalarCall,
    site: InvocationSite,
    argument_index: usize,
    structural_argument_index: usize,
    call_tables: &FunctionCallTables,
) -> Option<()> {
    let used = call_tables.use_cut(source, site)?;
    let signature = source.structural.as_ref()?;
    let LegalizedScalarArgument::Structural {
        semantic,
        target,
        indices,
    } = call.arguments.get(argument_index)?
    else {
        return None;
    };
    if semantic.access == StructuralAccess::Owned
        || target.place != semantic.place
        || target.access != semantic.access
        || target.path.as_ref() != semantic.path.as_slice()
        || target.indices.len() != indices.len()
        || target
            .indices
            .iter()
            .zip(indices.iter())
            .any(|(target, index)| !index.matches_target(target))
        || call
            .claim_transfers
            .iter()
            .any(|transfer| transfer.argument_index as usize == structural_argument_index)
        || source
            .parameters
            .len()
            .checked_add(signature.parameters.len())?
            != source.call_plan.parameters.len()
        || source
            .parameters
            .iter()
            .zip(&source.call_plan.parameters)
            .any(|(parameter, placement)| {
                ValueShape::for_internal_scalar(parameter.scalar_type) != Some(placement.shape)
                    || parameter.placement != *placement
            })
        || source
            .attachment
            .is_some_and(|attachment| source.geometry().declaration(attachment).is_err())
        || (!signature.parameters.is_empty() && !place_declaration::active_graph_accepted(source))
    {
        return None;
    }
    let types = source.geometry();
    let declaration = types.declaration(target.structural_type).ok()?;
    let expected = calling_conventions::terminal_layout::opaque_borrow_transport(
        &declaration.shape,
        semantic.access,
    )
    .or_else(|| internal_borrow_shape(target.structural_type, types))?;
    if target.shape != expected
        || target.destination != *stored_argument_placement(source, call, argument_index, expected)?
    {
        return None;
    }
    let root = || retained_root(source, site, semantic, target, call_tables);
    let window = match &target.derivation {
        Derivation::Owned => return None,
        Derivation::WholeBorrow => {
            if !semantic.path.is_empty() || !indices.is_empty() || target.source_byte_offset != 0 {
                return None;
            }
            match target.source {
                Source::EstablishedByteView { .. } | Source::EstablishedElementView { .. } => {
                    established_view_input::accepts_at(source, site, target)?;
                }
                Source::EstablishedPrimitiveLocal { .. } => return None,
                Source::Placement(_)
                | Source::BlockParameter { .. }
                | Source::StructuralHome { .. } => {
                    let root = root()?;
                    if terminal_semantics::borrowed_referent_presentation(
                        source.declarations(),
                        root.structural_type,
                        target.structural_type,
                    ) != Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                        && !terminal_semantics::descriptor_reborrow_matches(
                            source.declarations(),
                            root.structural_type,
                            root.access,
                            Some(root.access),
                            target.structural_type,
                            semantic.access,
                        )
                    {
                        return None;
                    }
                }
            }
            None
        }
        Derivation::PrimitiveLocal => {
            let Source::EstablishedPrimitiveLocal { psi_operation } = target.source else {
                return None;
            };
            let (producer, result, _, _) = primitive_local_input::local(source, semantic.place)?;
            if producer != psi_operation
                || target.root_structural_type != result.structural_type
                || target.structural_type != result.structural_type
                || !semantic.path.is_empty()
                || target.source_byte_offset != 0
                || !indices.is_empty()
            {
                return None;
            }
            call_tables.producer_before_cut(source, producer, used)?;
            None
        }
        Derivation::InlineLoan | Derivation::IndirectLoan(_) => {
            reference_input::validate_loan(source, root()?.as_ref(), semantic, target, indices)?;
            None
        }
        Derivation::FixedByteView => {
            let (offset, length) =
                fixed_byte_array_view(root()?.as_ref(), semantic, target.structural_type, types)?;
            Some((offset, length, 1))
        }
        Derivation::FixedElementView => Some(fixed_element_array_view(
            root()?.as_ref(),
            semantic,
            target.structural_type,
            types,
        )?),
        Derivation::ByteOwnerView => {
            byte_owner_input::view_argument_at(source, site, semantic, target, indices)?;
            None
        }
    };
    (target.fixed_array_length == window.map(|(_, length, _)| length)
        && target.element_stride == window.map(|(_, _, stride)| stride)
        && window
            .is_none_or(|(offset, _, _)| indices.is_empty() && target.source_byte_offset == offset)
        && (target.opened_referent.is_none()
            || matches!(target.derivation, Derivation::IndirectLoan(_))))
    .then_some(())
}

fn retained_root<'input>(
    source: &'input NativeFunction<'input>,
    site: InvocationSite,
    semantic: &StructuralArgument,
    target: &TargetStructuralArgument,
    call_tables: &FunctionCallTables,
) -> Option<Cow<'input, StructuralParameterDeclaration>> {
    let signature = source.structural.as_ref()?;
    let root = match &target.source {
        Source::Placement(placement) => {
            let parameter = signature
                .parameters
                .iter()
                .find(|parameter| parameter.semantic.place == semantic.place)?;
            if parameter.target.placement != *placement {
                return None;
            }
            Cow::Borrowed(&parameter.semantic)
        }
        Source::BlockParameter { block, place } => {
            let parameter = source.block(*block)?.structural_parameter(*place)?;
            if *place != semantic.place
                || !place_declaration::declares_block_parameter(
                    signature,
                    *place,
                    *block,
                    parameter.position,
                )
            {
                return None;
            }
            if terminal_semantics::descriptor_parameter_access(parameter, source.declarations())
                .is_some()
            {
                established_view_input::accepts_at(source, site, target)?;
            } else if parameter.access == StructuralAccess::Owned {
                if aggregate_result_input::block_home(source, *place)? != (*block, parameter) {
                    return None;
                }
            } else if address_join_input::join(source, *place)? != (*block, parameter) {
                return None;
            }
            Cow::Borrowed(parameter)
        }
        Source::StructuralHome { psi_operation } => {
            let (producer, result) = aggregate_result_input::home(source, semantic.place)?;
            if *psi_operation != producer {
                return None;
            }
            call_tables.producer_before_cut(
                source,
                producer,
                call_tables.use_cut(source, site)?,
            )?;
            if source
                .geometry()
                .declaration(result.structural_type)
                .ok()?
                .shape
                .is_view_descriptor()
                && (established_view_input::completed_descriptor(source, semantic.place)?.0
                    != producer
                    || !semantic
                        .access
                        .admits_referent(established_view_input::view_access(
                            source,
                            semantic.place,
                        )?))
            {
                return None;
            }
            Cow::Owned(StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                multiplicity: result.multiplicity,
                access: StructuralAccess::Owned,
                qualifications: result.qualifications.clone(),
                projected_qualifications: result.projected_qualifications.clone(),
                additional_input_qualifications: result.additional_input_qualifications.clone(),
            })
        }
        Source::EstablishedElementView { .. } => {
            established_view_input::accepts_view_loan(source, site, target)?;
            Cow::Owned(StructuralParameterDeclaration {
                place: semantic.place,
                position: 0,
                structural_type: established_view_input::element_view_type(source, semantic.place)?,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: established_view_input::view_access(source, semantic.place)?,
                qualifications: terminal_psi::ThinList::new(),
                projected_qualifications: terminal_psi::ThinList::new(),
                additional_input_qualifications: terminal_psi::ThinList::new(),
            })
        }
        Source::EstablishedPrimitiveLocal { .. } | Source::EstablishedByteView { .. } => {
            return None;
        }
    };
    (root.structural_type == target.root_structural_type
        && terminal_psi::structural_access_covers(root.access, semantic.access)
        && (!semantic.path.is_empty()
            || terminal_semantics::descriptor_source_projection_accessible(
                source.declarations(),
                root.structural_type,
                root.multiplicity,
                root.access,
                &semantic.path,
                semantic.access,
            )))
    .then_some(root)
}

/// The caller has checked the full stored plan and scalar placements.
/// Check this argument's geometry, including direct System V slices.
fn stored_argument_placement<'call>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &'call LegalizedScalarCall,
    argument_index: usize,
    shape: ValueShape,
) -> Option<&'call calling_conventions::ValuePlacement> {
    if call.call_plan.uses_direct_only_inputs()
        && !matches!(
            call.target,
            target_vocabulary::AbstractCallTarget::Machine(_)
        )
    {
        return None;
    }
    call.call_plan
        .parameters
        .get(argument_index)
        .filter(|placement| {
            if placement.shape == shape {
                return true;
            }
            let LegalizedScalarArgument::Structural {
                semantic, target, ..
            } = &call.arguments[argument_index]
            else {
                return false;
            };
            call.target.machine().is_some()
                && call.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
                && placement.shape == ValueShape::integer(16, 8)
                && source
                    .geometry()
                    .declaration(target.structural_type)
                    .is_ok_and(|declaration| {
                        calling_conventions::terminal_layout::direct_slice_parameter(
                            &declaration.shape,
                            semantic.access,
                            shape,
                        )
                    })
        })
}

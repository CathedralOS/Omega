// Validates borrowed structural call arguments against their retained source
// geometry, producer ordering, and stored call-plan placements.

use super::{LegalizedScalarArgument, LegalizedScalarCall, StructuralAccess, ValueShape};
use crate::instruction_selection::selection::established_view_input::{
    accepts_at, accepts_view_loan, completed_descriptor, element_view_type, view_access,
};
use crate::instruction_selection::selection::scalar_call_abi::scalar_argument_shape_indexed;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    bounded_byte_field_owner, fixed_byte_array_view, fixed_element_array_view,
    internal_borrow_shape, owned_storage_shape, runtime_borrowed_projection,
    runtime_borrowed_projection_at, stored_value_shape,
};

pub(crate) fn validate_borrowed_argument(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &LegalizedScalarCall,
    site: semantic_vocabulary::InvocationSite,
    argument_index: usize,
    structural_argument_index: usize,
    plan_and_scalars_checked: bool,
    call_tables: &super::function_tables::FunctionCallTables,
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
    // Claim transfers apply only to owned structural arguments; reject any
    // borrowed argument that carries a claim-transfer entry.
    if !call.claim_transfers.is_empty()
        && call
            .claim_transfers
            .iter()
            .any(|transfer| transfer.argument_index as usize == structural_argument_index)
    {
        return None;
    }
    if semantic
        .path
        .iter()
        .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Referent))
        || crate::instruction_selection::selection::reference_input::borrowed_argument(
            source, semantic, target, indices,
        )
        .is_some()
    {
        return validate_reference_argument(
            source,
            call,
            used,
            ReferenceArg {
                argument_index,
                semantic,
                target,
                indices,
            },
            plan_and_scalars_checked,
            call_tables,
        );
    }
    if source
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
    {
        return None;
    }
    let target_declaration = source.geometry().declaration(target.structural_type).ok();
    let is_byte_view_target = target_declaration.is_some_and(|declaration| {
        matches!(
            declaration.shape,
            terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
        )
    });
    let is_element_view_target = target_declaration.is_some_and(|declaration| {
        matches!(
            declaration.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
        )
    });
    let exclusive = matches!(
        semantic.access,
        terminal_psi::exclusive_borrow_pair_pattern!()
    );
    let local = crate::instruction_selection::selection::primitive_local_input::local(
        source,
        semantic.place,
    );
    let aggregate_home = crate::instruction_selection::selection::aggregate_result_input::home(
        source,
        semantic.place,
    );
    let aggregate_block_home =
        crate::instruction_selection::selection::aggregate_result_input::block_home(
            source,
            semantic.place,
        );
    let storage_root = aggregate_home
        .map(|(_, result)| result.structural_type)
        .or_else(|| aggregate_block_home.map(|(_, declaration)| declaration.structural_type))
        .or_else(|| {
            signature
                .parameters
                .iter()
                .find(|parameter| parameter.semantic.place == semantic.place)
                .filter(|parameter| {
                    matches!(
                        parameter.semantic.access,
                        terminal_psi::mutating_access_pair_pattern!()
                    ) || parameter.semantic.access == semantic.access
                })
                .map(|parameter| parameter.semantic.structural_type)
        });
    let storage_loan = storage_root
        .filter(|root| {
            owned_storage_shape(*root, source.geometry()).is_some()
                || source
                    .geometry()
                    .declaration(*root)
                    .ok()
                    .is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            terminal_psi::StructuralTypeShape::Reference { .. }
                        )
                    })
                    && stored_value_shape(*root, source.geometry()).is_some()
        })
        .and_then(|root| {
            let (selected, offset, elements) = runtime_borrowed_projection(
                root,
                &semantic.path,
                semantic.access,
                Some(target.structural_type),
                source.geometry(),
            )?;
            let shape = internal_borrow_shape(selected, source.geometry())?;
            (target.root_structural_type == root
                && matches!(
                    terminal_semantics::borrowed_referent_presentation(
                        source.declarations(),
                        selected,
                        target.structural_type,
                    ),
                    Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                )
                && target.source_byte_offset == offset
                && crate::instruction_selection::structural_inputs::runtime_indices_match(
                    indices, &elements,
                ))
            .then_some(shape)
        });
    let local_loan_eligible = aggregate_home.is_some_and(|(_, result)| {
        matches!(
            semantic.access,
            terminal_psi::reading_borrow_pair_pattern!()
        ) && result.multiplicity != terminal_psi::StructuralMultiplicity::Linear
    });
    let local_loan = (is_byte_view_target || is_element_view_target)
        .then_some(aggregate_home)
        .flatten()
        .filter(|(_, result)| {
            matches!(
                semantic.access,
                terminal_psi::reading_borrow_pair_pattern!()
            ) && result.multiplicity != terminal_psi::StructuralMultiplicity::Linear
        })
        .map(|(_, result)| terminal_psi::StructuralParameterDeclaration {
            place: result.place,
            position: 0,
            structural_type: result.structural_type,
            multiplicity: result.multiplicity,
            access: StructuralAccess::Owned,
            qualifications: result.qualifications.clone(),
            projected_qualifications: result.projected_qualifications.clone(),
            additional_input_qualifications: result.additional_input_qualifications.clone(),
        });
    let address_join =
        crate::instruction_selection::selection::address_join_input::join(source, semantic.place);
    let view_root = if is_byte_view_target || is_element_view_target {
        signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == semantic.place)
            .map(|parameter| &parameter.semantic)
            .or(local_loan.as_ref())
            .or(aggregate_block_home.map(|(_, declaration)| declaration))
            .or(address_join.map(|(_, joined)| joined))
            .or_else(|| {
                source
                    .structural_parameters_for_place(semantic.place)
                    .filter_map(|(block, parameter)| block.map(|_| parameter))
                    .find(|parameter| {
                        source
                            .geometry()
                            .declaration(parameter.structural_type)
                            .ok()
                            .is_some_and(|declaration| {
                                matches!(
                                    declaration.shape,
                                    terminal_psi::StructuralTypeShape::ByteSequence(
                                        terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                                    )
                                )
                            })
                    })
            })
    } else {
        None
    };
    let byte_view = if is_byte_view_target {
        view_root.and_then(|root| {
            fixed_byte_array_view(root, semantic, target.structural_type, source.geometry())
        })
    } else {
        None
    };
    let byte_field = if is_byte_view_target {
        crate::instruction_selection::selection::byte_owner_input::view_argument_at(
            source, site, semantic, target, indices,
        )
    } else {
        None
    };
    let byte_owner = if is_byte_view_target {
        signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == semantic.place)
            .and_then(|parameter| {
                bounded_byte_field_owner(
                    &parameter.semantic,
                    semantic,
                    target.structural_type,
                    source.geometry(),
                )
            })
    } else {
        None
    };
    let element_view = if is_element_view_target {
        view_root.and_then(|root| {
            fixed_element_array_view(root, semantic, target.structural_type, source.geometry())
        })
    } else {
        None
    };
    let established_view_loan = element_view_type(source, semantic.place)
        .or_else(|| {
            if !semantic.path.is_empty() {
                return None;
            }
            view_access(source, semantic.place)?;
            crate::instruction_selection::selection::established_view_input::view_type(
                source,
                semantic.place,
            )
        })
        .and_then(|view_type| {
            let formal = source
                .structural_parameters_for_place(semantic.place)
                .next()
                .map(|(_, parameter)| parameter);
            let (selected, offset, elements) = runtime_borrowed_projection_at(
                view_type,
                formal,
                &semantic.path,
                semantic.access,
                Some(target.structural_type),
                source.geometry(),
            )?;
            if target.root_structural_type != view_type
                || !terminal_semantics::borrowed_referent_matches(
                    source.declarations(),
                    selected,
                    target.structural_type,
                )
                || target.source_byte_offset != offset
                || target.fixed_array_length.is_some()
                || target.element_stride.is_some()
                || !crate::instruction_selection::structural_inputs::runtime_indices_match(
                    indices, &elements,
                )
            {
                return None;
            }
            let shape = internal_borrow_shape(selected, source.geometry())?;
            Some(shape)
        });
    let window = byte_view
        .map(|(offset, _)| offset)
        .or(element_view.map(|(offset, _, _)| offset));
    let projected_loan = projected_loan_shape(source, semantic, target, indices);
    let destination_shape = projected_loan
        .or_else(|| internal_borrow_shape(target.structural_type, source.geometry()))?;
    let block_forward = semantic.path.is_empty()
        && terminal_semantics::borrowed_referent_presentation(
            source.declarations(),
            target.root_structural_type,
            target.structural_type,
        ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
        && target.source_byte_offset == 0
        && indices.is_empty()
        && matches!(
            target.source,
            target_vocabulary::TargetStructuralArgumentSource::BlockParameter { .. }
        );
    let shape = if byte_field.is_some() {
        destination_shape
    } else if let Some((_, joined)) = address_join {
        if !semantic.access.admits_referent(joined.access) {
            return None;
        }
        if let Some(offset) = window {
            if target.root_structural_type != joined.structural_type
                || target.source_byte_offset != offset
                || !indices.is_empty()
            {
                return None;
            }
            destination_shape
        } else {
            let (selected, offset, elements) = runtime_borrowed_projection(
                joined.structural_type,
                &semantic.path,
                semantic.access,
                Some(target.structural_type),
                source.geometry(),
            )?;
            if target.root_structural_type != joined.structural_type
                || !terminal_semantics::borrowed_referent_matches(
                    source.declarations(),
                    selected,
                    target.structural_type,
                )
                || target.source_byte_offset != offset
                || !crate::instruction_selection::structural_inputs::runtime_indices_match(
                    indices, &elements,
                )
            {
                return None;
            }
            internal_borrow_shape(selected, source.geometry())?
        }
    } else if let Some(shape) = storage_loan {
        shape
    } else if block_forward
        && aggregate_block_home.is_none_or(|(_, declaration)| {
            terminal_semantics::descriptor_parameter_access(declaration, source.declarations())
                .is_some()
        })
    {
        destination_shape
    } else if let Some((offset, _)) = byte_view {
        if offset != target.source_byte_offset {
            return None;
        }
        destination_shape
    } else if let Some((offset, capacity)) = byte_owner {
        if offset != target.source_byte_offset {
            return None;
        }
        ValueShape::borrowed_reference(u32::try_from(capacity.checked_add(8)?).ok()?, 8)
    } else if let Some((offset, _)) = byte_field {
        if offset != target.source_byte_offset {
            return None;
        }
        destination_shape
    } else if let Some((offset, _, _)) = element_view {
        if offset != target.source_byte_offset {
            return None;
        }
        destination_shape
    } else if let Some(shape) = established_view_loan {
        shape
    } else if let Some((_, result, _, _)) = local {
        if target.structural_type != result.structural_type
            || target.root_structural_type != result.structural_type
            || !semantic.path.is_empty()
            || target.source_byte_offset != 0
        {
            return None;
        }
        internal_borrow_shape(result.structural_type, source.geometry())?
    } else if let Some(shape) = projected_loan {
        shape
    } else if exclusive
        || target_declaration.is_some_and(|declaration| {
            matches!(
                declaration.shape,
                terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            )
        })
    {
        return None;
    } else {
        destination_shape
    };
    let stored = stored_argument_placement(
        source,
        call,
        argument_index,
        shape,
        plan_and_scalars_checked,
        call_tables,
    )?;
    // When no indirect/projected/view home matched, only a whole, zero-offset
    // shared borrow of the exact root type is legal; everything else fails closed.
    let no_indirect_home = !exclusive
        && !block_forward
        && address_join.is_none()
        && storage_loan.is_none()
        && byte_view.is_none()
        && byte_field.is_none()
        && byte_owner.is_none()
        && element_view.is_none()
        && established_view_loan.is_none()
        && projected_loan.is_none();
    if source
        .attachment
        .is_some_and(|attachment| source.geometry().declaration(attachment).is_err())
        || (!signature.parameters.is_empty()
            && !crate::instruction_selection::selection::place_declaration::active_graph_accepted(
                source,
            ))
        || (no_indirect_home
            && (semantic.access != StructuralAccess::SharedBorrow || !semantic.path.is_empty()))
        || target.place != semantic.place
        || target.access != semantic.access
        || target.path != semantic.path
        || (no_indirect_home && target.root_structural_type != target.structural_type)
        || target.shape != shape
        || (no_indirect_home && target.source_byte_offset != 0)
        || target.fixed_array_length
            != byte_view
                .map(|(_, length)| length)
                .or(element_view.map(|(_, length, _)| length))
        || target.element_stride
            != byte_view
                .map(|_| 1)
                .or(element_view.map(|(_, _, stride)| stride))
        || target.destination != *stored
    {
        return None;
    }
    match &target.source {
        _ if byte_field.is_some() => {}
        target_vocabulary::TargetStructuralArgumentSource::StructuralHome { psi_operation } => {
            let (producer, _) = aggregate_home?;
            let home_view = local_loan_eligible && (byte_view.is_some() || element_view.is_some());
            let descriptor_home = established_view_loan.is_some()
                && view_access(source, semantic.place).is_some_and(|access| {
                    access == semantic.access
                        || access == StructuralAccess::MutableBorrow
                            && semantic.access == StructuralAccess::SharedBorrow
                })
                && completed_descriptor(source, semantic.place)
                    .is_some_and(|(actual, _)| actual == producer);
            if (storage_loan.is_none() && !home_view && !descriptor_home)
                || *psi_operation != producer
                || call_tables
                    .producer_before_cut(source, producer, used)
                    .is_none()
            {
                return None;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::EstablishedPrimitiveLocal {
            psi_operation,
        } => {
            let (producer, _, _, _) = local?;
            if *psi_operation != producer
                || call_tables
                    .producer_before_cut(source, producer, used)
                    .is_none()
            {
                return None;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::Placement(placement) => {
            let parameter = signature
                .parameters
                .iter()
                .find(|parameter| parameter.semantic.place == semantic.place)?;
            if target.root_structural_type != parameter.semantic.structural_type
                || *placement != parameter.target.placement
            {
                return None;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::BlockParameter { block, place }
            if address_join.is_some() =>
        {
            let (owner, joined) = address_join?;
            if *block != owner || *place != joined.place {
                return None;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::BlockParameter { block, place }
            if aggregate_block_home.is_some()
                && (storage_loan.is_some() || byte_view.is_some() || element_view.is_some()) =>
        {
            let (owner, declaration) = aggregate_block_home?;
            if *block != owner || *place != declaration.place {
                return None;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView { .. }
            if established_view_loan.is_some() =>
        {
            if semantic.path.is_empty() {
                accepts_at(source, site, target)?;
            } else {
                accepts_view_loan(source, site, target)?;
            }
        }
        target_vocabulary::TargetStructuralArgumentSource::EstablishedByteView { .. }
        | target_vocabulary::TargetStructuralArgumentSource::EstablishedElementView { .. }
        | target_vocabulary::TargetStructuralArgumentSource::BlockParameter { .. } => {
            accepts_at(source, site, target)?;
        }
    }
    Some(())
}

#[derive(Clone, Copy)]
struct ReferenceArg<'a> {
    argument_index: usize,
    semantic: &'a terminal_psi::StructuralArgument,
    target: &'a target_vocabulary::TargetStructuralArgument,
    indices: &'a [legalized_operations::LegalizedRuntimeIndexOperand],
}

fn validate_reference_argument(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &LegalizedScalarCall,
    used: (semantic_vocabulary::BlockId, usize),
    arg: ReferenceArg<'_>,
    plan_and_scalars_checked: bool,
    call_tables: &super::function_tables::FunctionCallTables,
) -> Option<()> {
    let ReferenceArg {
        argument_index,
        semantic,
        target,
        indices,
    } = arg;
    if let target_vocabulary::TargetStructuralArgumentSource::StructuralHome { psi_operation } =
        target.source
    {
        call_tables.producer_before_cut(source, psi_operation, used)?;
    }
    crate::instruction_selection::selection::reference_input::borrowed_argument(
        source, semantic, target, indices,
    )?;
    let shape = target.shape;
    let stored = stored_argument_placement(
        source,
        call,
        argument_index,
        shape,
        plan_and_scalars_checked,
        call_tables,
    )?;
    (target.destination == *stored).then_some(())
}

fn projected_loan_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Option<ValueShape> {
    let signature = source.structural.as_ref()?;
    let root = crate::instruction_selection::selection::arrival_parameter_input::parameter(
        source,
        semantic.place,
    )?;
    if !semantic.access.admits_referent(root.access) {
        return None;
    }
    if semantic.path.is_empty()
        && (root.structural_type == target.structural_type
            || terminal_semantics::descriptor_reborrow_matches(
                source.declarations(),
                root.structural_type,
                root.access,
                Some(root.access),
                target.structural_type,
                semantic.access,
            ))
        && let target_vocabulary::TargetStructuralArgumentSource::Placement(placement) =
            &target.source
    {
        let incoming = signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == semantic.place)?;
        // Forwarding a whole borrow preserves the caller's ABI placement.
        // A typed slice can have a known pointer and count without inline capacity.
        let shape = crate::instruction_selection::structural_inputs::parameter_shape(
            root,
            source.geometry(),
        )?;
        return (indices.is_empty()
            && target.indices.is_empty()
            && target.source_byte_offset == 0
            && root == &incoming.semantic
            && root.structural_type == target.root_structural_type
            && incoming.target.shape == shape
            && *placement == incoming.target.placement)
            .then_some(shape);
    }
    let declaration = source.geometry().declaration(root.structural_type).ok()?;
    if calling_conventions::terminal_layout::opaque_borrow_transport(
        &declaration.shape,
        semantic.access,
    )
    .is_some()
    {
        return None;
    }
    let (referent, offset, elements) = runtime_borrowed_projection(
        root.structural_type,
        &semantic.path,
        semantic.access,
        Some(target.structural_type),
        source.geometry(),
    )?;
    let shape = internal_borrow_shape(referent, source.geometry())?;
    (target.root_structural_type == root.structural_type
        && target.structural_type == referent
        && target.source_byte_offset == offset
        && crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices, &elements,
        ))
    .then_some(shape)
}

/// The stored call plan's placement for this argument, after checking
/// that every argument is the placement the plan gives it, that each
/// scalar argument's placement has its value's shape, and that this
/// argument's placement has the shape its source geometry requires.
/// Legalization stored the plan; selection does not compute it again.
fn stored_argument_placement<'call>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &'call LegalizedScalarCall,
    argument_index: usize,
    shape: ValueShape,
    plan_and_scalars_checked: bool,
    call_tables: &super::function_tables::FunctionCallTables,
) -> Option<&'call calling_conventions::ValuePlacement> {
    if !plan_and_scalars_checked {
        call.stored_plan_placements(source.call_plan.policy)?;
        for argument in &call.arguments {
            if let LegalizedScalarArgument::Scalar {
                source: value,
                placement,
            } = argument
                && scalar_argument_shape_indexed(call_tables, *value) != Some(placement.shape)
            {
                return None;
            }
        }
    }
    if call.call_plan.uses_direct_only_inputs()
        && !matches!(call.target, target_vocabulary::NativeCallTarget::Machine(_))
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

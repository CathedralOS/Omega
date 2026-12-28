// Lower internal-call structural arguments—including owned homes, established byte views, projected sub-slices, and fixed-array view loans—against callee ABI placements.

use super::super::scalar::byte_views::{block_source, is_immutable_byte_carrier_parameter};
use super::super::structural_layout::{
    checked_align_up_u32, resolve_structural_projection_path, structural_shape,
};
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::PendingInstructions;
use crate::target_lowering::control_flow::scalar_sources::{ScalarSources, runtime_indices};
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use calling_conventions::{ValuePlacement, ValueShape};
use semantic_vocabulary::{MachineId, OperationId, PlaceId, StructuralTypeId};
use target_operations::StructuralArgumentDerivation as Derivation;
use target_operations::{
    TargetStructuralArgument, TargetStructuralArgumentSource, TargetStructuralHomeRequirement,
    TargetStructuralParameter,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralTypeShape};

fn argument_type_mismatch(callee: MachineId, place: PlaceId) -> LoweringError {
    LoweringError::StructuralCallArgumentTypeMismatch { callee, place }
}

pub(crate) fn lower_structural_argument(
    argument: &terminal_psi::StructuralArgument,
    callee_parameter: &terminal_psi::StructuralParameterDeclaration,
    callee_has_qualifications: bool,
    callee_has_projected_qualifications: bool,
    shape: ValueShape,
    destination: &ValuePlacement,
    callee: MachineId,
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    local_homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
    established_views: &DenseIdMap<PlaceId, (OperationId, StructuralTypeId)>,
    operations: &PendingInstructions,
    scalar_sources: &ScalarSources<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    let owner_home = owned_owner_home(
        argument,
        callee_parameter,
        function,
        local_homes,
        structural_types,
    );
    if let Some(producer) = owner_home {
        let home = local_homes.get(&argument.place).ok_or(
            LoweringError::UnknownStructuralArgumentPlace {
                machine: function.machine,
                place: argument.place,
            },
        )?;
        let owner = home.shape;
        if shape
            != crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                crate::target_lowering::structural_signature::ParameterLane::Internal,
                callee_parameter.structural_type,
                owner,
                argument.access,
                structural_types,
            )
        {
            return Err(argument_type_mismatch(callee, argument.place));
        }
        return Ok(TargetStructuralArgument {
            derivation: Derivation::WholeBorrow,
            opened_referent: None,
            place: argument.place,
            access: argument.access,
            path: Vec::new().into(),
            root_structural_type: callee_parameter.structural_type,
            structural_type: callee_parameter.structural_type,
            shape,
            source_byte_offset: 0,
            fixed_array_length: None,
            element_stride: None,
            indices: Vec::new().into(),
            source: TargetStructuralArgumentSource::StructuralHome {
                psi_operation: producer,
            },
            destination: destination.clone(),
        });
    }
    if let Some((source, structural_type)) = established_views
        .get(&argument.place)
        .map(|(producer, structural_type)| {
            (
                target_operations::TargetStructuralArgumentSource::EstablishedByteView {
                    psi_operation: *producer,
                },
                *structural_type,
            )
        })
        .or_else(|| block_source(function, argument.place, structural_types))
    {
        if !argument.path.is_empty()
            || argument.access != StructuralAccess::SharedBorrow
            || !is_immutable_byte_carrier_parameter(callee_parameter, structural_types)
            || structural_type != callee_parameter.structural_type
            || shape != ValueShape::borrowed_reference(16, 8)
        {
            return Err(argument_type_mismatch(callee, argument.place));
        }
        return Ok(TargetStructuralArgument {
            derivation: Derivation::WholeBorrow,
            opened_referent: None,
            place: argument.place,
            access: argument.access,
            path: Vec::new().into(),
            root_structural_type: structural_type,
            structural_type,
            shape,
            source_byte_offset: 0,
            fixed_array_length: None,
            element_stride: None,
            indices: Vec::new().into(),
            source,
            destination: destination.clone(),
        });
    }
    let result_source = super::projected_result::source(operations, argument.place);
    let (source_structural_type, source_shape, source_placement) =
        if let Some(source) = parameters_by_place.get(&argument.place).copied() {
            (source.structural_type, source.shape, &source.placement)
        } else if let Some((home, placement)) = result_source {
            (home.structural_type(), home.layout.shape(), placement)
        } else if let Some(home) = local_homes.get(&argument.place) {
            let home_req = home.to_requirement(structural_types)?;
            return local_array_loan(
                argument,
                callee_parameter,
                shape,
                destination,
                callee,
                &home_req,
                structural_types,
            )?
            .ok_or(LoweringError::UnknownStructuralArgumentPlace {
                machine: function.machine,
                place: argument.place,
            });
        } else {
            return Err(LoweringError::UnknownStructuralArgumentPlace {
                machine: function.machine,
                place: argument.place,
            });
        };
    if let Some(root) = function.structural_parameter(argument.place)
        && let Some(loan) = fixed_array_view_argument(
            argument,
            callee_parameter,
            shape,
            destination,
            callee,
            root,
            source_shape.byte_size,
            source_placement.clone().into(),
            structural_types,
        )?
    {
        return Ok(loan);
    }
    let (selected, selected_shape, source_byte_offset, indices) = if argument.path.is_empty()
        && let Some(parameter) = function.structural_parameter(argument.place)
    {
        if parameter.structural_type != source_structural_type {
            return Err(argument_type_mismatch(callee, argument.place));
        }
        (
            super::super::structural_layout::ProjectedStorage::Declaration(source_structural_type),
            super::super::structural_layout::parameter_storage_shape(parameter, structural_types)?,
            0,
            Vec::new(),
        )
    } else {
        super::super::structural_layout::runtime_storage_projection(
            source_structural_type,
            &argument.path,
            structural_types,
        )?
    };
    let indices = runtime_indices(indices, function, scalar_sources, structural_types)?;
    let mut byte_field_capacity = None;
    let (projected_type, projected_shape) = match selected {
        super::super::structural_layout::ProjectedStorage::Field(field)
            if field.field_type.byte_sequence_carrier().is_some() =>
        {
            match field.field_type.byte_sequence_carrier() {
                Some(terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity }) => {
                    byte_field_capacity = Some(capacity);
                }
                Some(terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }) if callee_parameter.access == StructuralAccess::SharedBorrow
                    && structural_types
                        .get(callee_parameter.structural_type)
                        .is_some_and(|row| row.shape.is_shared_readable_byte_view()) => {}
                _ => return Err(argument_type_mismatch(callee, argument.place)),
            }
            (
                callee_parameter.structural_type,
                structural_shape(callee_parameter.structural_type, structural_types)?,
            )
        }
        selected @ super::super::structural_layout::ProjectedStorage::Declaration(_)
        | selected @ super::super::structural_layout::ProjectedStorage::Field(_) => (
            selected.declaration(
                source_structural_type,
                None,
                structural_types,
                terminal_psi::StructuralFieldType::canonical_leaf_type,
            )?,
            selected_shape,
        ),
    };
    let projected_argument = move |derivation| TargetStructuralArgument {
        derivation,
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type: source_structural_type,
        structural_type: callee_parameter.structural_type,
        shape,
        source_byte_offset,
        fixed_array_length: None,
        element_stride: None,
        indices: indices.into(),
        source: source_placement.clone().into(),
        destination: destination.clone(),
    };
    if let Some(capacity) = byte_field_capacity {
        let source_is_subloan = parameters_by_place
            .get(&argument.place)
            .is_some_and(|source| {
                source.multiplicity == StructuralMultiplicity::Unrestricted
                    && source.projected_qualifications.is_empty()
                    && match argument.access {
                        StructuralAccess::SharedBorrow => {
                            matches!(source.access, terminal_psi::reading_borrow_pair_pattern!())
                        }
                        StructuralAccess::MutableBorrow => {
                            source.access == StructuralAccess::MutableBorrow
                        }
                        StructuralAccess::WriteOnlyBorrow => matches!(
                            source.access,
                            terminal_psi::exclusive_borrow_pair_pattern!()
                        ),
                        _ => false,
                    }
            });
        let presented_is_byte_view = matches!(
            structural_types
                .get(callee_parameter.structural_type)
                .map(|declaration| &declaration.shape),
            Some(StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            ))
        );
        let presented_is_owner = structural_types
            .get(callee_parameter.structural_type)
            .is_some_and(|declaration| {
                declaration.shape
                    == StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                    )
            });
        let expected_shape = if presented_is_owner {
            crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                crate::target_lowering::structural_signature::ParameterLane::Internal,
                callee_parameter.structural_type,
                projected_shape,
                callee_parameter.access,
                structural_types,
            )
        } else {
            ValueShape::borrowed_reference(16, 8)
        };
        if !(presented_is_byte_view || presented_is_owner)
            || argument.access != callee_parameter.access
            || !matches!(
                argument.access,
                StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            )
            || callee_parameter.multiplicity != StructuralMultiplicity::Unrestricted
            || (!presented_is_owner && callee_has_qualifications)
            || callee_has_projected_qualifications
            || !source_is_subloan
            || (!presented_is_owner && argument.access == StructuralAccess::WriteOnlyBorrow)
            || shape != expected_shape
            || u64::from(source_byte_offset)
                .checked_add(8)
                .and_then(|end| end.checked_add(capacity))
                .is_none_or(|end| end > u64::from(source_shape.byte_size))
        {
            return Err(argument_type_mismatch(callee, argument.place));
        }
        return Ok(projected_argument(if presented_is_owner {
            Derivation::InlineLoan
        } else {
            Derivation::ByteOwnerView
        }));
    }
    let projected_parameter_shape =
        crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
            crate::target_lowering::structural_signature::ParameterLane::Internal,
            projected_type,
            projected_shape,
            callee_parameter.access,
            structural_types,
        );
    let unchanged_presentation = if argument.access == StructuralAccess::Owned {
        projected_type == callee_parameter.structural_type
    } else {
        matches!(
            terminal_semantics::borrowed_referent_presentation(
                structural_types.declarations(),
                projected_type,
                callee_parameter.structural_type
            ),
            Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
        )
    };
    if !unchanged_presentation
        || argument.access != callee_parameter.access
        || projected_parameter_shape != shape
        || projected_shape
            .byte_size
            .checked_add(source_byte_offset)
            .is_none_or(|end| end > source_shape.byte_size)
    {
        return Err(argument_type_mismatch(callee, argument.place));
    }
    Ok(projected_argument(
        if argument.access == StructuralAccess::Owned || argument.path.is_empty() {
            Derivation::whole(argument.access)
        } else {
            Derivation::InlineLoan
        },
    ))
}

fn owned_owner_home(
    argument: &terminal_psi::StructuralArgument,
    callee_parameter: &terminal_psi::StructuralParameterDeclaration,
    function: &optimization_unit::PsiOptimizationFunction,
    local_homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
    structural_types: &StructuralTypeLookup<'_>,
) -> Option<OperationId> {
    if !argument.path.is_empty()
        || argument.access != callee_parameter.access
        || !super::super::scalar::byte_views::is_owner_loan(callee_parameter, structural_types)
    {
        return None;
    }
    let (producer, result) = local_homes.get(&argument.place)?.operation_result()?;
    (result.place == argument.place
        && result.structural_type == callee_parameter.structural_type
        && result.multiplicity == StructuralMultiplicity::Unrestricted
        && result.projected_qualifications.is_empty()
        && result.qualification_establishments.is_empty()
        && result.claims.is_empty()
        && function.operations().any(|operation| {
            matches!(operation,
            abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation, result, ..
            } if *psi_operation == producer && result.place == argument.place)
        }))
    .then_some(producer)
}

pub(crate) fn local_array_loan(
    argument: &terminal_psi::StructuralArgument,
    callee_parameter: &terminal_psi::StructuralParameterDeclaration,
    shape: ValueShape,
    destination: &ValuePlacement,
    callee: MachineId,
    home: &TargetStructuralHomeRequirement,
    structural_types: &StructuralTypeLookup<'_>,
) -> Result<Option<TargetStructuralArgument>, LoweringError> {
    let Some((producer, result)) = home.operation_result() else {
        return Ok(None);
    };
    if result.place != argument.place
        || !matches!(
            argument.access,
            terminal_psi::reading_borrow_pair_pattern!()
        )
        || result.multiplicity == StructuralMultiplicity::Linear
        || !result.claims.is_empty()
    {
        return Ok(None);
    }
    let presented = terminal_psi::StructuralParameterDeclaration {
        place: result.place,
        position: callee_parameter.position,
        structural_type: result.structural_type,
        multiplicity: result.multiplicity,
        access: StructuralAccess::Owned,
        qualifications: result.qualifications.clone(),
        projected_qualifications: result.projected_qualifications.clone(),
        additional_input_qualifications: result.additional_input_qualifications.clone(),
    };
    fixed_array_view_argument(
        argument,
        callee_parameter,
        shape,
        destination,
        callee,
        &presented,
        home.layout.shape().byte_size,
        TargetStructuralArgumentSource::StructuralHome {
            psi_operation: producer,
        },
        structural_types,
    )
}

pub(crate) fn fixed_array_view_argument(
    argument: &terminal_psi::StructuralArgument,
    callee_parameter: &terminal_psi::StructuralParameterDeclaration,
    shape: ValueShape,
    destination: &ValuePlacement,
    callee: MachineId,
    root: &terminal_psi::StructuralParameterDeclaration,
    root_byte_size: u32,
    source: TargetStructuralArgumentSource,
    structural_types: &StructuralTypeLookup<'_>,
) -> Result<Option<TargetStructuralArgument>, LoweringError> {
    let mismatch = || LoweringError::StructuralCallArgumentTypeMismatch {
        callee,
        place: argument.place,
    };
    if argument.path.is_empty()
        && root.structural_type == callee_parameter.structural_type
        && structural_types
            .get(root.structural_type)
            .is_some_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
    {
        return Ok(None);
    }
    let too_large = || LoweringError::StructuralTypeTooLarge(root.structural_type);
    let (source_byte_offset, length, stride, backing_end, derivation) = if let Some(window) =
        terminal_semantics::fixed_byte_array_window(
            structural_types.declarations(),
            root,
            argument,
            callee_parameter,
        ) {
        let backing_offset = if window.backing_path.is_empty() {
            0
        } else {
            resolve_structural_projection_path(
                root.structural_type,
                window.backing_path,
                structural_types,
            )?
            .2
        };
        let offset = u64::from(backing_offset)
            .checked_add(window.offset)
            .and_then(|offset| u32::try_from(offset).ok())
            .ok_or_else(too_large)?;
        let stored_extent = if argument.path.is_empty()
            && matches!(
                structural_types
                    .get(root.structural_type)
                    .map(|row| &row.shape),
                Some(StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                ))
            ) {
            8
        } else {
            window.backing_length
        };
        let end = u64::from(backing_offset).checked_add(stored_extent);
        (offset, window.length, 1, end, Derivation::FixedByteView)
    } else if let Some(length) = terminal_semantics::fixed_element_array_extent(
        structural_types.declarations(),
        root,
        argument,
        callee_parameter,
    ) {
        let (array_type, backing_offset) = if argument.path.is_empty() {
            (root.structural_type, 0)
        } else {
            let (array_type, _, backing_offset) = resolve_structural_projection_path(
                root.structural_type,
                &argument.path,
                structural_types,
            )?;
            (array_type, backing_offset)
        };
        let Some(StructuralTypeShape::FixedArray { element, .. }) = structural_types
            .get(array_type)
            .map(|declaration| &declaration.shape)
        else {
            return Err(mismatch());
        };
        let element_shape = structural_shape(*element, structural_types)?;
        let stride =
            checked_align_up_u32(element_shape.byte_size, u32::from(element_shape.alignment))
                .ok_or_else(too_large)?;
        let end = u64::from(stride)
            .checked_mul(length)
            .and_then(|extent| u64::from(backing_offset).checked_add(extent));
        (
            backing_offset,
            length,
            stride,
            end,
            Derivation::FixedElementView,
        )
    } else {
        return Ok(None);
    };
    let carrier = structural_shape(callee_parameter.structural_type, structural_types)?;
    if shape != ValueShape::borrowed_reference(carrier.byte_size, carrier.alignment)
        || backing_end.is_none_or(|end| end > u64::from(root_byte_size))
    {
        return Err(mismatch());
    }
    let unchanged = argument.path.is_empty()
        && terminal_semantics::borrowed_referent_presentation(
            structural_types.declarations(),
            root.structural_type,
            callee_parameter.structural_type,
        ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged);
    Ok(Some(TargetStructuralArgument {
        derivation: if unchanged {
            Derivation::WholeBorrow
        } else {
            derivation
        },
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type: root.structural_type,
        structural_type: callee_parameter.structural_type,
        shape,
        source_byte_offset,
        fixed_array_length: (!unchanged).then_some(length),
        element_stride: (!unchanged).then_some(stride),
        indices: Vec::new().into(),
        source,
        destination: destination.clone(),
    }))
}

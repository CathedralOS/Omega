// Lowers a shared borrow of a bounded owned byte sequence (or a field
// projecting to one) into a 16-byte borrowed byte-view call argument.

use super::LiveDefinitions;
use crate::target_lowering::LoweringError;
use crate::target_lowering::function_signature::PreparedFunctionSignature;
use crate::target_lowering::structural_layout::reference_projection_regions;
use crate::target_lowering::structural_layout::runtime_storage_projection;
use crate::target_lowering::structural_layout::structural_shape;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractFunction;
use calling_conventions::ValueShape;
use target_operations::{
    TargetStructuralArgument, TargetStructuralArgumentSource, TargetStructuralHomeOrigin,
    TargetStructuralParameter,
};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralTypeShape,
};

pub(crate) fn shared_owner_view(
    argument: &StructuralArgument,
    declaration: &StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &AbstractFunction,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
) -> Result<Option<TargetStructuralArgument>, LoweringError> {
    if argument.access != StructuralAccess::SharedBorrow
        || argument.path.iter().any(|segment| {
            matches!(
                segment,
                terminal_psi::StructuralPathSegment::Referent
                    | terminal_psi::StructuralPathSegment::FixedRange { .. }
            )
        })
        || declaration.access != StructuralAccess::SharedBorrow
        || !types
            .get(declaration.structural_type)
            .is_some_and(|declared| declared.shape.is_shared_readable_byte_view())
    {
        return Ok(None);
    }
    let home = live.structural_homes.get(&argument.place);
    enum ResolvedSource<'a> {
        Parameter(&'a calling_conventions::ValuePlacement),
        Owned(TargetStructuralArgumentSource),
    }
    let (root_type, access, multiplicity, projected, source) = if let Some(home) = home {
        let source = match &home.origin {
            TargetStructuralHomeOrigin::OperationResult { operation, .. } => {
                TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: *operation,
                }
            }
            TargetStructuralHomeOrigin::BlockParameter { block, declaration } => {
                TargetStructuralArgumentSource::BlockParameter {
                    block: *block,
                    place: declaration.place,
                }
            }
        };
        (
            home.structural_type(),
            home.access(),
            home.multiplicity(),
            home.projected_qualifications(),
            ResolvedSource::Owned(source),
        )
    } else if let Some(arrival) = function.arrival_parameter(argument.place) {
        let source = if let Some(parameter) = prepared.parameter(argument.place) {
            ResolvedSource::Parameter(&parameter.placement)
        } else if live.address_joins.contains(argument.place) {
            let block = function
                .blocks
                .iter()
                .find(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .any(|parameter| parameter == arrival)
                })
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            ResolvedSource::Owned(TargetStructuralArgumentSource::BlockParameter {
                block: block.block,
                place: arrival.place,
            })
        } else {
            return Ok(None);
        };
        (
            arrival.structural_type,
            arrival.access,
            arrival.multiplicity,
            arrival.projected_qualifications.as_slice(),
            source,
        )
    } else {
        return Ok(None);
    };
    if !reference_projection_regions(root_type, &argument.path, types)
        .ok_or(LoweringError::UnsupportedStructuralReference(root_type))?
        .pointer_slots
        .is_empty()
    {
        return Ok(None);
    }
    let (selected, _, offset, runs) = runtime_storage_projection(root_type, &argument.path, types)?;
    let Some(selected_shape) = selected.shape(types) else {
        return Ok(None);
    };
    let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
        *selected_shape
    else {
        return Ok(None);
    };
    if home.is_some_and(|home| {
        home.has_claims()
            || home
                .operation_result()
                .is_some_and(|(_, result)| !result.qualification_establishments.is_empty())
    }) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let root_shape = structural_shape(root_type, types)?;
    if !matches!(
        access,
        StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
    ) || multiplicity != StructuralMultiplicity::Unrestricted
        || !projected.is_empty()
        || declaration.multiplicity != StructuralMultiplicity::Unrestricted
        || !declaration.projected_qualifications.is_empty()
        || destination.shape != ValueShape::borrowed_reference(16, 8)
        || (destination.placement.shape != destination.shape && destination.placement.shape != ValueShape::integer(16, 8))
        // A bounded owned byte sequence stores an 8-byte length prefix before
        // its inline `capacity` bytes; both must fit inside the root storage.
        || u64::from(offset)
            .checked_add(8)
            .and_then(|end| end.checked_add(capacity))
            .is_none_or(|end| end > u64::from(root_shape.byte_size))
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(live),
        types,
    )?;
    let source = match source {
        ResolvedSource::Parameter(placement) => placement.clone().into(),
        ResolvedSource::Owned(source) => source,
    };
    Ok(Some(TargetStructuralArgument {
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone(),
        root_structural_type: root_type,
        structural_type: declaration.structural_type,
        shape: destination.shape,
        source_byte_offset: offset,
        fixed_array_length: None,
        element_stride: None,
        indices,
        source,
        destination: destination.placement.clone(),
    }))
}

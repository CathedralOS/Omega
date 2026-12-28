// Lowers byte-sequence whole stores, field stores, view-descriptor updates,
// and indexed byte writes while enforcing write access and membership
// disjointness.

use super::observations::bounded_owner_storage;
use super::primitive_storage::field_root;
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::{IntegerSign, IntegerType, PlaceId};
use target_operations::TargetUnitOperation;
use terminal_psi::StructuralPathSegment;
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralTypeShape};

pub(crate) fn replace(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.view();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (psi_operation, destination, source, length, obligation, field_destination) =
        match operation {
            AbstractOperation::ByteSequenceStore {
                psi_operation,
                destination,
                source,
                length,
                obligation,
            } => {
                let (structural_type, access, multiplicity) = if let Some(home) =
                    live.structural_homes.get(destination)
                {
                    (home.structural_type(), home.access(), home.multiplicity())
                } else {
                    let parameter = function
                        .arrival_parameter(*destination)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                    if !parameter.projected_qualifications.is_empty() {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    (
                        parameter.structural_type,
                        parameter.access,
                        parameter.multiplicity,
                    )
                };
                if !matches!(
                    access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                ) || multiplicity != StructuralMultiplicity::Unrestricted
                    || !structural_types
                        .get(structural_type)
                        .is_some_and(|declaration| {
                            declaration.shape.is_bounded_owned_byte_sequence()
                        })
                    || function
                        .entry_claim_declarations
                        .iter()
                        .any(|claim| claim.input == *destination)
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                (psi_operation, destination, source, length, obligation, None)
            }
            AbstractOperation::StructuralByteSequenceFieldStore {
                psi_operation,
                destination,
                path,
                field,
                source,
                length,
                obligation,
            } => (
                psi_operation,
                destination,
                source,
                length,
                obligation,
                Some((
                    writable_field(
                        function,
                        structural_types,
                        prepared,
                        live,
                        *destination,
                        path,
                        *field,
                    )?,
                    *field,
                )),
            ),
            _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
        };
    if source == destination
        || !live
            .lengths
            .get(length)
            .is_some_and(|observed| observed.place == *source && observed.path.is_empty())
        || !(function.arrival_parameter(*source).is_some() || live.views.contains_key(source))
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let length_value = *live
        .integers
        .get(length)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if length_value.scalar_type()
        != IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(if let Some((destination, field)) = field_destination {
        TargetUnitOperation::StructuralByteSequenceFieldStore {
            psi_operation: *psi_operation,
            destination,
            field,
            source: *source,
            length: length_value.into_target_source(*length),
            obligation: *obligation,
        }
    } else {
        TargetUnitOperation::ByteSequenceStore {
            psi_operation: *psi_operation,
            destination: *destination,
            source: *source,
            length: length_value.into_target_source(*length),
            obligation: *obligation,
        }
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

fn writable_field(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    destination: PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    field: semantic_vocabulary::StructuralFieldId,
) -> Result<terminal_psi::StructuralArgument, LoweringError> {
    writable_byte_field(
        function,
        structural_types,
        prepared,
        live,
        destination,
        path,
        field,
        true,
        |carrier| {
            matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
            )
        },
    )
}

pub(crate) fn replace_view_descriptor(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.view();
    let AbstractOperation::StructuralByteViewFieldStore {
        psi_operation,
        destination,
        path,
        field,
        source,
        ..
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let shared_view = terminal_psi::ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };
    let destination_argument = match field {
        Some(field) => writable_byte_field(
            function,
            structural_types,
            prepared,
            live,
            *destination,
            path,
            *field,
            false,
            |carrier| carrier == shared_view,
        )?,
        None => {
            let home = live
                .structural_homes
                .get(destination)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            if !path.is_empty()
                || !home.projected_qualifications().is_empty()
                || !matches!(
                    structural_types
                        .get(home.structural_type())
                        .map(|declaration| &declaration.shape),
                    Some(declaration) if declaration.is_shared_readable_byte_view()
                )
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            terminal_psi::StructuralArgument {
                place: *destination,
                access: StructuralAccess::Owned,
                path: terminal_psi::ThinList::new(),
            }
        }
    };
    let source_type = live.structural_observation_type(function, *source);
    if source == destination
        || !source_type.is_some_and(|identity| {
            structural_types
                .get(identity)
                .is_some_and(|declaration| declaration.shape.is_borrowed_byte_view())
        })
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = super::primitive_storage::field_indices(
        function,
        structural_types,
        prepared,
        live,
        &destination_argument,
    )?;
    operations.push(TargetUnitOperation::StructuralByteViewFieldStore {
        psi_operation: *psi_operation,
        destination: destination_argument,
        field: *field,
        source: *source,
        indices: indices.into(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

fn writable_byte_field(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    destination: PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    field: semantic_vocabulary::StructuralFieldId,
    require_disjoint_memberships: bool,
    carrier_admitted: impl Fn(terminal_psi::ByteSequenceCarrier) -> bool,
) -> Result<terminal_psi::StructuralArgument, LoweringError> {
    let reference_destination = super::references::referent_projection(
        function,
        live,
        structural_types,
        destination,
        path,
        StructuralAccess::MutableBorrow,
    );
    let (root_type, access) = if let Some(reference) = &reference_destination {
        (reference.carrier_type, StructuralAccess::MutableBorrow)
    } else {
        field_root(function, structural_types, prepared, live, destination)?
    };
    if !matches!(
        access,
        StructuralAccess::Owned
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let root = destination;
    let (projection_root, projection_path) = reference_destination
        .as_ref()
        .map(|reference| (reference.referent, reference.path.as_slice()))
        .unwrap_or((root_type, path));
    if !terminal_psi::is_structural_scalar_store_path(projection_path)
        || function
            .entry_claim_declarations
            .iter()
            .any(|claim| claim.input == root)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let carrier = if projection_path.is_empty() {
        projection_root
    } else {
        crate::target_lowering::structural_layout::runtime_projection(
            projection_root,
            projection_path,
            structural_types,
        )?
        .0
    };
    let StructuralTypeShape::Record { fields, .. } = &structural_types
        .get(carrier)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
        .shape
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let mut matching = fields.iter().filter(|candidate| candidate.id == field);
    let selected = matching
        .next()
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if matching.next().is_some()
        || selected.relevance.is_erased()
        || !selected
            .field_type
            .byte_sequence_carrier()
            .is_some_and(carrier_admitted)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (whole, projected) = if let Some(parameter) = function.arrival_parameter(root) {
        (
            parameter.qualifications.as_slice(),
            parameter.projected_qualifications.as_slice(),
        )
    } else {
        let home = live
            .structural_homes
            .get(&root)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        (home.qualifications(), home.projected_qualifications())
    };
    if require_disjoint_memberships {
        if !whole.is_empty() {
            return Err(LoweringError::InvalidStructuralValueInput {
                machine: function.machine,
                place: root,
                reason: "byte field write overlaps a standing carrier membership",
            });
        }
        if !projected.is_empty() {
            let mut written = Vec::with_capacity(path.len() + 1);
            written.extend_from_slice(path);
            written.push(StructuralPathSegment::Field(selected.identity));
            if !terminal_semantics::structural_memberships_disjoint_from_write(
                whole, projected, &written,
            ) {
                return Err(LoweringError::InvalidStructuralValueInput {
                    machine: function.machine,
                    place: root,
                    reason: "byte field write overlaps a standing carrier membership",
                });
            }
        }
    }
    Ok(terminal_psi::StructuralArgument {
        place: root,
        access,
        path: (path.to_vec()).into(),
    })
}

pub(crate) fn replace_byte(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.view();
    let AbstractOperation::StructuralByteSequenceFieldByteStore {
        psi_operation,
        destination,
        path,
        field,
        index,
        value,
        length,
        obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let destination_argument = writable_field(
        function,
        structural_types,
        prepared,
        live,
        *destination,
        path,
        *field,
    )?;
    if !live.byte_field_lengths.get(length).is_some_and(
        |(source, measured_path, measured_field)| {
            source == destination
                && terminal_semantics::structural_paths_select_same_location(measured_path, path)
                && measured_field == field
        },
    ) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let index_value = *live
        .integers
        .get(index)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let byte_value = *live
        .integers
        .get(value)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let length_value = *live
        .integers
        .get(length)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    for (scalar_type, bits) in [
        (index_value.scalar_type(), 64),
        (byte_value.scalar_type(), 8),
        (length_value.scalar_type(), 64),
    ] {
        if scalar_type.sign() != IntegerSign::Unsigned
            || scalar_type.bits() != Some(bits)
            || scalar_type.is_address()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    operations.push(TargetUnitOperation::StructuralByteSequenceFieldByteStore {
        psi_operation: *psi_operation,
        destination: destination_argument,
        field: *field,
        index: index_value.into_target_source(*index),
        value: byte_value.into_target_source(*value),
        length: *length,
        obligation: *obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.view();
    let AbstractOperation::ByteSequenceWrite {
        psi_operation,
        destination,
        index,
        value,
        length,
        obligation,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let values =
        super::observations::scalar_values(live, &prepared.scalar_parameters, structural_types)?;
    if !crate::target_lowering::scalar::descriptor_operands::observes_count(
        function,
        &values,
        *length,
        destination,
        true,
    ) || !(live.structural_homes.contains_key(&destination.place)
        || live.views.contains_key(&destination.place)
        || live.block_views.contains(destination.place)
        || function.arrival_parameter(destination.place).is_some()
        || bounded_owner_storage(function, structural_types, live, destination.place))
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (selected, indices) =
        crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
            function,
            structural_types,
            live.element_view_backings(),
            destination,
        )?;
    let Some(terminal_psi::StructuralTypeDeclaration {
        shape: terminal_psi::StructuralTypeShape::ByteSequence(carrier),
        ..
    }) = structural_types.get(selected).copied()
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    // An unspecified carrier access (`None`) is only writable directly at the
    // root place; once we project through a path we require an explicit
    // mutable borrow or owned bounded carrier.
    let writable = matches!(
        destination.access,
        terminal_psi::mutating_access_pair_pattern!()
    ) && match carrier {
        terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(terminal_psi::StructuralAccess::MutableBorrow),
        }
        | terminal_psi::ByteSequenceCarrier::BoundedView {
            access: Some(terminal_psi::StructuralAccess::MutableBorrow),
            ..
        }
        | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => true,
        terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
        | terminal_psi::ByteSequenceCarrier::BoundedView { access: None, .. } => {
            destination.path.is_empty()
        }
        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
        | terminal_psi::ByteSequenceCarrier::BoundedView { .. } => false,
    };
    if !writable {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let index_value = *live
        .integers
        .get(index)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let byte_value = *live
        .integers
        .get(value)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let index_scalar = index_value.scalar_type();
    if index_scalar.sign() != semantic_vocabulary::IntegerSign::Unsigned
        || index_scalar.bits() != Some(64)
        || index_scalar.is_address()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let write_scalar = byte_value.scalar_type();
    if write_scalar.sign() != semantic_vocabulary::IntegerSign::Unsigned
        || !matches!(write_scalar.bits(), Some(8 | 32 | 64))
        || write_scalar.is_address()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::ByteSequenceWrite {
        psi_operation: *psi_operation,
        destination: destination.clone(),
        indices: indices.into(),
        index: index_value.into_target_source(*index),
        value: byte_value.into_target_source(*value),
        length: *length,
        obligation: *obligation,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

// Lowers primitive core memory resident operations (`core/memory/resident.omg`)
// into `CoreResidentStore`, `CoreResidentLoad`, `CoreResidentProject`, or
// zero-instruction retirement (`StackBackingClose`).

use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::references::ReferenceStorage;
use crate::target_lowering::structural_layout::{
    direct_scalar_field_geometry, reference_projection_regions, resolve_structural_projection_path,
    structural_shape,
};
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use language_core::sealed_intrinsics::CoreResidentOperation;
use semantic_vocabulary::{ReferenceOriginExtent, StructuralFieldId, StructuralTypeId, ValueId};
use target_operations::{
    BoundaryExecutionBinding, BoundarySettlementBinding, CompilerBuiltinExecution,
    CoreResidentAddressSource, CoreResidentValueSource, ReferenceRoot, TargetReferenceOrigin,
    TargetReferenceOriginBase, TargetUnitOperation,
};
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeShape,
};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
    resident_op: CoreResidentOperation,
) -> Result<(), LoweringError> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        boundary,
        structural_arguments,
        arguments,
        result,
        ..
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(
            site.function.machine,
        ));
    };
    let invalid = |reason| LoweringError::InvalidAccessLifecycle {
        machine: site.function.machine,
        operation: *psi_operation,
        boundary: *boundary,
        reason,
    };
    if settlement.execution
        != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::CoreResident(
            resident_op,
        ))
    {
        return Err(invalid(
            "core resident operation changed its admitted execution",
        ));
    }

    match resident_op {
        CoreResidentOperation::Initialize | CoreResidentOperation::InitializePinned => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident initialize requires a structural Resident result",
                ));
            };
            let Some(&address_value) = arguments.first() else {
                return Err(invalid("core resident initialize requires runtime_addr"));
            };
            validate_address_operand(address_value, site, invalid)?;
            let value_source = match arguments.as_slice() {
                [_, scalar_value, _, _] => {
                    let scalar_type =
                        super::scalar_sources::source(*scalar_value, site.function, site.live)?
                            .scalar_type();
                    let codec = runtime_abi::ScalarStorageCodec::from_scalar(scalar_type)
                        .ok_or_else(|| {
                            invalid("core resident scalar value has no storage codec")
                        })?;
                    CoreResidentValueSource::Scalar {
                        value: *scalar_value,
                        scalar_type,
                        byte_size: u32::from(codec.byte_size()),
                    }
                }
                [_, _, _] => {
                    let value_argument = structural_arguments.get(1).ok_or_else(|| {
                        invalid("core resident initialize requires owned structural value")
                    })?;
                    if value_argument.access != StructuralAccess::Owned {
                        return Err(invalid("core resident initialize value must be owned"));
                    }
                    let (pointer_offsets, byte_offset, byte_size) =
                        resolve_argument_geometry(value_argument, site, invalid)?;
                    CoreResidentValueSource::Structural {
                        source: value_argument.clone(),
                        pointer_offsets: pointer_offsets.into(),
                        byte_offset,
                        byte_size,
                    }
                }
                _ => {
                    return Err(invalid(
                        "core resident initialize received unexpected scalar arguments",
                    ));
                }
            };
            let result_shape = structural_shape(result.structural_type, site.types)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentStore {
                    psi_operation: *psi_operation,
                    result_home,
                    address: address_value,
                    value: value_source,
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::MoveOut | CoreResidentOperation::DestroyTake => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident move_out requires a MovedOut structural result",
                ));
            };
            let [address_value, _, _] = arguments.as_slice() else {
                return Err(invalid("core resident move_out requires runtime_addr"));
            };
            validate_address_operand(*address_value, site, invalid)?;
            let (value_offset, value_byte_size) =
                first_runtime_field_geometry(result.structural_type, site, invalid)?;
            let result_shape = structural_shape(result.structural_type, site.types)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            crate::target_lowering::control_flow::references::boundary_result_references(
                site.function,
                site.types,
                result,
                site.live,
            )?;
            site.operations.push(TargetUnitOperation::CoreResidentLoad {
                psi_operation: *psi_operation,
                result_home,
                address: *address_value,
                value_offset,
                value_byte_size,
                result_byte_size: result_shape.byte_size,
                result_alignment: u32::from(result_shape.alignment),
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::BorrowShared | CoreResidentOperation::BorrowMut => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid("core resident borrow requires a reference result"));
            };
            let [address_value, _] = arguments.as_slice() else {
                return Err(invalid("core resident borrow requires runtime_addr"));
            };
            validate_address_operand(*address_value, site, invalid)?;
            let expected_access = if resident_op == CoreResidentOperation::BorrowShared {
                StructuralAccess::SharedBorrow
            } else {
                StructuralAccess::MutableBorrow
            };
            let scalar_codec = register_native_reference_result(
                *psi_operation,
                result,
                expected_access,
                site,
                invalid,
            )?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentProject {
                    psi_operation: *psi_operation,
                    result_home,
                    address_source: CoreResidentAddressSource::ScalarAddress(*address_value),
                    scalar_codec,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::BorrowPinnedMut => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "borrow_pinned_mut requires a PinnedMut structural result",
                ));
            };
            let [address_value, _] = arguments.as_slice() else {
                return Err(invalid("borrow_pinned_mut requires runtime_addr"));
            };
            validate_address_operand(*address_value, site, invalid)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentProject {
                    psi_operation: *psi_operation,
                    result_home,
                    address_source: CoreResidentAddressSource::ScalarAddress(*address_value),
                    scalar_codec: None,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::PinnedAsRef => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid("pinned_as_ref requires a shared reference result"));
            };
            if !arguments.is_empty() {
                return Err(invalid("pinned_as_ref takes no scalar arguments"));
            }
            let [pinned_arg] = structural_arguments.as_slice() else {
                return Err(invalid("pinned_as_ref requires one PinnedMut borrow"));
            };
            let (pointer_offsets, addr_offset) =
                pinned_mut_addr_geometry(pinned_arg, site, invalid)?;
            let scalar_codec = register_native_reference_result(
                *psi_operation,
                result,
                StructuralAccess::SharedBorrow,
                site,
                invalid,
            )?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentProject {
                    psi_operation: *psi_operation,
                    result_home,
                    address_source: CoreResidentAddressSource::PinnedField {
                        source: pinned_arg.clone(),
                        pointer_offsets: pointer_offsets.into(),
                        addr_offset,
                        field_byte_offset: 0,
                    },
                    scalar_codec,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::StackBackingOpen => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "stack_backing_open requires an OpenedStackRegion result",
                ));
            };
            if !arguments.is_empty() {
                return Err(invalid("stack_backing_open takes no scalar arguments"));
            }
            let [buffer_arg] = structural_arguments.as_slice() else {
                return Err(invalid(
                    "stack_backing_open requires one mutable stack buffer",
                ));
            };
            if buffer_arg.access != StructuralAccess::MutableBorrow {
                return Err(invalid(
                    "stack_backing_open buffer must be mutably borrowed",
                ));
            }
            let (pointer_offsets, byte_offset, _) =
                resolve_argument_geometry(buffer_arg, site, invalid)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentProject {
                    psi_operation: *psi_operation,
                    result_home,
                    address_source: CoreResidentAddressSource::PlaceAddress {
                        source: buffer_arg.clone(),
                        pointer_offsets: pointer_offsets.into(),
                        byte_offset,
                    },
                    scalar_codec: None,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::StackBackingClose => {
            if !matches!(result, AbstractBoundaryResult::Unit) || arguments.len() != 2 {
                return Err(invalid(
                    "stack_backing_close must return unit with (base, length) arguments",
                ));
            }
            let [region_arg] = structural_arguments.as_slice() else {
                return Err(invalid(
                    "stack_backing_close requires one vacant region argument",
                ));
            };
            let _ = declaration;
            site.operations
                .push(TargetUnitOperation::DecomposeStructuralValue {
                    psi_operation: *psi_operation,
                    subject: region_arg.clone(),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::BorrowSlice | CoreResidentOperation::BorrowSliceMut => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident borrow_slice requires a slice view result",
                ));
            };
            let [base_value, count_value, _, _, _] = arguments.as_slice() else {
                return Err(invalid(
                    "core resident borrow_slice requires (runtime_base, runtime_count, base, stride, count)",
                ));
            };
            validate_address_operand(*base_value, site, invalid)?;
            validate_u64_operand(*count_value, site, invalid)?;
            let expected_access = if resident_op == CoreResidentOperation::BorrowSlice {
                StructuralAccess::SharedBorrow
            } else {
                StructuralAccess::MutableBorrow
            };
            let Some(result_decl) = site.types.get(result.structural_type) else {
                return Err(invalid("core resident borrow_slice result type is absent"));
            };
            let valid_slice_shape = match &result_decl.shape {
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access },
                ) => match expected_access {
                    StructuralAccess::SharedBorrow => {
                        access.is_none() || *access == Some(StructuralAccess::SharedBorrow)
                    }
                    StructuralAccess::MutableBorrow => {
                        *access == Some(StructuralAccess::MutableBorrow)
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
                },
                StructuralTypeShape::ElementView { access, .. } => match expected_access {
                    StructuralAccess::SharedBorrow => {
                        access.is_none() || *access == Some(StructuralAccess::SharedBorrow)
                    }
                    StructuralAccess::MutableBorrow => {
                        *access == Some(StructuralAccess::MutableBorrow)
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
                },
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => false,
            };
            if !valid_slice_shape {
                return Err(invalid(
                    "core resident borrow_slice result must be a matching slice view",
                ));
            }
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentProject {
                    psi_operation: *psi_operation,
                    result_home,
                    address_source: CoreResidentAddressSource::Slice {
                        base: *base_value,
                        count: *count_value,
                    },
                    scalar_codec: None,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::AdoptZeroed | CoreResidentOperation::RetirePlain => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident proof transition requires a structural custody result",
                ));
            };
            let result_home = site.establish_home(*psi_operation, result)?;
            if result_home.layout.shape().byte_size != 0 {
                return Err(invalid(
                    "core resident proof transition result must occupy zero runtime bytes",
                ));
            }
            site.operations.push(TargetUnitOperation::EstablishRecord {
                psi_operation: *psi_operation,
                result_home,
                instantiated: Default::default(),
                fields: std::sync::Arc::from([]),
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::ZeroInitialize => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident zero_initialize requires an EachAt custody result",
                ));
            };
            let [base_value, byte_length_value, _, _, _, _] = arguments.as_slice() else {
                return Err(invalid(
                    "core resident zero_initialize requires (runtime_base, runtime_byte_length, base, stride, count, byte_length)",
                ));
            };
            validate_address_operand(*base_value, site, invalid)?;
            validate_u64_operand(*byte_length_value, site, invalid)?;
            let result_shape = structural_shape(result.structural_type, site.types)?;
            if result_shape.byte_size != 0 {
                return Err(invalid(
                    "core resident zero_initialize result must occupy zero runtime bytes",
                ));
            }
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentStore {
                    psi_operation: *psi_operation,
                    result_home,
                    address: *base_value,
                    value: CoreResidentValueSource::ZeroBytes {
                        byte_length: *byte_length_value,
                    },
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreResidentOperation::Relocate => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core resident relocate requires a Relocated custody result",
                ));
            };
            let [src_value, dst_value, byte_length_value, _, _, _, _, _] = arguments.as_slice()
            else {
                return Err(invalid(
                    "core resident relocate requires (runtime_src, runtime_dst, runtime_byte_length, src, dst, stride, count, byte_length)",
                ));
            };
            validate_address_operand(*src_value, site, invalid)?;
            validate_address_operand(*dst_value, site, invalid)?;
            validate_u64_operand(*byte_length_value, site, invalid)?;
            let result_shape = structural_shape(result.structural_type, site.types)?;
            if result_shape.byte_size != 0 {
                return Err(invalid(
                    "core resident relocate result must occupy zero runtime bytes",
                ));
            }
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::CoreResidentStore {
                    psi_operation: *psi_operation,
                    result_home,
                    address: *dst_value,
                    value: CoreResidentValueSource::CopyBytes {
                        source_address: *src_value,
                        byte_length: *byte_length_value,
                    },
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
    }
}

pub(crate) fn lower_pinned_field_mut<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    settlement: &BoundarySettlementBinding,
    owner: StructuralTypeId,
    field: StructuralFieldId,
) -> Result<(), LoweringError> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        boundary,
        structural_arguments,
        arguments,
        result: AbstractBoundaryResult::Structural(result),
        ..
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(
            site.function.machine,
        ));
    };
    let invalid = |reason| LoweringError::InvalidAccessLifecycle {
        machine: site.function.machine,
        operation: *psi_operation,
        boundary: *boundary,
        reason,
    };
    if settlement.execution
        != BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        )
    {
        return Err(invalid("pinned_field_mut changed its admitted execution"));
    }
    if !arguments.is_empty() {
        return Err(invalid("pinned_field_mut takes no scalar arguments"));
    }
    let Some(pinned_arg) = structural_arguments.first() else {
        return Err(invalid(
            "pinned_field_mut requires a mutable PinnedMut borrow",
        ));
    };
    if pinned_arg.access != StructuralAccess::MutableBorrow {
        return Err(invalid(
            "pinned_field_mut requires a mutable borrow of PinnedMut",
        ));
    }
    let (pointer_offsets, addr_offset) = pinned_mut_addr_geometry(pinned_arg, site, invalid)?;
    let (field_byte_offset, _) = record_field_geometry(owner, field, site, invalid)?;
    let scalar_codec = register_native_reference_result(
        *psi_operation,
        result,
        StructuralAccess::MutableBorrow,
        site,
        invalid,
    )?;
    let result_home = site.establish_home(*psi_operation, result)?;
    site.operations
        .push(TargetUnitOperation::CoreResidentProject {
            psi_operation: *psi_operation,
            result_home,
            address_source: CoreResidentAddressSource::PinnedField {
                source: pinned_arg.clone(),
                pointer_offsets: pointer_offsets.into(),
                addr_offset,
                field_byte_offset,
            },
            scalar_codec,
        });
    site.provenance.operations.push(*psi_operation);
    Ok(())
}

fn validate_address_operand(
    address_value: ValueId,
    site: &RowSite<'_, '_>,
    invalid: impl FnOnce(&'static str) -> LoweringError,
) -> Result<(), LoweringError> {
    let scalar =
        super::scalar_sources::source(address_value, site.function, site.live)?.scalar_type();
    if !terminal_psi::StorageLocationQuery::Address.admits_result(scalar) {
        return Err(invalid(
            "core resident operation requires an address operand",
        ));
    }
    Ok(())
}

fn validate_u64_operand(
    count_value: ValueId,
    site: &RowSite<'_, '_>,
    invalid: impl Fn(&'static str) -> LoweringError,
) -> Result<(), LoweringError> {
    let scalar =
        super::scalar_sources::source(count_value, site.function, site.live)?.scalar_type();
    let expected = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| invalid("u64 integer type unavailable"))?,
    );
    if scalar != expected {
        return Err(invalid("core resident operation requires a u64 operand"));
    }
    Ok(())
}

pub(super) fn resolve_argument_geometry(
    argument: &StructuralArgument,
    site: &RowSite<'_, '_>,
    invalid: impl Fn(&'static str) -> LoweringError,
) -> Result<(Vec<u32>, u32, u32), LoweringError> {
    let root_type = site
        .live
        .structural_observation_type(site.function, argument.place)
        .ok_or_else(|| invalid("core resident lost its argument root type"))?;
    let regions = reference_projection_regions(root_type, &argument.path, site.types)
        .ok_or_else(|| invalid("core resident lost its argument projection"))?;
    if regions
        .pointer_slots
        .iter()
        .any(|slot| slot.scalar_descriptor || !slot.indices.is_empty())
    {
        return Err(invalid(
            "core resident requires a statically addressed argument",
        ));
    }
    let (shape, byte_offset) = if regions.path.is_empty() {
        (structural_shape(regions.root, site.types)?, 0)
    } else {
        let (_, shape, byte_offset) =
            resolve_structural_projection_path(regions.root, regions.path, site.types)?;
        (shape, byte_offset)
    };
    let pointer_offsets = regions
        .pointer_slots
        .into_iter()
        .map(|slot| slot.byte_offset)
        .collect();
    Ok((pointer_offsets, byte_offset, shape.byte_size))
}

fn pinned_mut_addr_geometry(
    pinned_argument: &StructuralArgument,
    site: &RowSite<'_, '_>,
    invalid: impl Fn(&'static str) -> LoweringError,
) -> Result<(Vec<u32>, u32), LoweringError> {
    let root_type = site
        .live
        .structural_observation_type(site.function, pinned_argument.place)
        .ok_or_else(|| invalid("pinned view lost its argument root type"))?;
    let regions = reference_projection_regions(root_type, &pinned_argument.path, site.types)
        .ok_or_else(|| invalid("pinned view lost its argument projection"))?;
    if regions
        .pointer_slots
        .iter()
        .any(|slot| slot.scalar_descriptor || !slot.indices.is_empty())
    {
        return Err(invalid(
            "pinned view requires a statically addressed PinnedMut",
        ));
    }
    let (pinned_type, base_offset) = if regions.path.is_empty() {
        (regions.root, 0)
    } else {
        let (selected, _, offset) =
            resolve_structural_projection_path(regions.root, regions.path, site.types)?;
        (selected, offset)
    };
    let (field_offset, field_size) = first_runtime_field_geometry(pinned_type, site, &invalid)?;
    if field_size != 8 {
        return Err(invalid("PinnedMut addr field must be an 8-byte address"));
    }
    let address_offset = base_offset
        .checked_add(field_offset)
        .ok_or_else(|| invalid("PinnedMut addr offset overflow"))?;
    let pointer_offsets = regions
        .pointer_slots
        .into_iter()
        .map(|slot| slot.byte_offset)
        .collect();
    Ok((pointer_offsets, address_offset))
}

fn first_runtime_field_geometry(
    record_type: StructuralTypeId,
    site: &RowSite<'_, '_>,
    invalid: impl Fn(&'static str) -> LoweringError,
) -> Result<(u32, u32), LoweringError> {
    let declaration = site
        .types
        .get(record_type)
        .ok_or_else(|| invalid("core resident record type is absent"))?;
    let Some(fields) = declaration.shape.record_fields() else {
        return Err(invalid("core resident expected a record type"));
    };
    let Some(first_field) = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && !matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
    }) else {
        return Ok((0, 0));
    };
    record_field_geometry(record_type, first_field.id, site, invalid)
}

fn record_field_geometry(
    record_type: StructuralTypeId,
    field_id: StructuralFieldId,
    site: &RowSite<'_, '_>,
    invalid: impl Fn(&'static str) -> LoweringError,
) -> Result<(u32, u32), LoweringError> {
    let declaration = site
        .types
        .get(record_type)
        .ok_or_else(|| invalid("core resident owner type is absent"))?;
    let fields = match &declaration.shape {
        StructuralTypeShape::Record { fields, .. }
        | StructuralTypeShape::Mixed { fields, .. }
        | StructuralTypeShape::TargetSum { fields, .. } => fields.as_slice(),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return Err(invalid("core resident owner type has no named fields"));
        }
    };
    let field = fields
        .iter()
        .find(|candidate| candidate.id == field_id && !candidate.relevance.is_erased())
        .ok_or_else(|| invalid("core resident field is absent from owner type"))?;
    if let Some(scalar_type) = field.field_type.scalar_type() {
        return direct_scalar_field_geometry(record_type, field_id, scalar_type, site.types);
    }
    let (_, shape, byte_offset) = resolve_structural_projection_path(
        record_type,
        &[StructuralPathSegment::Field(field.identity)],
        site.types,
    )?;
    Ok((byte_offset, shape.byte_size))
}

pub(super) fn register_native_reference_result(
    psi_operation: semantic_vocabulary::OperationId,
    result: &terminal_psi::StructuralOperationResult,
    expected_access: StructuralAccess,
    site: &mut RowSite<'_, '_>,
    invalid: impl FnOnce(&'static str) -> LoweringError,
) -> Result<Option<u64>, LoweringError> {
    let Some(StructuralTypeShape::Reference { access, referent }) = site
        .types
        .get(result.structural_type)
        .map(|declaration| &declaration.shape)
    else {
        return Err(invalid("core resident borrow result must be a reference"));
    };
    if *access != expected_access {
        return Err(invalid("core resident borrow result access mismatch"));
    }
    let referent = *referent;
    site.live.references.insert(
        (result.place, Vec::new()),
        ReferenceStorage {
            root: ReferenceRoot::Alternatives(
                vec![TargetReferenceOrigin {
                    base: TargetReferenceOriginBase::NativeAddress {
                        machine: site.function.machine,
                        operation: psi_operation,
                    },
                    path: Vec::new().into(),
                    extent: ReferenceOriginExtent::WithinRegion,
                }]
                .into(),
            ),
            carrier_type: result.structural_type,
            referent,
            placed: None,
        },
    );
    let scalar_codec = match site.types.scalar_storage_type(referent) {
        Some(scalar) => {
            let encoded = runtime_abi::ScalarStorageCodec::from_scalar(scalar)
                .and_then(runtime_abi::ScalarStorageCodec::encode)
                .ok_or_else(|| invalid("core resident scalar referent has no storage codec"))?;
            Some(encoded)
        }
        None => None,
    };
    Ok(scalar_codec)
}

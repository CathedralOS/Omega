// Lowers run-custody compiler builtins (`EmptyRunRelease`, `RunPartition`,
// `RunSlice`, `ByteRun`, and `ZeroedRun`) by resolving descriptor field byte
// offsets (`base`, `length`, `count`) and emitting their target operations.

use super::RowSite;
use crate::target_lowering::LoweringError;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use target_operations::{
    BoundaryExecutionBinding, BoundarySettlementBinding, CompilerBuiltinExecution,
};
use terminal_psi::{BoundaryMachineDeclaration, StructuralAccess, StructuralPathSegment};

pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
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
    let contract = terminal_semantics::empty_run_release_contract(
        site.types.catalog().as_slice(),
        declaration,
    )
    .map_err(invalid)?;
    let [source] = structural_arguments.as_slice() else {
        return Err(invalid("empty-run release requires one owned source"));
    };
    if !arguments.is_empty()
        || source.access != StructuralAccess::Owned
        || settlement.execution
            != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::EmptyRunRelease)
        || result.structural_type != contract.result.structural_type
        || result.multiplicity != contract.result.multiplicity
    {
        return Err(invalid("empty-run release changed its admitted invocation"));
    }
    let (source_type, _) =
        super::aggregate_results::value_input(site.function, site.types, site.live, source)?;
    if source_type != declaration.structural_parameters[0].structural_type {
        return Err(invalid("empty-run release changed its owned carrier"));
    }
    let root_type = site
        .live
        .structural_observation_type(site.function, source.place)
        .ok_or_else(|| invalid("empty-run release lost its source root"))?;
    let mut path = Vec::with_capacity(source.path.len() + 1);
    path.extend_from_slice(&source.path);
    path.push(StructuralPathSegment::Field(contract.storage));
    super::leaf_copy::copy_extent(
        *psi_operation,
        result,
        source.place,
        &path.into(),
        root_type,
        None,
        site,
    )
}

fn run_field_offsets(
    root_type: semantic_vocabulary::StructuralTypeId,
    prefix: &[StructuralPathSegment],
    run: terminal_semantics::RunDescriptorFields,
    types: &calling_conventions::terminal_layout::StructuralLayouts<'_>,
) -> Result<(u32, u32, u32), LoweringError> {
    let (selected_type, _, run_offset) = if prefix.is_empty() {
        (
            root_type,
            crate::target_lowering::structural_layout::structural_shape(root_type, types)?,
            0,
        )
    } else {
        crate::target_lowering::structural_layout::resolve_structural_projection_path(
            root_type, prefix, types,
        )?
    };
    let (_, _, storage_rel) =
        crate::target_lowering::structural_layout::resolve_structural_projection_path(
            selected_type,
            &[StructuralPathSegment::Field(run.storage)],
            types,
        )?;
    let storage_offset = run_offset
        .checked_add(storage_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.run_type))?;
    let u64_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| LoweringError::UnknownStructuralType(run.run_type))?,
    );
    let addr_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::address(64)
            .map_err(|_| LoweringError::UnknownStructuralType(run.run_type))?,
    );
    let base_rel = crate::target_lowering::structural_layout::direct_scalar_field_offset(
        run.extent_type,
        run.base,
        addr_scalar,
        types,
    )?;
    let length_rel = crate::target_lowering::structural_layout::direct_scalar_field_offset(
        run.extent_type,
        run.length,
        u64_scalar,
        types,
    )?;
    let count_rel = crate::target_lowering::structural_layout::direct_scalar_field_offset(
        run.run_type,
        run.count,
        u64_scalar,
        types,
    )?;
    let base = storage_offset
        .checked_add(base_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.run_type))?;
    let length = storage_offset
        .checked_add(length_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.run_type))?;
    let count = run_offset
        .checked_add(count_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.run_type))?;
    Ok((base, length, count))
}

pub(crate) fn lower_partition(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
    partition: language_core::sealed_intrinsics::RunPartitionOperation,
) -> Result<(), LoweringError> {
    use language_core::sealed_intrinsics::RunPartitionOperation;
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
        != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::RunPartition(
            partition,
        ))
    {
        return Err(invalid("run partition changed its admitted execution"));
    }
    let result_shape = crate::target_lowering::structural_layout::structural_shape(
        result.structural_type,
        site.types,
    )?;
    match partition {
        RunPartitionOperation::Split => {
            let contract = terminal_semantics::run_split_contract(
                site.types.catalog().as_slice(),
                declaration,
            )
            .map_err(invalid)?;
            let [source] = structural_arguments.as_slice() else {
                return Err(invalid("run split requires one owned run"));
            };
            let [cut_id] = arguments.as_slice() else {
                return Err(invalid("run split requires one u64 cut"));
            };
            if source.access != StructuralAccess::Owned
                || result.structural_type != contract.result.structural_type
                || result.multiplicity != contract.result.multiplicity
            {
                return Err(invalid("run split changed its admitted invocation"));
            }
            let root_type = site
                .live
                .structural_observation_type(site.function, source.place)
                .ok_or_else(|| invalid("run split lost its source root"))?;
            let (source_base_offset, source_length_offset, source_count_offset) =
                run_field_offsets(root_type, &source.path, contract.run, site.types)?;
            let (left_base_offset, left_length_offset, left_count_offset) = run_field_offsets(
                result.structural_type,
                &[StructuralPathSegment::Field(contract.left)],
                contract.run,
                site.types,
            )?;
            let (right_base_offset, right_length_offset, right_count_offset) = run_field_offsets(
                result.structural_type,
                &[StructuralPathSegment::Field(contract.right)],
                contract.run,
                site.types,
            )?;
            let cut = super::scalar_sources::source(*cut_id, site.function, site.live)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(target_operations::TargetUnitOperation::SplitRun {
                    psi_operation: *psi_operation,
                    result_home,
                    source: source.clone(),
                    cut,
                    source_base_offset,
                    source_length_offset,
                    source_count_offset,
                    left_base_offset,
                    left_length_offset,
                    left_count_offset,
                    right_base_offset,
                    right_length_offset,
                    right_count_offset,
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        RunPartitionOperation::Merge => {
            let contract = terminal_semantics::run_merge_contract(
                site.types.catalog().as_slice(),
                declaration,
            )
            .map_err(invalid)?;
            let [left, right] = structural_arguments.as_slice() else {
                return Err(invalid("run merge requires two owned runs"));
            };
            if !arguments.is_empty()
                || left.access != StructuralAccess::Owned
                || right.access != StructuralAccess::Owned
                || result.structural_type != contract.result.structural_type
                || result.multiplicity != contract.result.multiplicity
            {
                return Err(invalid("run merge changed its admitted invocation"));
            }
            let left_root = site
                .live
                .structural_observation_type(site.function, left.place)
                .ok_or_else(|| invalid("run merge lost its left source root"))?;
            let right_root = site
                .live
                .structural_observation_type(site.function, right.place)
                .ok_or_else(|| invalid("run merge lost its right source root"))?;
            let (left_base_offset, left_length_offset, left_count_offset) =
                run_field_offsets(left_root, &left.path, contract.run, site.types)?;
            let (right_base_offset, right_length_offset, right_count_offset) =
                run_field_offsets(right_root, &right.path, contract.run, site.types)?;
            let (result_base_offset, result_length_offset, result_count_offset) =
                run_field_offsets(result.structural_type, &[], contract.run, site.types)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(target_operations::TargetUnitOperation::MergeRun {
                    psi_operation: *psi_operation,
                    result_home,
                    left: left.clone(),
                    right: right.clone(),
                    left_base_offset,
                    left_length_offset,
                    left_count_offset,
                    right_base_offset,
                    right_length_offset,
                    right_count_offset,
                    result_base_offset,
                    result_length_offset,
                    result_count_offset,
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
    }
}

fn extent_field_offsets(
    root_type: semantic_vocabulary::StructuralTypeId,
    prefix: &[StructuralPathSegment],
    run: terminal_semantics::RunDescriptorFields,
    types: &calling_conventions::terminal_layout::StructuralLayouts<'_>,
) -> Result<(u32, u32), LoweringError> {
    let (_, _, extent_offset) = if prefix.is_empty() {
        (
            root_type,
            crate::target_lowering::structural_layout::structural_shape(root_type, types)?,
            0,
        )
    } else {
        crate::target_lowering::structural_layout::resolve_structural_projection_path(
            root_type, prefix, types,
        )?
    };
    let u64_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| LoweringError::UnknownStructuralType(run.extent_type))?,
    );
    let addr_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::address(64)
            .map_err(|_| LoweringError::UnknownStructuralType(run.extent_type))?,
    );
    let base_rel = crate::target_lowering::structural_layout::direct_scalar_field_offset(
        run.extent_type,
        run.base,
        addr_scalar,
        types,
    )?;
    let length_rel = crate::target_lowering::structural_layout::direct_scalar_field_offset(
        run.extent_type,
        run.length,
        u64_scalar,
        types,
    )?;
    let base = extent_offset
        .checked_add(base_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.extent_type))?;
    let length = extent_offset
        .checked_add(length_rel)
        .ok_or(LoweringError::UnknownStructuralType(run.extent_type))?;
    Ok((base, length))
}

pub(crate) fn lower_slice(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
    slice_op: language_core::sealed_intrinsics::RunSliceOperation,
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
        != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::RunSlice(slice_op))
    {
        return Err(invalid("run slice changed its admitted execution"));
    }
    let contract =
        terminal_semantics::run_slice_contract(site.types.catalog().as_slice(), declaration)
            .map_err(invalid)?;
    let [source] = structural_arguments.as_slice() else {
        return Err(invalid("run slice requires one borrowed run"));
    };
    if !arguments.is_empty()
        || source.access != contract.access
        || result.structural_type != contract.result.structural_type
        || result.multiplicity != contract.result.multiplicity
    {
        return Err(invalid("run slice changed its admitted invocation"));
    }
    let root_type = site
        .live
        .structural_observation_type(site.function, source.place)
        .ok_or_else(|| invalid("run slice lost its source root"))?;
    use crate::target_lowering::structural_layout::{
        ReferenceEndpoint, reference_projection_regions, reference_referent_projection,
    };
    // Only the innermost region holds the inline run. Each preceding
    // offset addresses a descriptor whose first word points to the next.
    let regions = reference_projection_regions(root_type, &source.path, site.types)
        .ok_or_else(|| invalid("run slice lost its source projection"))?;
    if !regions.pointer_slots.is_empty() {
        let (selected, _, _, indices) = reference_referent_projection(
            root_type,
            &source.path,
            source.access,
            ReferenceEndpoint::BorrowedArgument(contract.run.run_type),
            site.types,
        )?;
        if selected != contract.run.run_type
            || !regions.readable
            || !indices.is_empty()
            || regions
                .pointer_slots
                .iter()
                .any(|slot| slot.scalar_descriptor || !slot.indices.is_empty())
            || regions.pointer_slots.len()
                != source
                    .path
                    .iter()
                    .filter(|step| **step == StructuralPathSegment::Referent)
                    .count()
        {
            return Err(invalid("run slice requires a statically addressed run"));
        }
    }
    let (source_base_offset, _, source_count_offset) =
        run_field_offsets(regions.root, regions.path, contract.run, site.types)?;
    let result_shape = crate::target_lowering::structural_layout::structural_shape(
        result.structural_type,
        site.types,
    )?;
    let result_home = site.establish_home(*psi_operation, result)?;
    site.operations
        .push(target_operations::TargetUnitOperation::EstablishRunSlice {
            psi_operation: *psi_operation,
            result_home,
            source: source.clone(),
            source_pointer_offsets: regions
                .pointer_slots
                .into_iter()
                .map(|slot| slot.byte_offset)
                .collect(),
            source_base_offset,
            source_count_offset,
            result_byte_size: result_shape.byte_size,
            result_alignment: u32::from(result_shape.alignment),
        });
    site.provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn lower_byte_run(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
    byte_op: language_core::sealed_intrinsics::ByteRunOperation,
) -> Result<(), LoweringError> {
    use language_core::sealed_intrinsics::ByteRunOperation;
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
        != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::ByteRun(byte_op))
    {
        return Err(invalid("byte run custody changed its admitted execution"));
    }
    match byte_op {
        ByteRunOperation::InitializeZeroedBytes => {
            let contract = terminal_semantics::byte_run_initialize_contract(
                site.types.catalog().as_slice(),
                declaration,
            )
            .map_err(invalid)?;
            let [source] = structural_arguments.as_slice() else {
                return Err(invalid("byte-run initialization requires one owned extent"));
            };
            if !arguments.is_empty()
                || source.access != StructuralAccess::Owned
                || result.structural_type != contract.result.structural_type
                || result.multiplicity != contract.result.multiplicity
            {
                return Err(invalid(
                    "byte-run initialization changed its admitted invocation",
                ));
            }
            let root_type = site
                .live
                .structural_observation_type(site.function, source.place)
                .ok_or_else(|| invalid("byte-run initialization lost its source root"))?;
            let (source_base_offset, source_length_offset) =
                extent_field_offsets(root_type, &source.path, contract.run, site.types)?;
            let (result_base_offset, result_length_offset, result_count_offset) =
                run_field_offsets(result.structural_type, &[], contract.run, site.types)?;
            let result_shape = crate::target_lowering::structural_layout::structural_shape(
                result.structural_type,
                site.types,
            )?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(target_operations::TargetUnitOperation::InitializeByteRun {
                    psi_operation: *psi_operation,
                    result_home,
                    source: source.clone(),
                    source_base_offset,
                    source_length_offset,
                    result_base_offset,
                    result_length_offset,
                    result_count_offset,
                    result_byte_size: result_shape.byte_size,
                    result_alignment: u32::from(result_shape.alignment),
                    element_layout: None,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        ByteRunOperation::RetireByteRun | ByteRunOperation::RetirePlainRun => {
            let contract = terminal_semantics::byte_run_retire_contract(
                site.types.catalog().as_slice(),
                declaration,
            )
            .map_err(invalid)?;
            let [source] = structural_arguments.as_slice() else {
                return Err(invalid("byte-run retirement requires one owned run"));
            };
            if !arguments.is_empty()
                || source.access != StructuralAccess::Owned
                || result.structural_type != contract.result.structural_type
                || result.multiplicity != contract.result.multiplicity
            {
                return Err(invalid(
                    "byte-run retirement changed its admitted invocation",
                ));
            }
            let (source_type, _) = super::aggregate_results::value_input(
                site.function,
                site.types,
                site.live,
                source,
            )?;
            if source_type != declaration.structural_parameters[0].structural_type {
                return Err(invalid("byte-run retirement changed its owned carrier"));
            }
            let root_type = site
                .live
                .structural_observation_type(site.function, source.place)
                .ok_or_else(|| invalid("byte-run retirement lost its source root"))?;
            let mut path = Vec::with_capacity(source.path.len() + 1);
            path.extend_from_slice(&source.path);
            path.push(StructuralPathSegment::Field(contract.run.storage));
            super::leaf_copy::copy_extent(
                *psi_operation,
                result,
                source.place,
                &path.into(),
                root_type,
                None,
                site,
            )
        }
    }
}

pub(crate) fn lower_zeroed_run(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    declaration: &BoundaryMachineDeclaration,
    settlement: &BoundarySettlementBinding,
    element: semantic_vocabulary::StructuralTypeId,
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
        != BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::ZeroedRun)
    {
        return Err(invalid("zeroed run custody changed its admitted execution"));
    }
    let contract = terminal_semantics::zeroed_run_initialize_contract(
        site.types.catalog().as_slice(),
        declaration,
    )
    .map_err(invalid)?;
    if contract.element != element {
        return Err(invalid(
            "zeroed run custody changed its admitted element type",
        ));
    }
    let [source] = structural_arguments.as_slice() else {
        return Err(invalid(
            "zeroed-run initialization requires one owned extent",
        ));
    };
    if !arguments.is_empty()
        || source.access != StructuralAccess::Owned
        || result.structural_type != contract.result.structural_type
        || result.multiplicity != contract.result.multiplicity
    {
        return Err(invalid(
            "zeroed-run initialization changed its admitted invocation",
        ));
    }
    let root_type = site
        .live
        .structural_observation_type(site.function, source.place)
        .ok_or_else(|| invalid("zeroed-run initialization lost its source root"))?;
    let (source_base_offset, source_length_offset) =
        extent_field_offsets(root_type, &source.path, contract.run, site.types)?;
    let (result_base_offset, result_length_offset, result_count_offset) =
        run_field_offsets(result.structural_type, &[], contract.run, site.types)?;
    let result_shape = crate::target_lowering::structural_layout::structural_shape(
        result.structural_type,
        site.types,
    )?;
    let element_shape =
        crate::target_lowering::structural_layout::structural_shape(contract.element, site.types)?;
    let result_home = site.establish_home(*psi_operation, result)?;
    site.operations
        .push(target_operations::TargetUnitOperation::InitializeByteRun {
            psi_operation: *psi_operation,
            result_home,
            source: source.clone(),
            source_base_offset,
            source_length_offset,
            result_base_offset,
            result_length_offset,
            result_count_offset,
            result_byte_size: result_shape.byte_size,
            result_alignment: u32::from(result_shape.alignment),
            element_layout: Some((
                u64::from(element_shape.byte_size),
                u32::from(element_shape.alignment),
            )),
        });
    site.provenance.operations.push(*psi_operation);
    Ok(())
}

// Lowers atomic fences and atomic cell accesses into target-unit operations
// after checking memory orderings, natural alignment, and compare-exchange-once
// outcome layouts.

use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::reference_projection_regions;
use abstract_operations::AbstractAtomicEvent;
use semantic_vocabulary::OperationId;
use target_operations::TargetUnitOperation;
use terminal_psi::{AtomicAccessEvent, StructuralAccess};

pub(crate) fn lower<'a>(
    operation: OperationId,
    event: &'a AbstractAtomicEvent,
    site: &mut RowSite<'_, 'a>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    if let AbstractAtomicEvent::Fence { ordering } = event {
        operations.push(TargetUnitOperation::AtomicFence {
            psi_operation: operation,
            ordering: *ordering,
        });
        provenance.operations.push(operation);
        return Ok(());
    }
    let location = event
        .location()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let (access, result) = match event {
        AbstractAtomicEvent::Load {
            ordering, result, ..
        } => (
            AtomicAccessEvent::Load {
                ordering: *ordering,
            },
            Some(*result),
        ),
        AbstractAtomicEvent::Store {
            ordering, value, ..
        } => (
            AtomicAccessEvent::Store {
                ordering: *ordering,
                value: *value,
            },
            None,
        ),
        AbstractAtomicEvent::ReadModifyWrite {
            ordering,
            operation,
            operand,
            prior,
            ..
        } => (
            AtomicAccessEvent::ReadModifyWrite {
                ordering: *ordering,
                operation: (*operation).into(),
                operand: *operand,
            },
            Some(*prior),
        ),
        AbstractAtomicEvent::Swap {
            ordering,
            value,
            prior,
            ..
        } => (
            AtomicAccessEvent::Swap {
                ordering: *ordering,
                value: *value,
            },
            Some(*prior),
        ),
        AbstractAtomicEvent::CompareExchange {
            success,
            failure,
            expected,
            replacement,
            observed,
            ..
        } => (
            AtomicAccessEvent::CompareExchange {
                success: *success,
                failure: *failure,
                expected: *expected,
                replacement: *replacement,
            },
            Some(*observed),
        ),
        AbstractAtomicEvent::CompareExchangeOnce {
            custody,
            success,
            failure,
            expected,
            replacement,
            ..
        } => (
            AtomicAccessEvent::CompareExchangeOnce {
                custody: *custody,
                success: *success,
                failure: *failure,
                expected: *expected,
                replacement: *replacement,
            },
            None,
        ),
        AbstractAtomicEvent::Fence { .. } => {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    };
    let (root, root_access) =
        super::primitive_storage::field_root(function, types, prepared, live, location.root)?;
    if !access.ordering_is_legal()
        || access.observes_resident() && root_access == StructuralAccess::WriteOnlyBorrow
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let cell = terminal_semantics::atomic_cell_type(types.declarations(), root, &location.path)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let scalar_type = cell.scalar_type();
    let logical = types
        .closed_scalar(scalar_type)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let integer = target_operations::atomic_storage_integer_type_closed(access, logical)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let regions = reference_projection_regions(root, &location.path, types)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if !regions.readable {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let (field_byte_offset, bytes, leaf_indices) =
        crate::target_lowering::structural_layout::static_atomic_geometry(
            regions.root,
            regions.path,
            scalar_type,
            types,
        )?;
    // Hardware atomic instructions require the target cell to be naturally
    // aligned to its storage width, and every dynamic index stride must
    // preserve that alignment so runtime indexing cannot produce an unaligned
    // atomic address.
    if bytes != u32::from(integer.bits() / 8)
        || field_byte_offset % bytes != 0
        || leaf_indices.iter().any(|index| index.stride % bytes != 0)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = super::scalar_sources::runtime_indices(
        regions.selector_runs(leaf_indices),
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        types,
    )?;
    let operands = access
        .operands()
        .into_iter()
        .map(|value| {
            let source = super::scalar_sources::source(value, function, live)?;
            if source.scalar_type() != scalar_type {
                return Err(LoweringError::ValueTypeMismatch(value));
            }
            Ok(source)
        })
        .collect::<Result<Vec<_>, LoweringError>>()?;
    let result_home = result
        .map(|result| {
            if result.scalar_type != scalar_type {
                return Err(LoweringError::ValueTypeMismatch(result.value));
            }
            super::primitive_storage::retain_result(operation, result, live)
        })
        .transpose()?;
    let outcome_home = if let AbstractAtomicEvent::CompareExchangeOnce {
        outcome, custody, ..
    } = event
    {
        if !event.custody_is_consistent()
            || !terminal_psi::types::atomic_once_result_is_plain(outcome, *custody)
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let layout = types
            .get(outcome.structural_type)
            .and_then(|row| {
                target_operations::conventional_atomic_once_layout_closed(row, integer, *custody)
            })
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        let home = target_operations::TargetStructuralHomeRequirement {
            origin: target_operations::TargetStructuralHomeOrigin::OperationResult {
                operation,
                result: outcome.clone(),
            },
            layout: target_operations::TargetStructuralHomeLayout::Sum(layout.into()),
        };
        if live
            .structural_homes
            .insert(
                outcome.place,
                super::LiveStructuralHome::operation_custom(
                    operation,
                    outcome,
                    std::sync::Arc::new(home.layout.clone()),
                    home.layout.shape(),
                ),
            )
            .is_some()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        Some(home)
    } else {
        None
    };
    operations.push(TargetUnitOperation::AtomicAccess {
        psi_operation: operation,
        location: terminal_psi::StructuralArgument {
            place: location.root,
            access: root_access,
            path: (location.path.clone()).into(),
        },
        indices: indices.into(),
        scalar_type: integer,
        field_byte_offset,
        event: access,
        operands: operands.into(),
        result_home,
        outcome_home,
    });
    provenance.operations.push(operation);
    Ok(())
}

// Target lowering for indexed erased linear custody (`core/memory/each.omg`).
// Every `CoreEach` carrier occupies zero runtime bytes; non-borrow custody
// transitions lower to zero-instruction `EstablishZeroedStructural` /
// `DecomposeStructuralValue` while `borrow_one*` projects an erased reference
// bound to the parent `Each` borrow.

use super::core_resident::{register_native_reference_result, resolve_argument_geometry};
use super::row::RowSite;
use super::*;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use language_core::sealed_intrinsics::CoreEachOperation;
use target_operations::{CoreResidentAddressSource, TargetUnitOperation};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    settlement: &BoundarySettlementBinding,
    each_op: CoreEachOperation,
) -> Result<(), LoweringError> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        boundary,
        structural_arguments,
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
    let _ = settlement;
    match each_op {
        CoreEachOperation::RetireEmptyQuantity
        | CoreEachOperation::RetireEmpty
        | CoreEachOperation::SparseRetireEmpty => {
            if !matches!(result, AbstractBoundaryResult::Unit) {
                return Err(invalid("core each retire_empty must return unit"));
            }
            let [each_arg] = structural_arguments.as_slice() else {
                return Err(invalid(
                    "core each retire_empty requires one custody argument",
                ));
            };
            site.operations
                .push(TargetUnitOperation::DecomposeStructuralValue {
                    psi_operation: *psi_operation,
                    subject: each_arg.clone(),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreEachOperation::BorrowOne
        | CoreEachOperation::BorrowOneMut
        | CoreEachOperation::SparseBorrowOne
        | CoreEachOperation::SparseBorrowOneMut => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid("core each borrow_one requires a reference result"));
            };
            let [each_arg] = structural_arguments.as_slice() else {
                return Err(invalid(
                    "core each borrow_one requires one borrowed custody input",
                ));
            };
            let expected_access = if each_op.is_mutable_borrow() {
                StructuralAccess::MutableBorrow
            } else {
                StructuralAccess::SharedBorrow
            };
            if each_arg.access != expected_access {
                return Err(invalid("core each borrow_one argument access mismatch"));
            }
            let (pointer_offsets, byte_offset, _) =
                resolve_argument_geometry(each_arg, site, invalid)?;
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
                    address_source: CoreResidentAddressSource::PlaceAddress {
                        source: each_arg.clone(),
                        pointer_offsets: pointer_offsets.into(),
                        byte_offset,
                    },
                    scalar_codec,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        CoreEachOperation::EmptyQuantity
        | CoreEachOperation::FromOneQuantity
        | CoreEachOperation::IntoOneQuantity
        | CoreEachOperation::SplitQuantity
        | CoreEachOperation::MergeQuantity
        | CoreEachOperation::Empty
        | CoreEachOperation::FromOne
        | CoreEachOperation::IntoOne
        | CoreEachOperation::Split
        | CoreEachOperation::Merge
        | CoreEachOperation::ShiftLeft
        | CoreEachOperation::ShiftRight
        | CoreEachOperation::SparseEmpty
        | CoreEachOperation::SparseFromOne
        | CoreEachOperation::SparseFromRange
        | CoreEachOperation::SparseIntoRange
        | CoreEachOperation::SparseMerge
        | CoreEachOperation::SparseSplitOne => {
            let AbstractBoundaryResult::Structural(result) = result else {
                return Err(invalid(
                    "core each custody operation requires a structural result",
                ));
            };
            let result_home = site.establish_home(*psi_operation, result)?;
            if result_home.layout.shape().byte_size != 0 {
                return Err(invalid(
                    "core each custody result must occupy zero runtime bytes",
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
    }
}

use std::collections::BTreeMap;

use abstract_operations::{AbstractOperation, AbstractResult};
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, OperationKind, StructuralTypeDeclaration, TerminalMachine};

use crate::operations::LoweringError;

pub(super) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
    value_types: &BTreeMap<semantic_vocabulary::ValueId, ScalarType>,
) -> Result<AbstractOperation, LoweringError> {
    Ok(match operation.kind.clone() {
        OperationKind::PortWrite {
            service,
            port,
            value,
        } => AbstractOperation::PortWrite {
            psi_operation: operation.id,
            service,
            port,
            value,
        },
        OperationKind::ActivateTaskRegister {
            service,
            entries,
            gdt,
            task_state,
            selector,
            scratch,
        } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ActivateTaskRegister {
                psi_operation: operation.id,
                service,
                result: result.into(),
                entries,
                gdt,
                task_state,
                selector,
                scratch,
            }
        }
        OperationKind::ReadTaskRegister { service } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ReadTaskRegister {
                psi_operation: operation.id,
                service,
                result: result.into(),
            }
        }
        OperationKind::ReloadSegmentDescriptors {
            service,
            entries,
            gdt,
            kind,
            selector,
            scratch,
        } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ReloadSegmentDescriptors {
                psi_operation: operation.id,
                service,
                result: result.into(),
                entries,
                gdt,
                kind,
                selector,
                scratch,
            }
        }
        OperationKind::ReadSegmentSelector { service, register } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ReadSegmentSelector {
                psi_operation: operation.id,
                service,
                register,
                result: result.into(),
            }
        }
        OperationKind::GlobalDescriptorTable {
            service,
            operation: direction,
            source,
        } => AbstractOperation::GlobalDescriptorTable {
            psi_operation: operation.id,
            service,
            operation: direction,
            source,
        },
        OperationKind::FxState {
            operation: direction,
            source,
        } => AbstractOperation::FxState {
            psi_operation: operation.id,
            operation: direction,
            source,
        },
        OperationKind::RegisterAccess { service, event } => AbstractOperation::RegisterAccess {
            psi_operation: operation.id,
            service,
            event,
            result: operation.result.scalar().map(Into::into),
        },
        OperationKind::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            range_obligation,
        } => {
            let invalid = || LoweringError::InvalidWriteOnlyPrimitiveStore(operation.id);
            let destination =
                super::structural_scalar_fields::store_destination(machine, destination)
                    .ok_or_else(invalid)?;
            let Some(scalar_type) = value_types.get(&value).copied() else {
                return Err(invalid());
            };
            let access = destination
                .parameter()
                .map_or(terminal_psi::StructuralAccess::Owned, |parameter| {
                    parameter.access
                });
            if !terminal_semantics::reference_source_projection_accessible(
                structural_types.iter(),
                destination.structural_type(),
                destination.multiplicity(),
                access,
                &path,
                terminal_psi::StructuralAccess::WriteOnlyBorrow,
            ) {
                return Err(invalid());
            }
            let has_claims = machine
                .entry_claims
                .iter()
                .any(|claim| claim.input == destination.place())
                || machine
                    .content_entry_claims
                    .iter()
                    .any(|claim| claim.input.root == destination.place());
            if !terminal_semantics::primitive_store_preserves_custody(
                destination.multiplicity(),
                has_claims,
                &path,
            ) {
                return Err(invalid());
            }
            if super::primitive_projection::leaf_type(
                structural_types,
                destination.structural_type(),
                &path,
                |index| value_types.get(&index).copied(),
            ) != Some(scalar_type)
            {
                return Err(invalid());
            }
            AbstractOperation::WriteOnlyPrimitiveStore {
                psi_operation: operation.id,
                destination,
                path,
                value: AbstractResult { value, scalar_type },
                range_obligation,
            }
        }
        _ => unreachable!("effect router is exhaustive"),
    })
}

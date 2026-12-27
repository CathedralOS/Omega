// Support module in `machine::operation` that lowers hardware/system effect operations (ports, descriptor tables, registers, FX state) and write-only primitive stores into `AbstractOperation`.

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::{AbstractOperation, AbstractResult};
use terminal_psi::{Operation, OperationKind, TerminalMachine};

use crate::abstract_lowering::operations::LoweringError;

pub(super) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    value_types: &ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::PortWrite {
            service,
            port,
            value,
        } => AbstractOperation::PortWrite {
            psi_operation: operation.id,
            service: *service,
            port: *port,
            value: *value,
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
                service: *service,
                result: result.into(),
                entries: *entries,
                gdt: gdt.clone(),
                task_state: task_state.clone(),
                selector: *selector,
                scratch: scratch.clone(),
            }
        }
        OperationKind::ReadTaskRegister { service } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ReadTaskRegister {
                psi_operation: operation.id,
                service: *service,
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
                service: *service,
                result: result.into(),
                entries: *entries,
                gdt: gdt.clone(),
                kind: *kind,
                selector: *selector,
                scratch: scratch.clone(),
            }
        }
        OperationKind::ReadSegmentSelector { service, register } => {
            let Some(result) = operation.result.scalar() else {
                return Err(LoweringError::InvalidDescriptorTableOperation(operation.id));
            };
            AbstractOperation::ReadSegmentSelector {
                psi_operation: operation.id,
                service: *service,
                register: *register,
                result: result.into(),
            }
        }
        OperationKind::GlobalDescriptorTable {
            service,
            operation: direction,
            source,
        } => AbstractOperation::GlobalDescriptorTable {
            psi_operation: operation.id,
            service: *service,
            operation: *direction,
            source: source.clone(),
        },
        OperationKind::FxState {
            operation: direction,
            source,
        } => AbstractOperation::FxState {
            psi_operation: operation.id,
            operation: *direction,
            source: source.clone(),
        },
        OperationKind::RegisterAccess { service, event } => AbstractOperation::RegisterAccess {
            psi_operation: operation.id,
            service: *service,
            event: *event,
            result: operation.result.scalar().map(Into::into),
        },
        OperationKind::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            range_obligation,
        } => {
            let invalid = || LoweringError::InvalidWriteOnlyPrimitiveStore(operation.id);
            let destination = super::structural_scalar_fields::store_destination(
                machine,
                value_types,
                *destination,
            )
            .ok_or_else(invalid)?;
            let Some(scalar_type) = value_types.get(value).copied() else {
                return Err(invalid());
            };
            let access = destination
                .parameter()
                .map_or(terminal_psi::StructuralAccess::Owned, |parameter| {
                    parameter.access
                });
            // Write-only primitive stores must pass three fail-closed checks:
            // write-only projection accessibility, custody preservation against
            // any active entry/content claims, and exact leaf scalar type match.
            if !terminal_semantics::reference_source_projection_accessible(
                type_index,
                destination.structural_type(),
                destination.multiplicity(),
                access,
                path,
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
                path,
            ) {
                return Err(invalid());
            }
            if super::primitive_projection::leaf_type(
                type_index,
                destination.structural_type(),
                path,
                |index| value_types.get(&index).copied(),
            ) != Some(scalar_type)
            {
                return Err(invalid());
            }
            AbstractOperation::WriteOnlyPrimitiveStore {
                psi_operation: operation.id,
                destination,
                path: path.clone(),
                value: AbstractResult {
                    value: *value,
                    scalar_type,
                },
                range_obligation: *range_obligation,
            }
        }
        _ => unreachable!("effect router is exhaustive"),
    })
}

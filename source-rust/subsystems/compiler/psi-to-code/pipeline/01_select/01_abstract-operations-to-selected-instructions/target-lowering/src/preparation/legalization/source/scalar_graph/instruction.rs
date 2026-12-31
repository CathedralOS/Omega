// Projects retained `TargetUnitOperation` rows into `LegalizedScalarInstructionKind`
// and wraps them with their already-retained execution and custody metadata.
//
// This module directly projects reference-formation operations (`project_reference`)
// and fixed-array view formation (`project_fixed_array`), verifying that each
// `result_home` matches its defining `psi_operation` and resolving runtime selector
// indices and bounds obligations against the admitted `AcceptedObligationFact` table.
// Call operations live in `call_instructions`, storage/view/sequence operations live
// in `storage_instructions`, and top-level row dispatch is re-exported from
// `preparation::legalization::instruction::project`.

use super::Error;
use crate::preparation::LegalizationError;
use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedValueDefinition,
};

pub(crate) mod call_instructions;

pub(crate) mod storage_instructions;

pub(crate) fn project_reference<'a>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'a>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    use target_operations::TargetUnitOperation as Target;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
    )]
    let (operation, home, indices): (_, _, &[_]) = match targeted {
        Target::BorrowAt {
            psi_operation,
            result_home,
            ..
        } => (*psi_operation, result_home, &[]),
        Target::UpgradeMutability {
            psi_operation,
            result_home,
            indices,
            ..
        }
        | Target::EstablishReference {
            psi_operation,
            result_home,
            indices,
            ..
        }
        | Target::EstablishAccessReference {
            psi_operation,
            result_home,
            indices,
            ..
        } => (*psi_operation, result_home, indices),
        _ => return Err(Error::custody()),
    };
    let facts = facts.into();
    let (_, result) = home
        .operation_result()
        .filter(|(defining, _)| *defining == operation)
        .ok_or(Error::custody())?;
    let indices: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
        if indices.is_empty() {
            thread_local! {
                static EMPTY: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
                    std::sync::Arc::from([]);
            }
            EMPTY.with(std::sync::Arc::clone)
        } else {
            crate::preparation::legalization::runtime_indices::retained_operands(
                facts, machine, operation, indices,
            )?
            .into()
        };
    let shape = home.layout.shape();
    // Formation already owns its result contract and selector geometry.
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
    )]
    Ok(match targeted {
        Target::BorrowAt {
            address,
            element_count,
            ..
        } => LegalizedScalarInstructionKind::BorrowAt {
            result: result.clone(),
            address: *address,
            element_count: *element_count,
            shape,
        },
        Target::UpgradeMutability { source, .. } => {
            LegalizedScalarInstructionKind::UpgradeMutability {
                result: result.clone(),
                source: source.clone(),
                indices,
                shape,
            }
        }
        Target::EstablishReference {
            source, storage, ..
        } => LegalizedScalarInstructionKind::EstablishReference {
            result: result.clone(),
            source: source.clone(),
            storage: *storage,
            indices,
            shape,
        },
        Target::EstablishAccessReference {
            source,
            correspondence,
            ..
        } => LegalizedScalarInstructionKind::EstablishAccessReference {
            result: result.clone(),
            source: source.clone(),
            correspondence: correspondence.clone(),
            indices,
            shape,
        },
        _ => return Err(Error::custody()),
    })
}

/// A fixed-array reference into a view keeps its result home, the
/// measured length and the proof that the length equals the extent.
pub(crate) fn project_fixed_array<'a>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'a>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts = facts.into();
    let target_operations::TargetUnitOperation::ElementViewFixedArray {
        psi_operation,
        result_home,
        source,
        indices,
        length,
        extent,
        obligation,
    } = targeted
    else {
        return Err(Error::custody());
    };
    let (_, result) = result_home
        .operation_result()
        .filter(|(defining, _)| *defining == *psi_operation)
        .ok_or(Error::custody())?;
    let indices = if indices.is_empty() {
        thread_local! {
            static EMPTY: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
                std::sync::Arc::from([]);
        }
        EMPTY.with(std::sync::Arc::clone)
    } else {
        crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into()
    };
    let accepted_fact = crate::preparation::legalization::obligations::retained_fact(
        facts,
        machine,
        *psi_operation,
        *obligation,
    )?;
    Ok(LegalizedScalarInstructionKind::ElementViewFixedArray {
        result: result.clone(),
        source: source.clone(),
        indices,
        length: *length,
        extent: *extent,
        obligation: *obligation,
        accepted_fact,
        shape: result_home.layout.shape(),
    })
}

pub(crate) use crate::preparation::legalization::instruction::project;

/// The instruction owns its already-retained execution and custody annotations.
pub(crate) fn with_metadata(
    source: &target_operations::TargetInstructionSource,
    kind: LegalizedScalarInstructionKind,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<LegalizedScalarInstruction, Error> {
    Ok(LegalizedScalarInstruction {
        operation: source.operation,
        result: source
            .result
            .map(|result| {
                Ok::<_, Error>(LegalizedValueDefinition {
                    value: result.value,
                    scalar_type: types
                        .scalar(result.scalar_type)
                        .ok_or_else(Error::custody)?,
                    definition_site: result.site,
                })
            })
            .transpose()?,
        kind,
        work: std::sync::Arc::clone(&source.metadata.work),
        effect: source.metadata.effect,
        ownership: std::sync::Arc::clone(&source.metadata.ownership),
    })
}

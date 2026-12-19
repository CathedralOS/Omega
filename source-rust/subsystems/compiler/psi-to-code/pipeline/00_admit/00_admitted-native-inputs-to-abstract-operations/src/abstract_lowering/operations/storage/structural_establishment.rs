// Support module for `abstract_lowering::operations::storage`: lowers structural establishment operations (arrays, sum cases, records, byte-sequence literals, and trivial/zeroed locals) into `AbstractOperation`.

use abstract_operations::AbstractOperation;
use terminal_psi::{
    Block, Operation, OperationKind, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalMachine, find_structural_type,
};

use super::{LoweredAffineLocal, StructuralLiteral};
use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    block: &Block,
    machine: &TerminalMachine,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    structural_types: &[StructuralTypeDeclaration],
    byte_sequence_literals: &[StructuralLiteral<'_>],
    unit_affine_locals: &[StructuralLiteral<'_>],
    lowered_unit_affine_locals: &mut Vec<LoweredAffineLocal>,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::EstablishNativeCodeLayout { machine } => {
            let result =
                super::structural_result(operation, LoweringError::UnsupportedScalarArray)?;
            AbstractOperation::EstablishNativeCodeLayout {
                psi_operation: operation.id,
                result,
                machine: *machine,
            }
        }
        OperationKind::EstablishByteSequenceConcatenation {
            left,
            right,
            capacity_obligation,
        } => {
            let result = super::structural_result(
                operation,
                LoweringError::InvalidByteSequenceConcatenation,
            )?;
            AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation: operation.id,
                result,
                left: left.clone(),
                right: right.clone(),
                capacity_obligation: *capacity_obligation,
            }
        }
        OperationKind::EstablishStructuralArray { elements } => {
            let result =
                super::structural_result(operation, LoweringError::UnsupportedScalarArray)?;
            AbstractOperation::EstablishStructuralArray {
                psi_operation: operation.id,
                result,
                elements: elements.clone(),
            }
        }
        OperationKind::EstablishScalarArray { elements } => {
            let result =
                super::structural_result(operation, LoweringError::UnsupportedScalarArray)?;
            AbstractOperation::EstablishScalarArray {
                psi_operation: operation.id,
                result,
                elements: elements.clone(),
            }
        }
        // Scalar-only and structural sum cases converge onto the same `EstablishCase` abstract op so downstream lowering handles one initializer shape.
        OperationKind::EstablishScalarCase {
            result_case,
            fields,
        } => {
            let result =
                super::structural_result(operation, LoweringError::UnsupportedPayloadlessCase)?;
            AbstractOperation::EstablishCase {
                psi_operation: operation.id,
                result,
                result_case: *result_case,
                fields: fields
                    .iter()
                    .map(|field| terminal_psi::RecordFieldInitializer {
                        field: field.field,
                        value: terminal_psi::RecordFieldValue::Scalar {
                            value: field.value,
                            range_obligation: field.range_obligation,
                        },
                    })
                    .collect(),
            }
        }
        OperationKind::EstablishStructuralCase {
            result_case,
            fields,
        } => {
            let result =
                super::structural_result(operation, LoweringError::UnsupportedStructuralCase)?;
            AbstractOperation::EstablishCase {
                psi_operation: operation.id,
                result,
                result_case: *result_case,
                fields: fields.clone(),
            }
        }
        OperationKind::EstablishByteSequenceLiteral {
            destination,
            bytes,
            qualifications,
            ..
        } => {
            let (place, _, structural_type) = byte_sequence_literals
                .iter()
                .find(|(place, _, _)| place.id == *destination)
                .copied()
                .ok_or(LoweringError::UnsupportedByteSequenceLiteral(operation.id))?;
            let declaration = find_structural_type(structural_types, structural_type)
                .ok_or(LoweringError::UnsupportedByteSequenceLiteral(operation.id))?;
            if !matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
            ) {
                return Err(LoweringError::UnsupportedByteSequenceLiteral(operation.id));
            }
            AbstractOperation::EstablishByteSequenceLiteral {
                psi_operation: operation.id,
                place: *place,
                structural_type: declaration.clone(),
                bytes: bytes.clone(),
                qualifications: qualifications.clone(),
            }
        }
        OperationKind::EstablishTrivialAffineLocal { destination } => {
            let (place, ordinal, structural_type) = unit_affine_locals
                .iter()
                .find(|(place, _, _)| place.id == *destination)
                .copied()
                .ok_or_else(|| unsupported_return(machine, block))?;
            let declaration = find_structural_type(structural_types, structural_type)
                .ok_or_else(|| unsupported_return(machine, block))?;
            // Trivial affine locals must lower in exact ordinal order and target an empty record so slot assignment stays deterministic.
            if usize::try_from(ordinal) != Ok(lowered_unit_affine_locals.len())
                || !matches!(declaration.shape, StructuralTypeShape::Record { ref fields, .. } if fields.is_empty())
            {
                return Err(unsupported_return(machine, block));
            }
            let declaration = declaration.clone();
            lowered_unit_affine_locals.push((operation.id, *place, declaration.clone()));
            AbstractOperation::EstablishTrivialAffineLocal {
                psi_operation: operation.id,
                place: *place,
                structural_type: declaration,
            }
        }
        OperationKind::EstablishZeroedStructural { .. } => {
            let result = structural_result(operation, machine, block)?;
            AbstractOperation::EstablishZeroedStructural {
                psi_operation: operation.id,
                result,
            }
        }
        OperationKind::EstablishStructuralLocal { .. } => {
            let result = structural_result(operation, machine, block)?;
            AbstractOperation::EstablishStructuralLocal {
                psi_operation: operation.id,
                result,
            }
        }
        OperationKind::EstablishRecord { fields } => {
            let result = structural_result(operation, machine, block)?;
            let field_types = fields
                .iter()
                .filter_map(|input| {
                    packages
                        .field_type(machine.id, operation.id, input.field)
                        .map(|ty| (input.field, ty.clone()))
                })
                .collect();
            let instantiated =
                abstract_operations::InstantiatedFieldTypes::from_fields(field_types)
                    .ok_or(LoweringError::DuplicatePackageField(operation.id))?;
            AbstractOperation::EstablishRecord {
                psi_operation: operation.id,
                result,
                instantiated,
                fields: fields.clone(),
            }
        }
        _ => unreachable!("structural-establishment router is exhaustive"),
    })
}

fn unsupported_return(machine: &TerminalMachine, block: &Block) -> LoweringError {
    LoweringError::UnsupportedStructuralReturn {
        machine: machine.id,
        edge: block
            .terminator
            .edges()
            .next()
            .expect("every terminator carries an edge"),
    }
}

fn structural_result(
    operation: &Operation,
    machine: &TerminalMachine,
    block: &Block,
) -> Result<terminal_psi::StructuralOperationResult, LoweringError> {
    operation
        .result
        .structural()
        .cloned()
        .ok_or_else(|| unsupported_return(machine, block))
}

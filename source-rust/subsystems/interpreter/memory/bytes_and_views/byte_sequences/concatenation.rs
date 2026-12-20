// Executes `EstablishByteSequenceConcatenation` into a newly minted bounded owned byte sequence within its declared capacity.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};
use terminal_psi::{ByteSequenceCarrier, Operation, OperationKind, StructuralTypeShape};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_concatenation(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => EstablishByteSequenceConcatenation { left, right, .. });
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place)
            || self.byte_sequence_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
            self.structural_declaration(result.structural_type)?.shape
        else {
            return Err(malformed());
        };
        let left = self.byte_sequence_operand_view(left)?;
        let right = self.byte_sequence_operand_view(right)?;
        let length = left.len().checked_add(right.len()).ok_or(malformed())?;
        if u64::try_from(length).map_err(|_| malformed())? > capacity {
            return Err(malformed());
        }
        let bytes = super::storage::ByteSequenceStorage::concat(
            left.bytes(),
            right.bytes(),
            self.account.as_ref(),
        )?;
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.clone(),
        );
        let mut staged_bytes = crate::storage::runtime_rows::RuntimeRows::from_rows(
            self.account.as_ref(),
            [(
                result.place,
                ByteSequenceBinding::Immutable(ByteSequenceView::new(bytes)),
            )],
        )?;
        let mut staged_value = crate::storage::runtime_rows::RuntimeRows::from_rows(
            self.account.as_ref(),
            [(result.place, value)],
        )?;
        self.byte_sequence_values.validate_append(&staged_bytes)?;
        self.structural_values.validate_append(&staged_value)?;
        self.byte_sequence_values.append(&mut staged_bytes)?;
        self.structural_values.append(&mut staged_value)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::values::TerminalScalarValue;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::byte_sequences::storage::ByteSequenceStorage;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, PlaceId,
        StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::control_flow::ByteSequenceOperand;
    use terminal_psi::{
        BoundaryParameterKind, OperationResult, StructuralAccess, StructuralArgument,
        StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
        StructuralTypeDeclaration,
    };

    #[test]
    fn concatenation_rejects_occupied_destination_and_rolls_back_under_budget() {
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let left_place = PlaceId::new(1).unwrap();
        let right_place = PlaceId::new(2).unwrap();
        let dest_place = PlaceId::new(3).unwrap();
        let left_len = ValueId::new(1).unwrap();
        let right_len = ValueId::new(2).unwrap();
        let ty = StructuralTypeId::new(1).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();

        let make_execution = |cell_limit: u64| {
            let sponsor = BuildEvaluationSponsor::new_with_measurement(
                BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cell_limit, 100, 100, 100).unwrap(),
                measurement,
            )
            .unwrap();
            let account = sponsor.begin_invocation(measurement, 100).unwrap();
            let mut program = empty_program();
            let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    id: ty,
                    identity: Default::default(),
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: true,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                        capacity: 8,
                    }),
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
            let mut arguments = Vec::new();
            for (position, place) in [(0, left_place), (1, right_place)] {
                module.machines[0]
                    .parameter_order
                    .push(BoundaryParameterKind::Structural);
                module.machines[0]
                    .structural_parameters
                    .push(StructuralParameterDeclaration {
                        place,
                        position,
                        structural_type: ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::SharedBorrow,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                    });
                arguments.push(TerminalStructuralValue::minted(
                    u64::from(position) + 1,
                    ty,
                    Vec::new(),
                ));
            }
            let mut execution = TerminalExecution::start_with_program(
                program,
                &[],
                crate::TerminalStructuralInputs {
                    arguments: &arguments,
                    ..Default::default()
                },
                None,
                Some(account),
            )
            .unwrap();
            for (place, bytes) in [(left_place, b"ab"), (right_place, b"cd")] {
                let view = ByteSequenceView::new(
                    ByteSequenceStorage::copy(bytes, execution.account.as_ref()).unwrap(),
                );
                execution
                    .byte_sequence_values
                    .insert(place, ByteSequenceBinding::Immutable(view))
                    .unwrap();
            }
            for id in [left_len, right_len] {
                execution
                    .values
                    .insert(
                        id,
                        TerminalScalarValue::Integer {
                            scalar_type: u64_ty,
                            value: IntegerValue::Unsigned(2),
                        },
                    )
                    .unwrap();
            }
            (sponsor, execution)
        };

        let op = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(Box::new(StructuralOperationResult {
                place: dest_place,
                structural_type: ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                claims: Vec::new(),
                qualification_establishments: Vec::new(),
            })),
            OperationKind::EstablishByteSequenceConcatenation {
                left: ByteSequenceOperand::Whole {
                    source: StructuralArgument::whole(left_place, StructuralAccess::SharedBorrow),
                    length: left_len,
                },
                right: ByteSequenceOperand::Whole {
                    source: StructuralArgument::whole(right_place, StructuralAccess::SharedBorrow),
                    length: right_len,
                },
                capacity_obligation: ObligationId::new(1).unwrap(),
            },
        );

        // Baseline uses cells for frame + 2 structural_values + 2 byte_sequence_values + 2 scalar values.
        // Give exactly 1 spare cell so staging both destination rows fails on the second cell.
        let (probe_sponsor, probe_exec) = make_execution(100);
        let baseline = probe_sponsor.live_storage_cells();
        drop(probe_exec);
        drop(probe_sponsor);

        let (tight_sponsor, mut tight_exec) = make_execution(baseline + 1);
        assert!(tight_exec.execute_byte_sequence_concatenation(&op).is_err());
        assert!(!tight_exec.byte_sequence_values.contains_key(&dest_place));
        assert!(!tight_exec.structural_values.contains_key(&dest_place));
        assert_eq!(tight_sponsor.live_storage_cells(), baseline);

        // With 2 spare cells, concatenation succeeds once, and repeating onto the
        // occupied destination place is rejected without overwriting the result.
        let (_, mut ok_exec) = make_execution(baseline + 2);
        ok_exec.execute_byte_sequence_concatenation(&op).unwrap();
        assert_eq!(
            ok_exec
                .byte_sequence_values
                .require(&dest_place)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"abcd"
        );
        assert!(ok_exec.execute_byte_sequence_concatenation(&op).is_err());
    }
}

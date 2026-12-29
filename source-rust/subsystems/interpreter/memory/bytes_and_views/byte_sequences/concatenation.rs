// Executes `EstablishByteSequenceConcatenation` into a newly minted bounded owned byte sequence within its declared capacity.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use crate::storage::byte_sequences::ByteSequenceView;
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
        self.publish_immutable_bytes(
            result.place,
            result.structural_type,
            result.qualifications.to_vec(),
            ByteSequenceView::new(bytes),
        )?;
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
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
        let structural_type_id = StructuralTypeId::new(1).unwrap();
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
                    id: structural_type_id,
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
                        structural_type: structural_type_id,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::SharedBorrow,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    });
                arguments.push(TerminalStructuralValue::minted(
                    u64::from(position) + 1,
                    structural_type_id,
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
                )
                .with_descriptor_home(execution.structural_value(place).unwrap().clone());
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

        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: dest_place,
                structural_type: structural_type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                claims: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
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
        assert!(
            tight_exec
                .execute_byte_sequence_concatenation(&operation)
                .is_err()
        );
        assert!(!tight_exec.byte_sequence_values.contains_key(&dest_place));
        assert!(!tight_exec.structural_values.contains_key(&dest_place));
        assert_eq!(tight_sponsor.live_storage_cells(), baseline);

        // With 2 spare cells, concatenation succeeds once, and repeating onto the
        // occupied destination place is rejected without overwriting the result.
        let (_, mut ok_exec) = make_execution(baseline + 2);
        ok_exec
            .execute_byte_sequence_concatenation(&operation)
            .unwrap();
        let view = ok_exec
            .byte_sequence_values
            .require(&dest_place)
            .unwrap()
            .immutable()
            .unwrap();
        let result = ok_exec.structural_value(dest_place).unwrap();
        let source = ok_exec.structural_value(left_place).unwrap();
        assert_eq!(view.bytes(), b"abcd");
        assert!(view.matches_descriptor_home(result));
        assert!(view.matches_bound_descriptor_home(result, result));
        let detached = view.owned_snapshot();
        assert!(!detached.matches_descriptor_home(result));
        assert!(!detached.matches_bound_descriptor_home(result, result));
        let stale = detached.with_descriptor_home(source.clone());
        assert!(!stale.matches_descriptor_home(result));
        assert!(!stale.matches_bound_descriptor_home(result, result));
        assert!(
            ok_exec
                .execute_byte_sequence_concatenation(&operation)
                .is_err()
        );
    }
}

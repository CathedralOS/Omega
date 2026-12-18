// Unit tests verifying that `retained_operands` resolves matching obligation
// facts and rejects mismatched machines, owners, or obligations.

use super::retained_operands;
use optimization_unit::{AcceptedObligationFact, PsiProvenance};
use semantic_vocabulary::{MachineId, ObligationId, OperationId, ValueId};
use target_operations::{TargetStructuralRuntimeIndex, TargetUnitScalarArgumentSource};

#[test]
fn retained_index_needs_only_target_row_and_admitted_fact() {
    let machine = MachineId::new(1).unwrap();
    let operation = OperationId::new(2).unwrap();
    let obligation = ObligationId::new(3).unwrap();
    let value = ValueId::new(4).unwrap();
    let scalar_type = target_operations::selector_carrier_type();
    let index = TargetStructuralRuntimeIndex {
        operand: TargetUnitScalarArgumentSource::Parameter {
            parameter_index: 0,
            source_value: value,
            scalar_type,
        },
        stride: 24,
        extent: Some(7),
        obligation,
    };
    let fact = AcceptedObligationFact::new(
        terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([5; 32]),
        },
        [6; 32],
        machine,
        PsiProvenance::Operation(operation),
        obligation,
        vec![7],
    );
    let lowered = retained_operands(
        std::slice::from_ref(&fact),
        machine,
        operation,
        std::slice::from_ref(&index),
    )
    .unwrap();
    assert_eq!(
        lowered,
        [legalized_operations::LegalizedRuntimeIndexOperand {
            operand: abstract_operations::AbstractResult { value, scalar_type },
            stride: 24,
            extent: Some(7),
            obligation,
            accepted_fact: fact.identity,
        }]
    );
    assert!(retained_operands(&[], machine, operation, std::slice::from_ref(&index)).is_err());
    for wrong in [
        AcceptedObligationFact {
            machine: MachineId::new(9).unwrap(),
            ..fact.clone()
        },
        AcceptedObligationFact {
            owner: PsiProvenance::Operation(OperationId::new(9).unwrap()).into(),
            ..fact.clone()
        },
        AcceptedObligationFact {
            owner: optimization_unit::AcceptedObligationOwner::Terminator(
                semantic_vocabulary::BlockId::new(2).unwrap(),
            ),
            ..fact.clone()
        },
        AcceptedObligationFact {
            obligation: ObligationId::new(9).unwrap(),
            ..fact
        },
    ] {
        assert!(
            retained_operands(&[wrong], machine, operation, std::slice::from_ref(&index)).is_err()
        );
    }
}

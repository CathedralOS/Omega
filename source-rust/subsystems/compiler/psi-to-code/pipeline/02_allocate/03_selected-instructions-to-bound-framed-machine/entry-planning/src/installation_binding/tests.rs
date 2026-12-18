// Unit tests verifying that `RetainedHandlerMeasurements` rejects duplicates, mismatched byte splits, wrong machines, and missing placements.
use super::*;
use runtime_abi::static_interrupts::{InstalledInterruptEntryPlan, InstalledInterruptFrame};

#[test]
fn a_guard_must_match_the_actual_handler_at_its_placement() {
    let row = InstalledInterruptStackRequirement {
        installation_machine: semantic_vocabulary::MachineId::new(5).unwrap(),
        arrival: None,
        fault_exclusion: None,
        psi: terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([8; 32]),
        },
        target: target::TargetProfile::UefiX64.native_target(),
        operation: semantic_vocabulary::OperationId::new(7).unwrap(),
        placement_index: 2,
        entry: semantic_vocabulary::MachineId::new(4).unwrap(),
        entry_plan: InstalledInterruptEntryPlan::new(InstalledInterruptFrame::NoErrorCode),
        body_bytes: 128,
        bridge_bytes: 96,
        call_stack_bias: 8,
        alignment: 16,
    };
    let handlers = RetainedHandlerMeasurements::from_rows([row.clone()]).unwrap();
    assert_eq!(handlers.measure_guard(&row), Ok(row.clone()));
    assert!(RetainedHandlerMeasurements::from_rows([row.clone(), row.clone()]).is_err());
    let mut wrong = row.clone();
    wrong.bridge_bytes -= 8;
    wrong.body_bytes += 8;
    assert_eq!(wrong.own_bytes(), row.own_bytes());
    assert!(handlers.measure_guard(&wrong).is_err());
    let mut other_machine = row.clone();
    other_machine.installation_machine = semantic_vocabulary::MachineId::new(6).unwrap();
    assert!(handlers.measure_guard(&other_machine).is_err());
    let mut missing = row;
    missing.placement_index += 1;
    assert!(handlers.measure_guard(&missing).is_err());
}

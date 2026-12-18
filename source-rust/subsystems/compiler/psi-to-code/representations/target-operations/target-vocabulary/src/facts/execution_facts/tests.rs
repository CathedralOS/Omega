// Unit tests for `NativeExecutionFacts` sealing, root binding, and flat entry-slab encoding.

use super::*;

pub(super) fn roots(entry: MachineId) -> NativeExecutionRoots {
    NativeExecutionRoots {
        psi: TerminalPsiIdentity {
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        },
        optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(b"test unit"),
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        selection: OptimizationSelectionIdentity::from_bytes([2; 32]),
        budget_per_pass: OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        entry,
    }
}

#[test]
fn sealed_execution_facts_share_the_results_and_bind_preparation_roots() {
    let entry = MachineId::new(1).unwrap();
    let main = Arc::new(ReachableCallableInvocations {
        roots: vec![entry],
        reached_machines: vec![entry],
        invocations: Vec::new(),
        inputs: Vec::new(),
    });
    let facts = NativeExecutionFacts::seal(roots(entry), Arc::clone(&main), Vec::new()).unwrap();
    assert!(Arc::ptr_eq(&facts.rows.main, &main));
    assert!(Arc::ptr_eq(&facts.rows, &facts.clone().rows));
    let mut bytes = Vec::new();
    facts.encode(&mut bytes);
    assert_eq!(
        facts.identity_bytes(),
        ::wire::digest_encoder::content_identity(&bytes)
    );
    let mut reselected = roots(entry);
    reselected.selection = OptimizationSelectionIdentity::from_bytes([3; 32]);
    let mut rebudgeted = roots(entry);
    rebudgeted.budget_per_pass = OptimizationWorkBudget::new(2, 1, 1, 1, 1).unwrap();
    for changed in [reselected, rebudgeted] {
        let changed = NativeExecutionFacts::seal(changed, Arc::clone(&main), Vec::new()).unwrap();
        assert_ne!(facts.identity_bytes(), changed.identity_bytes());
    }
    assert!(
        facts
            .callable_invocations_from(MachineId::new(2).unwrap())
            .is_none()
    );
}

#[test]
fn missing_activated_entry_summary_is_not_an_empty_invocation_context() {
    let entry = MachineId::new(1).unwrap();
    let callback = MachineId::new(2).unwrap();
    let main = Arc::new(ReachableCallableInvocations {
        roots: vec![entry, callback],
        reached_machines: vec![entry, callback],
        invocations: Vec::new(),
        inputs: Vec::new(),
    });
    assert_eq!(
        NativeExecutionFacts::seal(roots(entry), main, Vec::new()).unwrap_err(),
        NativeExecutionFactsError::Invalid(
            "callable entry summaries differ from the activated roots"
        )
    );
}

#[test]
fn multi_entry_flat_byte_slab_encodes_exact_length_and_identity() {
    let entry = MachineId::new(1).unwrap();
    let callback_a = MachineId::new(2).unwrap();
    let callback_b = MachineId::new(5).unwrap();
    let helper = MachineId::new(6).unwrap();
    let main = Arc::new(ReachableCallableInvocations {
        roots: vec![entry, callback_a, callback_b],
        reached_machines: vec![entry, callback_a, callback_b, helper],
        invocations: Vec::new(),
        inputs: Vec::new(),
    });
    let summary_a = Arc::new(ReachableCallableInvocations {
        roots: vec![callback_a],
        reached_machines: vec![callback_a],
        invocations: Vec::new(),
        inputs: Vec::new(),
    });
    let summary_b = Arc::new(ReachableCallableInvocations {
        roots: vec![callback_b],
        reached_machines: vec![callback_b, helper],
        invocations: Vec::new(),
        inputs: Vec::new(),
    });
    let facts = NativeExecutionFacts::seal(
        roots(entry),
        Arc::clone(&main),
        vec![
            (callback_a, Arc::clone(&summary_a)),
            (callback_b, Arc::clone(&summary_b)),
        ],
    )
    .unwrap();
    assert_eq!(facts.rows.entry_byte_offsets.len(), 3);
    assert_eq!(facts.rows.entry_byte_offsets[0], 0);
    assert_eq!(
        facts.rows.entry_byte_offsets[2],
        facts.rows.entry_bytes.len()
    );
    assert_eq!(
        facts.callable_invocations_from(callback_a),
        Some(summary_a.as_ref())
    );
    assert_eq!(
        facts.callable_invocations_from(callback_b),
        Some(summary_b.as_ref())
    );
    let mut bytes = Vec::new();
    facts.encode(&mut bytes);
    assert_eq!(bytes.len(), encoded_len(&facts.rows));
    assert_eq!(
        facts.identity_bytes(),
        ::wire::digest_encoder::content_identity(&bytes)
    );
}

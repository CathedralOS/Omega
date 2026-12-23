// Unit tests verifying `SelectedInstructionProvenance` work-settlement custody, uniqueness, and nonzero-unit checks.

use super::{EdgeId, OperationId, PsiProvenance, SelectedInstructionProvenance, WorkSettlement};

#[test]
fn work_custody_binds_sites_uniqueness_and_units() {
    let operation = OperationId::new(2).expect("operation id");
    let edge = EdgeId::new(3).expect("edge id");
    let claimed =
        SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            operations: vec![operation],
            edges: vec![edge],
            work: vec![
                WorkSettlement {
                    site: PsiProvenance::Operation(operation),
                    units: 7,
                },
                WorkSettlement {
                    site: PsiProvenance::Edge(edge),
                    units: 11,
                },
            ],
            ..Default::default()
        });
    assert!(claimed.work_settles_only_claimed_sites());
    assert!(SelectedInstructionProvenance::default().work_settles_only_claimed_sites());
    assert!(
        SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            edges: vec![edge],
            ..Default::default()
        })
        .work_settles_only_claimed_sites()
    );

    let mut forged = claimed.clone();
    forged.work.push(WorkSettlement {
        site: PsiProvenance::Operation(OperationId::new(41).expect("operation id")),
        units: 1,
    });
    assert!(!forged.work_settles_only_claimed_sites());

    let mut forged = claimed.clone();
    forged.work.push(WorkSettlement {
        site: PsiProvenance::Edge(EdgeId::new(43).expect("edge id")),
        units: 1,
    });
    assert!(!forged.work_settles_only_claimed_sites());

    let mut forged = claimed.clone();
    forged.work.push(WorkSettlement {
        site: PsiProvenance::Operation(operation),
        units: 1,
    });
    assert!(!forged.work_settles_only_claimed_sites());

    let mut forged = claimed.clone();
    forged.work[1].units = 0;
    assert!(!forged.work_settles_only_claimed_sites());

    assert!(
        !SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            operations: vec![operation],
            work: vec![WorkSettlement {
                site: PsiProvenance::Edge(EdgeId::new(2).expect("edge id")),
                units: 1,
            }],
            ..Default::default()
        })
        .work_settles_only_claimed_sites()
    );
}

#[test]
fn work_custody_checks_large_settlement_batches_without_false_positives() {
    let operations: Vec<OperationId> = (1..=20)
        .map(|id| OperationId::new(id).expect("operation id"))
        .collect();
    let work: Vec<WorkSettlement> = operations
        .iter()
        .enumerate()
        .map(|(index, &operation)| WorkSettlement {
            site: PsiProvenance::Operation(operation),
            units: (index as u64) + 1,
        })
        .collect();
    let mut large =
        SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            operations,
            work,
            ..Default::default()
        });
    assert!(large.work_settles_only_claimed_sites());

    large.work.push(WorkSettlement {
        site: PsiProvenance::Operation(OperationId::new(10).expect("operation id")),
        units: 1,
    });
    assert!(!large.work_settles_only_claimed_sites());
}

#[test]
fn plain_and_inlined_storage_preserve_equality_and_size() {
    use semantic_vocabulary::{MachineId, ObligationId};

    let operation = OperationId::new(5).expect("operation id");
    let machine = MachineId::new(7).expect("machine id");
    let obligation = ObligationId::new(9).expect("obligation id");

    assert_eq!(std::mem::size_of::<SelectedInstructionProvenance>(), 8);
    assert!(
        std::mem::size_of::<super::ProvenanceStorage>()
            < std::mem::size_of::<super::InlinedProvenanceStorage>()
    );

    let plain =
        SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            operations: vec![operation],
            ..Default::default()
        });
    assert_eq!(plain.inlined_machine(), None);
    assert!(plain.inlined_call_chain().is_empty());
    assert!(plain.inlined_obligations().is_empty());
    assert!(!plain.has_any_obligations());

    let mut promoted = plain.clone();
    promoted.set_inlined_machine(machine);
    assert_ne!(plain, promoted);
    assert_eq!(promoted.inlined_machine(), Some(machine));
    assert_eq!(promoted.operations.as_slice(), &[operation]);

    promoted.push_inlined_obligation(machine, obligation);
    assert!(promoted.has_any_obligations());
    assert_eq!(promoted.inlined_obligations(), &[(machine, obligation)]);

    let mut cleared =
        SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            work: vec![WorkSettlement {
                site: PsiProvenance::Operation(operation),
                units: 3,
            }],
            ..Default::default()
        });
    cleared.clear_work();
    assert!(cleared.is_empty());
    assert_eq!(cleared, SelectedInstructionProvenance::default());
}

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

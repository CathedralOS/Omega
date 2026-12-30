// Unit tests for batched provenance merging in `provenance.rs`, checking
// equivalence with sequential transfers and newest-source duplicate retention.

use super::*;
use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use selected_instructions::SelectedInstructionProvenanceData;
use semantic_vocabulary::{EdgeId, ObligationId, OperationId, ValueId};

fn evidence(identity: u64, units: u64) -> SelectedInstructionProvenance {
    let operation = OperationId::new(identity).unwrap();
    let edge = EdgeId::new(identity).unwrap();
    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![operation],
        values: vec![ValueId::new(identity).unwrap()],
        edges: vec![edge],
        obligations: vec![ObligationId::new(identity).unwrap()],
        work: vec![
            WorkSettlement {
                site: PsiProvenance::Operation(operation),
                units,
            },
            WorkSettlement {
                site: PsiProvenance::Edge(edge),
                units: 1,
            },
        ],
    })
}

#[test]
fn batches_match_individual_transfers_across_repeated_sites() {
    for count in [0, 1, 7, 8, 15, 16, 17, 256] {
        let sources: Vec<_> = (0..count)
            .map(|position| {
                let mut source = evidence(1 + (position * 13) % 37, position + 1);
                if position % 5 == 1 {
                    source.clear_work();
                }
                source
            })
            .collect();
        let mut expected = evidence(1, u64::MAX);
        let mut actual = expected.clone();
        for source in &sources {
            merge_provenance_into(&mut expected, source.clone());
        }
        merge_transfers(&mut actual, sources);
        assert_eq!(actual, expected, "transfer count {count}");
        assert!(actual.work_settles_only_claimed_sites());
        assert_eq!(actual.values_slice(), [ValueId::new(1).unwrap()]);
    }
}

#[test]
fn newest_operations_and_work_can_come_from_different_transfers() {
    let mut target = evidence(2, u64::MAX);
    let mut newest = evidence(3, 1);
    newest.clear_work();
    merge_transfers(&mut target, [evidence(2, 7), evidence(1, 3), newest]);
    assert_eq!(
        target.operations_slice(),
        [3, 1, 2].map(|identity| OperationId::new(identity).unwrap())
    );
    assert_eq!(
        target.edges_slice(),
        [1, 2, 3].map(|identity| EdgeId::new(identity).unwrap())
    );
    assert_eq!(
        target.obligations_slice(),
        [1, 2, 3].map(|identity| ObligationId::new(identity).unwrap())
    );
    assert_eq!(
        target
            .work_slice()
            .iter()
            .map(|item| item.units)
            .collect::<Vec<_>>(),
        [3, 1, u64::MAX, 2]
    );
    assert_eq!(target.values_slice(), [ValueId::new(2).unwrap()]);
}

#[test]
fn duplicate_claims_in_the_newest_source_remain_visible_to_validation() {
    for count in [1, 32] {
        let mut target = evidence(1, 3);
        let mut newest = evidence(1, 7);
        newest.extend_operations([OperationId::new(1).unwrap()]);
        let duplicate = newest.work_slice()[0];
        newest.push_work(duplicate);
        let mut sources: Vec<_> = (2..=count).map(|identity| evidence(identity, 1)).collect();
        sources.push(newest);
        merge_transfers(&mut target, sources);
        assert_eq!(target.operations_slice()[0], target.operations_slice()[1]);
        assert_eq!(target.work_slice()[0].units, 10);
        assert_eq!(target.work_slice()[2], duplicate);
        assert!(!target.work_settles_only_claimed_sites());
    }
}

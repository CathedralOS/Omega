// Unit tests for `admit_same_stack_contribution` validation, digest stability,
// and hosted foreign-frame commitment updates.

use super::*;
use terminal_psi::TerminalIdentityIndex;

fn candidate() -> SameStackContributionAdmissionCandidate {
    SameStackContributionAdmissionCandidate {
        provider_plan_report_identity: 17,
        provider_plan_commitment: SameStackProviderPlanCommitment::from_digest([7; 32]),
        requirement_identity: TerminalIdentityIndex(1),
        receipt: SameStackContributionAdmissionReceiptId::from_normalized_identity(19).unwrap(),
        bytes: 0,
        alignment: 16,
    }
}

#[test]
fn a_zero_byte_provider_leaf_keeps_its_exact_contribution() {
    let candidate = candidate();
    let admitted = admit_same_stack_contribution(
        candidate.clone(),
        candidate.provider_plan_report_identity,
        candidate.provider_plan_commitment,
        candidate.requirement_identity,
    )
    .unwrap();
    assert_eq!(admitted.bytes(), 0);
    assert_eq!(admitted.alignment(), 16);
    assert_eq!(admitted.receipt(), candidate.receipt);
    assert_eq!(
        admitted.provider_plan_commitment(),
        candidate.provider_plan_commitment
    );
    assert_eq!(
        admitted.requirement_identity(),
        candidate.requirement_identity
    );
    assert_eq!(
        admitted.report_identity().normalized_identity(),
        0x2c7194780071e676
    );
    assert_eq!(
        admitted.commitment().as_bytes(),
        [
            0xe4, 0x88, 0x6e, 0xe2, 0xd6, 0x1d, 0x84, 0xc9, 0x82, 0x01, 0xa9, 0x40, 0x86, 0xab,
            0xe7, 0xa1, 0x76, 0x88, 0xea, 0x46, 0xec, 0xdd, 0x9d, 0x25, 0xe3, 0x40, 0xa8, 0x32,
            0x18, 0xea, 0xc2, 0xd7
        ]
    );
}

#[test]
fn a_changed_plan_or_requirement_cannot_issue_the_contribution() {
    let candidate = candidate();
    for (report, commitment, requirement) in [
        (0, [7; 32], 1),
        (18, [7; 32], 1),
        (17, [0; 32], 1),
        (17, [9; 32], 1),
        (17, [7; 32], 0),
        (17, [7; 32], 2),
    ] {
        assert!(
            admit_same_stack_contribution(
                candidate.clone(),
                report,
                SameStackProviderPlanCommitment::from_digest(commitment),
                TerminalIdentityIndex(requirement),
            )
            .is_err()
        );
    }
}

#[test]
fn zero_receipts_and_invalid_alignment_are_refused() {
    assert!(SameStackContributionAdmissionReceiptId::from_normalized_identity(0).is_err());
    let candidate = candidate();
    for alignment in [0, 3] {
        let invalid = SameStackContributionAdmissionCandidate {
            alignment,
            ..candidate.clone()
        };
        assert!(
            admit_same_stack_contribution(
                invalid,
                17,
                candidate.provider_plan_commitment,
                candidate.requirement_identity,
            )
            .is_err()
        );
    }
}

#[test]
fn hosted_foreign_frames_update_commitment_and_preserve_canonical_set() {
    let candidate = candidate();
    let base = admit_same_stack_contribution(
        candidate.clone(),
        candidate.provider_plan_report_identity,
        candidate.provider_plan_commitment,
        candidate.requirement_identity,
    )
    .unwrap();
    let unchanged = base.clone().with_hosted_foreign_frames([]);
    assert_eq!(unchanged.commitment(), base.commitment());
    assert!(unchanged.hosted_foreign_frames().is_empty());

    let receipts_a = [[2u8; 32], [1u8; 32]];
    let receipts_b = [[3u8; 32]];
    let single_batch = base
        .clone()
        .with_hosted_foreign_frames([[3u8; 32], [1u8; 32], [2u8; 32], [1u8; 32]]);
    let incremental = base
        .clone()
        .with_hosted_foreign_frames(receipts_a)
        .with_hosted_foreign_frames(receipts_b);
    let reversed = base
        .clone()
        .with_hosted_foreign_frames(receipts_b)
        .with_hosted_foreign_frames(receipts_a);
    let repeated = incremental
        .clone()
        .with_hosted_foreign_frames(receipts_a)
        .with_hosted_foreign_frames(receipts_b);

    assert_ne!(incremental.commitment(), base.commitment());
    assert_eq!(
        incremental.hosted_foreign_frames(),
        &[[1u8; 32], [2u8; 32], [3u8; 32]][..]
    );
    assert_eq!(incremental, single_batch);
    assert_eq!(reversed, single_batch);
    assert_eq!(repeated, single_batch);
}

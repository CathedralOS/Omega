// Verifies non-zero sentinel enforcement on `WorkScheduleIdentity` and `PackageKeyIdentity`.

use super::{PackageKeyIdentity, WorkScheduleIdentity};

#[test]
fn work_schedule_identity_is_nonzero_and_separate_from_semantic_ids() {
    assert_eq!(WorkScheduleIdentity::new(0), None);
    assert_eq!(
        WorkScheduleIdentity::new(3)
            .expect("nonzero work schedule")
            .marker(),
        3
    );
}

#[test]
fn package_key_identity_rejects_the_reserved_zero_digest() {
    assert_eq!(PackageKeyIdentity::from_digest([0; 32]), None);

    let digest = [7; 32];
    assert_eq!(
        PackageKeyIdentity::from_digest(digest)
            .expect("nonzero package key identity")
            .digest(),
        digest
    );
}

// Tests `TerminalAuthorityDisposition` canonical wire-order validation, deduplication, subset checks, and missing-class reporting.

use super::*;
use record_storage::{RecordLimits, decode, encode};

#[test]
fn stored_dispositions_require_the_canonical_class_order() {
    // The stored record contains one vector of class tags.
    #[derive(Record)]
    struct StoredDisposition {
        classes: Vec<TerminalAuthorityClass>,
    }

    use TerminalAuthorityClass::{MachineControl, PortIo};
    let bytes = |classes| encode(&StoredDisposition { classes }, RecordLimits::default()).unwrap();
    for classes in [vec![], vec![MachineControl, PortIo]] {
        let value = TerminalAuthorityDisposition::from_classes(classes.clone());
        let stored = bytes(classes);
        assert_eq!(encode(&value, RecordLimits::default()).unwrap(), stored);
        assert_eq!(
            decode::<TerminalAuthorityDisposition>(&stored, RecordLimits::default()).unwrap(),
            value
        );
    }
    for classes in [vec![PortIo, MachineControl], vec![PortIo, PortIo]] {
        assert!(
            decode::<TerminalAuthorityDisposition>(&bytes(classes), RecordLimits::default())
                .is_err()
        );
    }
}

#[test]
fn disposition_bitmask_deduplicates_and_reports_first_missing_class() {
    use TerminalAuthorityClass::{FilesystemContentRead, MachineControl, PortIo};
    let wider = TerminalAuthorityDisposition::from_classes([
        PortIo,
        FilesystemContentRead,
        PortIo,
        MachineControl,
    ]);
    assert_eq!(
        wider.classes(),
        &[FilesystemContentRead, MachineControl, PortIo]
    );
    let narrower = TerminalAuthorityDisposition::from_classes([MachineControl, PortIo]);
    assert!(wider.contains_all(&narrower));
    assert!(!narrower.contains_all(&wider));
    assert_eq!(
        narrower.first_missing_class(&wider),
        Some(FilesystemContentRead)
    );
    assert_eq!(wider.first_missing_class(&narrower), None);
}

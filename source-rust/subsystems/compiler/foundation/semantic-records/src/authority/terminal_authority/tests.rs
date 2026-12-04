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

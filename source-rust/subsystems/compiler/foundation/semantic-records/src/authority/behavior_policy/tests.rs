// Verifies `TerminalAuthorityClass` canonical tag ordering, single-byte wire round-trips, and out-of-range tag rejection.

use super::TerminalAuthorityClass;
use record_storage::{RecordLimits, decode, encode};

#[test]
fn physical_policy_tags_preserve_retained_encoding() {
    use TerminalAuthorityClass::*;
    let expected = [
        FilesystemContentRead,
        FilesystemContentWrite,
        FilesystemMetadataQuery,
        DirectoryEnumeration,
        FilesystemNamespaceMutation,
        FilesystemMetadataMutation,
        ProcessOutput,
        ProcessTermination,
        MachineControl,
        PortIo,
        InterruptControl,
        InterruptEntry,
        RootMemoryAccess,
        ProcessInput,
        HostNetworkStack,
        OffMachineNetworkTransmit,
    ];
    assert_eq!(TerminalAuthorityClass::ALL, expected);
    for (tag, class) in expected.into_iter().enumerate() {
        let bytes = [u8::try_from(tag).expect("class tag fits in one byte")];
        assert_eq!(class.canonical_tag(), bytes[0]);
        assert_eq!(encode(&class, RecordLimits::default()).unwrap(), bytes);
        assert_eq!(
            decode::<TerminalAuthorityClass>(&bytes, RecordLimits::default()).unwrap(),
            class,
        );
    }
    for invalid_tag in [16, 255] {
        assert!(
            decode::<TerminalAuthorityClass>(&[invalid_tag], RecordLimits::default(),).is_err()
        );
    }
}

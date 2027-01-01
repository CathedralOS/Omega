// Unit tests for reference access-permission checks on projected places.

use super::*;

#[test]
fn projected_access_respects_each_reference_permission() {
    use StructuralAccess::{MutableBorrow, SharedBorrow, WriteOnlyBorrow};
    let machine = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    for requested in [SharedBorrow, MutableBorrow, WriteOnlyBorrow] {
        assert!(require_access(machine, source, MutableBorrow, requested).is_ok());
        assert_eq!(
            require_access(machine, source, SharedBorrow, requested).is_ok(),
            requested == SharedBorrow
        );
        assert_eq!(
            require_access(machine, source, WriteOnlyBorrow, requested).is_ok(),
            requested == WriteOnlyBorrow
        );
    }
}

#[test]
fn write_only_access_distinguishes_read_from_mutable_request() {
    use StructuralAccess::{MutableBorrow, SharedBorrow, WriteOnlyBorrow};
    let machine = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let read_err = require_access(machine, source, WriteOnlyBorrow, SharedBorrow)
        .expect_err("shared read through write-only access must be rejected");
    assert!(
        format!("{read_err:?}").contains("cannot read stored contents through write-only access"),
        "{read_err:?}"
    );
    let mutable_err = require_access(machine, source, WriteOnlyBorrow, MutableBorrow)
        .expect_err("mutable borrow through write-only access must be rejected");
    assert!(
        format!("{mutable_err:?}").contains(
            "this place requires mutable source access, and the reference it is reached through grants write-only access only"
        ),
        "{mutable_err:?}"
    );
}

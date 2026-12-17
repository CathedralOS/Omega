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

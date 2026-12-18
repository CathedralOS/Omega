// Unit tests for `descriptor_family` access compatibility on borrowed byte-sequence fields.

use super::{StructuralTypeShape, descriptor_family};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

#[test]
fn borrowed_byte_fields_preserve_declared_and_occurrence_access() {
    use StructuralAccess::{MutableBorrow, SharedBorrow, WriteOnlyBorrow};
    let view =
        |access| StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access });
    let shared = view(Some(SharedBorrow));
    let mutable = view(Some(MutableBorrow));
    let write_only = view(Some(WriteOnlyBorrow));
    let unspecified = view(None);
    assert!(descriptor_family(
        Some(&mutable),
        &shared,
        Some(MutableBorrow)
    ));
    assert!(descriptor_family(
        Some(&mutable),
        &write_only,
        Some(MutableBorrow)
    ));
    assert!(descriptor_family(
        Some(&unspecified),
        &mutable,
        Some(MutableBorrow)
    ));
    assert!(descriptor_family(
        Some(&shared),
        &unspecified,
        Some(SharedBorrow)
    ));
    assert!(!descriptor_family(
        Some(&shared),
        &mutable,
        Some(SharedBorrow)
    ));
    assert!(!descriptor_family(
        Some(&mutable),
        &mutable,
        Some(SharedBorrow)
    ));
}

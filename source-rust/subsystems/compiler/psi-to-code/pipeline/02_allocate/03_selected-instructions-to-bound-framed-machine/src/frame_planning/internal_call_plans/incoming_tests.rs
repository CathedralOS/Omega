// Unit tests verifying incoming structural parameter location classification for opaque borrows and owned indirect copies.

use super::*;
use calling_conventions::{MachineRegister, ValueShape};
use semantic_vocabulary::ScalarType;
use terminal_psi::StructuralAccess;

#[test]
fn an_opaque_borrowed_word_retains_its_incoming_pointer() {
    let register = MachineRegister::X86Rdx;
    let mut placement = ValuePlacement {
        shape: ValueShape::integer(8, 8),
        locations: vec![ValueLocation::Register {
            register,
            value_byte_offset: 0,
            byte_size: 8,
        }],
    };
    let source = StructuralSourceLocation::IncomingOpaquePointer {
        location: IndirectPointerLocation::Register(register),
    };
    let opaque = terminal_psi::StructuralTypeShape::Opaque;
    assert_eq!(
        incoming_location(StructuralAccess::SharedBorrow, &placement, &opaque).unwrap(),
        source
    );
    assert!(
        incoming_location(
            StructuralAccess::SharedBorrow,
            &placement,
            &terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        )
        .is_err()
    );
    assert!(incoming_location(StructuralAccess::Owned, &placement, &opaque).is_err());
    placement.shape = ValueShape::borrowed_reference(64, 16);
    assert!(incoming_location(StructuralAccess::SharedBorrow, &placement, &opaque).is_err());
}

#[test]
fn owned_indirect_location_keeps_owned_copy_meaning() {
    let register = MachineRegister::Aarch64X(0);
    let mut placement = ValuePlacement {
        shape: ValueShape::integer(16, 8),
        locations: vec![ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(register),
            copy_stack_byte_offset: Some(0),
            byte_size: 16,
            alignment: 8,
        }],
    };
    assert_eq!(
        incoming_location(
            StructuralAccess::Owned,
            &placement,
            &terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        )
        .unwrap(),
        StructuralSourceLocation::IncomingIndirectPointer { register }
    );
    let [ValueLocation::Indirect { pointer, .. }] = placement.locations.as_mut_slice() else {
        panic!("one indirect parameter");
    };
    *pointer = IndirectPointerLocation::Stack {
        stack_byte_offset: 32,
        alignment: 8,
    };
    assert_eq!(
        incoming_location(
            StructuralAccess::Owned,
            &placement,
            &terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        )
        .unwrap(),
        StructuralSourceLocation::IncomingIndirectStackPointer {
            stack_byte_offset: 32,
            alignment: 8
        }
    );
    placement.shape = ValueShape::integer(8, 8);
    assert!(
        incoming_location(
            StructuralAccess::Owned,
            &placement,
            &terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        )
        .is_err()
    );
}

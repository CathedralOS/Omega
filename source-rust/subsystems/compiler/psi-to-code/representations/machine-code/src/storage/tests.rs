// Unit tests ensuring only direct local stack residence reports a stack home offset.

use super::{MachineRegister, StructuralSourceLocation};

#[test]
fn only_local_stack_residence_supplies_a_stack_home_offset() {
    assert_eq!(
        StructuralSourceLocation::Stack { byte_offset: 32 }.stack_byte_offset(),
        Some(32)
    );
    for source in [
        StructuralSourceLocation::IncomingIndirectPointer {
            register: MachineRegister::X86Rcx,
        },
        StructuralSourceLocation::IncomingIndirectStackPointer {
            stack_byte_offset: 32,
            alignment: 8,
        },
        StructuralSourceLocation::IncomingBorrowedPointer {
            location: calling_conventions::IndirectPointerLocation::Register(
                MachineRegister::Aarch64X(0),
            ),
        },
        StructuralSourceLocation::IncomingBorrowedPointer {
            location: calling_conventions::IndirectPointerLocation::Stack {
                stack_byte_offset: 32,
                alignment: 8,
            },
        },
    ] {
        assert_eq!(source.stack_byte_offset(), None, "{source:?}");
    }
}

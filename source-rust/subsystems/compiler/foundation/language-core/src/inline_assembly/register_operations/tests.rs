// Unit tests verifying `AsmRegisterOperation` catalog tags, intrinsic lookups,
// carrier signatures, and authority predicates in `register_operations.rs`.

use super::*;

#[test]
fn control_register_events_preserve_closed_catalog_identity_and_authority() {
    use crate::inline_assembly::AsmControlRegister;
    for control in [
        AsmControlRegister::Cr0,
        AsmControlRegister::Cr2,
        AsmControlRegister::Cr3,
        AsmControlRegister::Cr4,
    ] {
        let register = AsmSystemRegister::Control(control);
        let read = AsmRegisterOperation::SystemRead(register);
        assert_eq!(
            AsmRegisterOperation::from_intrinsic_name(control.read_intrinsic_name()),
            Some(read)
        );
        assert_eq!(
            AsmRegisterOperation::from_catalog_tag(read.catalog_tag()),
            Some(read)
        );
        assert!(read.requires_service_authority());
        assert_eq!(read.result_carrier(), Some(AsmRegisterCarrier::U64));
        assert!(read.input_carriers().is_empty());
        let write = AsmRegisterOperation::SystemWrite(register);
        assert_eq!(
            write.is_admitted(),
            control.write_intrinsic_name().is_some()
        );
        assert_eq!(
            AsmRegisterOperation::from_catalog_tag(write.catalog_tag()),
            write.is_admitted().then_some(write)
        );
        if let Some(name) = control.write_intrinsic_name() {
            assert_eq!(AsmRegisterOperation::from_intrinsic_name(name), Some(write));
            assert_eq!(write.input_carriers(), &[AsmRegisterCarrier::U64]);
            assert_eq!(write.result_carrier(), None);
            assert!(write.requires_service_authority());
        }
    }
}

#[test]
fn x86_register_signatures_retain_exact_carriers_and_catalog_identity() {
    use AsmRegisterCarrier::*;
    for (name, operation, inputs, result) in [
        (
            "asm#hlt",
            AsmRegisterOperation::ProcessorHalt,
            &[][..],
            None,
        ),
        (
            "asm#swapgs",
            AsmRegisterOperation::SwapGsBase,
            &[][..],
            None,
        ),
        (
            "asm#cli",
            AsmRegisterOperation::InterruptControl(AsmInterruptControlKind::Disable),
            &[][..],
            None,
        ),
        (
            "asm#sti",
            AsmRegisterOperation::InterruptControl(AsmInterruptControlKind::Enable),
            &[][..],
            None,
        ),
        (
            "asm#port_in",
            AsmRegisterOperation::PortRead,
            &[U16][..],
            Some(U8),
        ),
        (
            "asm#port_out",
            AsmRegisterOperation::PortWrite,
            &[U16, U8][..],
            None,
        ),
        (
            "asm#port_in16",
            AsmRegisterOperation::PortRead16,
            &[U16][..],
            Some(U16),
        ),
        (
            "asm#port_out16",
            AsmRegisterOperation::PortWrite16,
            &[U16, U16][..],
            None,
        ),
        (
            "asm#port_in32",
            AsmRegisterOperation::PortRead32,
            &[U16][..],
            Some(U32),
        ),
        (
            "asm#port_out32",
            AsmRegisterOperation::PortWrite32,
            &[U16, U32][..],
            None,
        ),
        (
            "asm#rdmsr",
            AsmRegisterOperation::ModelSpecificRead,
            &[U32][..],
            Some(U64),
        ),
        (
            "asm#wrmsr",
            AsmRegisterOperation::ModelSpecificWrite,
            &[U32, U64][..],
            None,
        ),
        (
            "asm#rdtsc",
            AsmRegisterOperation::TimeStampCounterRead,
            &[][..],
            Some(U64),
        ),
    ] {
        assert_eq!(
            AsmRegisterOperation::from_intrinsic_name(name),
            Some(operation)
        );
        assert_eq!(
            AsmRegisterOperation::from_catalog_tag(operation.catalog_tag()),
            Some(operation)
        );
        assert_eq!(operation.input_carriers(), inputs);
        assert_eq!(operation.result_carrier(), result);
        assert_eq!(
            operation.target_applicability(),
            AsmTargetApplicability::X86_64
        );
    }
    assert!(!AsmRegisterOperation::TimeStampCounterRead.requires_service_authority());
    assert!(AsmRegisterOperation::PortRead16.requires_service_authority());
    assert!(AsmRegisterOperation::PortWrite16.requires_service_authority());
    assert!(AsmRegisterOperation::PortRead32.requires_service_authority());
    assert!(AsmRegisterOperation::PortWrite32.requires_service_authority());
    let entry_write = AsmRegisterOperation::ModelSpecificEntryWrite;
    assert_eq!(
        AsmRegisterOperation::from_catalog_tag(entry_write.catalog_tag()),
        Some(entry_write)
    );
    assert_eq!(entry_write.input_carriers(), &[U32]);
    assert_eq!(entry_write.result_carrier(), None);
    assert!(entry_write.requires_service_authority());
    assert!(entry_write.is_admitted());
    assert_eq!(
        entry_write.target_applicability(),
        AsmTargetApplicability::X86_64
    );
    for tag in [0x206, 0x304, 0x404, u16::MAX] {
        assert_eq!(AsmRegisterOperation::from_catalog_tag(tag), None);
    }
}

#[test]
fn software_interrupt_events_preserve_vector_and_catalog_identity() {
    for vector in [0u8, 32, 48, 128, 129, 255] {
        let interrupt_operation = AsmRegisterOperation::SoftwareInterrupt(vector);
        assert_eq!(interrupt_operation.catalog_tag(), 0x700 | u16::from(vector));
        assert_eq!(
            AsmRegisterOperation::from_catalog_tag(interrupt_operation.catalog_tag()),
            Some(interrupt_operation)
        );
        assert!(interrupt_operation.input_carriers().is_empty());
        assert_eq!(interrupt_operation.result_carrier(), None);
        assert!(interrupt_operation.requires_service_authority());
        assert!(interrupt_operation.is_admitted());
        assert_eq!(
            interrupt_operation.target_applicability(),
            AsmTargetApplicability::X86_64
        );
    }
}

#[test]
fn direct_system_and_control_register_lookups_match_full_catalogs() {
    use crate::inline_assembly::AsmControlRegister;
    for control in AsmControlRegister::ALL {
        assert_eq!(
            AsmControlRegister::from_read_mnemonic(control.read_mnemonic()),
            Some(control)
        );
        assert_eq!(
            AsmControlRegister::from_read_intrinsic_name(control.read_intrinsic_name()),
            Some(control)
        );
        if let Some(write) = control.write_mnemonic() {
            assert_eq!(
                AsmControlRegister::from_write_mnemonic(write),
                Some(control)
            );
        }
        if let Some(write) = control.write_intrinsic_name() {
            assert_eq!(
                AsmControlRegister::from_write_intrinsic_name(write),
                Some(control)
            );
        }
    }
    for register in AsmSystemRegister::ALL {
        assert_eq!(
            AsmSystemRegister::from_catalog_id(register.catalog_id()),
            Some(register)
        );
        assert_eq!(
            AsmSystemRegister::from_read_mnemonic(register.read_mnemonic()),
            Some(register)
        );
        assert_eq!(
            AsmSystemRegister::from_read_intrinsic_name(register.read_intrinsic_name()),
            Some(register)
        );
        if let Some(write) = register.write_mnemonic() {
            assert_eq!(
                AsmSystemRegister::from_write_mnemonic(write),
                Some(register)
            );
        }
        if let Some(write) = register.write_intrinsic_name() {
            assert_eq!(
                AsmSystemRegister::from_write_intrinsic_name(write),
                Some(register)
            );
        }
    }
    assert_eq!(AsmSystemRegister::from_catalog_id(14), None);
}

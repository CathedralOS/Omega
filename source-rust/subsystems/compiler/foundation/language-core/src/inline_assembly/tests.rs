// Unit tests locking inline-assembly catalog contracts, refusal classes,
// architectural predicates, scratch register slots, and intrinsic-to-mnemonic
// mappings.

use super::{
    ArithmeticForm, AsmAuthorityRequirement, AsmCacheOperationKind, AsmCatalogEntry,
    AsmControlRegister, AsmFenceKind, AsmFlagsDataFlow, AsmFxStateOperation,
    AsmGlobalDescriptorTableOperation, AsmInstructionAvailability, AsmInstructionContract,
    AsmInstructionRefusal, AsmInstructionSerializationKind, AsmInstructionShape,
    AsmInterruptControlKind, AsmInterruptFlagEffect, AsmMemoryOrdering, AsmMemoryTransferKind,
    AsmOperandAccess, AsmPrivilegeExitKind, AsmSchedulingHintKind, AsmSystemRegister,
    AsmTargetApplicability, WordOperands, WordOperation, X86FlagsEnvironment, asm_catalog_entry,
    asm_intrinsic_mnemonic, is_canonical_fxsave_control_state, is_canonical_x86_address,
    is_canonical_x86_user_address, is_safe_x86_trap_rflags, is_valid_x86_cr3_root,
    is_valid_x86_iret_selectors, is_valid_x86_lstar_msr, is_valid_x86_star_msr, scratch_register,
};

#[test]
fn catalog_separates_user_and_deriver_availability() {
    let AsmCatalogEntry::Contract(hlt) = asm_catalog_entry("hlt").expect("hlt contract") else {
        panic!("hlt must be a contracted instruction");
    };
    assert_eq!(hlt.availability, AsmInstructionAvailability::UserChecked);
    assert_eq!(
        hlt.required_authority,
        AsmAuthorityRequirement::MachineOwner
    );

    let AsmCatalogEntry::Contract(iretq) = asm_catalog_entry("iretq").expect("iretq contract")
    else {
        panic!("iretq must be a contracted instruction");
    };
    assert_eq!(iretq.availability, AsmInstructionAvailability::UserChecked);
    assert_eq!(
        iretq.shape,
        AsmInstructionShape::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturn)
    );
    assert_eq!(
        iretq.required_authority,
        AsmAuthorityRequirement::MachineAndInterruptControl
    );
    assert_eq!(iretq.operands.len(), 5);

    for spelling in ["sysret", "sysretq"] {
        let AsmCatalogEntry::Contract(sysret) =
            asm_catalog_entry(spelling).expect("sysret contract")
        else {
            panic!("{spelling} must be a contracted instruction");
        };
        assert_eq!(sysret.availability, AsmInstructionAvailability::UserChecked);
        assert_eq!(
            sysret.shape,
            AsmInstructionShape::PrivilegeExit(AsmPrivilegeExitKind::SystemReturn)
        );
        assert_eq!(
            sysret.required_authority,
            AsmAuthorityRequirement::MachineAndInterruptControl
        );
        assert_eq!(sysret.operands.len(), 2);
        assert_eq!(sysret.clobbers, &["rcx", "r10", "r11"]);
    }

    for (spelling, op, expected_ty) in [
        ("fxsave64", AsmFxStateOperation::Save, "@mutable [u8; 512]"),
        ("fxrstor64", AsmFxStateOperation::Restore, "@[u8; 512]"),
    ] {
        let AsmCatalogEntry::Contract(fx) = asm_catalog_entry(spelling).expect("fx contract")
        else {
            panic!("{spelling} must be a contracted instruction");
        };
        assert_eq!(fx.availability, AsmInstructionAvailability::UserChecked);
        assert_eq!(fx.shape, AsmInstructionShape::FxState(op));
        assert_eq!(fx.required_authority, AsmAuthorityRequirement::None);
        assert_eq!(fx.operands.len(), 1);
        assert_eq!(fx.operands[0].expected_type_name, expected_ty);
        assert_eq!(fx.clobbers, &["r10"]);
    }

    let AsmCatalogEntry::Contract(eret) = asm_catalog_entry("eret").expect("eret contract") else {
        panic!("eret must be a contracted instruction");
    };
    assert_eq!(eret.availability, AsmInstructionAvailability::DeriverOnly);

    let AsmCatalogEntry::Contract(lidt) = asm_catalog_entry("lidt").expect("lidt contract") else {
        panic!("lidt must be a contracted instruction");
    };
    assert_eq!(lidt.availability, AsmInstructionAvailability::DeriverOnly);
    assert_eq!(lidt.shape, AsmInstructionShape::DescriptorTableLoad);
    assert_eq!(lidt.required_authority, AsmAuthorityRequirement::IdtControl);
    assert_eq!(lidt.operands.len(), 1);
    assert!(lidt.operands[0].requires_place());
    assert_eq!(lidt.operands[0].target_register, "r10");
    assert_eq!(lidt.clobbers, &["r10"]);
}

#[test]
fn x86_privilege_and_fxstate_architectural_predicates() {
    // CR3 page-aligned canonical physical address.
    assert!(is_valid_x86_cr3_root(0x0010_0000));
    assert!(is_valid_x86_cr3_root(0x000f_ffff_ffff_f000));
    assert!(!is_valid_x86_cr3_root(0x0010_0001)); // unaligned
    assert!(!is_valid_x86_cr3_root(0x0010_0000_0000_0000)); // > 52-bit physical
    assert!(!is_valid_x86_cr3_root(0xffff_8000_0010_0000)); // kernel virtual, not physical

    // Canonical addresses.
    assert!(is_canonical_x86_address(0x0000_7fff_ffff_ffff));
    assert!(is_canonical_x86_address(0xffff_8000_0000_0000));
    assert!(!is_canonical_x86_address(0x0000_8000_0000_0000));
    assert!(!is_canonical_x86_address(0xffff_7fff_ffff_ffff));
    assert!(is_canonical_x86_user_address(0x0000_0000_0040_1000));
    assert!(!is_canonical_x86_user_address(0xffff_8000_0000_0000));

    // Safe RFLAGS mask.
    assert!(is_safe_x86_trap_rflags(0x202));
    assert!(is_safe_x86_trap_rflags(0x002));
    assert!(!is_safe_x86_trap_rflags(0x000)); // missing bit 1
    assert!(!is_safe_x86_trap_rflags(0x3202)); // IOPL=3
    assert!(!is_safe_x86_trap_rflags(0x4202)); // NT=1
    assert!(!is_safe_x86_trap_rflags(0x20202)); // VM=1

    // Valid Ring-0 and Ring-3 IRET selectors.
    assert!(is_valid_x86_iret_selectors(0x08, 0x10)); // Ring 0
    assert!(is_valid_x86_iret_selectors(0x08, 0x00)); // Ring 0 null SS permitted in 64-bit
    assert!(is_valid_x86_iret_selectors(0x23, 0x1b)); // Ring 3
    assert!(!is_valid_x86_iret_selectors(0x00, 0x10)); // null CS
    assert!(!is_valid_x86_iret_selectors(0x23, 0x00)); // Ring 3 null SS
    assert!(!is_valid_x86_iret_selectors(0x23, 0x10)); // mismatched RPL
    assert!(!is_valid_x86_iret_selectors(0x09, 0x11)); // Ring 1 forbidden
    assert!(!is_valid_x86_iret_selectors(0x27, 0x1f)); // LDT TI=1 forbidden

    // Valid STAR / LSTAR MSRs.
    assert!(is_valid_x86_star_msr((0x0013u64 << 48) | (0x0008u64 << 32)));
    assert!(!is_valid_x86_star_msr(0x0013u64 << 48)); // null kernel CS
    assert!(!is_valid_x86_star_msr(
        (0x0017u64 << 48) | (0x0008u64 << 32)
    )); // LDT TI=1
    assert!(is_valid_x86_lstar_msr(0xffff_8000_0010_0000));
    assert!(!is_valid_x86_lstar_msr(0));
    assert!(!is_valid_x86_lstar_msr(0x0000_8000_0000_0000)); // non-canonical

    // Canonical FXSAVE64 control state.
    let mut fx = [0u8; 512];
    fx[0] = 0x7f;
    fx[1] = 0x03;
    fx[24] = 0x80;
    fx[25] = 0x1f;
    assert!(is_canonical_fxsave_control_state(&fx));
    fx[24] = 0x81; // sticky exception flag bit 0 ignored
    assert!(is_canonical_fxsave_control_state(&fx));
    fx[25] = 0x00; // unmasked SSE exceptions -> non-canonical
    assert!(!is_canonical_fxsave_control_state(&fx));
}

#[test]
fn port_contracts_pin_operands_and_realized_clobbers() {
    let AsmCatalogEntry::Contract(out) = asm_catalog_entry("out").expect("out contract") else {
        panic!("out must be a contracted instruction");
    };
    assert_eq!(out.target, AsmTargetApplicability::X86_64);
    assert_eq!(out.required_authority, AsmAuthorityRequirement::PortIo);
    assert_eq!(
        out.operands
            .iter()
            .map(|operand| (
                operand.role,
                operand.target_register,
                operand.access,
                operand.expected_type_name,
            ))
            .collect::<Vec<_>>(),
        vec![
            ("port", "dx", AsmOperandAccess::Read, "u16"),
            ("value", "al", AsmOperandAccess::Read, "u8"),
        ]
    );
    assert_eq!(out.clobbers, &["rax", "rdx", "r10", "r11", "r15"]);

    let AsmCatalogEntry::Contract(input) = asm_catalog_entry("in").expect("in contract") else {
        panic!("in must be a contracted instruction");
    };
    assert_eq!(
        input
            .operands
            .iter()
            .map(|operand| (
                operand.role,
                operand.target_register,
                operand.access,
                operand.expected_type_name,
            ))
            .collect::<Vec<_>>(),
        vec![
            ("destination", "al", AsmOperandAccess::Write, "u8"),
            ("port", "dx", AsmOperandAccess::Read, "u16"),
        ]
    );
    assert_eq!(input.clobbers, &["rax", "rdx", "r10", "r15"]);
}

#[test]
fn flags_contracts_are_explicit_and_stack_balanced_by_lowering() {
    let AsmCatalogEntry::Contract(snapshot) = asm_catalog_entry("pushfq").expect("pushfq contract")
    else {
        panic!("pushfq must be contracted");
    };
    assert_eq!(snapshot.required_authority, AsmAuthorityRequirement::None);
    assert_eq!(
        snapshot.flags_data_flow,
        AsmFlagsDataFlow::SnapshotToOperand
    );
    assert_eq!(snapshot.operands[0].access, AsmOperandAccess::Write);
    assert_eq!(snapshot.operands[0].expected_type_name, "u64");
    assert_eq!(snapshot.clobbers, &["r10", "r15"]);

    let AsmCatalogEntry::Contract(restore) = asm_catalog_entry("popfq").expect("popfq contract")
    else {
        panic!("popfq must be contracted");
    };
    assert_eq!(
        restore.required_authority,
        AsmAuthorityRequirement::MachineOwner
    );
    assert_eq!(
        restore.flags_data_flow,
        AsmFlagsDataFlow::RestoreFromOperand
    );
    assert_eq!(
        restore.interrupt_flag_effect,
        AsmInterruptFlagEffect::RestoreFromOperand
    );
    assert_eq!(restore.operands[0].access, AsmOperandAccess::ReadPlace);
    assert_eq!(restore.clobbers, &["r10", "r15"]);
}

#[test]
fn x86_flags_environment_validates_reserved_bits_and_restores_arithmetic_only() {
    let image: u64 = 0x246;
    let mut environment = X86FlagsEnvironment::new(image).expect("valid host image");
    assert_eq!(environment.snapshot(), image);
    assert!(X86FlagsEnvironment::new(image & !2).is_err());
    assert!(X86FlagsEnvironment::new(image | 8).is_err());
    assert!(X86FlagsEnvironment::new(image | (1 << 22)).is_err());
    environment.restore_arithmetic_bits(!0u64);
    assert_eq!(environment.snapshot(), (image & !0x8d5) | 0x8d5);
    environment.restore_arithmetic_bits(0);
    assert_eq!(environment.snapshot(), image & !0x8d5);
}

#[test]
fn msr_contracts_pin_structured_value_flow_and_machine_authority() {
    let AsmCatalogEntry::Contract(read) = asm_catalog_entry("rdmsr").expect("rdmsr contract")
    else {
        panic!("rdmsr must be contracted");
    };
    assert_eq!(read.target, AsmTargetApplicability::X86_64);
    assert_eq!(
        read.required_authority,
        AsmAuthorityRequirement::MachineOwner
    );
    assert_eq!(read.operands[0].access, AsmOperandAccess::Write);
    assert_eq!(read.operands[0].target_register, "edx:eax");
    assert_eq!(read.operands[1].expected_type_name, "u32");
    assert_eq!(read.clobbers, &["rax", "rcx", "rdx", "r10", "r11", "r15"]);

    let AsmCatalogEntry::Contract(write) = asm_catalog_entry("wrmsr").expect("wrmsr contract")
    else {
        panic!("wrmsr must be contracted");
    };
    assert_eq!(
        write.required_authority,
        AsmAuthorityRequirement::MachineOwner
    );
    assert_eq!(write.operands[0].target_register, "ecx");
    assert_eq!(write.operands[1].expected_type_name, "u64");
    assert_eq!(write.clobbers, &["rax", "rcx", "rdx", "r10", "r11", "r15"]);
}

#[test]
fn control_register_contracts_pin_exact_u64_flow_and_machine_authority() {
    for register in [
        AsmControlRegister::Cr0,
        AsmControlRegister::Cr2,
        AsmControlRegister::Cr3,
        AsmControlRegister::Cr4,
    ] {
        let AsmCatalogEntry::Contract(read) =
            asm_catalog_entry(register.read_mnemonic()).expect("control-register read contract")
        else {
            panic!("control-register read must be contracted");
        };
        assert_eq!(
            read.shape,
            AsmInstructionShape::ControlRegisterRead(register)
        );
        assert_eq!(read.target, AsmTargetApplicability::X86_64);
        assert_eq!(
            read.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(read.operands[0].access, AsmOperandAccess::Write);
        assert_eq!(read.operands[0].target_register, register.name());
        assert_eq!(read.operands[0].expected_type_name, "u64");
        assert_eq!(read.clobbers, &["r10", "r15"]);
    }

    for register in [
        AsmControlRegister::Cr0,
        AsmControlRegister::Cr3,
        AsmControlRegister::Cr4,
    ] {
        let mnemonic = register
            .write_mnemonic()
            .expect("writable control register");
        let AsmCatalogEntry::Contract(write) =
            asm_catalog_entry(mnemonic).expect("control-register write contract")
        else {
            panic!("control-register write must be contracted");
        };
        assert_eq!(
            write.shape,
            AsmInstructionShape::ControlRegisterWrite(register)
        );
        assert_eq!(
            write.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(write.operands[0].access, AsmOperandAccess::Read);
        assert_eq!(write.operands[0].target_register, register.name());
        assert_eq!(write.operands[0].expected_type_name, "u64");
        assert_eq!(write.clobbers, &["rax", "r10", "r11", "r15"]);
    }

    assert_eq!(asm_catalog_entry("write_cr2"), None);
}

#[test]
fn system_register_contracts_pin_exact_u64_flow_and_machine_authority() {
    for register in AsmSystemRegister::ALL
        .into_iter()
        .filter(|register| register.target_applicability() == AsmTargetApplicability::Aarch64)
    {
        let AsmCatalogEntry::Contract(read) =
            asm_catalog_entry(register.read_mnemonic()).expect("system-register read contract")
        else {
            panic!("system-register read must be contracted");
        };
        assert_eq!(
            read.shape,
            AsmInstructionShape::SystemRegisterRead(register)
        );
        assert_eq!(read.target, AsmTargetApplicability::Aarch64);
        assert_eq!(
            read.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(read.operands[0].access, AsmOperandAccess::Write);
        assert_eq!(read.operands[0].target_register, register.name());
        assert_eq!(read.operands[0].expected_type_name, "u64");
        assert_eq!(read.clobbers, &["x9", "x15"]);
    }

    for register in AsmSystemRegister::ALL.into_iter().filter(|register| {
        register.target_applicability() == AsmTargetApplicability::Aarch64
            && register.write_mnemonic().is_some()
    }) {
        let mnemonic = register.write_mnemonic().expect("writable system register");
        let AsmCatalogEntry::Contract(write) =
            asm_catalog_entry(mnemonic).expect("system-register write contract")
        else {
            panic!("system-register write must be contracted");
        };
        assert_eq!(
            write.shape,
            AsmInstructionShape::SystemRegisterWrite(register)
        );
        assert_eq!(write.target, AsmTargetApplicability::Aarch64);
        assert_eq!(
            write.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(write.operands[0].access, AsmOperandAccess::Read);
        assert_eq!(write.operands[0].target_register, register.name());
        assert_eq!(write.operands[0].expected_type_name, "u64");
        assert_eq!(write.clobbers, &["x9", "x10", "x11", "x15"]);
    }

    assert_eq!(asm_catalog_entry("write_esr_el1"), None);
    assert_eq!(asm_catalog_entry("write_far_el1"), None);
}

#[test]
fn packed_integer_mnemonics_name_their_x86_contract_declarations() {
    use crate::sealed_intrinsics::PackedIntegerPrimitive;
    for primitive in PackedIntegerPrimitive::ALL {
        let mnemonic = primitive.mnemonic();
        assert_eq!(
            PackedIntegerPrimitive::from_mnemonic(mnemonic),
            Some(primitive)
        );
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(
            contract.shape,
            AsmInstructionShape::PackedInteger(primitive)
        );
        let target = match mnemonic {
            "pclmulqdq" | "aesenc" | "aesenclast" | "aesdec" | "aesdeclast" | "sha256msg1"
            | "sha256msg2" | "sha256rnds2" => AsmTargetApplicability::X86_64,
            "pmull" | "pmull2" | "aese" | "aesd" | "aesmc" | "sha256su0" | "sha256h"
            | "sha256h2" | "sha256su1" | "eor3" | "bcax" | "rax1" => {
                AsmTargetApplicability::Aarch64
            }
            _ => AsmTargetApplicability::Any,
        };
        assert_eq!(contract.target, target);
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert!(contract.clobbers.is_empty());
        let row = crate::sealed_intrinsics::SealedIntrinsicCatalog::match_declaration(
            std::path::Path::new("hardware/assembly_packed_integer.omg"),
            mnemonic,
            |source| source == crate::bundled_files::BundledFile::CoreAssemblyPackedInteger,
        );
        assert_eq!(
            row,
            Some(
                crate::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                    crate::sealed_intrinsics::CompilerPrimitive::PackedInteger(primitive)
                )
            )
        );
    }
    // `movq` stays the scalar register move; the vector load is `vmovq`.
    assert!(matches!(
        asm_catalog_entry("movq"),
        Some(AsmCatalogEntry::Contract(contract))
            if contract.shape == AsmInstructionShape::RegisterMove
    ));
}

#[test]
fn register_move_contracts_delegate_operand_checking_to_the_assignment() {
    for mnemonic in ["mov", "movq"] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("register-move contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(contract.shape, AsmInstructionShape::RegisterMove);
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert_eq!(contract.target, AsmTargetApplicability::Any);
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn addition_establishes_the_same_arithmetic_flag_flow_as_subtraction() {
    let Some(AsmCatalogEntry::Contract(addition)) = asm_catalog_entry("add") else {
        panic!("add retains a checked arithmetic contract");
    };
    let Some(AsmCatalogEntry::Contract(subtraction)) = asm_catalog_entry("sub") else {
        panic!("sub retains a checked arithmetic contract");
    };
    for (contract, operation) in [
        (addition, WordOperation::Add),
        (subtraction, WordOperation::Subtract),
    ] {
        assert_eq!(
            contract.shape,
            AsmInstructionShape::Arithmetic(ArithmeticForm {
                operation,
                operands: WordOperands::InPlace,
            })
        );
    }
    assert_eq!(addition.flags_data_flow, AsmFlagsDataFlow::ArithmeticResult);
    assert_eq!(addition.flags_data_flow, subtraction.flags_data_flow);
    assert_eq!(addition.target, AsmTargetApplicability::X86_64);
    assert_eq!(addition.clobbers, &["rflags"]);
    assert_eq!(
        addition.availability,
        AsmInstructionAvailability::UserChecked
    );
    assert_eq!(addition.required_authority, AsmAuthorityRequirement::None);
}

#[test]
fn catalog_names_semantic_refusal_classes() {
    let Some(AsmCatalogEntry::Contract(branch)) = asm_catalog_entry("jnz") else {
        panic!("jnz retains its checked zero-flag edge");
    };
    assert_eq!(
        branch.shape,
        AsmInstructionShape::ConditionalJump {
            test: super::FlagTest::Zero,
            when_set: false
        }
    );
    assert_eq!(branch.flags_data_flow, AsmFlagsDataFlow::ConditionalBranch);
    for mnemonic in [
        "retq", "retn", "retw", "retaa", "retab", "retf", "lret", "iret", "iretd", "iretw", "call",
        "callq", "callf", "lcall", "jmpq", "jmpf", "jmpl", "ljmp", "ljmpl", "br", "blr", "bl",
        "bx", "blx", "bc", "braa", "brab", "braaz", "brabz", "blraa", "blrab", "blraaz", "blrabz",
        "eretaa", "eretab", "drps", "cbz", "cbnz", "tbz", "tbnz", "loop", "loope", "loopne",
        "loopz", "loopnz", "jcxz", "jecxz", "jrcxz", "int1", "int3", "into",
    ] {
        assert_eq!(
            asm_catalog_entry(mnemonic),
            Some(AsmCatalogEntry::Refused(
                AsmInstructionRefusal::HiddenControlExit
            )),
            "{mnemonic} stays a hidden-exit refusal"
        );
    }
    assert!(matches!(
        asm_catalog_entry("int"),
        Some(AsmCatalogEntry::Contract(AsmInstructionContract {
            shape: AsmInstructionShape::SoftwareInterrupt,
            required_authority: AsmAuthorityRequirement::MachineAndInterruptControl,
            ..
        }))
    ));
    for mnemonic in [
        "ldpsw",
        "ldnp",
        "stnp",
        "push",
        "pop",
        "pushq",
        "popq",
        "pushw",
        "pushl",
        "pushf",
        "pushfd",
        "pusha",
        "pushal",
        "pushad",
        "popa",
        "popal",
        "popad",
        "popw",
        "popl",
        "popf",
        "popfd",
        "enter",
        "leave",
        "ldtr",
        "ldtrb",
        "ldtrh",
        "ldtrsb",
        "ldtrsh",
        "ldtrsw",
        "sttr",
        "sttrb",
        "sttrh",
        "ldapr",
        "ldaprb",
        "ldaprh",
        "ldaprsb",
        "ldaprsh",
        "ldaprsw",
        "ldapur",
        "ldapurb",
        "ldapurh",
        "ldapursb",
        "ldapursh",
        "ldapursw",
        "stlur",
        "stlurb",
        "stlurh",
        "ldlar",
        "ldlarb",
        "ldlarh",
        "stllr",
        "stllrb",
        "stllrh",
        "ldxr",
        "ldxrb",
        "ldxrh",
        "stxr",
        "stxrb",
        "stxrh",
        "ldaxr",
        "ldaxrb",
        "ldaxrh",
        "stlxr",
        "stlxrb",
        "stlxrh",
        "ldxp",
        "stxp",
        "ldaxp",
        "stlxp",
        "ldar",
        "ldarb",
        "ldarh",
        "stlr",
        "stlrb",
        "stlrh",
        "ld64b",
        "st64b",
        "st64bv",
        "st64bv0",
        "ld1",
        "st1",
        "ld2",
        "st2",
        "ld3",
        "st3",
        "ld4",
        "st4",
        "ld1r",
        "ld2r",
        "ld3r",
        "ld4r",
        "swpb",
        "swph",
        "swpab",
        "swpah",
        "swpalb",
        "swpalh",
        "swplb",
        "swplh",
        "casb",
        "cash",
        "casab",
        "casah",
        "caslb",
        "caslh",
        "casalb",
        "casalh",
        "casp",
        "caspa",
        "caspal",
        "caspl",
        "ldaddb",
        "ldaddh",
        "ldaddab",
        "ldaddah",
        "ldaddlb",
        "ldaddlh",
        "ldaddalb",
        "ldaddalh",
        "ldclrb",
        "ldclrh",
        "ldclrab",
        "ldclrah",
        "ldclrlb",
        "ldclrlh",
        "ldclralb",
        "ldclralh",
        "ldeorb",
        "ldeorh",
        "ldeorab",
        "ldeorah",
        "ldeorlb",
        "ldeorlh",
        "ldeoralb",
        "ldeoralh",
        "ldsetb",
        "ldseth",
        "ldsetab",
        "ldsetah",
        "ldsetlb",
        "ldsetlh",
        "ldsetalb",
        "ldsetalh",
        "ldsmax",
        "ldsmaxb",
        "ldsmaxh",
        "ldsmaxa",
        "ldsmaxab",
        "ldsmaxah",
        "ldsmaxl",
        "ldsmaxlb",
        "ldsmaxlh",
        "ldsmaxal",
        "ldsmaxalb",
        "ldsmaxalh",
        "ldsmin",
        "ldsminb",
        "ldsminh",
        "ldsmina",
        "ldsminab",
        "ldsminah",
        "ldsminl",
        "ldsminlb",
        "ldsminlh",
        "ldsminal",
        "ldsminalb",
        "ldsminalh",
        "ldumax",
        "ldumaxb",
        "ldumaxh",
        "ldumaxa",
        "ldumaxab",
        "ldumaxah",
        "ldumaxl",
        "ldumaxlb",
        "ldumaxlh",
        "ldumaxal",
        "ldumaxalb",
        "ldumaxalh",
        "ldumin",
        "lduminb",
        "lduminh",
        "ldumina",
        "lduminab",
        "lduminah",
        "lduminl",
        "lduminlb",
        "lduminlh",
        "lduminal",
        "lduminalb",
        "lduminalh",
        "staddb",
        "staddh",
        "staddlb",
        "staddlh",
        "stclrb",
        "stclrh",
        "stclrlb",
        "stclrlh",
        "steorb",
        "steorh",
        "steorlb",
        "steorlh",
        "stsetb",
        "stseth",
        "stsetlb",
        "stsetlh",
        "stsmax",
        "stsmaxb",
        "stsmaxh",
        "stsmaxl",
        "stsmaxlb",
        "stsmaxlh",
        "stsmin",
        "stsminb",
        "stsminh",
        "stsminl",
        "stsminlb",
        "stsminlh",
        "stumax",
        "stumaxb",
        "stumaxh",
        "stumaxl",
        "stumaxlb",
        "stumaxlh",
        "stumin",
        "stuminb",
        "stuminh",
        "stuminl",
        "stuminlb",
        "stuminlh",
        "xadd",
        "cmpxchg",
        "cmpxchg8b",
        "cmpxchg16b",
        "xlat",
        "xlatb",
        "lds",
        "les",
        "lss",
        "lfs",
        "lgs",
        "sidt",
        "movnti",
        "movntq",
        "movntdq",
        "movntdqa",
        "bound",
        "fxsave",
        "fxrstor",
        "xsave",
        "xsavec",
        "xsaves",
        "xsaveopt",
        "xrstor",
        "xrstors",
        "movs",
        "movsb",
        "movsw",
        "movsq",
        "lods",
        "lodsb",
        "lodsw",
        "lodsq",
        "lodsd",
        "stos",
        "stosb",
        "stosw",
        "stosq",
        "stosd",
        "scas",
        "scasb",
        "scasw",
        "scasq",
        "scasd",
        "cmps",
        "cmpsb",
        "cmpsw",
        "cmpsq",
        "ins",
        "outs",
        "insb",
        "insw",
        "insd",
        "outsb",
        "outsw",
        "outsd",
    ] {
        assert_eq!(
            asm_catalog_entry(mnemonic),
            Some(AsmCatalogEntry::Refused(
                AsmInstructionRefusal::UnmodeledMemoryAccess
            )),
            "{mnemonic} stays an unmodeled-memory refusal"
        );
    }
    for (mnemonic, operation) in [
        ("sgdt", AsmGlobalDescriptorTableOperation::Store),
        ("lgdt", AsmGlobalDescriptorTableOperation::Load),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("descriptor-table contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(
            contract.shape,
            AsmInstructionShape::GlobalDescriptorTable(operation),
            "{mnemonic}"
        );
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
    }
    for mnemonic in ["db", "svc", "hvc", "smc", "brk", "dsb"] {
        assert_eq!(
            asm_catalog_entry(mnemonic),
            None,
            "{mnemonic} stays an unknown mnemonic"
        );
    }
}

#[test]
fn writeback_scales_signed_byte_displacements_exactly() {
    use AsmMemoryTransferKind::{Load, StorePair};
    assert_eq!(
        super::resolve_asm_form("ldr", Some(2), Some("count")),
        asm_catalog_entry("ldr")
    );
    assert_eq!(Load.element_delta(32, -256), Some(-64));
    assert_eq!(Load.element_delta(64, 248), Some(31));
    assert_eq!(Load.element_delta(64, 256), None);
    assert_eq!(Load.element_delta(32, -1), None);
    assert_eq!(StorePair.element_delta(64, -512), Some(-64));
    assert_eq!(StorePair.element_delta(64, 504), Some(63));
    assert_eq!(StorePair.element_delta(32, 256), None);
    assert_eq!(StorePair.element_delta(64, -520), None);
    for name in [
        "ldur.pre",
        "sturb.post",
        "lea.pre",
        "ldr.pre.post",
        "stp.wb",
    ] {
        assert!(!matches!(
            asm_catalog_entry(name),
            Some(AsmCatalogEntry::Contract(_))
        ));
    }
}

#[test]
fn memory_transfer_contracts_pin_place_operands_and_operand_order() {
    for (mnemonic, kind) in [
        ("ldp", AsmMemoryTransferKind::LoadPair),
        ("stp", AsmMemoryTransferKind::StorePair),
        ("ldur", AsmMemoryTransferKind::Load),
        ("stur", AsmMemoryTransferKind::Store),
        ("ldr", AsmMemoryTransferKind::Load),
        ("str", AsmMemoryTransferKind::Store),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("memory-transfer contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(
            contract.shape,
            AsmInstructionShape::MemoryTransfer(kind, super::IndexMode::Direct)
        );
        assert_eq!(contract.target, AsmTargetApplicability::Aarch64);
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert_eq!(contract.memory_ordering, AsmMemoryOrdering::None);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
    for mnemonic in ["ldpsw", "ldxr", "stxrh", "ldar"] {
        assert_eq!(
            asm_catalog_entry(mnemonic),
            Some(AsmCatalogEntry::Refused(
                AsmInstructionRefusal::UnmodeledMemoryAccess
            )),
            "{mnemonic} stays an unmodeled-memory refusal"
        );
    }
}

#[test]
fn fence_contracts_pin_ordering_without_invented_clobbers() {
    for (mnemonic, kind) in [
        ("lfence", AsmFenceKind::Load),
        ("sfence", AsmFenceKind::Store),
        ("mfence", AsmFenceKind::Full),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("fence contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(contract.memory_ordering, AsmMemoryOrdering::Fence(kind));
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn pipeline_directive_contracts_pin_no_authority_and_no_clobbers() {
    macro_rules! row {
        ($name:literal => $kind:path => $target:ident) => {
            ($name, $kind, AsmTargetApplicability::$target)
        };
    }
    for (mnemonic, kind, target) in [
        row!("serialize" => AsmInstructionSerializationKind::Serialize => X86_64),
        (
            "isb",
            AsmInstructionSerializationKind::InstructionSynchronizationBarrier,
            AsmTargetApplicability::Aarch64,
        ),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("serialization contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(
            contract.shape,
            AsmInstructionShape::InstructionSerialization(kind)
        );
        assert_eq!(contract.target, target);
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert_eq!(contract.memory_ordering, AsmMemoryOrdering::None);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }

    for (mnemonic, kind, target) in [
        row!("pause" => AsmSchedulingHintKind::SpinPause => X86_64),
        row!("yield" => AsmSchedulingHintKind::Yield => Aarch64),
        row!("nop" => AsmSchedulingHintKind::Nop => Any),
        row!("wfe" => AsmSchedulingHintKind::WaitForEvent => Aarch64),
        row!("wfi" => AsmSchedulingHintKind::WaitForInterrupt => Aarch64),
        row!("sev" => AsmSchedulingHintKind::SendEvent => Aarch64),
        row!("sevl" => AsmSchedulingHintKind::SendEventLocal => Aarch64),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("scheduling-hint contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(contract.shape, AsmInstructionShape::SchedulingHint(kind));
        assert_eq!(contract.target, target);
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn cache_operation_contracts_pin_machine_owner_and_no_operands() {
    for (mnemonic, kind) in [
        ("wbinvd", AsmCacheOperationKind::WriteBackInvalidate),
        ("invd", AsmCacheOperationKind::Invalidate),
        ("wbnoinvd", AsmCacheOperationKind::WriteBackNoInvalidate),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("cache-operation contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(contract.shape, AsmInstructionShape::CacheOperation(kind));
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
        assert_eq!(
            contract.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn interrupt_control_contracts_pin_authority_and_delayed_sti_semantics() {
    for (mnemonic, flag_effect) in [
        ("cli", AsmInterruptFlagEffect::Disable),
        ("sti", AsmInterruptFlagEffect::EnableAfterNextInstruction),
    ] {
        let AsmCatalogEntry::Contract(contract) =
            asm_catalog_entry(mnemonic).expect("interrupt-control contract")
        else {
            panic!("{mnemonic} must be contracted");
        };
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
        assert_eq!(
            contract.required_authority,
            AsmAuthorityRequirement::MachineOwner
        );
        assert_eq!(contract.interrupt_flag_effect, flag_effect);
        assert!(contract.operands.is_empty());
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn every_intrinsic_name_answers_with_its_contracted_mnemonic() {
    let mut pairs: Vec<(&str, &str)> = vec![
        ("asm#hlt", "hlt"),
        ("asm#swapgs", "swapgs"),
        ("asm#port_out", "out"),
        ("asm#port_in", "in"),
        ("asm#pushfq", "pushfq"),
        ("asm#popfq", "popfq"),
        ("asm#rdmsr", "rdmsr"),
        ("asm#wrmsr", "wrmsr"),
    ];
    for kind in [AsmFenceKind::Load, AsmFenceKind::Store, AsmFenceKind::Full] {
        pairs.push((kind.intrinsic_name(), kind.mnemonic()));
    }
    for kind in [
        AsmInterruptControlKind::Disable,
        AsmInterruptControlKind::Enable,
    ] {
        pairs.push((kind.intrinsic_name(), kind.mnemonic()));
    }
    for kind in [
        AsmInstructionSerializationKind::Serialize,
        AsmInstructionSerializationKind::InstructionSynchronizationBarrier,
    ] {
        pairs.push((kind.intrinsic_name(), kind.mnemonic()));
    }
    for kind in [
        AsmSchedulingHintKind::SpinPause,
        AsmSchedulingHintKind::Yield,
        AsmSchedulingHintKind::Nop,
        AsmSchedulingHintKind::WaitForEvent,
        AsmSchedulingHintKind::WaitForInterrupt,
        AsmSchedulingHintKind::SendEvent,
        AsmSchedulingHintKind::SendEventLocal,
    ] {
        pairs.push((kind.intrinsic_name(), kind.mnemonic()));
    }
    for kind in [
        AsmCacheOperationKind::WriteBackInvalidate,
        AsmCacheOperationKind::Invalidate,
        AsmCacheOperationKind::WriteBackNoInvalidate,
    ] {
        pairs.push((kind.intrinsic_name(), kind.mnemonic()));
    }
    for register in [
        AsmControlRegister::Cr0,
        AsmControlRegister::Cr2,
        AsmControlRegister::Cr3,
        AsmControlRegister::Cr4,
    ] {
        pairs.push((register.read_intrinsic_name(), register.read_mnemonic()));
        if let Some(name) = register.write_intrinsic_name() {
            pairs.push((name, register.write_mnemonic().expect("writable")));
        }
    }
    for register in [
        AsmSystemRegister::SctlrEl1,
        AsmSystemRegister::TcrEl1,
        AsmSystemRegister::Ttbr0El1,
        AsmSystemRegister::Ttbr1El1,
        AsmSystemRegister::MairEl1,
        AsmSystemRegister::VbarEl1,
        AsmSystemRegister::TpidrEl1,
        AsmSystemRegister::EsrEl1,
        AsmSystemRegister::FarEl1,
    ] {
        pairs.push((register.read_intrinsic_name(), register.read_mnemonic()));
        if let Some(name) = register.write_intrinsic_name() {
            pairs.push((name, register.write_mnemonic().expect("writable")));
        }
    }
    assert_eq!(pairs.len(), 48, "one pair per asm intrinsic builtin");

    for (intrinsic_name, mnemonic) in pairs {
        assert_eq!(
            asm_intrinsic_mnemonic(intrinsic_name),
            Some(mnemonic),
            "{intrinsic_name} must answer with its source mnemonic"
        );
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            panic!("{mnemonic} must be a contracted catalog entry");
        };
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked,
            "{mnemonic} must be user-checked"
        );
    }

    for spelling in ["hlt", "in", "read_cr0", "max", "sqrt", "old", "asm#", ""] {
        assert_eq!(asm_intrinsic_mnemonic(spelling), None, "{spelling:?}");
    }
}

#[test]
fn zero_flag_branches_retain_polarity_without_effects_or_authority() {
    for (mnemonic, when_set) in [("jz", true), ("jnz", false)] {
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            panic!("zero-flag branch needs a catalog contract");
        };
        assert_eq!(
            contract.shape,
            AsmInstructionShape::ConditionalJump {
                test: super::FlagTest::Zero,
                when_set
            }
        );
        assert_eq!(
            contract.flags_data_flow,
            AsmFlagsDataFlow::ConditionalBranch
        );
        assert_eq!(
            contract.availability,
            AsmInstructionAvailability::UserChecked
        );
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
        assert_eq!(contract.required_authority, AsmAuthorityRequirement::None);
        assert!(contract.clobbers.is_empty());
    }
}

#[test]
fn arm_assembly_accepts_each_hosted_arm_target() {
    for target in ["linux_arm64", "macos_arm64", "windows_arm64"] {
        assert!(AsmTargetApplicability::Aarch64.accepts_target_name(target));
        assert!(!AsmTargetApplicability::X86_64.accepts_target_name(target));
    }
}

#[test]
fn word_forms_bind_inputs_independently_of_the_flag_operation() {
    use AsmTargetApplicability::{Aarch64, Any, X86_64};
    use WordOperation::{Add, BitwiseAnd, Subtract};
    for (name, target, operation, destination, left) in [
        ("add", X86_64, Add, Some(1), 1),
        ("sub", X86_64, Subtract, Some(1), 1),
        ("adds", Aarch64, Add, Some(1), 2),
        ("subs", Aarch64, Subtract, Some(1), 2),
        ("cmp", Any, Subtract, None, 1),
        ("test", X86_64, BitwiseAnd, None, 1),
    ] {
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(name) else {
            panic!("missing {name}");
        };
        let AsmInstructionShape::Arithmetic(form) = contract.shape else {
            panic!("wrong shape for {name}");
        };
        assert_eq!(contract.target, target);
        assert_eq!(form.operation, operation);
        assert_eq!(contract.flags_data_flow, AsmFlagsDataFlow::ArithmeticResult);
        let operands = [1, 2, 3, 4];
        let arity = left + 1;
        assert_eq!(
            form.bind(&operands[..arity]),
            Some((destination, left, arity))
        );
        assert_eq!(form.bind(&operands[..arity - 1]), None);
        assert_eq!(form.bind(&operands[..=arity]), None);
    }
}

#[test]
fn comparison_and_arm_local_edges_retain_catalog_target_demands() {
    let Some(AsmCatalogEntry::Contract(compare)) = asm_catalog_entry("cmp") else {
        panic!("comparison has a structured register contract");
    };
    assert_eq!(
        compare.shape,
        AsmInstructionShape::Arithmetic(ArithmeticForm {
            operation: WordOperation::Subtract,
            operands: WordOperands::FlagsOnly,
        })
    );
    assert_eq!(compare.flags_data_flow, AsmFlagsDataFlow::ArithmeticResult);
    assert_eq!(compare.required_authority, AsmAuthorityRequirement::None);
    for (mnemonic, shape) in [
        ("b", AsmInstructionShape::JumpState),
        (
            "b.eq",
            AsmInstructionShape::ConditionalJump {
                test: super::FlagTest::Zero,
                when_set: true,
            },
        ),
        (
            "b.ne",
            AsmInstructionShape::ConditionalJump {
                test: super::FlagTest::Zero,
                when_set: false,
            },
        ),
    ] {
        let Some(AsmCatalogEntry::Contract(branch)) = asm_catalog_entry(mnemonic) else {
            panic!("local branch retains its checked edge");
        };
        assert_eq!(branch.target, AsmTargetApplicability::Aarch64);
        assert_eq!(branch.shape, shape);
        assert!(branch.clobbers.is_empty());
    }
    assert_eq!(
        AsmTargetApplicability::X86_64.intersect(AsmTargetApplicability::Aarch64),
        None
    );
    assert_eq!(
        scratch_register("w28").map(|(_, target, clobber)| (target, clobber)),
        Some((AsmTargetApplicability::Aarch64, "x28"))
    );
    assert_eq!(scratch_register("w29"), None);
    assert_eq!(scratch_register("w30"), None);
}

#[test]
fn fence_event_identity_keeps_target_mask_and_authority_separate() {
    use super::AsmRegisterOperation;
    let mut tags = Vec::new();
    for kind in AsmFenceKind::ALL {
        let operation = AsmRegisterOperation::MemoryFence(kind);
        let tag = operation.catalog_tag();
        assert!(!tags.contains(&tag));
        tags.push(tag);
        assert_eq!(
            AsmRegisterOperation::from_catalog_tag(operation.catalog_tag()),
            Some(operation)
        );
        assert_eq!(
            AsmRegisterOperation::from_intrinsic_name(kind.intrinsic_name()),
            Some(operation)
        );
        assert!(!operation.requires_service_authority());
        assert!(operation.input_carriers().is_empty() && operation.result_carrier().is_none());
        assert_eq!(operation.target_applicability(), kind.target());
        let contract = super::AsmInstructionContract::memory_fence(kind);
        assert_eq!(contract.memory_ordering, AsmMemoryOrdering::Fence(kind));
        assert!(contract.clobbers.is_empty() && contract.operands.is_empty());
        assert_eq!(contract.target, kind.target());
    }
    assert_eq!(AsmRegisterOperation::from_catalog_tag(0x50e), None);
    for (tag, operation) in [
        (0x50a, AsmRegisterOperation::Aarch64ReadDit),
        (0x50b, AsmRegisterOperation::Aarch64EnableDit),
        (0x50c, AsmRegisterOperation::Aarch64RestoreDit),
        (0x50d, AsmRegisterOperation::Aarch64SpeculationBarrier),
    ] {
        assert_eq!(operation.catalog_tag(), tag);
        assert_eq!(AsmRegisterOperation::from_catalog_tag(tag), Some(operation));
        assert_eq!(
            operation.target_applicability(),
            AsmTargetApplicability::Aarch64
        );
        assert!(!operation.requires_service_authority());
    }
    for option in ["ish", "osh", "nsh", "0", "", "SY"] {
        assert_eq!(AsmFenceKind::from_aarch64_option(option), None);
    }
}

#[test]
fn cpu_hint_event_tags_are_portable_and_authority_free() {
    use super::AsmRegisterOperation;

    for (tag, operation) in [
        (0x506, AsmRegisterOperation::CpuPause),
        (
            0x507,
            AsmRegisterOperation::PrefetchRead { streaming: false },
        ),
        (
            0x508,
            AsmRegisterOperation::PrefetchRead { streaming: true },
        ),
        (0x509, AsmRegisterOperation::CpuNop),
    ] {
        assert_eq!(operation.catalog_tag(), tag);
        assert_eq!(AsmRegisterOperation::from_catalog_tag(tag), Some(operation));
        assert_eq!(
            operation.target_applicability(),
            AsmTargetApplicability::Any
        );
        assert!(!operation.requires_service_authority());
        assert!(operation.result_carrier().is_none());
        assert!(operation.is_admitted());
    }
    assert_eq!(
        AsmRegisterOperation::from_intrinsic_name("asm#nop"),
        Some(AsmRegisterOperation::CpuNop)
    );
    assert!(AsmRegisterOperation::CpuNop.input_carriers().is_empty());
}

#[test]
fn ordinary_scalar_result_matches_native_calling_conventions() {
    use super::{ASM_SCRATCH_SLOT_COUNT, AsmRegisterView};
    use crate::native_call::{NativeCallingConvention, target_platform};

    let targets = [
        "linux_x86_64",
        "macos_x86_64",
        "windows_x86_64",
        "uefi_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_arm64",
    ];
    for slot in 0..ASM_SCRATCH_SLOT_COUNT {
        let Some(view) = AsmRegisterView::from_scratch_slot(slot) else {
            continue;
        };
        for target in targets {
            let (architecture, format) = target_platform(target).expect("known native target");
            let convention = NativeCallingConvention::for_target(architecture, format);
            let expected = convention.integer_result_registers().first() == Some(&view.parent());
            let actual =
                view.target().accepts_target_name(target) && view.is_ordinary_scalar_result();
            assert_eq!(
                actual,
                expected,
                "mismatch for view `{}` on target `{target}`",
                view.name()
            );
        }
    }
}

#[test]
fn arithmetic_chains_define_only_their_own_status_bits() {
    use super::{FlagEffects as Flag, ProductForm};
    use crate::cpu_features::{CpuFeature, X86TargetFeature};
    for (mnemonic, reads, defines, undefined, feature) in [
        (
            "adcx",
            Flag::CARRY,
            Flag::CARRY,
            0,
            Some(X86TargetFeature::Adx),
        ),
        (
            "adox",
            Flag::OVERFLOW,
            Flag::OVERFLOW,
            0,
            Some(X86TargetFeature::Adx),
        ),
        ("adcs", Flag::CARRY, Flag::NZCV, 0, None),
        ("test", 0, Flag::STATUS & !16, 16, None),
        ("subs", 0, Flag::NZCV, 0, None),
    ] {
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            panic!("{mnemonic}")
        };
        let AsmInstructionShape::Arithmetic(form) = contract.shape else {
            panic!("{mnemonic}")
        };
        let effects = form.operation.flags(contract.target);
        assert_eq!(
            effects,
            Flag {
                reads,
                defines,
                undefined
            }
        );
        assert_eq!(
            effects.preserves(Flag::ZERO),
            matches!(mnemonic, "adcx" | "adox")
        );
        assert_eq!(contract.word_feature(), feature.map(CpuFeature::X86_64));
    }
    for (mnemonic, form, feature) in [
        ("mulx", ProductForm::Split, Some(X86TargetFeature::Bmi2)),
        ("umulh", ProductForm::High, None),
    ] {
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            panic!("{mnemonic}")
        };
        assert_eq!(contract.shape, AsmInstructionShape::Product(form));
        assert_eq!(contract.word_feature(), feature.map(CpuFeature::X86_64));
        assert_eq!(contract.flags_data_flow, AsmFlagsDataFlow::None);
    }
}

// Count distinct contracts, so spelling aliases do not inflate coverage.
// These are exposure classes, not evidence of a successful target build.
#[test]
fn atomic_ordering_and_result_roles_are_checked_together() {
    use super::{AtomicResult, AtomicUpdate};
    use crate::atomic::MemoryOrdering::*;
    use crate::cpu_features::{Aarch64TargetFeature, CpuFeature};
    for (suffix, ordering) in [
        ("", NoOrdering),
        ("a", Receive),
        ("l", Publish),
        ("al", ReceivePublish),
    ] {
        let Some(AsmCatalogEntry::Contract(compare)) = asm_catalog_entry(&format!("cas{suffix}"))
        else {
            panic!("missing cas{suffix}")
        };
        let AsmInstructionShape::Atomic(access) = compare.shape else {
            panic!("missing compare-exchange")
        };
        assert_eq!(access.update, AtomicUpdate::CompareExchange);
        assert_eq!(access.result, AtomicResult::ReplaceExpected);
        assert_eq!(access.ordering, ordering);
        assert_eq!(
            access.failure_ordering(),
            if suffix.contains('a') {
                Receive
            } else {
                NoOrdering
            }
        );
        assert_eq!(
            compare.word_feature(),
            Some(CpuFeature::Aarch64(Aarch64TargetFeature::Lse))
        );
        for (name, update) in [
            ("swp", AtomicUpdate::Exchange),
            ("ldadd", AtomicUpdate::Add),
            ("ldclr", AtomicUpdate::Clear),
            ("ldset", AtomicUpdate::Set),
            ("ldeor", AtomicUpdate::Toggle),
        ] {
            let Some(AsmCatalogEntry::Contract(form)) =
                asm_catalog_entry(&format!("{name}{suffix}"))
            else {
                panic!("missing {name}{suffix}")
            };
            let AsmInstructionShape::Atomic(access) = form.shape else {
                panic!("missing atomic action")
            };
            assert_eq!(
                (access.update, access.result, access.ordering),
                (update, AtomicResult::Separate, ordering)
            );
            assert_eq!(
                form.word_feature(),
                Some(CpuFeature::Aarch64(Aarch64TargetFeature::Lse))
            );
        }
    }
    for invalid in [
        "xadd",
        "ldcas",
        "stcas",
        "casla",
        "ldswp",
        "stswp",
        "swpla",
        "stadda",
        "stclral",
        "ldsetb",
        "stseth",
        "lock.xchg",
    ] {
        assert!(
            !matches!(
                asm_catalog_entry(invalid),
                Some(AsmCatalogEntry::Contract(_))
            ),
            "{invalid}"
        );
    }
}

#[test]
fn catalog_exposure_counts_distinguish_aliases_and_refused_forms() {
    use crate::sealed_intrinsics::PackedIntegerPrimitive;
    use AsmInstructionShape::*;

    let ordinary = "lock.cmpxchg cas casa casl casal xchg lock.xadd swp swpa swpl swpal ldadd ldadda ldaddl ldaddal ldclr ldclra ldclrl ldclral ldeor ldeora ldeorl ldeoral ldset ldseta ldsetl ldsetal stadd staddl stclr stclrl steor steorl stset stsetl \
        setz sete setnz setne setb setc setnae setae setnb setnc seto setno sets setns setp setpe setnp setpo setl setnge setge setnl setle setng setg setnle setbe setna seta setnbe \
        ldr.pre ldr.post str.pre str.post ldp.pre ldp.post stp.pre stp.post ldrb.pre ldrb.post ldrh.pre ldrh.post ldrsb.pre ldrsb.post ldrsh.pre ldrsh.post ldrsw.pre ldrsw.post strb.pre strb.post strh.pre strh.post \
        ldrb ldurb ldrh ldurh ldrsb ldursb ldrsh ldursh ldrsw ldursw strb sturb strh sturh popcnt lzcnt tzcnt shl sal shr sar rol shlx shrx sarx rorx bswap not rev mvn clz rbit mul udiv sdiv lslv lsrv asrv rorv lsl lsr asr ror cmovz cmove cmovnz cmovne cmovb cmovc cmovnae cmovae cmovnb cmovnc cmovo cmovno cmovs cmovns cmovp cmovpe cmovnp cmovpo cmovl cmovnge cmovge cmovnl cmovle cmovng cmovg cmovnle cmovbe cmovna cmova cmovnbe \
        and or xor orr eor imul mulx umulh div idiv adcx adox adcs add sub test adds subs cmp b jz je jnz jne b.eq b.ne jb jc jnae jae jnb jnc b.cs b.hs b.cc b.lo jo jno b.vs b.vc js jns b.mi b.pl jp jpe jnp jpo jl jnge jge jnl b.lt b.ge jle jng jg jnle b.le b.gt jbe jna ja jnbe b.ls b.hi jmp hlt \
        swapgs int out in outw inw outl inl rdtsc lfence sfence mfence dmb cli sti popfq \
        rdmsr wrmsr serialize isb pause yield nop wfe wfi sev sevl wbinvd invd wbnoinvd \
        sgdt lgdt lidt fxsave64 fxrstor64 iretq sysret sysretq eret ret mov movq lea ldp stp ldur stur ldr \
        str";
    let names = ordinary
        .split_ascii_whitespace()
        .chain(
            AsmSystemRegister::ALL
                .into_iter()
                .flat_map(|register| [Some(register.read_mnemonic()), register.write_mnemonic()])
                .flatten()
                .filter(|name| *name != "popfq"),
        )
        .chain(
            PackedIntegerPrimitive::ALL
                .iter()
                .map(|primitive| primitive.mnemonic()),
        );
    let mut spellings = 0;
    let mut contracts = Vec::new();
    for mnemonic in names {
        let Some(AsmCatalogEntry::Contract(form)) = asm_catalog_entry(mnemonic) else {
            panic!("missing instruction contract for {mnemonic}");
        };
        spellings += 1;
        if !contracts.contains(&form) {
            contracts.push(form);
        }
    }
    for name in ["and", "add", "sub"] {
        let Some(AsmCatalogEntry::Contract(form)) = super::resolve_asm_form(name, Some(3), None)
        else {
            panic!("missing three-register form for {name}");
        };
        assert_eq!(form.target, AsmTargetApplicability::Aarch64);
        assert_eq!(form.flags_data_flow, AsmFlagsDataFlow::None);
        assert!(!contracts.contains(&form));
        contracts.push(form);
    }
    let Some(AsmCatalogEntry::Contract(rotate)) = super::resolve_asm_form("ror", Some(2), None)
    else {
        panic!("missing x86 rotate");
    };
    assert_eq!(rotate.target, AsmTargetApplicability::X86_64);
    assert_eq!(rotate.flags_data_flow, AsmFlagsDataFlow::ArithmeticResult);
    contracts.push(rotate);
    for name in ["csel", "cset"] {
        spellings += 1;
        for suffix in "eq ne cs hs cc lo vs vc mi pl lt ge le gt ls hi".split_whitespace() {
            let Some(AsmCatalogEntry::Contract(form)) =
                super::resolve_asm_form(name, None, Some(suffix))
            else {
                panic!("missing {name} condition {suffix}");
            };
            if !contracts.contains(&form) {
                contracts.push(form);
            }
        }
    }
    let mut counts = [0usize; 6];
    for contract in &contracts {
        let group = match contract.shape {
            DescriptorTableLoad | DerivedExit => {
                assert_eq!(
                    contract.availability,
                    AsmInstructionAvailability::DeriverOnly
                );
                0
            }
            InstructionSerialization(_) | CacheOperation(_) => 1,
            Arithmetic(_)
            | Transform(..)
            | Atomic(_)
            | Product(_)
            | Divide { .. }
            | CheckedReturn
            | JumpState
            | ConditionalJump { .. }
            | ConditionalMove { .. }
            | ConditionalSelect { .. }
            | ConditionalSet { .. }
            | RegisterMove
            | MemoryTransfer(..)
            | EffectiveAddress => 2,
            PackedInteger(_) => 3,
            SchedulingHint(AsmSchedulingHintKind::Nop) => 4,
            Halt
            | SwapGsBase
            | SoftwareInterrupt
            | PortOut
            | PortIn
            | PortOut16
            | PortIn16
            | PortOut32
            | PortIn32
            | MemoryFence(_)
            | InterruptControl(_)
            | FlagsSnapshot
            | FlagsRestore
            | MsrRead
            | MsrWrite
            | TimeStampCounterRead
            | ControlRegisterRead(_)
            | ControlRegisterWrite(_)
            | SystemRegisterRead(_)
            | SystemRegisterWrite(_)
            | TimingState(_)
            | SchedulingHint(_)
            | GlobalDescriptorTable(_)
            | FxState(_)
            | PrivilegeExit(_) => 5,
        };
        if group != 0 {
            assert_eq!(
                contract.availability,
                AsmInstructionAvailability::UserChecked
            );
        }
        counts[group] += 1;
    }
    assert_eq!(
        (spellings, contracts.len(), counts),
        (701, 675, [2, 5, 214, 398, 1, 55])
    );
}

#[test]
fn x86_double_width_div_and_idiv_catalog_forms_and_refusals() {
    for (mnemonic, signed) in [("div", false), ("idiv", true)] {
        let Some(AsmCatalogEntry::Contract(contract)) =
            super::resolve_asm_form(mnemonic, Some(1), None)
        else {
            panic!("missing contract for {mnemonic}");
        };
        assert_eq!(contract.target, AsmTargetApplicability::X86_64);
        assert_eq!(contract.shape, AsmInstructionShape::Divide { signed });
        assert_eq!(contract.flags_data_flow, AsmFlagsDataFlow::ArithmeticResult);
        assert_eq!(contract.clobbers, &["rflags"]);
        assert_eq!(contract.word_feature(), None);
    }
    for unsupported in [
        "divb", "divw", "divl", "divq", "idivb", "idivw", "idivl", "idivq",
    ] {
        assert!(
            !matches!(
                asm_catalog_entry(unsupported),
                Some(AsmCatalogEntry::Contract(_))
            ),
            "{unsupported}"
        );
    }
}

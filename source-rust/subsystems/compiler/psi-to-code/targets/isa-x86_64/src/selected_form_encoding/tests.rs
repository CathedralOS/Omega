// Unit tests for x86_64 selected-form encoders and validators: golden byte vectors,
// bit-flip and overlong-encoding rejection, catalog size bounds, and assembler reference digests.

use super::*;
use optimization_core::AcceptedObligationFactIdentity;
use selected_instructions::{
    AccessorScalarForm, AtomicForm, AtomicOperation, ByteSequencePredicate, ControlRegister,
    FloatResultPolicyForm, FrameStorageSlotId, FxStateOperation, GlobalDescriptorTableOperation,
    IeeeFloatArithmeticForm, InterruptControlKind, LocalStorageSlotId,
    MachineAlternativeFamily as Family, MachineAlternativeKey as Key, MemoryFenceKind,
    PackedByteWidth, PrivilegeExitKind, RegisterOperation, SaturatingCarrier, SaturatingOperation,
    SegmentRegister, SegmentReload, SelectedImageAddressReference, SelectedInstructionKind as Kind,
    SystemRegister, TrappingForm,
};
use semantic_vocabulary::{IntegerValue, ObligationId, OperationId, PlaceId, ServiceId};
use target::NativeTarget;

fn phys() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_x86_64_physical_register_model()
}

fn views(p: &ValidatedPhysicalRegisterModel, names: &[&str]) -> Vec<RegisterViewId> {
    names
        .iter()
        .map(|n| p.model().view_named(n).unwrap().id)
        .collect()
}

#[test]
fn sign_extended_moves_match_assembler_and_preserve_all_immediate_bits() {
    // Each line gives the signed input and the .text bytes assembled by ml64
    // for MOV RAX, value and MOV R8, value, one row per distinct catalog gap.
    let corpus =
        include_str!("../../tests/fixtures/materialize_i64/positive/sign_extended/mov.txt");
    let physical = phys();
    let key = Key {
        family: Family::MaterializeI64,
        variant: 0,
    };
    assert_eq!(corpus.lines().count(), 53);
    for line in corpus.lines() {
        let mut fields = line.split_ascii_whitespace();
        let signed: i64 = fields.next().unwrap().parse().unwrap();
        for register in ["rax", "r8"] {
            let operands = views(physical, &[register]);
            let expected: [u8; 7] =
                std::array::from_fn(|_| u8::from_str_radix(fields.next().unwrap(), 16).unwrap());
            let immediate = i32::from_le_bytes(expected[3..].try_into().unwrap());
            assert_eq!(i64::from(immediate), signed);
            for value in [
                IntegerValue::Signed(i128::from(signed)),
                IntegerValue::Unsigned(u128::from(signed as u64)),
            ] {
                let kind = Kind::MaterializeI64 { value };
                let encoding = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
                assert_eq!(encoding.bytes(), expected, "{kind:?} {register}");
                assert_every_bit_flip_rejected(&expected, |mutated| {
                    validate_x86_64_selected_form_encoding(physical, kind, key, &operands, mutated)
                        .is_err()
                });
            }
        }
        assert!(fields.next().is_none());
    }
}

#[test]
fn ordinary_memory_forms_preserve_width_and_use_the_shortest_fixed_displacement() {
    let physical = phys();
    for (kind, family, base, displacement, expected) in [
        (
            Kind::Load8 { byte_offset: 0 },
            Family::Load8,
            "rsi",
            0,
            &[0x0f, 0xb6, 0x06][..],
        ),
        (
            Kind::Load16 { byte_offset: 0 },
            Family::Load16,
            "rbp",
            0,
            &[0x0f, 0xb7, 0x45, 0],
        ),
        (
            Kind::Load32 { byte_offset: 0 },
            Family::Load32,
            "r13",
            0,
            &[0x41, 0x8b, 0x45, 0],
        ),
        (
            Kind::Load64 { byte_offset: 0 },
            Family::Load64,
            "r12",
            0,
            &[0x49, 0x8b, 0x04, 0x24],
        ),
        (
            Kind::AddressOffset { byte_offset: 128 },
            Family::AddressOffset,
            "r12",
            128,
            &[0x49, 0x8d, 0x84, 0x24, 0x80, 0, 0, 0],
        ),
        (
            Kind::AddressOffset {
                byte_offset: 1 << 31,
            },
            Family::AddressOffset,
            "r12",
            1 << 31,
            &[
                0x49, 0x8d, 0x84, 0x24, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x8d, 0x40, 1,
            ],
        ),
        (
            Kind::AddressOffset {
                byte_offset: u32::MAX,
            },
            Family::AddressOffset,
            "rax",
            i64::from(u32::MAX),
            &[
                0x48, 0x8d, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x8d, 0x80, 0xff, 0xff, 0xff, 0x7f,
                0x48, 0x8d, 0x40, 1,
            ],
        ),
        (
            Kind::Store {
                byte_offset: 0,
                byte_size: 1,
            },
            Family::Store,
            "rsi",
            0,
            &[0x88, 0x06],
        ),
        (
            Kind::Store {
                byte_offset: 127,
                byte_size: 2,
            },
            Family::Store,
            "r12",
            127,
            &[0x66, 0x41, 0x89, 0x44, 0x24, 0x7f],
        ),
        (
            Kind::Store {
                byte_offset: 1,
                byte_size: 4,
            },
            Family::Store,
            "r13",
            1,
            &[0x41, 0x89, 0x45, 1],
        ),
        (
            Kind::Store {
                byte_offset: 128,
                byte_size: 8,
            },
            Family::Store,
            "rbp",
            128,
            &[0x48, 0x89, 0x85, 0x80, 0, 0, 0],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let operands = views(physical, &[base, "rax"]);
        let encoded =
            encode_x86_64_selected_memory_form(physical, kind, key, &operands, displacement)
                .unwrap();
        assert_eq!(encoded.bytes(), expected);
        assert_eq!(
            validate_x86_64_selected_memory_form(
                physical,
                kind,
                key,
                &operands,
                displacement,
                expected
            )
            .unwrap(),
            encoded
        );
        let mut changed = expected.to_vec();
        *changed.last_mut().unwrap() ^= 1;
        assert!(
            validate_x86_64_selected_memory_form(
                physical,
                kind,
                key,
                &operands,
                displacement,
                &changed
            )
            .is_err()
        );
    }
}

#[test]
fn wide_address_steps_require_an_exact_projection_and_cannot_rewrite_a_load_or_store() {
    let physical = phys();
    let operands = views(physical, &["rsi", "rax"]);
    let byte_offset = 1 << 31;
    for (kind, family, displacement) in [
        (
            Kind::AddressOffset { byte_offset },
            Family::AddressOffset,
            i64::from(byte_offset) + 1,
        ),
        (
            Kind::Load64 { byte_offset },
            Family::Load64,
            i64::from(byte_offset),
        ),
        (
            Kind::Store {
                byte_offset,
                byte_size: 8,
            },
            Family::Store,
            i64::from(byte_offset),
        ),
    ] {
        let key = Key { family, variant: 0 };
        assert!(
            encode_x86_64_selected_memory_form(physical, kind, key, &operands, displacement)
                .is_err()
        );
    }
}

#[test]
fn base_displacement_handles_stack_and_signed_byte_boundaries() {
    // RSP is reserved for the frame and cannot be passed as an ordinary virtual operand.
    for (base, disp, expected) in [
        (4, 0, &[0x04, 0x24][..]),
        (4, -128, &[0x44, 0x24, 0x80]),
        (4, -129, &[0x84, 0x24, 0x7f, 0xff, 0xff, 0xff]),
        (5, 0, &[0x45, 0]),
        (13, 0, &[0x45, 0]),
        (12, 127, &[0x44, 0x24, 0x7f]),
        (12, 128, &[0x84, 0x24, 0x80, 0, 0, 0]),
    ] {
        let mut bytes = Vec::new();
        super::emit::append_base_displacement(&mut bytes, 0, base, disp);
        assert_eq!(bytes, expected);
    }
}

#[test]
fn scalar_and_control_golden_vectors_round_trip_and_reject_mutations() {
    let p = phys();
    let op = OperationId::new(1).unwrap();
    let place = PlaceId::new(2).unwrap();
    let ob = ObligationId::new(1).unwrap();
    let fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let extend_thirteen = |sign| {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 13).unwrap();
        Kind::ExtendIntegerWord(
            selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
        )
    };
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

    let svc = ServiceId::new(1).unwrap();
    let cases: &[(Kind, Family, u32, &[&str], &[u8])] = &[
        (
            Kind::AtomicFence,
            Family::AtomicFence,
            0,
            &[],
            &[0x0f, 0xae, 0xf0],
        ),
        (Kind::Crash, Family::Crash, 0, &[], &[0x0f, 0x0b]),
        (
            Kind::PrivilegedCrash,
            Family::PrivilegedCrash,
            0,
            &[],
            &[0xfa, 0xf4, 0xeb, 0xfd],
        ),
        (Kind::ReturnUnit, Family::ReturnUnit, 0, &[], &[0xc3]),
        (
            Kind::ReturnScalar,
            Family::ReturnScalar,
            0,
            &["rax"],
            &[0xc3],
        ),
        (
            Kind::ReturnScalar,
            Family::ReturnScalar,
            0,
            &["xmm0"],
            &[0xc3],
        ),
        (
            Kind::ReturnAggregate { fragment_count: 2 },
            Family::ReturnAggregate,
            0,
            &["rax", "rdx"],
            &[0xc3],
        ),
        (
            Kind::PortWrite {
                service: svc,
                port: 0x20,
                value: 0x20,
            },
            Family::PortWrite,
            0,
            &[],
            &[
                0x49, 0xba, 0x20, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd2, 0x49, 0xbb, 0x20, 0, 0, 0,
                0, 0, 0, 0, 0x44, 0x89, 0xd8, 0xee,
            ],
        ),
        (
            Kind::MaterializeI64 {
                value: IntegerValue::Signed(0),
            },
            Family::MaterializeI64,
            1,
            &["rax"],
            &[0x31, 0xc0],
        ),
        (
            Kind::MaterializeI64 {
                value: IntegerValue::Signed(-1),
            },
            Family::MaterializeI64,
            0,
            &["r12"],
            &[0x49, 0xc7, 0xc4, 0xff, 0xff, 0xff, 0xff],
        ),
        (
            Kind::MaterializeI64 {
                value: IntegerValue::Signed(-2_147_483_649),
            },
            Family::MaterializeI64,
            0,
            &["r12"],
            &[0x49, 0xbc, 0xff, 0xff, 0xff, 0x7f, 0xff, 0xff, 0xff, 0xff],
        ),
        (
            Kind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x8000_0000),
            },
            Family::MaterializeI64,
            0,
            &["r12"],
            &[0x41, 0xbc, 0, 0, 0, 0x80],
        ),
        (
            Kind::ImageAddress {
                reference: SelectedImageAddressReference::ByteLiteral {
                    operation: op,
                    place,
                },
            },
            Family::ImageAddress,
            0,
            &["r9"],
            &[0x4c, 0x8d, 0x0d, 0, 0, 0, 0],
        ),
        (
            Kind::MaterializeBooleanEqual,
            Family::MaterializeBooleanEqual,
            0,
            &["rax"],
            &[0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
        ),
        (
            Kind::MaterializeBooleanNotEqual,
            Family::MaterializeBooleanNotEqual,
            0,
            &["rax"],
            &[0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0],
        ),
        (
            Kind::MaterializeBooleanEqual,
            Family::MaterializeBooleanEqual,
            0,
            &["rsi"],
            &[0x40, 0x0f, 0x94, 0xc6, 0x40, 0x0f, 0xb6, 0xf6],
        ),
        (
            Kind::ZeroExtendU8,
            Family::ZeroExtendU8,
            0,
            &["rax", "rcx"],
            &[0x0f, 0xb6, 0xc8],
        ),
        (
            Kind::ZeroExtendU8,
            Family::ZeroExtendU8,
            0,
            &["rsi", "rcx"],
            &[0x40, 0x0f, 0xb6, 0xce],
        ),
        (
            Kind::ZeroExtendU16,
            Family::ZeroExtendU16,
            0,
            &["r8", "r15"],
            &[0x45, 0x0f, 0xb7, 0xf8],
        ),
        (
            Kind::ZeroExtendU32,
            Family::ZeroExtendU32,
            0,
            &["rax", "rcx"],
            &[0x89, 0xc1],
        ),
        (
            extend_thirteen(Unsigned),
            Family::ExtendIntegerWord,
            0,
            &["rax", "rcx"],
            &[0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe1, 51, 0x48, 0xc1, 0xe9, 51],
        ),
        (
            extend_thirteen(Signed),
            Family::ExtendIntegerWord,
            0,
            &["r8", "r8"],
            &[0x49, 0xc1, 0xe0, 51, 0x49, 0xc1, 0xf8, 51],
        ),
        (
            Kind::SignExtendI8,
            Family::SignExtendI8,
            0,
            &["rax", "rcx"],
            &[0x48, 0x0f, 0xbe, 0xc8],
        ),
        (
            Kind::SignExtendI16,
            Family::SignExtendI16,
            0,
            &["rax", "rcx"],
            &[0x48, 0x0f, 0xbf, 0xc8],
        ),
        (
            Kind::SignExtendI32,
            Family::SignExtendI32,
            0,
            &["rax", "rcx"],
            &[0x48, 0x63, 0xc8],
        ),
        (
            Kind::CopyI64,
            Family::CopyI64,
            0,
            &["r8", "r15"],
            &[0x4d, 0x89, 0xc7],
        ),
        (
            Kind::CompareI64Zero,
            Family::CompareI64Zero,
            0,
            &["r12"],
            &[0x4d, 0x85, 0xe4],
        ),
        (
            Kind::CompareI64,
            Family::CompareI64,
            0,
            &["rax", "rcx"],
            &[0x48, 0x39, 0xc8],
        ),
        (
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(4095),
            },
            Family::CompareI64Immediate,
            0,
            &["rax"],
            &[0x48, 0x81, 0xf8, 0xff, 0x0f, 0, 0],
        ),
        (
            Kind::WrappingAddI64,
            Family::WrappingAddI64,
            0,
            &["rbp", "r13", "r12"],
            &[0x4e, 0x8d, 0x64, 0x2d, 0],
        ),
        (
            Kind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(128),
                obligation: ob,
                accepted_fact: fact,
            },
            Family::ExactAddI64Immediate,
            0,
            &["r12", "r15"],
            &[0x4d, 0x8d, 0xbc, 0x24, 0x80, 0, 0, 0],
        ),
        (
            Kind::ExactSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(128),
                obligation: ob,
                accepted_fact: fact,
            },
            Family::ExactSubtractI64Immediate,
            0,
            &["rax", "rcx"],
            &[0x48, 0x8d, 0x48, 0x80],
        ),
        (
            Kind::WrappingSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(128),
            },
            Family::WrappingSubtractI64Immediate,
            0,
            &["rax", "rcx"],
            &[0x48, 0x8d, 0x48, 0x80],
        ),
        (
            Kind::WrappingSubtractI64,
            Family::WrappingSubtractI64,
            0,
            &["rax", "rax", "rax"],
            &[0x31, 0xc0],
        ),
        (
            Kind::WrappingSubtractI64,
            Family::WrappingSubtractI64,
            1,
            &["r8", "r9", "r8"],
            &[0x4d, 0x29, 0xc8],
        ),
        (
            Kind::WrappingSubtractI64,
            Family::WrappingSubtractI64,
            2,
            &["r8", "r9", "r9"],
            &[0x49, 0xf7, 0xd9, 0x4d, 0x01, 0xc1],
        ),
        (
            Kind::WrappingSubtractI64,
            Family::WrappingSubtractI64,
            3,
            &["r8", "r9", "r10"],
            &[0x4d, 0x89, 0xc2, 0x4d, 0x29, 0xca],
        ),
        (
            Kind::WrappingMultiplyI64,
            Family::WrappingMultiplyI64,
            3,
            &["r8", "r9", "r10"],
            &[0x4d, 0x89, 0xc2, 0x4d, 0x0f, 0xaf, 0xd1],
        ),
        (
            Kind::WrappingShiftLeftI64,
            Family::WrappingShiftLeftI64,
            0,
            &["rax", "rcx", "r9"],
            &[0x49, 0x89, 0xc1, 0x49, 0xd3, 0xe1],
        ),
        (
            Kind::WrappingShiftRightU64,
            Family::WrappingShiftRightU64,
            0,
            &["r10", "rcx", "r12"],
            &[0x4d, 0x89, 0xd4, 0x49, 0xd3, 0xec],
        ),
        (
            Kind::WrappingShiftRightI64,
            Family::WrappingShiftRightI64,
            0,
            &["rdx", "rcx", "rdi"],
            &[0x48, 0x89, 0xd7, 0x48, 0xd3, 0xff],
        ),
        (
            Kind::ExactShiftLeftI64 {
                obligation: ob,
                accepted_fact: fact,
            },
            Family::ExactShiftLeftI64,
            0,
            &["rcx", "rcx", "r14"],
            &[0x49, 0x89, 0xce, 0x49, 0xd3, 0xe6],
        ),
        (
            Kind::ExactShiftRightU64 {
                obligation: ob,
                accepted_fact: fact,
            },
            Family::ExactShiftRightU64,
            0,
            &["r8", "rcx", "rax"],
            &[0x4c, 0x89, 0xc0, 0x48, 0xd3, 0xe8],
        ),
        (
            Kind::ExactShiftRightI64 {
                obligation: ob,
                accepted_fact: fact,
            },
            Family::ExactShiftRightI64,
            0,
            &["r15", "rcx", "r11"],
            &[0x4d, 0x89, 0xfb, 0x49, 0xd3, 0xfb],
        ),
        (
            Kind::Bmi1AndnI64,
            Family::Bmi1AndnI64,
            0,
            &["r10", "r11", "r9"],
            &[0xc4, 0x42, 0xa8, 0xf2, 0xcb],
        ),
        (
            Kind::Bmi1BlsrI64,
            Family::Bmi1BlsrI64,
            0,
            &["r14", "r14"],
            &[0xc4, 0xc2, 0x88, 0xf3, 0xce],
        ),
        (
            Kind::Bmi1BlsrI64,
            Family::Bmi1BlsrI64,
            0,
            &["rcx", "rax"],
            &[0xc4, 0xe2, 0xf8, 0xf3, 0xc9],
        ),
        (
            Kind::Bmi2BzhiU64,
            Family::Bmi2BzhiU64,
            0,
            &["r10", "r11", "r9"],
            &[0xc4, 0x42, 0xa0, 0xf5, 0xca],
        ),
        (
            Kind::Bmi2WrappingShiftI64 {
                direction: selected_instructions::instructions::Bmi2ShiftDirection::Left,
            },
            Family::Bmi2WrappingShiftI64,
            0,
            &["rax", "rdx", "r9"],
            &[0xc4, 0x62, 0xe9, 0xf7, 0xc8],
        ),
        (
            Kind::Bmi2WrappingShiftI64 {
                direction: selected_instructions::instructions::Bmi2ShiftDirection::RightLogical,
            },
            Family::Bmi2WrappingShiftI64,
            0,
            &["r9", "r10", "r9"],
            &[0xc4, 0x42, 0xab, 0xf7, 0xc9],
        ),
        (
            Kind::Bmi2ExactShiftI64 {
                direction: selected_instructions::instructions::Bmi2ShiftDirection::RightArithmetic,
                obligation: ob,
                accepted_fact: fact,
            },
            Family::Bmi2ExactShiftI64,
            0,
            &["rdi", "rsi", "rax"],
            &[0xc4, 0xe2, 0xca, 0xf7, 0xc7],
        ),
        (
            Kind::BitwiseAndI64,
            Family::BitwiseAndI64,
            0,
            &["r12", "r15", "r12"],
            &[0x4d, 0x21, 0xfc],
        ),
        (
            Kind::BitwiseNotI64,
            Family::BitwiseNotI64,
            0,
            &["r12", "r12"],
            &[0x49, 0xf7, 0xd4],
        ),
        (
            Kind::Bmi1TrailingZerosU64,
            Family::Bmi1TrailingZerosU64,
            0,
            &["r12", "r10"],
            &[0xf3, 0x4d, 0x0f, 0xbc, 0xd4],
        ),
        (
            Kind::Bmi1TrailingZerosU32,
            Family::Bmi1TrailingZerosU32,
            0,
            &["rsi", "rax"],
            &[0xf3, 0x0f, 0xbc, 0xc6],
        ),
        (
            Kind::Bmi1TrailingZerosU32,
            Family::Bmi1TrailingZerosU32,
            0,
            &["r9", "r9"],
            &[0xf3, 0x45, 0x0f, 0xbc, 0xc9],
        ),
        (
            Kind::TrailingZerosU64,
            Family::TrailingZerosU64,
            0,
            &["rsi", "rax"],
            &[
                0x48, 0x0f, 0xbc, 0xc6, 0x75, 0x05, 0xb8, 0x40, 0x00, 0x00, 0x00,
            ],
        ),
        (
            Kind::TrailingZerosU32,
            Family::TrailingZerosU32,
            0,
            &["rsi", "rax"],
            &[0x0f, 0xbc, 0xc6, 0x75, 0x05, 0xb8, 0x20, 0x00, 0x00, 0x00],
        ),
        (
            Kind::LeadingZerosU64,
            Family::LeadingZerosU64,
            0,
            &["rsi", "rax"],
            &[
                0x48, 0x0f, 0xbd, 0xc6, 0x75, 0x05, 0xb8, 0x7f, 0x00, 0x00, 0x00, 0x83, 0xf0, 0x3f,
            ],
        ),
        (
            Kind::LeadingZerosU32,
            Family::LeadingZerosU32,
            0,
            &["rsi", "rax"],
            &[
                0x0f, 0xbd, 0xc6, 0x75, 0x05, 0xb8, 0x3f, 0x00, 0x00, 0x00, 0x83, 0xf0, 0x1f,
            ],
        ),
        (
            Kind::SwapBytesU64,
            Family::SwapBytesU64,
            0,
            &["rax", "rax"],
            &[0x48, 0x0f, 0xc8],
        ),
        (
            Kind::SwapBytesU32,
            Family::SwapBytesU32,
            0,
            &["rax", "rax"],
            &[0x0f, 0xc8],
        ),
        (
            Kind::ZeroBytes,
            Family::ZeroBytes,
            0,
            &["rdi", "rcx", "rax"],
            &[
                0x40, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x14, 0x48, 0xc7, 0x44,
                0x07, 0xf8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39,
                0xc8, 0x76, 0xec, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x0e, 0x40, 0xc6,
                0x44, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xf2,
            ],
        ),
        (
            Kind::VectorZeroBytes,
            Family::VectorZeroBytes,
            0,
            &["rdi", "rcx", "rax"],
            &[
                0xc5, 0xf9, 0xef, 0xc0, 0x40, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77,
                0x12, 0xc4, 0xe1, 0x7e, 0x7f, 0x44, 0x07, 0xe0, 0x48, 0x83, 0xc0, 0x20, 0x72, 0x05,
                0x48, 0x39, 0xc8, 0x76, 0xee, 0x48, 0x83, 0xe8, 0x18, 0x48, 0x39, 0xc8, 0x77, 0x14,
                0x48, 0xc7, 0x44, 0x07, 0xf8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x08, 0x72,
                0x05, 0x48, 0x39, 0xc8, 0x76, 0xec, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73,
                0x0e, 0x40, 0xc6, 0x44, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72,
                0xf2,
            ],
        ),
        (
            Kind::CopyBytes,
            Family::CopyBytes,
            0,
            &["rsi", "rdi", "rcx", "rax", "rdx"],
            &[
                0x40, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x15, 0x48, 0x8b, 0x54,
                0x06, 0xf8, 0x48, 0x89, 0x54, 0x07, 0xf8, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48,
                0x39, 0xc8, 0x76, 0xeb, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x13, 0x48,
                0x0f, 0xb6, 0x54, 0x06, 0x00, 0x40, 0x88, 0x54, 0x07, 0x00, 0x48, 0xff, 0xc0, 0x48,
                0x39, 0xc8, 0x72, 0xed,
            ],
        ),
        (
            Kind::VectorCopyBytes,
            Family::VectorCopyBytes,
            0,
            &["rsi", "rdi", "rcx", "rax", "rdx"],
            &[
                0x40, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x19, 0xc4, 0xe1, 0x7e,
                0x6f, 0x44, 0x06, 0xe0, 0xc4, 0xe1, 0x7e, 0x7f, 0x44, 0x07, 0xe0, 0x48, 0x83, 0xc0,
                0x20, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xe7, 0x48, 0x83, 0xe8, 0x18, 0x48, 0x39,
                0xc8, 0x77, 0x15, 0x48, 0x8b, 0x54, 0x06, 0xf8, 0x48, 0x89, 0x54, 0x07, 0xf8, 0x48,
                0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xeb, 0x48, 0x83, 0xe8, 0x08,
                0x48, 0x39, 0xc8, 0x73, 0x13, 0x48, 0x0f, 0xb6, 0x54, 0x06, 0x00, 0x40, 0x88, 0x54,
                0x07, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xed,
            ],
        ),
        (
            Kind::Float32ToBits,
            Family::Float32ToBits,
            0,
            &["xmm0", "rax"],
            &[0x66, 0x0f, 0x7e, 0xc0],
        ),
        (
            Kind::BitsToFloat32,
            Family::BitsToFloat32,
            0,
            &["r9", "xmm2"],
            &[0x66, 0x41, 0x0f, 0x6e, 0xd1],
        ),
        (
            Kind::Float64ToBits,
            Family::Float64ToBits,
            0,
            &["xmm8", "rax"],
            &[0x66, 0x4c, 0x0f, 0x7e, 0xc0],
        ),
        (
            Kind::BitsToFloat64,
            Family::BitsToFloat64,
            0,
            &["r15", "xmm15"],
            &[0x66, 0x4d, 0x0f, 0x6e, 0xff],
        ),
    ];
    let constraints = crate::validate_x86_64_register_constraint_catalog(
        crate::x86_64_register_constraint_catalog(p),
        p,
    )
    .unwrap();
    let catalog =
        crate::x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    for &(kind, family, variant, names, expected) in cases {
        let ops = views(p, names);
        let key = Key { family, variant };
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        let planned = catalog
            .declarations
            .iter()
            .flat_map(|declaration| declaration.alternatives.iter())
            .find(|alternative| alternative.key == key)
            .unwrap();
        assert_eq!(
            enc.footprint().encoded,
            planned.encoded,
            "{kind:?} v{variant}"
        );
        assert_eq!(enc.bytes(), expected, "{kind:?} v{variant}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, expected).unwrap(),
            enc
        );
        assert_every_bit_flip_rejected(expected, |b| {
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, b).is_err()
        });
        assert_byte_fragility(expected, |b| {
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, b).is_err()
        });
    }
    assert_eq!(
        encode_x86_64_selected_form(
            p,
            Kind::ReturnScalar,
            Key {
                family: Family::ReturnScalar,
                variant: 0
            },
            &views(p, &["rcx"])
        ),
        Err(X86_64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_x86_64_selected_form(
            p,
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(i32::MAX as u128 + 1),
            },
            Key {
                family: Family::CompareI64Immediate,
                variant: 0
            },
            &views(p, &["rax"])
        ),
        Err(X86_64SelectedFormEncodingError::ImmediateOutsideU12)
    );
}

#[test]
fn a_same_register_copy_encodes_to_nothing_and_admits_no_bytes() {
    let p = phys();
    let key = Key {
        family: Family::CopyI64,
        variant: 0,
    };
    let same = views(p, &["r9", "r9"]);
    let enc = encode_x86_64_selected_form(p, Kind::CopyI64, key, &same).unwrap();
    assert!(enc.bytes().is_empty());
    assert_eq!(
        validate_x86_64_selected_form_encoding(p, Kind::CopyI64, key, &same, &[]).unwrap(),
        enc
    );
    // `mov r9, r9` is still the wrong bytes for this row.
    assert!(
        validate_x86_64_selected_form_encoding(p, Kind::CopyI64, key, &same, &[0x4d, 0x89, 0xc9])
            .is_err()
    );
    // A copy between different registers may not claim the empty encoding.
    let different = views(p, &["r8", "r15"]);
    assert_eq!(
        validate_x86_64_selected_form_encoding(p, Kind::CopyI64, key, &different, &[]),
        Err(X86_64SelectedFormEncodingError::MalformedEncoding)
    );
}

#[test]
fn variable_shift_rejects_wrong_count_or_an_early_destination_alias() {
    let physical = phys();
    let key = Key {
        family: Family::WrappingShiftLeftI64,
        variant: 0,
    };
    for names in [
        ["rax", "rdi", "r9"],
        ["rax", "rcx", "rcx"],
        ["rax", "rcx", "rax"],
    ] {
        let operands = views(physical, &names);
        assert_eq!(
            encode_x86_64_selected_form(physical, Kind::WrappingShiftLeftI64, key, &operands),
            Err(X86_64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn exhaustive_families_encode_validate_and_reject_corruptions() {
    let p = phys();
    let ob = ObligationId::new(1).unwrap();
    let fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);

    for op in [
        SaturatingOperation::Add,
        SaturatingOperation::Subtract,
        SaturatingOperation::Divide,
        SaturatingOperation::Remainder,
        SaturatingOperation::Multiply,
    ] {
        for carrier in SaturatingCarrier::ALL {
            let (kind, family) = match op {
                SaturatingOperation::Add => (
                    Kind::SaturatingAdd { carrier },
                    Family::SaturatingAdd(carrier),
                ),
                SaturatingOperation::Subtract => (
                    Kind::SaturatingSubtract { carrier },
                    Family::SaturatingSubtract(carrier),
                ),
                SaturatingOperation::Divide => (
                    Kind::SaturatingDivide {
                        carrier,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                    Family::SaturatingDivide(carrier),
                ),
                SaturatingOperation::Remainder => (
                    Kind::SaturatingRemainder {
                        carrier,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                    Family::SaturatingRemainder(carrier),
                ),
                SaturatingOperation::Multiply => (
                    Kind::SaturatingMultiply { carrier },
                    Family::SaturatingMultiply(carrier),
                ),
            };
            let names: &[&str] = match op {
                SaturatingOperation::Divide | SaturatingOperation::Remainder => {
                    &["rax", "r11", "rax", "rdx"]
                }
                SaturatingOperation::Multiply if carrier == SaturatingCarrier::U64 => {
                    &["rax", "r11", "rax", "rdx"]
                }
                SaturatingOperation::Add if carrier == SaturatingCarrier::U64 => {
                    &["r12", "r13", "r15"]
                }
                SaturatingOperation::Subtract if !carrier.is_signed() => &["r12", "r13", "r15"],
                SaturatingOperation::Add
                | SaturatingOperation::Subtract
                | SaturatingOperation::Multiply => &["r12", "r13", "r14", "r15"],
            };
            let ops = views(p, names);
            let key = Key { family, variant: 0 };
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            if op == SaturatingOperation::Remainder {
                assert_eq!(&enc.bytes()[..2], &[0x31, 0xd2]);
                assert_eq!(enc.bytes().len(), if carrier.is_signed() { 16 } else { 8 });
            }
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
                enc
            );
        }
    }

    for form in TrappingForm::ALL {
        let kind = Kind::TrappingInteger { form };
        let key = Key {
            family: Family::TrappingInteger(form),
            variant: 0,
        };
        let found = [
            &["rdi", "r8", "r9"][..],
            &["rdi", "rsi", "r8"],
            &["rdi", "rsi", "r8", "r9"],
            &["rdi", "rcx", "r8"],
            &["rdi", "rcx", "r8", "r9"],
            &["rax", "r11", "rax", "rdx"],
        ]
        .into_iter()
        .any(|names| {
            let ops = views(p, names);
            encode_x86_64_selected_form(p, kind, key, &ops).is_ok_and(|enc| {
                validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap()
                    == enc
            })
        });
        assert!(found, "missing trapping form {form:?}");
    }

    for form in AtomicForm::ALL {
        let kind = Kind::AtomicAccess { form };
        let key = Key {
            family: Family::AtomicAccess(form),
            variant: 0,
        };
        let names: &[&str] = match form.operation {
            AtomicOperation::CompareExchange
                if form.width == selected_instructions::AtomicWidth::Bits128 =>
            {
                &["r12", "rax", "rdx", "rbx", "rcx", "r14", "r15"]
            }
            AtomicOperation::Load | AtomicOperation::Store => &["r12", "r15"],
            AtomicOperation::CompareExchange => &["r12", "rax", "r13", "r15"],
            AtomicOperation::CompareExchangeOnce => &["r12", "rax", "r13", "r14", "r15"],
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap => &["r12", "r13", "r15"],
        };
        let ops = views(p, names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    for form in IeeeFloatArithmeticForm::ALL {
        let kind = Kind::NearestIeeeFloatArithmetic { form };
        let key = Key {
            family: Family::NearestIeeeFloatArithmetic(form),
            variant: 0,
        };
        let ops = views(p, &["r12", "r13", "r14", "r15"][..form.operand_count() + 1]);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    for form in FloatResultPolicyForm::ALL {
        let kind = Kind::FloatResultPolicy { form };
        let key = Key {
            family: Family::FloatResultPolicy(form),
            variant: 0,
        };
        let ops = views(p, &["r12", "r13", "r15"][..form.operand_count() + 1]);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    for (op, names) in [
        (
            RegisterOperation::MemoryFence(MemoryFenceKind::Full),
            &[][..],
        ),
        (
            RegisterOperation::GlobalDescriptorTable(GlobalDescriptorTableOperation::Load),
            &["rdi"],
        ),
        (RegisterOperation::FxState(FxStateOperation::Save), &["rdi"]),
        (
            RegisterOperation::FxState(FxStateOperation::Restore),
            &["rsi"],
        ),
        (
            RegisterOperation::PrivilegeExit(PrivilegeExitKind::InterruptReturn),
            &["rax", "rcx", "rdx", "r8", "r9"],
        ),
        (
            RegisterOperation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext),
            &["rax", "rcx", "rdx", "r8", "r9", "rdi"],
        ),
        (
            RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturn),
            &["r11", "rcx"],
        ),
        (
            RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext),
            &["r11", "rcx", "rax", "r10"],
        ),
        (
            RegisterOperation::SystemRead(SystemRegister::Control(ControlRegister::Cr3)),
            &["rax"],
        ),
        (
            RegisterOperation::SystemWrite(SystemRegister::Control(ControlRegister::Cr4)),
            &["r12"],
        ),
        (
            RegisterOperation::InterruptControl(InterruptControlKind::Disable),
            &[],
        ),
        (RegisterOperation::ProcessorHalt, &[]),
        (RegisterOperation::CpuPause, &[]),
        (RegisterOperation::SwapGsBase, &[]),
        (RegisterOperation::SoftwareInterrupt(0x30), &[]),
        (
            RegisterOperation::SystemRead(SystemRegister::Rflags),
            &["rax"],
        ),
        (
            RegisterOperation::SystemWrite(SystemRegister::Rflags),
            &["r15"],
        ),
        (RegisterOperation::PortRead, &["rdi", "rax"]),
        (RegisterOperation::PortWrite, &["r11", "r10"]),
        (RegisterOperation::PortRead16, &["rdi", "rax"]),
        (RegisterOperation::PortWrite16, &["r11", "r10"]),
        (RegisterOperation::PortRead32, &["rdi", "r12"]),
        (RegisterOperation::PortWrite32, &["r11", "r10"]),
        (RegisterOperation::ModelSpecificRead, &["rdi", "rax"]),
        (RegisterOperation::ModelSpecificWrite, &["r11", "r10"]),
        (RegisterOperation::TimeStampCounterRead, &["r12"]),
        (RegisterOperation::TimeStampCounterRead, &["rax"]),
        (
            RegisterOperation::TaskRegisterActivate,
            &["rdi", "rsi", "rdx", "rcx", "r8", "rax"],
        ),
        (RegisterOperation::TaskRegisterRead, &["r15"]),
        (
            RegisterOperation::SegmentReload(SegmentReload::Code),
            &["rdi", "rdx", "rcx", "r8", "rax"],
        ),
        (
            RegisterOperation::SegmentReload(SegmentReload::Data),
            &["rdi", "rdx", "rcx", "r8", "rax"],
        ),
        (
            RegisterOperation::SegmentRead(SegmentRegister::Gs),
            &["r15"],
        ),
    ] {
        let family = register_access::family(op).unwrap();
        let kind = Kind::RegisterAccess { operation: op };
        let key = Key { family, variant: 0 };
        let ops = views(p, names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        if op == RegisterOperation::CpuPause {
            assert_eq!(enc.bytes(), &[0xf3, 0x90]);
        }
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    for pred in [
        ByteSequencePredicate::NonEmpty,
        ByteSequencePredicate::NoNul,
        ByteSequencePredicate::AsciiOnly,
        ByteSequencePredicate::ValidUtf8,
    ] {
        for reg_names in [
            ["r13", "r14", "r12", "r15", "r8"],
            ["rax", "rcx", "rdx", "rsi", "rdi"],
        ] {
            let ops = views(p, &reg_names);
            let kind = Kind::ScanByteSequence { predicate: pred };
            let key = Key {
                family: Family::ScanByteSequence,
                variant: 0,
            };
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            assert!(
                enc.bytes().len() >= 13,
                "ScanByteSequence {:?} with {:?} encoded {} bytes < declared min 13",
                pred,
                reg_names,
                enc.bytes().len()
            );
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
                enc
            );
        }
    }
}

#[test]
fn branches_memory_installed_and_hosted_forms_round_trip() {
    let p = phys();
    let op = OperationId::new(1).unwrap();
    let place = PlaceId::new(2).unwrap();
    let local = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: op,
        place,
    });
    let boundary = LocalStorageSlotId::Boundary { operation: op };

    let jmp = encode_x86_64_selected_jump_form(
        p,
        Key {
            family: Family::Jump,
            variant: 0,
        },
        -5,
    )
    .unwrap();
    assert_eq!(jmp.bytes(), &[0xe9, 0xfb, 0xff, 0xff, 0xff]);
    assert_eq!(
        validate_x86_64_selected_jump_form(
            p,
            Key {
                family: Family::Jump,
                variant: 0
            },
            -5,
            jmp.bytes()
        )
        .unwrap(),
        jmp
    );

    let jnz = encode_x86_64_selected_short_nonzero_branch_form(
        p,
        Key {
            family: Family::ConditionalBranchNonZero,
            variant: 0,
        },
        12,
    )
    .unwrap();
    assert_eq!(jnz.bytes(), &[0x75, 12]);
    assert!(
        validate_x86_64_selected_short_nonzero_branch_form(
            p,
            Key {
                family: Family::ConditionalBranchNonZero,
                variant: 0
            },
            13,
            jnz.bytes()
        )
        .is_err()
    );

    for (kind, family, names, disp) in [
        (
            Kind::Load8 { byte_offset: 12 },
            Family::Load8,
            &["r12", "r15"][..],
            12i64,
        ),
        (
            Kind::Load64 { byte_offset: 16 },
            Family::Load64,
            &["r12", "r15"],
            16,
        ),
        (
            Kind::Store {
                byte_offset: 6,
                byte_size: 2,
            },
            Family::Store,
            &["rdi", "rax"],
            6,
        ),
        (
            Kind::Load64Indexed,
            Family::Load64Indexed,
            &["r13", "rcx", "r15"],
            0,
        ),
        (
            Kind::LoadPacked {
                byte_offset: 8,
                width: PackedByteWidth::Five,
            },
            Family::LoadPacked5,
            &["r12", "r13", "r15"],
            8,
        ),
        (
            Kind::StorePacked {
                byte_offset: 8,
                width: PackedByteWidth::Three,
            },
            Family::StorePacked,
            &["r12", "r13", "r15"],
            8,
        ),
        (
            Kind::SaveFloatingControl { slot: boundary },
            Family::SaveFloatingControl,
            &[],
            16,
        ),
    ] {
        let ops = views(p, names);
        let key = Key { family, variant: 0 };
        let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, disp).unwrap();
        assert_eq!(
            validate_x86_64_selected_memory_form(p, kind, key, &ops, disp, enc.bytes()).unwrap(),
            enc
        );
    }
    for form in AccessorScalarForm::ALL {
        let kind = Kind::AccessorScalarAccess {
            form,
            byte_offset: 16,
            contract: [7; 32],
        };
        let key = Key {
            family: Family::AccessorScalarAccess(form),
            variant: 0,
        };
        let ops = views(p, &["r12", "r15"]);
        let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, 16).unwrap();
        assert_eq!(
            validate_x86_64_selected_memory_form(p, kind, key, &ops, 16, enc.bytes()).unwrap(),
            enc
        );
    }

    let aligned = encode_x86_64_selected_frame_form(
        p,
        Kind::FrameAddress {
            slot: local,
            byte_offset: 24,
        },
        Key {
            family: Family::FrameAddress,
            variant: 0,
        },
        &views(p, &["r12"]),
        48,
        64,
    )
    .unwrap();
    assert_eq!(
        validate_x86_64_selected_frame_form(
            p,
            Kind::FrameAddress {
                slot: local,
                byte_offset: 24
            },
            Key {
                family: Family::FrameAddress,
                variant: 0
            },
            &views(p, &["r12"]),
            48,
            64,
            aligned.bytes()
        )
        .unwrap(),
        aligned
    );

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_x64()] {
        let exit = hosted_exit_process::encode_x86_64_selected_hosted_exit_process_form(
            target,
            p,
            Kind::HostedExitProcessI32,
            Key {
                family: Family::HostedExitProcessI32,
                variant: 0,
            },
            &views(p, &["r11"]),
        )
        .unwrap();
        assert_eq!(
            hosted_exit_process::validate_x86_64_selected_hosted_exit_process_form(
                target,
                p,
                Kind::HostedExitProcessI32,
                Key {
                    family: Family::HostedExitProcessI32,
                    variant: 0
                },
                &views(p, &["r11"]),
                exit.bytes()
            )
            .unwrap(),
            exit
        );
        let write = encode_x86_64_selected_hosted_write_byte_form(
            target,
            p,
            Kind::HostedWriteByteI32 { slot: boundary },
            Key {
                family: Family::HostedWriteByteI32,
                variant: 0,
            },
            &views(p, &["r11"]),
            32,
        )
        .unwrap();
        assert_eq!(
            validate_x86_64_selected_hosted_write_byte_form(
                target,
                p,
                Kind::HostedWriteByteI32 { slot: boundary },
                Key {
                    family: Family::HostedWriteByteI32,
                    variant: 0
                },
                &views(p, &["r11"]),
                32,
                write.bytes()
            )
            .unwrap(),
            write
        );
    }

    let cpu = encode_x86_64_selected_form(
        p,
        Kind::InstalledInterruptCpuCheck { gdt_bytes: 64 },
        Key {
            family: Family::InstalledInterruptCpuCheck,
            variant: 0,
        },
        &views(p, &["rdi", "rsi", "rcx", "rax"]),
    )
    .unwrap();
    assert_eq!(
        validate_x86_64_selected_form_encoding(
            p,
            Kind::InstalledInterruptCpuCheck { gdt_bytes: 64 },
            Key {
                family: Family::InstalledInterruptCpuCheck,
                variant: 0
            },
            &views(p, &["rdi", "rsi", "rcx", "rax"]),
            cpu.bytes()
        )
        .unwrap(),
        cpu
    );
}

#[test]
fn encoded_scalar_fast_paths_encode_validate_and_cover_rex_low_bytes() {
    let p = phys();
    let load_ops = views(p, &["r12", "r13", "r8", "r9", "r10", "rax"]);
    let load = encode_x86_64_selected_form(
        p,
        Kind::LoadEncodedScalar,
        Key {
            family: Family::LoadEncodedScalar,
            variant: 0,
        },
        &load_ops,
    )
    .unwrap();
    assert_eq!(
        validate_x86_64_selected_form_encoding(
            p,
            Kind::LoadEncodedScalar,
            Key {
                family: Family::LoadEncodedScalar,
                variant: 0,
            },
            &load_ops,
            load.bytes(),
        )
        .unwrap(),
        load
    );
    // Contains fast-path 64-bit load (`mov rax, [r12]` = 49 8b 04 24) and u8/u16/i32 checks.
    assert!(
        load.bytes()
            .windows(4)
            .any(|w| w == [0x49, 0x8b, 0x04, 0x24])
    );
    assert_every_bit_flip_rejected(load.bytes(), |b| {
        validate_x86_64_selected_form_encoding(
            p,
            Kind::LoadEncodedScalar,
            Key {
                family: Family::LoadEncodedScalar,
                variant: 0,
            },
            &load_ops,
            b,
        )
        .is_err()
    });

    // Value in `rsi` exercises REX 0x40 prefix for 1-byte store (`40 88 37`: mov [rdi], sil).
    let store_ops = views(p, &["rdi", "rdx", "rsi", "r8", "r9", "r10"]);
    let store = encode_x86_64_selected_form(
        p,
        Kind::StoreEncodedScalar,
        Key {
            family: Family::StoreEncodedScalar,
            variant: 0,
        },
        &store_ops,
    )
    .unwrap();
    assert_eq!(
        validate_x86_64_selected_form_encoding(
            p,
            Kind::StoreEncodedScalar,
            Key {
                family: Family::StoreEncodedScalar,
                variant: 0,
            },
            &store_ops,
            store.bytes(),
        )
        .unwrap(),
        store
    );
    assert!(store.bytes().windows(3).any(|w| w == [0x40, 0x88, 0x37]));
    assert!(store.bytes().windows(3).any(|w| w == [0x48, 0x89, 0x37]));
    assert_every_bit_flip_rejected(store.bytes(), |b| {
        validate_x86_64_selected_form_encoding(
            p,
            Kind::StoreEncodedScalar,
            Key {
                family: Family::StoreEncodedScalar,
                variant: 0,
            },
            &store_ops,
            b,
        )
        .is_err()
    });
}

#[test]
fn system_call_conformance_and_callback_field_vectors() {
    let p = crate::validated_x86_64_physical_register_model();
    let target = NativeTarget::linux_x64();
    let catalog = crate::x86_64_register_constraint_catalog_for(p);
    let kind = Kind::NormalizedForeignCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(3).unwrap(),
        ordinal: 0,
    };
    let key = Key {
        family: Family::NormalizedForeignCall,
        variant: 0,
    };
    fn summarize(
        enc: ValidatedX86_64SelectedFormEncoding,
    ) -> isa_conformance::system_call::Encoding {
        isa_conformance::system_call::Encoding {
            bytes: enc.bytes().to_vec(),
            effects: enc.footprint().encoded.clone(),
        }
    }
    let rows: Vec<_> = crate::x86_64_linux_system_call_keys()
        .into_iter()
        .map(|k| catalog.constraint(k).unwrap())
        .collect();
    let operands: Vec<_> = rows[0]
        .operands
        .iter()
        .map(|operand| operand.fixed_view.unwrap())
        .collect();
    let accesses: Vec<_> = rows[0]
        .operands
        .iter()
        .map(|operand| operand.access)
        .collect();
    for (number, length) in [(0, 4), (1, 7), (i64::from(u32::MAX), 7), (1_i64 << 32, 12)] {
        let encoded = system_call::encode_x86_64_selected_system_call_form(
            target, p, kind, key, &operands, &accesses, number,
        )
        .unwrap();
        assert_eq!(encoded.bytes().len(), length);
        if length < 12 {
            let mut overlong = vec![0x48, 0xb8];
            overlong.extend(number.to_le_bytes());
            overlong.extend([0x0f, 0x05]);
            assert!(
                system_call::validate_x86_64_selected_system_call_form(
                    target, p, kind, key, &operands, &accesses, number, &overlong
                )
                .is_err()
            );
        }
    }
    isa_conformance::system_call::conformance(
        &rows,
        p.model().view_named("rsp").unwrap().id,
        |v, a, n| {
            system_call::encode_x86_64_selected_system_call_form(target, p, kind, key, v, a, n)
                .map(summarize)
        },
        |v, a, n, b| {
            system_call::validate_x86_64_selected_system_call_form(target, p, kind, key, v, a, n, b)
                .map(summarize)
        },
        |v, a, n, b| {
            system_call::validate_x86_64_selected_system_call_form(
                NativeTarget::windows_x64(),
                p,
                kind,
                key,
                v,
                a,
                n,
                b,
            )
            .is_err()
        },
    );

    let field = X86_64CallbackMaterializationDestination::RecordField {
        root_register: calling_conventions::MachineRegister::X86Rdi,
        placements: calling_conventions::PrivateCallbackPlacements::new(&[
            layout_plans::LayoutPlacementReport::Bits {
                container: 4,
                container_width: 32,
                destination_lsb: 5,
                source_lsb: 17,
                width: 10,
            },
        ]),
    };
    assert_eq!(
        normalized_foreign_call::callback_group_bytes(field).unwrap(),
        [
            0x4c, 0x8d, 0x1d, 0x00, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x87, 0x04, 0x00, 0x00, 0x00,
            0x48, 0xc1, 0xc8, 0x05, 0x48, 0xc1, 0xe8, 0x0a, 0x48, 0xc1, 0xe0, 0x0a, 0x48, 0xc1,
            0xc0, 0x05, 0x4d, 0x89, 0xda, 0x49, 0xc1, 0xea, 0x11, 0x49, 0xc1, 0xe2, 0x36, 0x49,
            0xc1, 0xea, 0x36, 0x49, 0xc1, 0xe2, 0x05, 0x4c, 0x09, 0xd0, 0x40, 0x89, 0x87, 0x04,
            0x00, 0x00, 0x00
        ]
    );
}

#[test]
fn encodes_cr3_privilege_exits_and_fxsave64_exact_opcodes() {
    let p = phys();

    // `swapgs` = `0F 01 F8`
    let swapgs = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::SwapGsBase,
        },
        Key {
            family: Family::SwapGsBase,
            variant: 0,
        },
        &[],
    )
    .unwrap();
    assert_eq!(swapgs.bytes(), &[0x0f, 0x01, 0xf8]);

    // `int 0x30` = `CD 30`, `int 0x80` = `CD 80`
    for vector in [0x30u8, 0x80u8] {
        let encoded = encode_x86_64_selected_form(
            p,
            Kind::RegisterAccess {
                operation: RegisterOperation::SoftwareInterrupt(vector),
            },
            Key {
                family: Family::SoftwareInterrupt,
                variant: 0,
            },
            &[],
        )
        .unwrap();
        assert_eq!(encoded.bytes(), &[0xcd, vector]);
    }

    // `mov r10, cr2` = `41 0F 20 D2` (`0F 20 /2`)
    let read_cr2 = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::SystemRead(SystemRegister::Control(ControlRegister::Cr2)),
        },
        Key {
            family: Family::ControlRegisterRead,
            variant: 0,
        },
        &views(p, &["rax"]),
    )
    .unwrap();
    assert_eq!(&read_cr2.bytes()[..4], &[0x41, 0x0f, 0x20, 0xd2]);

    // `write_cr2` is read-only and must refuse encoding.
    let write_cr2 = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::SystemWrite(SystemRegister::Control(
                ControlRegister::Cr2,
            )),
        },
        Key {
            family: Family::ControlRegisterWrite,
            variant: 0,
        },
        &views(p, &["rdi"]),
    );
    assert!(write_cr2.is_err(), "CR2 write must refuse encoding");

    // `mov r10, cr3` = `41 0F 20 DA` (`0F 20 /3`)
    let read_cr3 = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::SystemRead(SystemRegister::Control(ControlRegister::Cr3)),
        },
        Key {
            family: Family::ControlRegisterRead,
            variant: 0,
        },
        &views(p, &["rax"]),
    )
    .unwrap();
    assert_eq!(&read_cr3.bytes()[..4], &[0x41, 0x0f, 0x20, 0xda]);

    // `mov cr3, r10` = `41 0F 22 DA` (`0F 22 /3`)
    let write_cr3 = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::SystemWrite(SystemRegister::Control(
                ControlRegister::Cr3,
            )),
        },
        Key {
            family: Family::ControlRegisterWrite,
            variant: 0,
        },
        &views(p, &["rdi"]),
    )
    .unwrap();
    assert_eq!(
        write_cr3.bytes(),
        &[0x49, 0x89, 0xfa, 0x41, 0x0f, 0x22, 0xda]
    );

    // `fxsave64 [r10]` = `49 0F AE 02` (`REX.W+B 0F AE /0`)
    let fxsave = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::FxState(FxStateOperation::Save),
        },
        Key {
            family: Family::FxStateSave,
            variant: 0,
        },
        &views(p, &["rdi"]),
    )
    .unwrap();
    assert_eq!(fxsave.bytes(), &[0x49, 0x89, 0xfa, 0x49, 0x0f, 0xae, 0x02]);

    // `fxrstor64 [r10]` = `49 0F AE 0A` (`REX.W+B 0F AE /1`)
    let fxrstor = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::FxState(FxStateOperation::Restore),
        },
        Key {
            family: Family::FxStateRestore,
            variant: 0,
        },
        &views(p, &["rsi"]),
    )
    .unwrap();
    assert_eq!(fxrstor.bytes(), &[0x49, 0x89, 0xf2, 0x49, 0x0f, 0xae, 0x0a]);

    // `iretq`: push ss(r9), rsp_val(r8), rflags(rdx), cs(rcx), rip(rax); `48 CF`
    let iretq = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(PrivilegeExitKind::InterruptReturn),
        },
        Key {
            family: Family::PrivilegeInterruptReturn,
            variant: 0,
        },
        &views(p, &["rax", "rcx", "rdx", "r8", "r9"]),
    )
    .unwrap();
    assert_eq!(
        iretq.bytes(),
        &[0x41, 0x51, 0x41, 0x50, 0x52, 0x51, 0x50, 0x48, 0xcf]
    );

    // `sysretq` with already-placed RCX/R11 = bare `48 0F 07`
    let sysret_direct = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturn),
        },
        Key {
            family: Family::PrivilegeSystemReturn,
            variant: 0,
        },
        &views(p, &["rcx", "r11"]),
    )
    .unwrap();
    assert_eq!(sysret_direct.bytes(), &[0x48, 0x0f, 0x07]);

    // `sysretq` with swapped (rip=r11, rflags=rcx) uses r10 without clobbering, ends with `48 0F 07`
    let sysret_swapped = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturn),
        },
        Key {
            family: Family::PrivilegeSystemReturn,
            variant: 0,
        },
        &views(p, &["r11", "rcx"]),
    )
    .unwrap();
    assert_eq!(
        sysret_swapped.bytes(),
        &[
            0x4d, 0x89, 0xda, // mov r10, r11
            0x49, 0x89, 0xcb, // mov r11, rcx
            0x4c, 0x89, 0xd1, // mov rcx, r10
            0x48, 0x0f, 0x07, // sysretq
        ]
    );

    // Full-context `iretq`: push [ss(r9), rsp(r8), rflags(rdx), cs(rcx), rip(rax)],
    // move `regs_ptr(rdi)` into `rax`, load rbx..r15 from `[rax + 8..112]`,
    // load `rax` last from `[rax]`, then `iretq` (`48 CF`).
    let iretq_full = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(
                PrivilegeExitKind::InterruptReturnFullContext,
            ),
        },
        Key {
            family: Family::PrivilegeInterruptReturnFullContext,
            variant: 0,
        },
        &views(p, &["rax", "rcx", "rdx", "r8", "r9", "rdi"]),
    )
    .unwrap();
    assert_eq!(
        &iretq_full.bytes()[..10],
        &[
            0x41, 0x51, // push r9 (ss)
            0x41, 0x50, // push r8 (rsp)
            0x52, // push rdx (rflags)
            0x51, // push rcx (cs)
            0x50, // push rax (rip)
            0x48, 0x89, 0xf8, // mov rax, rdi (regs_ptr)
        ]
    );
    assert_eq!(
        &iretq_full.bytes()[iretq_full.bytes().len() - 5..],
        &[
            0x48, 0x8b, 0x00, // mov rax, [rax]
            0x48, 0xcf, // iretq
        ]
    );
    assert_eq!(iretq_full.bytes().len(), 10 + 14 * 4 + 5);

    // Full-context `iretq` with `regs_ptr` already in `rax` omits `mov rax, regs_ptr`.
    let iretq_full_rax = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(
                PrivilegeExitKind::InterruptReturnFullContext,
            ),
        },
        Key {
            family: Family::PrivilegeInterruptReturnFullContext,
            variant: 0,
        },
        &views(p, &["rbx", "rcx", "rdx", "r8", "r9", "rax"]),
    )
    .unwrap();
    assert_eq!(iretq_full_rax.bytes().len(), 7 + 14 * 4 + 5);
    assert_eq!(
        &iretq_full_rax.bytes()[7..11],
        &[0x48, 0x8b, 0x58, 0x08] // mov rbx, [rax + 8]
    );

    // Full-context `sysretq` with aliased registers (rip=r11, rflags=rcx, user_rsp=rax, regs_ptr=r10):
    // pushes all 4 onto the kernel stack, pops into (rcx, r11, r10, rax), restores
    // 11 non-rcx/r11/r10/rax GPRs, switches `rsp <- r10`, restores r10 and rax, then `sysretq`.
    let sysret_full = encode_x86_64_selected_form(
        p,
        Kind::RegisterAccess {
            operation: RegisterOperation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext),
        },
        Key {
            family: Family::PrivilegeSystemReturnFullContext,
            variant: 0,
        },
        &views(p, &["r11", "rcx", "rax", "r10"]),
    )
    .unwrap();
    assert_eq!(
        &sysret_full.bytes()[..12],
        &[
            0x41, 0x52, // push r10 (regs_ptr)
            0x50, // push rax (user_rsp)
            0x51, // push rcx (rflags)
            0x41, 0x53, // push r11 (rip)
            0x59, // pop rcx (rip)
            0x41, 0x5b, // pop r11 (rflags)
            0x41, 0x5a, // pop r10 (user_rsp)
            0x58, // pop rax (regs_ptr)
        ]
    );
    assert_eq!(
        &sysret_full.bytes()[sysret_full.bytes().len() - 13..],
        &[
            0x4c, 0x89, 0xd4, // mov rsp, r10
            0x4c, 0x8b, 0x50, 0x48, // mov r10, [rax + 72]
            0x48, 0x8b, 0x00, // mov rax, [rax]
            0x48, 0x0f, 0x07, // sysretq
        ]
    );
    assert_eq!(sysret_full.bytes().len(), 12 + 11 * 4 + 13);
}

#[test]
fn conditional_branch_zero_encodes_je_near_and_short_forms() {
    let p = phys();
    let k = Key {
        family: Family::ConditionalBranchZero,
        variant: 0,
    };

    let near = encode_x86_64_selected_zero_branch_form(p, k, 0x1234).unwrap();
    assert_eq!(near.bytes(), &[0x0f, 0x84, 0x34, 0x12, 0x00, 0x00]);
    assert_eq!(
        validate_x86_64_selected_zero_branch_form(p, k, 0x1234, near.bytes()).unwrap(),
        near
    );
    // Negative: `jne rel32` bytes must not validate as `ConditionalBranchZero`.
    assert!(
        validate_x86_64_selected_zero_branch_form(p, k, 0x1234, &[0x0f, 0x85, 0x34, 0x12, 0, 0])
            .is_err()
    );

    let short = encode_x86_64_selected_short_zero_branch_form(p, k, 16).unwrap();
    assert_eq!(short.bytes(), &[0x74, 0x10]);
    assert_eq!(
        validate_x86_64_selected_short_zero_branch_form(p, k, 16, short.bytes()).unwrap(),
        short
    );
    // Negative: `jne rel8` bytes must not validate as `ConditionalBranchZero`.
    assert!(validate_x86_64_selected_short_zero_branch_form(p, k, 16, &[0x75, 0x10]).is_err());
}

#[test]
fn conditional_branch_u64_less_or_equal_and_greater_than_encode_jbe_and_ja() {
    let p = phys();

    let le_near_key = Key {
        family: Family::ConditionalBranchU64LessOrEqual,
        variant: 0,
    };
    let le_short_key = Key {
        family: Family::ConditionalBranchU64LessOrEqual,
        variant: 1,
    };
    let le_near =
        encode_x86_64_selected_u64_less_or_equal_branch_form(p, le_near_key, 0x1234).unwrap();
    assert_eq!(le_near.bytes(), &[0x0f, 0x86, 0x34, 0x12, 0x00, 0x00]);
    assert_eq!(
        validate_x86_64_selected_u64_less_or_equal_branch_form(
            p,
            le_near_key,
            0x1234,
            le_near.bytes(),
        )
        .unwrap(),
        le_near
    );
    let le_short =
        encode_x86_64_selected_u64_less_or_equal_branch_form(p, le_short_key, 16).unwrap();
    assert_eq!(le_short.bytes(), &[0x76, 0x10]);
    assert_eq!(
        validate_x86_64_selected_u64_less_or_equal_branch_form(
            p,
            le_short_key,
            16,
            le_short.bytes(),
        )
        .unwrap(),
        le_short
    );
    // Negative: `ja` opcode must not validate as `ConditionalBranchU64LessOrEqual`.
    assert!(
        validate_x86_64_selected_u64_less_or_equal_branch_form(
            p,
            le_near_key,
            0x1234,
            &[0x0f, 0x87, 0x34, 0x12, 0, 0],
        )
        .is_err()
    );
    assert!(
        validate_x86_64_selected_u64_less_or_equal_branch_form(p, le_short_key, 16, &[0x77, 0x10])
            .is_err()
    );

    let gt_near_key = Key {
        family: Family::ConditionalBranchU64GreaterThan,
        variant: 0,
    };
    let gt_short_key = Key {
        family: Family::ConditionalBranchU64GreaterThan,
        variant: 1,
    };
    let gt_near =
        encode_x86_64_selected_u64_greater_than_branch_form(p, gt_near_key, 0x1234).unwrap();
    assert_eq!(gt_near.bytes(), &[0x0f, 0x87, 0x34, 0x12, 0x00, 0x00]);
    assert_eq!(
        validate_x86_64_selected_u64_greater_than_branch_form(
            p,
            gt_near_key,
            0x1234,
            gt_near.bytes(),
        )
        .unwrap(),
        gt_near
    );
    let gt_short =
        encode_x86_64_selected_u64_greater_than_branch_form(p, gt_short_key, -16).unwrap();
    assert_eq!(gt_short.bytes(), &[0x77, 0xf0]);
    assert_eq!(
        validate_x86_64_selected_u64_greater_than_branch_form(
            p,
            gt_short_key,
            -16,
            gt_short.bytes(),
        )
        .unwrap(),
        gt_short
    );
    // Negative: `jbe` opcode must not validate as `ConditionalBranchU64GreaterThan`.
    assert!(
        validate_x86_64_selected_u64_greater_than_branch_form(
            p,
            gt_near_key,
            0x1234,
            &[0x0f, 0x86, 0x34, 0x12, 0, 0],
        )
        .is_err()
    );
    assert!(
        validate_x86_64_selected_u64_greater_than_branch_form(p, gt_short_key, -16, &[0x76, 0xf0])
            .is_err()
    );
}

#[test]
fn add_shifted_left_i64_encodes_scaled_lea_and_rejects_out_of_range() {
    let p = phys();
    let k = Key {
        family: Family::AddShiftedLeftI64,
        variant: 0,
    };

    let scale2 = encode_x86_64_selected_form(
        p,
        Kind::AddShiftedLeftI64 { shift: 1 },
        k,
        &views(p, &["rdi", "rsi", "rax"]),
    )
    .unwrap();
    assert_eq!(scale2.bytes(), &[0x48, 0x8d, 0x04, 0x77]);

    let scale8_rbp = encode_x86_64_selected_form(
        p,
        Kind::AddShiftedLeftI64 { shift: 3 },
        k,
        &views(p, &["rbp", "r12", "r8"]),
    )
    .unwrap();
    assert_eq!(scale8_rbp.bytes(), &[0x4e, 0x8d, 0x44, 0xe5, 0x00]);

    // Negative: shifts outside 1..=3 and `rsp` as the scaled index must reject.
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::AddShiftedLeftI64 { shift: 0 },
            k,
            &views(p, &["rdi", "rsi", "rax"]),
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::AddShiftedLeftI64 { shift: 4 },
            k,
            &views(p, &["rdi", "rsi", "rax"]),
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::AddShiftedLeftI64 { shift: 1 },
            k,
            &views(p, &["rdi", "rsp", "rax"]),
        )
        .is_err()
    );
}

#[test]
fn immediate_products_use_the_shortest_signed_width_and_preserve_the_binding() {
    let physical = phys();
    let flags = physical.model().view_named("condition_flags").unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([19; 32]);
    for (immediate, registers, expected) in [
        (
            i32::MIN,
            ["rax", "rcx"],
            &[0x48, 0x69, 0xc8, 0, 0, 0, 0x80][..],
        ),
        (
            -129,
            ["rdx", "rax"],
            &[0x48, 0x69, 0xc2, 0x7f, 0xff, 0xff, 0xff],
        ),
        (-128, ["r9", "r10"], &[0x4d, 0x6b, 0xd1, 0x80]),
        (-1, ["r12", "rax"], &[0x49, 0x6b, 0xc4, 0xff]),
        (0, ["r13", "r13"], &[0x4d, 0x6b, 0xed, 0]),
        (17, ["rax", "r8"], &[0x4c, 0x6b, 0xc0, 17]),
        (127, ["rcx", "rcx"], &[0x48, 0x6b, 0xc9, 127]),
        (128, ["rax", "rcx"], &[0x48, 0x69, 0xc8, 0x80, 0, 0, 0]),
        (
            i32::MAX,
            ["r8", "r15"],
            &[0x4d, 0x69, 0xf8, 0xff, 0xff, 0xff, 0x7f],
        ),
    ] {
        let operands = views(physical, &registers);
        for (kind, family) in [
            (
                Kind::ExactMultiplyI64Immediate {
                    immediate,
                    obligation,
                    accepted_fact,
                },
                Family::ExactMultiplyI64Immediate,
            ),
            (
                Kind::WrappingMultiplyI64Immediate { immediate },
                Family::WrappingMultiplyI64Immediate,
            ),
        ] {
            let key = Key { family, variant: 0 };
            let encoded = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
            assert_eq!(encoded.bytes(), expected);
            let footprint = encoded.footprint();
            assert_eq!(footprint.register_reads, [operands[0]]);
            assert_eq!(footprint.register_writes, [operands[1]]);
            assert_eq!(footprint.encoded.implicit_unit_clobbers, flags.units);
            assert!(footprint.writes_rflags);
            let validate = |bytes: &[u8]| {
                validate_x86_64_selected_form_encoding(physical, kind, key, &operands, bytes)
            };
            assert_eq!(validate(expected).unwrap(), encoded);
            for bit in 0..expected.len() * 8 {
                let mut corrupted = expected.to_vec();
                corrupted[bit / 8] ^= 1 << (bit % 8);
                assert!(validate(&corrupted).is_err());
            }
            if expected.len() == 4 {
                let mut overlong = vec![expected[0], 0x69, expected[2]];
                overlong.extend(immediate.to_le_bytes());
                assert!(validate(&overlong).is_err());
            }
            assert!(
                encode_x86_64_selected_form(physical, kind, Key { family, variant: 1 }, &operands)
                    .is_err()
            );
            assert!(encode_x86_64_selected_form(physical, kind, key, &operands[..1]).is_err());
        }
    }
}

#[test]
fn compact_imm8_compare_mask_and_load8_indexed_round_trip_and_reject_overlong() {
    let p = phys();

    // CompareI64Immediate uses TEST for zero. 1..=127 uses 4-byte 0x83 imm8; 128..=4095 uses 7-byte 0x81 imm32.
    let cmp_key = Key {
        family: Family::CompareI64Immediate,
        variant: 0,
    };
    for (imm, reg, expected) in [
        (0u128, "rax", &[0x48, 0x85, 0xc0][..]),
        (0, "r11", &[0x4d, 0x85, 0xdb]),
        (127, "r11", &[0x49, 0x83, 0xfb, 0x7f]),
        (128, "rax", &[0x48, 0x81, 0xf8, 0x80, 0x00, 0x00, 0x00]),
    ] {
        let kind = Kind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(imm),
        };
        let ops = views(p, &[reg]);
        let enc = encode_x86_64_selected_form(p, kind, cmp_key, &ops).unwrap();
        assert_eq!(enc.bytes(), expected, "CompareI64Immediate({imm})");
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, cmp_key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }
    let zero = Kind::CompareI64Immediate {
        immediate: IntegerValue::Signed(0),
    };
    let operands = views(p, &["r11"]);
    for invalid in [
        &[0x49, 0x83, 0xfb, 0][..],
        &[0x45, 0x85, 0xdb],
        &[0x4d, 0x85, 0xda],
    ] {
        assert!(
            validate_x86_64_selected_form_encoding(p, zero, cmp_key, &operands, invalid).is_err()
        );
    }
    // Overlong imm32 encoding for immediate=127 must be rejected.
    assert!(
        validate_x86_64_selected_form_encoding(
            p,
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(127),
            },
            cmp_key,
            &views(p, &["rax"]),
            &[0x48, 0x81, 0xf8, 0x7f, 0, 0, 0],
        )
        .is_err()
    );

    // Low-width masks prefer sign-extended imm8, then the accumulator encoding.
    let mask_key = Key {
        family: Family::BitwiseAndI64Mask,
        variant: 0,
    };
    for (width, ops_names, expected) in [
        (7u8, &["rax", "rax"][..], &[0x83, 0xe0, 0x7f][..]),
        (7, &["rcx", "rax"], &[0x89, 0xc8, 0x83, 0xe0, 0x7f]),
        (8, &["rax", "rax"], &[0x25, 0xff, 0x00, 0x00, 0x00]),
    ] {
        let kind = Kind::BitwiseAndI64Mask { width };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_form(p, kind, mask_key, &ops).unwrap();
        assert_eq!(enc.bytes(), expected, "BitwiseAndI64Mask({width})");
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, mask_key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    // Load8Indexed: ordinary low-register base uses 4-byte mod=00 without REX;
    // rbp/r13 uses 6-byte mod=01 disp8=0 without REX.W.
    let load8_key = Key {
        family: Family::Load8Indexed,
        variant: 0,
    };
    for (ops_names, expected) in [
        (&["rcx", "rax", "rax"][..], &[0x0f, 0xb6, 0x04, 0x01][..]),
        (
            &["r13", "rcx", "r15"],
            &[0x45, 0x0f, 0xb6, 0x7c, 0x0d, 0x00],
        ),
    ] {
        let ops = views(p, ops_names);
        let enc =
            encode_x86_64_selected_memory_form(p, Kind::Load8Indexed, load8_key, &ops, 0).unwrap();
        assert_eq!(enc.bytes(), expected, "Load8Indexed({ops_names:?})");
        assert_eq!(
            validate_x86_64_selected_memory_form(
                p,
                Kind::Load8Indexed,
                load8_key,
                &ops,
                0,
                enc.bytes()
            )
            .unwrap(),
            enc
        );
    }
    // Overlong disp32=0 and redundant REX.W encodings for Load8Indexed must be rejected.
    for rejected in [
        &[0x48, 0x0f, 0xb6, 0x84, 0x01, 0, 0, 0, 0][..],
        &[0x48, 0x0f, 0xb6, 0x04, 0x01][..],
    ] {
        assert!(
            validate_x86_64_selected_memory_form(
                p,
                Kind::Load8Indexed,
                load8_key,
                &views(p, &["rcx", "rax", "rax"]),
                0,
                rejected,
            )
            .is_err()
        );
    }

    // Store byte keeps REX=0x40 when storing sil/dil/bpl, elides it for al/cl/dl/bl.
    let store_key = Key {
        family: Family::Store,
        variant: 0,
    };
    let store1 = Kind::Store {
        byte_offset: 0,
        byte_size: 1,
    };
    let sil_store =
        encode_x86_64_selected_memory_form(p, store1, store_key, &views(p, &["rax", "rsi"]), 0)
            .unwrap();
    assert_eq!(sil_store.bytes(), &[0x40, 0x88, 0x30]);
    let al_store =
        encode_x86_64_selected_memory_form(p, store1, store_key, &views(p, &["rsi", "rax"]), 0)
            .unwrap();
    assert_eq!(al_store.bytes(), &[0x88, 0x06]);
    assert!(
        validate_x86_64_selected_memory_form(
            p,
            store1,
            store_key,
            &views(p, &["rsi", "rax"]),
            0,
            &[0x40, 0x88, 0x06],
        )
        .is_err()
    );

    // Scalar QWORD-loop CopyBytes (60 B) and ZeroBytes (54 B) and AVX2-vectorized
    // VectorCopyBytes (94 B) and VectorZeroBytes (85 B) stay at their exact declared sizes
    // across ordinary and rbp/r13/sil register combinations and round-trip validate.
    for (kind, family, expected_len) in [
        (Kind::CopyBytes, Family::CopyBytes, 60),
        (Kind::VectorCopyBytes, Family::VectorCopyBytes, 94),
    ] {
        let copy_key = Key { family, variant: 0 };
        for names in [
            ["rdi", "rsi", "rdx", "rcx", "rax"],
            ["rbp", "r13", "r8", "r9", "rsi"],
        ] {
            let ops = views(p, &names);
            let enc = encode_x86_64_selected_form(p, kind, copy_key, &ops).unwrap();
            assert_eq!(enc.bytes().len(), expected_len);
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, copy_key, &ops, enc.bytes())
                    .unwrap(),
                enc
            );
        }
    }
    for (kind, family, expected_len) in [
        (Kind::ZeroBytes, Family::ZeroBytes, 54),
        (Kind::VectorZeroBytes, Family::VectorZeroBytes, 85),
    ] {
        let zero_key = Key { family, variant: 0 };
        for names in [["rdi", "rsi", "rcx"], ["r13", "r8", "r9"]] {
            let ops = views(p, &names);
            let enc = encode_x86_64_selected_form(p, kind, zero_key, &ops).unwrap();
            assert_eq!(enc.bytes().len(), expected_len);
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, zero_key, &ops, enc.bytes())
                    .unwrap(),
                enc
            );
        }
    }
}

#[test]
fn direct_frame_loads_and_stores_encode_compact_rsp_forms_and_reject_overlong() {
    let p = phys();
    let local = selected_instructions::FrameStorageSlotId::Local(
        selected_instructions::LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(0),
        },
    );
    let incoming = selected_instructions::FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };
    let activation = selected_instructions::FrameStorageSlotId::ActivationBase;

    let cases: &[(Kind, Family, &[&str], i64, &[u8])] = &[
        // Direct loads: zero scratch register, shortest disp0/disp8/disp32 from rsp.
        (
            Kind::Load8Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Load8Frame,
            &["rax"],
            0,
            &[0x0f, 0xb6, 0x04, 0x24],
        ),
        (
            Kind::Load16Frame {
                slot: local,
                byte_offset: 2,
            },
            Family::Load16Frame,
            &["r8"],
            16,
            &[0x44, 0x0f, 0xb7, 0x44, 0x24, 0x10],
        ),
        (
            Kind::Load32Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Load32Frame,
            &["rax"],
            0,
            &[0x8b, 0x04, 0x24],
        ),
        (
            Kind::Load64Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Load64Frame,
            &["rax"],
            0,
            &[0x48, 0x8b, 0x04, 0x24],
        ),
        (
            Kind::Load64Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Load64Frame,
            &["r12"],
            -8,
            &[0x4c, 0x8b, 0x64, 0x24, 0xf8],
        ),
        (
            Kind::Load64Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Load64Frame,
            &["rcx"],
            256,
            &[0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00],
        ),
        // Direct stores: single mov to [rsp + disp] when alignment == 1 (no lea).
        (
            Kind::Store8Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Store8Frame,
            &["rax", "rcx"],
            0,
            &[0x88, 0x04, 0x24],
        ),
        (
            Kind::Store8Frame {
                slot: local,
                byte_offset: 1,
            },
            Family::Store8Frame,
            &["rdi", "rcx"],
            16,
            &[0x40, 0x88, 0x7c, 0x24, 0x10],
        ),
        (
            Kind::Store16Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Store16Frame,
            &["rax", "rcx"],
            0,
            &[0x66, 0x89, 0x04, 0x24],
        ),
        (
            Kind::Store32Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::Store32Frame,
            &["rax", "rcx"],
            0,
            &[0x89, 0x04, 0x24],
        ),
        (
            Kind::Store64 {
                slot: local,
                byte_offset: 0,
            },
            Family::Store64,
            &["rax", "rcx"],
            0,
            &[0x48, 0x89, 0x04, 0x24],
        ),
        (
            Kind::Store64 {
                slot: local,
                byte_offset: 0,
            },
            Family::Store64,
            &["r9", "rcx"],
            -16,
            &[0x4c, 0x89, 0x4c, 0x24, 0xf0],
        ),
        // Scalar XMM spills use baseline MOVSD.
        (
            Kind::LoadFloat64Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::LoadFloat64Frame,
            &["xmm0", "rax"],
            0,
            &[0xf2, 0x0f, 0x10, 0x04, 0x24],
        ),
        (
            Kind::StoreFloat64Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::StoreFloat64Frame,
            &["xmm8", "rax"],
            32,
            &[0xf2, 0x44, 0x0f, 0x11, 0x44, 0x24, 0x20],
        ),
        (
            Kind::PackedLoad256Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedLoad256Frame,
            &["ymm0"],
            127,
            &[0xc5, 0xfe, 0x6f, 0x44, 0x24, 0x7f],
        ),
        (
            Kind::PackedStore256Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedStore256Frame,
            &["ymm8"],
            128,
            &[0xc5, 0x7e, 0x7f, 0x84, 0x24, 0x80, 0, 0, 0],
        ),
        (
            Kind::PackedLoad512Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedLoad512Frame,
            &["zmm31"],
            -8192,
            &[0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7c, 0x24, 0x80],
        ),
        (
            Kind::PackedStore512Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedStore512Frame,
            &["zmm0"],
            48,
            &[0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x84, 0x24, 48, 0, 0, 0],
        ),
        // Packed XMM spills use unaligned MOVUPS even on an SSE-only host.
        (
            Kind::PackedLoad128Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedLoad128Frame,
            &["xmm0", "rax"],
            0,
            &[0x0f, 0x10, 0x04, 0x24],
        ),
        (
            Kind::PackedStore128Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedStore128Frame,
            &["xmm8", "rax"],
            32,
            &[0x44, 0x0f, 0x11, 0x44, 0x24, 0x20],
        ),
        (
            Kind::PackedLoad128Frame {
                slot: local,
                byte_offset: 0,
            },
            Family::PackedLoad128Frame,
            &["xmm15", "rax"],
            -256,
            &[0x44, 0x0f, 0x10, 0xbc, 0x24, 0x00, 0xff, 0xff, 0xff],
        ),
    ];

    for &(kind, family, ops_names, disp, expected) in cases {
        let key = Key { family, variant: 0 };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_frame_form(p, kind, key, &ops, disp, 1).unwrap();
        assert_eq!(enc.bytes(), expected, "{kind:?} disp={disp}");
        assert_eq!(
            validate_x86_64_selected_frame_form(p, kind, key, &ops, disp, 1, enc.bytes()).unwrap(),
            enc
        );
        // Also reachable via `encode_x86_64_selected_memory_form` (alignment == 1).
        assert_eq!(
            encode_x86_64_selected_memory_form(p, kind, key, &ops, disp).unwrap(),
            enc
        );
    }

    let wide = Kind::PackedLoad512Frame {
        slot: local,
        byte_offset: 0,
    };
    let key = Key {
        family: Family::PackedLoad512Frame,
        variant: 0,
    };
    for (names, offset, alignment) in [
        (&["ymm0"][..], 0, 1),
        (&["zmm0", "rax"], 0, 1),
        (&["zmm0"], 0, 64),
        (&["zmm0"], i64::from(i32::MAX) + 1, 1),
        (&["zmm0"], i64::from(i32::MIN) - 1, 1),
    ] {
        assert!(
            encode_x86_64_selected_frame_form(p, wide, key, &views(p, names), offset, alignment)
                .is_err()
        );
    }
    assert!(
        validate_x86_64_selected_frame_form(
            p,
            wide,
            key,
            &views(p, &["zmm0"]),
            48,
            1,
            &[0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x44, 0x24, 48]
        )
        .is_err()
    );

    // Over-aligned slots first form the aligned address. XMM transfers use
    // r13 as scratch, which requires a disp8 byte even at offset zero.
    for (kind, family, ops_names, suffix) in [
        (
            Kind::Load64Frame {
                slot: local,
                byte_offset: 16,
            },
            Family::Load64Frame,
            &["r12"][..],
            &[0x4d, 0x8b, 0x24, 0x24][..],
        ),
        (
            Kind::Store64 {
                slot: local,
                byte_offset: 16,
            },
            Family::Store64,
            &["rax", "r12"],
            &[0x49, 0x89, 0x04, 0x24],
        ),
        (
            Kind::LoadFloat64Frame {
                slot: local,
                byte_offset: 16,
            },
            Family::LoadFloat64Frame,
            &["xmm8", "r13"],
            &[0xf2, 0x45, 0x0f, 0x10, 0x45, 0],
        ),
        (
            Kind::StoreFloat64Frame {
                slot: local,
                byte_offset: 16,
            },
            Family::StoreFloat64Frame,
            &["xmm8", "r13"],
            &[0xf2, 0x45, 0x0f, 0x11, 0x45, 0],
        ),
        (
            Kind::PackedLoad128Frame {
                slot: local,
                byte_offset: 16,
            },
            Family::PackedLoad128Frame,
            &["xmm8", "r13"],
            &[0x45, 0x0f, 0x10, 0x45, 0],
        ),
        (
            Kind::PackedStore128Frame {
                slot: local,
                byte_offset: 16,
            },
            Family::PackedStore128Frame,
            &["xmm8", "r13"],
            &[0x45, 0x0f, 0x11, 0x45, 0],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_frame_form(p, kind, key, &ops, 48, 64).unwrap();
        assert!(enc.footprint().writes_rflags);
        assert!(enc.bytes().len() <= 28);
        assert!(enc.bytes().ends_with(suffix), "{kind:?}");
        assert_eq!(
            validate_x86_64_selected_frame_form(p, kind, key, &ops, 48, 64, enc.bytes()).unwrap(),
            enc
        );
    }

    // Negative controls: reject overlong disp32, ActivationBase, and Incoming stores.
    assert!(
        validate_x86_64_selected_frame_form(
            p,
            Kind::Load64Frame {
                slot: local,
                byte_offset: 0,
            },
            Key {
                family: Family::Load64Frame,
                variant: 0,
            },
            &views(p, &["rax"]),
            0,
            1,
            &[0x48, 0x8b, 0x84, 0x24, 0, 0, 0, 0],
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_frame_form(
            p,
            Kind::Load64Frame {
                slot: activation,
                byte_offset: 0,
            },
            Key {
                family: Family::Load64Frame,
                variant: 0,
            },
            &views(p, &["rax"]),
            0,
            1,
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_frame_form(
            p,
            Kind::Store64 {
                slot: incoming,
                byte_offset: 0,
            },
            Key {
                family: Family::Store64,
                variant: 0,
            },
            &views(p, &["rax", "rcx"]),
            16,
            1,
        )
        .is_err()
    );
}

const GENERAL_REGISTERS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];

#[test]
fn bitwise_immediate_widths_match_assembler_and_preserve_flags() {
    let physical = phys();
    let mut actual = Vec::new();
    for immediate in [
        i32::MIN,
        -129,
        -128,
        -1,
        0,
        1,
        7,
        63,
        127,
        128,
        255,
        4095,
        i32::MAX,
    ] {
        let mask = i64::from(immediate) as u64;
        for (kind, family) in [
            (
                Kind::BitwiseAndI64Immediate { mask },
                Family::BitwiseAndI64Immediate,
            ),
            (
                Kind::BitwiseOrI64Immediate { mask },
                Family::BitwiseOrI64Immediate,
            ),
            (
                Kind::BitwiseXorI64Immediate { mask },
                Family::BitwiseXorI64Immediate,
            ),
        ] {
            let key = Key { family, variant: 0 };
            for source in GENERAL_REGISTERS {
                for destination in GENERAL_REGISTERS {
                    let operands = views(physical, &[source, destination]);
                    let encoded = encode_x86_64_selected_form(physical, kind, key, &operands);
                    if source == "rsp" || destination == "rsp" {
                        assert!(encoded.is_err(), "stack pointer must stay reserved");
                        continue;
                    }
                    let encoded = encoded.unwrap();
                    let bytes = encoded.bytes();
                    actual.extend_from_slice(bytes);
                    assert!(encoded.footprint().writes_rflags);
                    let validate = |candidate: &[u8]| {
                        validate_x86_64_selected_form_encoding(
                            physical, kind, key, &operands, candidate,
                        )
                    };
                    assert_eq!(validate(bytes).unwrap(), encoded);
                    let mut wrong_mask = bytes.to_vec();
                    *wrong_mask.last_mut().unwrap() ^= 1;
                    assert!(validate(&wrong_mask).is_err());
                }
            }
        }
    }
    // MASM ml64 14.44.35207, each signed immediate above, AND/OR/XOR in
    // register order. Prepend clang's MOVL or MOVQ for each untied input.
    // Only AND with a nonnegative immediate uses 32-bit operands.
    assert_assembler_bytes(
        "OMEGA_X86_BITWISE_REFERENCE",
        &actual,
        70_227,
        0x6f45_c1fb_b1da_6f88,
    );
}

#[test]
fn low_masks_share_the_immediate_encoder_and_reject_invalid_widths() {
    let physical = phys();
    let mask_key = Key {
        family: Family::BitwiseAndI64Mask,
        variant: 0,
    };
    let immediate_key = Key {
        family: Family::BitwiseAndI64Immediate,
        variant: 0,
    };
    for (source, destination) in [
        ("rax", "rax"),
        ("r15", "rax"),
        ("rdi", "rdx"),
        ("rcx", "r8"),
        ("r13", "r15"),
    ] {
        let operands = views(physical, &[source, destination]);
        for width in 1..=31 {
            let mask = (1u64 << width) - 1;
            let low = encode_x86_64_selected_form(
                physical,
                Kind::BitwiseAndI64Mask { width },
                mask_key,
                &operands,
            )
            .unwrap();
            let immediate = encode_x86_64_selected_form(
                physical,
                Kind::BitwiseAndI64Immediate { mask },
                immediate_key,
                &operands,
            )
            .unwrap();
            assert_eq!(low.bytes(), immediate.bytes());
            assert_eq!(low.footprint(), immediate.footprint());
        }
        for width in [0, 32, 63, 64] {
            assert!(
                encode_x86_64_selected_form(
                    physical,
                    Kind::BitwiseAndI64Mask { width },
                    mask_key,
                    &operands
                )
                .is_err()
            );
        }
        // Not the sign extension of a signed imm32.
        for mask in [0x8000_0000, 0xffff_ffff, 1u64 << 32] {
            assert!(
                encode_x86_64_selected_form(
                    physical,
                    Kind::BitwiseAndI64Immediate { mask },
                    immediate_key,
                    &operands
                )
                .is_err()
            );
        }
    }
}

#[test]
fn group_two_immediate_shifts_and_rotations_match_assembler_for_all_register_pairs() {
    let physical = phys();
    let registers =
        GENERAL_REGISTERS.map(|name| (name, physical.model().view_named(name).unwrap().id));
    let mut actual = Vec::new();
    for shift in 0..=u8::MAX {
        for (kind, family) in [
            (
                Kind::ShiftLeftI64Immediate { shift },
                Family::ShiftLeftI64Immediate,
            ),
            (
                Kind::ShiftRightU64Immediate { shift },
                Family::ShiftRightU64Immediate,
            ),
            (
                Kind::ShiftRightI64Immediate { shift },
                Family::ShiftRightI64Immediate,
            ),
            (
                Kind::RotateRightI64Immediate { shift },
                Family::RotateRightI64Immediate,
            ),
            (
                Kind::RotateRightI32Immediate { shift },
                Family::RotateRightI32Immediate,
            ),
        ] {
            let key = Key { family, variant: 0 };
            let width = if family == Family::RotateRightI32Immediate {
                32
            } else {
                64
            };
            let outside_width = shift == 0 || shift >= width;
            for (source, source_view) in registers {
                for (destination, destination_view) in registers {
                    let operands = [source_view, destination_view];
                    let encoded = encode_x86_64_selected_form(physical, kind, key, &operands);
                    if outside_width || source == "rsp" || destination == "rsp" {
                        assert!(encoded.is_err(), "{kind:?} {source} -> {destination}");
                        continue;
                    }
                    let encoded = encoded.unwrap();
                    let bytes = encoded.bytes();
                    actual.extend_from_slice(bytes);
                    assert!(encoded.footprint().writes_rflags);
                    let validate = |candidate: &[u8]| {
                        validate_x86_64_selected_form_encoding(
                            physical, kind, key, &operands, candidate,
                        )
                    };
                    assert_eq!(validate(bytes).unwrap(), encoded);
                    let is_lea_shift_left = family == Family::ShiftLeftI64Immediate
                        && (1..=3).contains(&shift)
                        && source != destination;
                    if is_lea_shift_left {
                        assert_eq!(bytes[1], 0x8d, "{kind:?} {source} -> {destination}");
                        let expected_len = match shift {
                            1 if source == "rbp" || source == "r13" => 5,
                            1 => 4,
                            _ => 8,
                        };
                        assert_eq!(bytes.len(), expected_len);
                        for index in [2usize, 3] {
                            let mut changed = bytes.to_vec();
                            changed[index] ^= 0x08;
                            assert!(validate(&changed).is_err());
                        }
                        if shift >= 2 {
                            assert_eq!(&bytes[4..8], &[0, 0, 0, 0]);
                            let mut nonzero_disp = bytes.to_vec();
                            nonzero_disp[4] = 1;
                            assert!(validate(&nonzero_disp).is_err());
                        }
                    } else {
                        let mut wrong_count = bytes.to_vec();
                        if shift == 1 {
                            assert_eq!(bytes[bytes.len() - 2], 0xd1);
                            wrong_count[bytes.len() - 2] = 0xc1;
                            wrong_count.push(1);
                        } else {
                            assert_eq!(bytes[bytes.len() - 3], 0xc1);
                            wrong_count[bytes.len() - 1] = 1;
                        }
                        assert!(validate(&wrong_count).is_err());
                        // Change only the operation or the destination in ModRM.
                        // A same-size instruction can compute a different result.
                        let operand = bytes.len() - if shift == 1 { 1 } else { 2 };
                        for mask in [0x08, 0x01] {
                            let mut changed = bytes.to_vec();
                            changed[operand] ^= mask;
                            assert!(validate(&changed).is_err());
                        }
                        if source != destination {
                            let mut wrong_source = bytes.to_vec();
                            let copy_operand = if bytes[0] == 0x89 { 1 } else { 2 };
                            assert_eq!(bytes[copy_operand - 1], 0x89);
                            wrong_source[copy_operand] ^= 0x08;
                            assert!(validate(&wrong_source).is_err());
                        }
                    }
                }
            }
        }
        if shift == 2 {
            // Retain the original reference for counts one and two, with three-operand
            // `lea` encodings for distinct-register `ShiftLeftI64Immediate` counts 1..=2.
            assert_assembler_bytes(
                "OMEGA_X86_SHIFT_REFERENCE",
                &actual,
                13_699,
                0x53b2_5314_44ea_1faf,
            );
        }
    }
    // GNU as 2.44 --64, AT&T order. For each count, assemble shlq (using three-operand
    // leaq for distinct-register counts 1..=3), shrq, sarq, rorq and (through 31) rorl
    // in GENERAL_REGISTERS pair order, excluding rsp.
    // (4 * 63 + 31) * 15 * 15 = 63,675 admitted encodings.
    assert_assembler_bytes(
        "OMEGA_X86_ALL_SHIFT_REFERENCE",
        &actual,
        427_336,
        0x3187_43e1_750b_c419,
    );
}

#[test]
fn shift_left_immediate_uses_three_operand_lea_for_shifts_one_to_three() {
    let physical = phys();
    let key = Key {
        family: Family::ShiftLeftI64Immediate,
        variant: 0,
    };

    // Distinct registers with shift in 1..=3 emit three-operand `lea` without a `mov`.
    let lea_cases: &[(u8, &str, &str, &[u8])] = &[
        // lea rcx, [rax + rax]
        (1, "rax", "rcx", &[0x48, 0x8d, 0x0c, 0x00]),
        // lea rax, [rbp + rbp + 0] (rbp requires disp8 = 0)
        (1, "rbp", "rax", &[0x48, 0x8d, 0x44, 0x2d, 0x00]),
        // lea r8, [r12 + r12] (r12 has REX.X=1, REX.B=1)
        (1, "r12", "r8", &[0x4f, 0x8d, 0x04, 0x24]),
        // lea r9, [r13 + r13 + 0] (r13 requires disp8 = 0)
        (1, "r13", "r9", &[0x4f, 0x8d, 0x4c, 0x2d, 0x00]),
        // lea rcx, [0 + rax*4]
        (2, "rax", "rcx", &[0x48, 0x8d, 0x0c, 0x85, 0, 0, 0, 0]),
        // lea rax, [0 + rbp*4]
        (2, "rbp", "rax", &[0x48, 0x8d, 0x04, 0xad, 0, 0, 0, 0]),
        // lea r10, [0 + r8*4]
        (2, "r8", "r10", &[0x4e, 0x8d, 0x14, 0x85, 0, 0, 0, 0]),
        // lea r15, [0 + r12*8]
        (3, "r12", "r15", &[0x4e, 0x8d, 0x3c, 0xe5, 0, 0, 0, 0]),
        // lea r8, [0 + r13*8]
        (3, "r13", "r8", &[0x4e, 0x8d, 0x04, 0xed, 0, 0, 0, 0]),
        // lea rdx, [0 + r15*8]
        (3, "r15", "rdx", &[0x4a, 0x8d, 0x14, 0xfd, 0, 0, 0, 0]),
    ];
    for &(shift, source, destination, expected) in lea_cases {
        let operands = views(physical, &[source, destination]);
        let encoded = encode_x86_64_selected_form(
            physical,
            Kind::ShiftLeftI64Immediate { shift },
            key,
            &operands,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes(),
            expected,
            "shift={shift} {source} -> {destination}"
        );
    }

    // Same register with shift in 1..=3 keeps compact in-place `shl`.
    let in_place_cases: &[(u8, &str, &[u8])] = &[
        (1, "rax", &[0x48, 0xd1, 0xe0]),
        (2, "rcx", &[0x48, 0xc1, 0xe1, 0x02]),
        (3, "r12", &[0x49, 0xc1, 0xe4, 0x03]),
    ];
    for &(shift, register, expected) in in_place_cases {
        let operands = views(physical, &[register, register]);
        let encoded = encode_x86_64_selected_form(
            physical,
            Kind::ShiftLeftI64Immediate { shift },
            key,
            &operands,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes(),
            expected,
            "in-place shift={shift} {register}"
        );
    }

    // Shift >= 4 with distinct registers still emits `mov dst, src; shl dst, shift`.
    let shift_four = encode_x86_64_selected_form(
        physical,
        Kind::ShiftLeftI64Immediate { shift: 4 },
        key,
        &views(physical, &["r8", "r11"]),
    )
    .unwrap();
    assert_eq!(
        shift_four.bytes(),
        &[0x4d, 0x89, 0xc3, 0x49, 0xc1, 0xe3, 0x04]
    );
}

fn assert_assembler_bytes(variable: &str, actual: &[u8], length: usize, digest: u64) {
    assert_eq!(actual.len(), length);
    if let Some(path) = std::env::var_os(variable) {
        let reference = std::fs::read(path).unwrap();
        assert_eq!(actual.len(), reference.len());
        for (offset, (encoded, assembled)) in actual.iter().zip(reference).enumerate() {
            assert_eq!(*encoded, assembled, "assembler byte {offset}");
        }
    }
    let checksum = actual.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
    });
    assert_eq!(checksum, digest);
}

#[test]
fn extending_a_63_bit_word_uses_two_unit_shifts() {
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};
    let physical = phys();
    for (sign, final_operand) in [(Signed, 0xf8), (Unsigned, 0xe8)] {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 63).unwrap();
        let kind = Kind::ExtendIntegerWord(
            selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
        );
        let key = Key {
            family: Family::ExtendIntegerWord,
            variant: 0,
        };
        for source in ["r8", "rax"] {
            let operands = views(physical, &[source, "r8"]);
            let mut expected = Vec::new();
            if source != "r8" {
                expected.extend([0x49, 0x89, 0xc0]);
            }
            expected.extend([0x49, 0xd1, 0xe0, 0x49, 0xd1, final_operand]);
            let encoded = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
            assert_eq!(encoded.bytes(), expected);
        }
    }
}

#[test]
fn rotate_right_i64_immediate_encodes_rorq_and_rejects_out_of_range_shift() {
    let p = phys();
    let alt = Key {
        family: Family::RotateRightI64Immediate,
        variant: 0,
    };

    // rorq $17, %rax == 48 c1 c8 11
    let same = encode_x86_64_selected_form(
        p,
        Kind::RotateRightI64Immediate { shift: 17 },
        alt,
        &views(p, &["rax", "rax"]),
    )
    .expect("rorq $17, %rax");
    assert_eq!(same.bytes(), [0x48, 0xc1, 0xc8, 0x11]);

    // movq %rax, %r12; rorq $51, %r12 == 49 89 c4 49 c1 cc 33
    let distinct = encode_x86_64_selected_form(
        p,
        Kind::RotateRightI64Immediate { shift: 51 },
        alt,
        &views(p, &["rax", "r12"]),
    )
    .expect("mov + rorq $51, %r12");
    assert_eq!(distinct.bytes(), [0x49, 0x89, 0xc4, 0x49, 0xc1, 0xcc, 0x33]);

    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::RotateRightI64Immediate { shift: 0 },
            alt,
            &views(p, &["rax", "rax"]),
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::RotateRightI64Immediate { shift: 64 },
            alt,
            &views(p, &["rax", "rax"]),
        )
        .is_err()
    );
}

#[test]
fn rotate_right_i32_immediate_encodes_rorl_and_rejects_out_of_range_shift() {
    let p = phys();
    let alt = Key {
        family: Family::RotateRightI32Immediate,
        variant: 0,
    };

    // rorl $25, %eax == c1 c8 19
    let same = encode_x86_64_selected_form(
        p,
        Kind::RotateRightI32Immediate { shift: 25 },
        alt,
        &views(p, &["rax", "rax"]),
    )
    .expect("rorl $25, %eax");
    assert_eq!(same.bytes(), [0xc1, 0xc8, 0x19]);

    // movl %eax, %r12d; rorl $17, %r12d == 41 89 c4 41 c1 cc 11
    let distinct = encode_x86_64_selected_form(
        p,
        Kind::RotateRightI32Immediate { shift: 17 },
        alt,
        &views(p, &["rax", "r12"]),
    )
    .expect("movl + rorl $17, %r12d");
    assert_eq!(distinct.bytes(), [0x41, 0x89, 0xc4, 0x41, 0xc1, 0xcc, 0x11]);

    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::RotateRightI32Immediate { shift: 0 },
            alt,
            &views(p, &["rax", "rax"]),
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::RotateRightI32Immediate { shift: 32 },
            alt,
            &views(p, &["rax", "rax"]),
        )
        .is_err()
    );
}

#[test]
fn r1b_indexed_mem_alu_and_vex_xmm_shift_forms_encode_and_validate() {
    let p = phys();
    // `LoadIndexed` / `StoreIndexed` with nonzero disp, scale, and base=r13 SIB edge case.
    for (kind, family, ops_names, disp, expected) in [
        (
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 8,
                signed: false,
            },
            Family::LoadIndexed64,
            &["rdx", "rax", "rbx"][..],
            0i64,
            &[0x48, 0x8b, 0x1c, 0xc2][..],
        ),
        (
            Kind::LoadIndexed {
                byte_offset: 24,
                byte_size: 1,
                scale: 2,
                signed: false,
            },
            Family::LoadIndexed8,
            &["r13", "rcx", "r15"][..],
            24,
            &[0x45, 0x0f, 0xb6, 0x7c, 0x4d, 0x18][..],
        ),
        (
            Kind::LoadIndexed {
                byte_offset: 0x810,
                byte_size: 4,
                scale: 4,
                signed: true,
            },
            Family::LoadIndexed32,
            &["rbp", "r15", "r15"][..],
            0x810,
            &[0x4e, 0x63, 0xbc, 0xbd, 0x10, 0x08, 0x00, 0x00][..],
        ),
        (
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 2,
                scale: 2,
                signed: true,
            },
            Family::LoadIndexed16,
            &["r13", "rax", "rax"][..],
            0,
            &[0x49, 0x0f, 0xbf, 0x44, 0x45, 0x00][..],
        ),
        (
            Kind::LoadIndexed {
                byte_offset: 8,
                byte_size: 1,
                scale: 1,
                signed: true,
            },
            Family::LoadIndexed8,
            &["rdx", "rcx", "rsi"][..],
            8,
            &[0x48, 0x0f, 0xbe, 0x74, 0x0a, 0x08][..],
        ),
        (
            Kind::StoreIndexed {
                byte_offset: 256,
                byte_size: 8,
                scale: 8,
            },
            Family::StoreIndexed,
            &["rdx", "rax", "rdi"][..],
            256,
            &[0x48, 0x89, 0xbc, 0xc2, 0x00, 0x01, 0x00, 0x00][..],
        ),
        (
            Kind::CompareMemI64 {
                byte_offset: 16,
                mem_on_left: false,
            },
            Family::CompareMemI64,
            &["rax", "rcx"][..],
            16,
            &[0x48, 0x3b, 0x41, 0x10][..],
        ),
        (
            Kind::CompareMemI64 {
                byte_offset: 16,
                mem_on_left: true,
            },
            Family::CompareMemI64,
            &["rax", "rcx"][..],
            16,
            &[0x48, 0x39, 0x41, 0x10][..],
        ),
        (
            Kind::CompareMemI64Immediate {
                immediate: IntegerValue::Unsigned(0x41),
                byte_offset: 4,
                byte_size: 1,
            },
            Family::CompareMemByteImmediate,
            &["rsi"][..],
            4,
            &[0x80, 0x7e, 0x04, 0x41][..],
        ),
        (
            Kind::CompareMemI64Immediate {
                immediate: IntegerValue::Signed(-1),
                byte_offset: 8,
                byte_size: 8,
            },
            Family::CompareMemI64Immediate,
            &["rsi"][..],
            8,
            &[0x48, 0x83, 0x7e, 0x08, 0xff][..],
        ),
        (
            Kind::AddMemI64 { byte_offset: 16 },
            Family::AddMemI64,
            &["rax", "rcx", "rax"][..],
            16,
            &[0x48, 0x03, 0x41, 0x10][..],
        ),
        (
            Kind::AddMemI64 { byte_offset: 16 },
            Family::AddMemI64,
            &["rax", "rcx", "rdx"][..],
            16,
            &[0x48, 0x89, 0xc2, 0x48, 0x03, 0x51, 0x10][..],
        ),
        (
            Kind::AddMemI64 { byte_offset: 16 },
            Family::AddMemI64,
            &["rax", "rcx", "rcx"][..],
            16,
            &[0x48, 0x8b, 0x49, 0x10, 0x48, 0x01, 0xc1][..],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, disp).unwrap();
        assert_eq!(enc.bytes(), expected, "{kind:?}");
        assert_eq!(
            validate_x86_64_selected_memory_form(p, kind, key, &ops, disp, enc.bytes()).unwrap(),
            enc
        );
    }

    // CompareMemByteImmediate must reject out-of-u8 immediates; LoadIndexed rejects rsp index.
    assert!(
        encode_x86_64_selected_memory_form(
            p,
            Kind::CompareMemI64Immediate {
                immediate: IntegerValue::Unsigned(256),
                byte_offset: 0,
                byte_size: 1,
            },
            Key {
                family: Family::CompareMemByteImmediate,
                variant: 0
            },
            &views(p, &["rsi"]),
            0,
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_memory_form(
            p,
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 8,
                signed: false,
            },
            Key {
                family: Family::LoadIndexed64,
                variant: 0
            },
            &views(p, &["rax", "rsp", "rcx"]),
            0,
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_memory_form(
            p,
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 8,
                signed: true,
            },
            Key {
                family: Family::LoadIndexed64,
                variant: 0
            },
            &views(p, &["rdx", "rax", "rbx"]),
            0,
        )
        .is_err()
    );

    // IEEE float ops that shift XMM bitfields (Negate / FromInteger(U64)) emit VEX, never legacy 66 0f 72/73.
    for (op, format, ops_names) in [
        (
            selected_instructions::IeeeFloatArithmeticOperation::Negate,
            selected_instructions::IeeeFloatFormat::Binary32,
            &["rax", "rcx"][..],
        ),
        (
            selected_instructions::IeeeFloatArithmeticOperation::FromInteger(
                selected_instructions::IeeeFloatIntegerCarrier::U64,
            ),
            selected_instructions::IeeeFloatFormat::Binary64,
            &["rax", "rcx"][..],
        ),
    ] {
        let form = IeeeFloatArithmeticForm {
            operation: op,
            format,
        };
        let kind = Kind::NearestIeeeFloatArithmetic { form };
        let key = Key {
            family: Family::NearestIeeeFloatArithmetic(form),
            variant: 0,
        };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert!(
            !enc.bytes()
                .windows(3)
                .any(|w| w == [0x66, 0x0f, 0x72] || w == [0x66, 0x0f, 0x73]),
            "legacy 66 0f 72/73 leaked into {:?}: {:02x?}",
            op,
            enc.bytes()
        );
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    }

    // Sub-32-bit int-to-float uses packed VEX.128.F3.0F E6 (vcvtdq2pd), whose vvvv must be 1111 (0xfa), not !LEFT (0xda).
    for carrier in [
        selected_instructions::IeeeFloatIntegerCarrier::U8,
        selected_instructions::IeeeFloatIntegerCarrier::I8,
        selected_instructions::IeeeFloatIntegerCarrier::U16,
        selected_instructions::IeeeFloatIntegerCarrier::I16,
    ] {
        for format in [
            selected_instructions::IeeeFloatFormat::Binary32,
            selected_instructions::IeeeFloatFormat::Binary64,
        ] {
            let form = IeeeFloatArithmeticForm {
                operation: selected_instructions::IeeeFloatArithmeticOperation::FromInteger(
                    carrier,
                ),
                format,
            };
            let kind = Kind::NearestIeeeFloatArithmetic { form };
            let key = Key {
                family: Family::NearestIeeeFloatArithmetic(form),
                variant: 0,
            };
            let ops = views(p, &["rax", "rcx"]);
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            assert!(
                enc.bytes()
                    .windows(4)
                    .any(|w| w == [0xc5, 0xfa, 0xe6, 0xe4]),
                "missing valid vcvtdq2pd (vvvv=1111) for {:?}/{:?}: {:02x?}",
                carrier,
                format,
                enc.bytes()
            );
            assert!(
                !enc.bytes()
                    .windows(4)
                    .any(|w| w == [0xc5, 0xda, 0xe6, 0xe4]),
                "invalid vcvtdq2pd vvvv leaked for {:?}/{:?}: {:02x?}",
                carrier,
                format,
                enc.bytes()
            );
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
                enc
            );
        }
    }
}

#[test]
fn sse_integer_binary_forms_overwrite_only_the_left_xmm() {
    use selected_instructions::instructions::SseIntegerOp;
    let physical = phys();
    let key = Key {
        family: Family::PackedSseBinary128Reg,
        variant: 0,
    };
    let operands = views(physical, &["xmm9", "xmm15", "xmm9"]);
    let untied = views(physical, &["xmm9", "xmm15", "xmm15"]);
    for (operation, opcode) in [
        (SseIntegerOp::AddBytes, &[0xfc][..]),
        (SseIntegerOp::AddBytesUnsignedSaturating, &[0xdc]),
        (SseIntegerOp::SubBytesUnsignedSaturating, &[0xd8]),
        (SseIntegerOp::AddWordsSignedSaturating, &[0xed]),
        (SseIntegerOp::SubWordsSignedSaturating, &[0xe9]),
        (SseIntegerOp::UnpackLowQuadwords, &[0x6c]),
        (SseIntegerOp::SubBytes, &[0xf8]),
        (SseIntegerOp::AddWords, &[0xfd]),
        (SseIntegerOp::SubWords, &[0xf9]),
        (SseIntegerOp::MulLowWords, &[0xd5]),
        (SseIntegerOp::AddDoublewords, &[0xfe]),
        (SseIntegerOp::SubDoublewords, &[0xfa]),
        (SseIntegerOp::MulLowDoublewords, &[0x38, 0x40]),
        (SseIntegerOp::And, &[0xdb]),
        (SseIntegerOp::Or, &[0xeb]),
        (SseIntegerOp::Xor, &[0xef]),
    ] {
        let kind = Kind::PackedSseBinary128Reg { operation };
        let expected = [&[0x66, 0x45, 0x0f][..], opcode, &[0xcf]].concat();
        let encoding = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
        assert_eq!(encoding.bytes(), expected, "{operation:?}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, &expected)
                .unwrap(),
            encoding
        );
        assert_eq!(encoding.footprint().encoded.external_operand_reads, [0, 1]);
        assert_eq!(encoding.footprint().encoded.external_operand_writes, [2]);
        assert!(encode_x86_64_selected_form(physical, kind, key, &untied).is_err());
        assert_every_bit_flip_rejected(&expected, |mutated| {
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, mutated).is_err()
        });
    }
    let copy = Key {
        family: Family::PackedCopy128Reg,
        variant: 0,
    };
    for (names, expected) in [
        (["xmm11", "xmm1"], &[0x66, 0x41, 0x0f, 0x6f, 0xcb][..]),
        (["xmm5", "xmm5"], &[]),
    ] {
        let operands = views(physical, &names);
        let encoding =
            encode_x86_64_selected_form(physical, Kind::PackedCopy128Reg, copy, &operands).unwrap();
        assert_eq!(encoding.bytes(), expected);
        assert_eq!(
            validate_x86_64_selected_form_encoding(
                physical,
                Kind::PackedCopy128Reg,
                copy,
                &operands,
                expected
            )
            .unwrap(),
            encoding
        );
    }
}

#[test]
fn wrapping_halfwords_use_sse2_and_store_exactly_eight_bytes() {
    let physical = phys();
    // Independently assembled with clang -cc1as -triple x86_64-apple-darwin
    // -show-encoding. All register banks and the SIB index need extension bits.
    for (kind, family, names, expected) in [
        (
            Kind::PackedFromGpr64ZeroExtend,
            Family::PackedFromGpr64ZeroExtend,
            &["r12", "xmm15"][..],
            &[0x66, 0x4d, 0x0f, 0x6e, 0xfc][..],
        ),
        (
            Kind::PackedNarrowI32x4ToI16x4WrappingReg,
            Family::PackedNarrowI32x4ToI16x4WrappingReg,
            &["xmm2", "xmm9"],
            &[
                0xf2, 0x44, 0x0f, 0x70, 0xca, 0x88, 0xf3, 0x45, 0x0f, 0x70, 0xc9, 0x88, 0x66, 0x45,
                0x0f, 0x70, 0xc9, 0x88, 0xf3, 0x45, 0x0f, 0x7e, 0xc9,
            ],
        ),
        (
            Kind::PackedShiftLeftUniformI16x8Reg,
            Family::PackedShiftLeftUniformI16x8Reg,
            &["xmm9", "xmm15", "xmm9"],
            &[0x66, 0x45, 0x0f, 0xf1, 0xcf],
        ),
        (
            Kind::PackedStore64Indexed {
                byte_offset: 16,
                scale: 2,
            },
            Family::PackedStore64Indexed,
            &["r13", "r12", "xmm9"],
            &[0x66, 0x47, 0x0f, 0xd6, 0x4c, 0x65, 0x10],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let operands = views(physical, names);
        let encoding = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
        assert_eq!(encoding.bytes(), expected, "{kind:?}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, expected)
                .unwrap(),
            encoding
        );
        let effects = &encoding.footprint().encoded;
        assert!(effects.implicit_unit_clobbers.is_empty());
        if family == Family::PackedStore64Indexed {
            assert_eq!(
                effects.memory,
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 8,
                }
            );
            assert_eq!(effects.external_operand_reads, [0, 1, 2]);
            assert!(effects.external_operand_writes.is_empty());
        }
        assert_every_bit_flip_rejected(expected, |mutated| {
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, mutated).is_err()
        });
    }
    assert!(
        encode_x86_64_selected_form(
            physical,
            Kind::PackedShiftLeftUniformI16x8Reg,
            Key {
                family: Family::PackedShiftLeftUniformI16x8Reg,
                variant: 0
            },
            &views(physical, &["xmm1", "xmm2", "xmm2"]),
        )
        .is_err()
    );
}

#[test]
fn packed_broadcast_gpr_encodes_and_validates_all_lane_widths() {
    let p = phys();
    let key = Key {
        family: Family::PackedBroadcastGpr,
        variant: 0,
    };
    for (lane_bytes, half_width) in [
        (1u8, false),
        (2, false),
        (4, false),
        (8, false),
        (1, true),
        (2, true),
        (4, true),
    ] {
        for names in [&["rax", "xmm0"][..], &["r12", "xmm15"][..]] {
            let kind = Kind::PackedBroadcastGpr {
                lane_bytes,
                half_width,
            };
            let ops = views(p, names);
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            assert!(
                (9..=21).contains(&enc.bytes().len()),
                "lane_bytes={lane_bytes} names={names:?} len={}",
                enc.bytes().len()
            );
            assert_eq!(
                validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
                enc
            );
            let mut mutated = enc.bytes().to_vec();
            *mutated.last_mut().unwrap() ^= 1;
            assert!(validate_x86_64_selected_form_encoding(p, kind, key, &ops, &mutated).is_err());
        }
    }
    for (bad_width, half_width) in [(0u8, false), (3, false), (16, false), (8, true)] {
        assert_eq!(
            encode_x86_64_selected_form(
                p,
                Kind::PackedBroadcastGpr {
                    lane_bytes: bad_width,
                    half_width,
                },
                key,
                &views(p, &["rax", "xmm0"]),
            ),
            Err(X86_64SelectedFormEncodingError::MalformedEncoding)
        );
    }
    assert_eq!(
        encode_x86_64_selected_form(
            p,
            Kind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            },
            key,
            &views(p, &["rax"]),
        ),
        Err(X86_64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn x86_64_immediate_alu_and_packed_indexed_forms_encode_and_validate() {
    let p = phys();

    // WrappingAddI64Immediate, BitwiseAndI64Immediate, BitwiseXorI64Immediate, signed CompareI64Immediate.
    for (kind, family, ops_names) in [
        (
            Kind::WrappingAddI64Immediate { offset: 128 },
            Family::WrappingAddI64Immediate,
            &["rax", "rcx"][..],
        ),
        (
            Kind::WrappingAddI64Immediate { offset: -128 },
            Family::WrappingAddI64Immediate,
            &["rdx", "rdx"][..],
        ),
        (
            Kind::BitwiseAndI64Immediate { mask: 0x3f },
            Family::BitwiseAndI64Immediate,
            &["rsi", "rsi"][..],
        ),
        (
            Kind::BitwiseAndI64Immediate { mask: 0xff_0000 },
            Family::BitwiseAndI64Immediate,
            &["r13", "rdx"][..],
        ),
        (
            Kind::BitwiseXorI64Immediate { mask: 0x80 },
            Family::BitwiseXorI64Immediate,
            &["rdx", "rdx"][..],
        ),
        (
            Kind::BitwiseOrI64Immediate { mask: 1 },
            Family::BitwiseOrI64Immediate,
            &["rax", "rax"][..],
        ),
        (
            Kind::BitwiseOrI64Immediate { mask: 0x00ff_0000 },
            Family::BitwiseOrI64Immediate,
            &["r9", "rcx"][..],
        ),
        (
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Signed(-32768),
            },
            Family::CompareI64Immediate,
            &["r8"][..],
        ),
        (
            Kind::PackedSanitizeTblIndicesU8x16Reg,
            Family::PackedSanitizeTblIndicesU8x16Reg,
            &["xmm1", "xmm2"][..],
        ),
        (
            Kind::PackedTblU8x16RawReg,
            Family::PackedTblU8x16RawReg,
            &["xmm0", "xmm2", "xmm4"][..],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc,
            "{kind:?}"
        );
    }

    // PackedLoad32ZeroExtendIndexed and PackedStore32Indexed memory forms.
    for (kind, family, ops_names) in [
        (
            Kind::PackedLoad32ZeroExtendIndexed,
            Family::PackedLoad32ZeroExtendIndexed,
            &["rdi", "rax", "xmm3"][..],
        ),
        (
            Kind::PackedStore32Indexed,
            Family::PackedStore32Indexed,
            &["rdi", "rcx", "xmm8"][..],
        ),
        (
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: 1,
            },
            Family::PackedLoad128Indexed,
            &["rdi", "rax", "xmm3"][..],
        ),
        (
            Kind::PackedLoad128Indexed {
                byte_offset: 16,
                scale: 4,
            },
            Family::PackedLoad128Indexed,
            &["rbp", "r9", "xmm11"][..],
        ),
        (
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 8,
            },
            Family::PackedStore128Indexed,
            &["r13", "rcx", "xmm8"][..],
        ),
        (
            Kind::PackedStore128Indexed {
                byte_offset: 512,
                scale: 2,
            },
            Family::PackedStore128Indexed,
            &["rdi", "rsi", "xmm2"][..],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let ops = views(p, ops_names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc,
            "{kind:?}"
        );
    }
    // MOVDQU xmm3, [rdi + rax] and MOVDQU [rdi + rsi*2 + 512], xmm2.
    let load_enc = encode_x86_64_selected_form(
        p,
        Kind::PackedLoad128Indexed {
            byte_offset: 0,
            scale: 1,
        },
        Key {
            family: Family::PackedLoad128Indexed,
            variant: 0,
        },
        &views(p, &["rdi", "rax", "xmm3"]),
    )
    .unwrap();
    assert_eq!(load_enc.bytes(), &[0xf3, 0x0f, 0x6f, 0x1c, 0x07]);
    let store_enc = encode_x86_64_selected_form(
        p,
        Kind::PackedStore128Indexed {
            byte_offset: 512,
            scale: 2,
        },
        Key {
            family: Family::PackedStore128Indexed,
            variant: 0,
        },
        &views(p, &["rdi", "rsi", "xmm2"]),
    )
    .unwrap();
    assert_eq!(
        store_enc.bytes(),
        &[0xf3, 0x0f, 0x7f, 0x94, 0x77, 0x00, 0x02, 0x00, 0x00]
    );
    // Reject unsupported SIB scale 16 on x86-64.
    assert!(
        encode_x86_64_selected_form(
            p,
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: 16,
            },
            Key {
                family: Family::PackedLoad128Indexed,
                variant: 0,
            },
            &views(p, &["rdi", "rax", "xmm3"]),
        )
        .is_err()
    );
}

#[test]
fn ordinary_xmm_transfers_use_movdqu_without_avx() {
    let physical = phys();
    for (kind, family, names, expected) in [
        (
            Kind::PackedLoad128 { byte_offset: 0 },
            Family::PackedLoad128,
            ["rdi", "xmm3"],
            &[0xf3, 0x0f, 0x6f, 0x1f][..],
        ),
        (
            Kind::PackedLoad128 { byte_offset: 0 },
            Family::PackedLoad128,
            ["r13", "xmm8"],
            &[0xf3, 0x45, 0x0f, 0x6f, 0x45, 0][..],
        ),
        (
            Kind::PackedStore128 { byte_offset: 127 },
            Family::PackedStore128,
            ["rsi", "xmm2"],
            &[0xf3, 0x0f, 0x7f, 0x56, 0x7f][..],
        ),
        (
            Kind::PackedStore128 { byte_offset: 512 },
            Family::PackedStore128,
            ["r12", "xmm15"],
            &[0xf3, 0x45, 0x0f, 0x7f, 0xbc, 0x24, 0, 2, 0, 0][..],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let operands = views(physical, &names);
        let encoded = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
        assert_eq!(encoded.bytes(), expected);
        assert_eq!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, expected)
                .unwrap(),
            encoded,
        );
        let inputs = if family == Family::PackedLoad128 {
            1
        } else {
            2
        };
        assert_eq!(encoded.footprint().register_reads, operands[..inputs]);
        assert_eq!(encoded.footprint().register_writes, operands[inputs..]);
    }
    let key = Key {
        family: Family::PackedLoad128,
        variant: 0,
    };
    let operands = views(physical, &["rdi", "xmm3"]);
    assert!(
        validate_x86_64_selected_form_encoding(
            physical,
            Kind::PackedLoad128 { byte_offset: 0 },
            key,
            &operands,
            &[0xc5, 0xfa, 0x6f, 0x1f],
        )
        .is_err()
    );
    assert!(
        encode_x86_64_selected_form(
            physical,
            Kind::PackedLoad128 {
                byte_offset: u32::MAX
            },
            key,
            &operands,
        )
        .is_err()
    );
}

#[test]
fn indexed_vectors_use_sse_or_avx2_with_exact_sib_displacements() {
    let physical = phys();
    // Clang's x86_64 integrated assembler, covering both VEX prefix lengths,
    // REX.R/X/B, forced disp8 zero, signed disp8 and disp32.
    for (kind, family, names, expected) in [
        (
            Kind::PackedLoad128Indexed {
                byte_offset: 16,
                scale: 4,
            },
            Family::PackedLoad128Indexed,
            ["rbp", "r9", "xmm11"],
            &[0xf3, 0x46, 0x0f, 0x6f, 0x5c, 0x8d, 0x10][..],
        ),
        (
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 8,
            },
            Family::PackedStore128Indexed,
            ["r13", "r12", "xmm9"],
            &[0xf3, 0x47, 0x0f, 0x7f, 0x4c, 0xe5, 0x00][..],
        ),
        (
            Kind::PackedLoad256Indexed {
                byte_offset: 0,
                scale: 1,
            },
            Family::PackedLoad256Indexed,
            ["rdi", "rax", "ymm3"],
            &[0xc5, 0xfe, 0x6f, 0x1c, 0x07][..],
        ),
        (
            Kind::PackedStore256Indexed {
                byte_offset: 512,
                scale: 2,
            },
            Family::PackedStore256Indexed,
            ["rdi", "rsi", "ymm2"],
            &[0xc5, 0xfe, 0x7f, 0x94, 0x77, 0x00, 0x02, 0x00, 0x00][..],
        ),
        (
            Kind::PackedLoad256Indexed {
                byte_offset: -128,
                scale: 4,
            },
            Family::PackedLoad256Indexed,
            ["rbp", "r9", "ymm11"],
            &[0xc4, 0x21, 0x7e, 0x6f, 0x5c, 0x8d, 0x80][..],
        ),
        (
            Kind::PackedStore256Indexed {
                byte_offset: 0,
                scale: 8,
            },
            Family::PackedStore256Indexed,
            ["r13", "r12", "ymm9"],
            &[0xc4, 0x01, 0x7e, 0x7f, 0x4c, 0xe5, 0x00][..],
        ),
    ] {
        let key = Key { family, variant: 0 };
        let operands = views(physical, &names);
        let encoded = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
        assert_eq!(encoded.bytes(), expected, "{kind:?}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, expected)
                .unwrap(),
            encoded,
        );
        let mut corrupted = expected.to_vec();
        *corrupted.last_mut().unwrap() ^= 1;
        assert!(
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, &corrupted)
                .is_err()
        );
    }

    let key = Key {
        family: Family::PackedLoad256Indexed,
        variant: 0,
    };
    for (scale, index, destination) in [
        (0, "rcx", "ymm1"),
        (3, "rcx", "ymm1"),
        (16, "rcx", "ymm1"),
        (4, "rsp", "ymm1"),
        (4, "rcx", "xmm1"),
    ] {
        let kind = Kind::PackedLoad256Indexed {
            byte_offset: 0,
            scale,
        };
        let operands = views(physical, &["rdi", index, destination]);
        assert!(encode_x86_64_selected_form(physical, kind, key, &operands).is_err());
    }
}

#[test]
fn memory_and_accessor_encodings_fit_declared_catalog_size_bounds() {
    use selected_instructions::MachineSizeKnowledge;

    let p = phys();
    let constraints = crate::validate_x86_64_register_constraint_catalog(
        crate::x86_64_register_constraint_catalog(p),
        p,
    )
    .unwrap();
    let catalog =
        crate::x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    let check_size = |key: Key, actual: usize, label: &str| {
        let alt = catalog
            .declarations
            .iter()
            .flat_map(|decl| decl.alternatives.iter())
            .find(|alt| alt.key == key)
            .unwrap_or_else(|| panic!("missing catalog declaration for {label} ({key:?})"));
        let actual_u16 = u16::try_from(actual).expect("encoded byte count fits u16");
        match alt.size {
            MachineSizeKnowledge::ExactBytes(expected) => {
                assert_eq!(actual_u16, expected, "{label}: exact size mismatch");
            }
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes,
                maximum_bytes,
            } => {
                assert!(
                    actual_u16 >= minimum_bytes,
                    "{label}: actual {actual_u16} < declared min {minimum_bytes}"
                );
                if let Some(max) = maximum_bytes {
                    assert!(
                        actual_u16 <= max,
                        "{label}: actual {actual_u16} > declared max {max}"
                    );
                }
            }
        }
    };

    // Every AccessorScalarForm across low-GPR disp=0 (shortest REX-elided form)
    // and SIB/high-GPR disp32 (longest form).
    for form in AccessorScalarForm::ALL {
        for (names, disp) in [(&["rax", "rcx"][..], 0i64), (&["r12", "r15"][..], 0x1000)] {
            let kind = Kind::AccessorScalarAccess {
                form,
                byte_offset: disp as u32,
                contract: [7; 32],
            };
            let key = Key {
                family: Family::AccessorScalarAccess(form),
                variant: 0,
            };
            let ops = views(p, names);
            let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, disp).unwrap();
            check_size(
                key,
                enc.bytes().len(),
                &format!("AccessorScalarAccess({form:?}, {names:?}, disp={disp})"),
            );
        }
    }

    // Only address projections can expand beyond one signed displacement.
    // Reusing r12 forces the longest base encoding on every step.
    let key = Key {
        family: Family::AddressOffset,
        variant: 0,
    };
    let operands = views(p, &["r12", "r12"]);
    for (byte_offset, expected) in [(1 << 31, 13), (u32::MAX - 1, 16), (u32::MAX, 21)] {
        let kind = Kind::AddressOffset { byte_offset };
        let enc =
            encode_x86_64_selected_memory_form(p, kind, key, &operands, i64::from(byte_offset))
                .unwrap();
        assert_eq!(enc.bytes().len(), expected);
        check_size(key, enc.bytes().len(), &format!("{kind:?}"));
    }

    // Ordinary loads, stores, indexed accesses, and byte loops across low and high GPRs.
    for (names, disp) in [(&["rax", "rcx"][..], 0i64), (&["r12", "r15"][..], 0x1000)] {
        let ops = views(p, names);
        for (kind, family) in [
            (
                Kind::Load8 {
                    byte_offset: disp as u32,
                },
                Family::Load8,
            ),
            (
                Kind::Load16 {
                    byte_offset: disp as u32,
                },
                Family::Load16,
            ),
            (
                Kind::Load32 {
                    byte_offset: disp as u32,
                },
                Family::Load32,
            ),
            (
                Kind::Load64 {
                    byte_offset: disp as u32,
                },
                Family::Load64,
            ),
            (
                Kind::AddressOffset {
                    byte_offset: disp as u32,
                },
                Family::AddressOffset,
            ),
            (
                Kind::Store {
                    byte_offset: disp as u32,
                    byte_size: 1,
                },
                Family::Store,
            ),
            (
                Kind::Store {
                    byte_offset: disp as u32,
                    byte_size: 2,
                },
                Family::Store,
            ),
            (
                Kind::Store {
                    byte_offset: disp as u32,
                    byte_size: 4,
                },
                Family::Store,
            ),
            (
                Kind::Store {
                    byte_offset: disp as u32,
                    byte_size: 8,
                },
                Family::Store,
            ),
        ] {
            let key = Key { family, variant: 0 };
            let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, disp).unwrap();
            check_size(key, enc.bytes().len(), &format!("{kind:?} {names:?}"));
        }
    }

    for (names, disp) in [
        (&["rax", "rcx", "rdx"][..], 0i64),
        (&["r13", "r14", "r15"][..], 0x1000),
    ] {
        let ops = views(p, names);
        for (kind, family, d) in [
            (Kind::Load8Indexed, Family::Load8Indexed, 0),
            (Kind::Load16Indexed, Family::Load16Indexed, 0),
            (Kind::Load32Indexed, Family::Load32Indexed, 0),
            (Kind::Load64Indexed, Family::Load64Indexed, 0),
            (
                Kind::LoadIndexed {
                    byte_offset: disp as i32,
                    byte_size: 1,
                    scale: 1,
                    signed: false,
                },
                Family::LoadIndexed8,
                disp,
            ),
            (
                Kind::LoadIndexed {
                    byte_offset: disp as i32,
                    byte_size: 2,
                    scale: 2,
                    signed: true,
                },
                Family::LoadIndexed16,
                disp,
            ),
            (
                Kind::LoadIndexed {
                    byte_offset: disp as i32,
                    byte_size: 4,
                    scale: 4,
                    signed: false,
                },
                Family::LoadIndexed32,
                disp,
            ),
            (
                Kind::LoadIndexed {
                    byte_offset: disp as i32,
                    byte_size: 8,
                    scale: 8,
                    signed: false,
                },
                Family::LoadIndexed64,
                disp,
            ),
            (
                Kind::StoreIndexed {
                    byte_offset: disp as i32,
                    byte_size: 1,
                    scale: 1,
                },
                Family::StoreIndexed,
                disp,
            ),
            (
                Kind::StoreIndexed {
                    byte_offset: disp as i32,
                    byte_size: 2,
                    scale: 2,
                },
                Family::StoreIndexed,
                disp,
            ),
            (
                Kind::StoreIndexed {
                    byte_offset: disp as i32,
                    byte_size: 4,
                    scale: 4,
                },
                Family::StoreIndexed,
                disp,
            ),
            (
                Kind::StoreIndexed {
                    byte_offset: disp as i32,
                    byte_size: 8,
                    scale: 8,
                },
                Family::StoreIndexed,
                disp,
            ),
        ] {
            let key = Key { family, variant: 0 };
            let enc = encode_x86_64_selected_memory_form(p, kind, key, &ops, d).unwrap();
            check_size(key, enc.bytes().len(), &format!("{kind:?} {names:?} d={d}"));
        }
    }

    for names in [
        &["rax", "rcx", "rdx", "rsi", "rdi", "rbx", "rbp", "r8"][..],
        &["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][..],
    ] {
        let ops = views(p, names);
        let key = Key {
            family: Family::CompareByteSequences,
            variant: 0,
        };
        let enc = encode_x86_64_selected_form(p, Kind::CompareByteSequences, key, &ops).unwrap();
        check_size(
            key,
            enc.bytes().len(),
            &format!("CompareByteSequences {names:?}"),
        );
    }

    for names in [
        &["rax", "rcx", "rdx", "rsi", "rdi"][..],
        &["r8", "r9", "r10", "r11", "r12"][..],
    ] {
        let ops = views(p, names);
        let key = Key {
            family: Family::CopyBytes,
            variant: 0,
        };
        let enc = encode_x86_64_selected_form(p, Kind::CopyBytes, key, &ops).unwrap();
        check_size(key, enc.bytes().len(), &format!("CopyBytes {names:?}"));
    }

    for names in [&["rax", "rcx", "rdx"][..], &["r8", "r9", "r10"][..]] {
        let ops = views(p, names);
        let key = Key {
            family: Family::ZeroBytes,
            variant: 0,
        };
        let enc = encode_x86_64_selected_form(p, Kind::ZeroBytes, key, &ops).unwrap();
        check_size(key, enc.bytes().len(), &format!("ZeroBytes {names:?}"));
    }
}

#[test]
fn wave_z2_simd_reg_ops_encode_validate_and_fit_max_bytes() {
    use selected_instructions::{PackedFloatReduceOp as FR, PackedIntReduceOp as IR};
    let p = phys();

    let check = |kind: Kind, family: Family, names: &[&str]| {
        let key = Key { family, variant: 0 };
        let ops = views(p, names);
        let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
        assert!(!enc.bytes().is_empty(), "{kind:?} {names:?}");
        assert_eq!(
            validate_x86_64_selected_form_encoding(p, kind, key, &ops, enc.bytes()).unwrap(),
            enc
        );
    };

    for names in [
        &["xmm1", "xmm2", "xmm0"][..],
        &["xmm14", "xmm15", "xmm13"][..],
    ] {
        check(
            Kind::PackedCmpGeU16x8Reg,
            Family::PackedCmpGeU16x8Reg,
            names,
        );
        check(
            Kind::PackedCmpGtU16x8Reg,
            Family::PackedCmpGtU16x8Reg,
            names,
        );
        check(
            Kind::PackedSubHalvingU16x8Reg,
            Family::PackedSubHalvingU16x8Reg,
            names,
        );
        check(
            Kind::PackedShiftLanesI16x8Reg,
            Family::PackedShiftLanesI16x8Reg,
            names,
        );
        check(
            Kind::PackedShiftLanesU16x8Reg,
            Family::PackedShiftLanesU16x8Reg,
            names,
        );
    }

    for names in [&["xmm1", "xmm0"][..], &["xmm14", "xmm15"][..]] {
        check(
            Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 4 },
            Family::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            names,
        );
        check(Kind::PackedAbsF32x4Reg, Family::PackedAbsF32x4Reg, names);
        check(Kind::PackedAbsF64x2Reg, Family::PackedAbsF64x2Reg, names);
        check(Kind::PackedNegF64x2Reg, Family::PackedNegF64x2Reg, names);
        for op in [
            FR::SumF32x4,
            FR::MinF32x4,
            FR::MaxF32x4,
            FR::SumF64x2,
            FR::MinF64x2,
            FR::MaxF64x2,
        ] {
            check(
                Kind::PackedReduceFloatReg { op },
                Family::PackedReduceFloatReg,
                names,
            );
        }
    }

    for names in [&["xmm1", "rax"][..], &["xmm15", "r12"][..]] {
        for op in [
            IR::AddU8x16,
            IR::MinU8x16,
            IR::MaxU8x16,
            IR::AddI16x8,
            IR::MinI16x8,
            IR::MaxI16x8,
            IR::MinU16x8,
            IR::MaxU16x8,
            IR::AddI32x4,
            IR::MinI32x4,
            IR::MaxI32x4,
            IR::MinU32x4,
            IR::MaxU32x4,
        ] {
            check(
                Kind::PackedReduceIntReg { op },
                Family::PackedReduceIntReg,
                names,
            );
        }
    }
}

#[test]
fn prefetch_encodes_both_localities_and_extended_base() {
    let physical = phys();
    let alternative = Key {
        family: Family::PrefetchRead,
        variant: 0,
    };
    for (streaming, base, expected) in [
        (false, "rax", &[0x0f, 0x18, 0x08][..]),
        (true, "r13", &[0x41, 0x0f, 0x18, 0x45, 0x00]),
    ] {
        let kind = Kind::RegisterAccess {
            operation: RegisterOperation::PrefetchRead { streaming },
        };
        let operands = views(physical, &[base]);
        let encoded = encode_x86_64_selected_form(physical, kind, alternative, &operands).unwrap();
        assert_eq!(encoded.bytes(), expected);
        validate_x86_64_selected_form_encoding(physical, kind, alternative, &operands, expected)
            .unwrap();
    }
}

#[test]
fn streaming_copy_encodes_alignment_checks_and_both_non_temporal_stores() {
    let physical = phys();
    let kind = Kind::StreamingCopy;
    let alternative = Key {
        family: Family::StreamingCopy,
        variant: 0,
    };
    let operands = views(physical, &["rax", "rcx", "rdx", "r8", "r9"]);
    let encoded = encode_x86_64_selected_form(physical, kind, alternative, &operands).unwrap();
    let expected_clobbers =
        register_model::sorted_units(["condition_flags", "xmm0", "xmm1"].into_iter().flat_map(
            |name| {
                physical
                    .model()
                    .view_named(name)
                    .unwrap()
                    .units
                    .iter()
                    .copied()
            },
        ));
    assert_eq!(
        encoded.footprint().encoded.implicit_unit_clobbers,
        expected_clobbers
    );
    // StreamingCopy must stay within baseline SSE2 (zero VEX/AVX prefixes) and
    // end with the exact scalar CopyBytes fallback loop.
    assert!(
        !encoded.bytes().contains(&0xc4) && !encoded.bytes().contains(&0xc5),
        "StreamingCopy must not emit VEX/AVX bytes: {:02x?}",
        encoded.bytes()
    );
    let scalar_copy = encode_x86_64_selected_form(
        physical,
        Kind::CopyBytes,
        Key {
            family: Family::CopyBytes,
            variant: 0,
        },
        &operands,
    )
    .unwrap();
    assert!(
        encoded.bytes().ends_with(scalar_copy.bytes()),
        "StreamingCopy fallback must match baseline scalar CopyBytes"
    );
    // Contrast with VectorCopyBytes (selected only when AVX2 is guaranteed):
    // it emits 3-byte VEX (0xc4) vmovdqu ymm0 and clobbers ymm0.
    let vector_copy = encode_x86_64_selected_form(
        physical,
        Kind::VectorCopyBytes,
        Key {
            family: Family::VectorCopyBytes,
            variant: 0,
        },
        &operands,
    )
    .unwrap();
    assert!(
        vector_copy.bytes().contains(&0xc4),
        "VectorCopyBytes must emit VEX/AVX bytes"
    );
    assert!(
        physical
            .model()
            .view_named("ymm0")
            .unwrap()
            .units
            .iter()
            .all(|unit| {
                vector_copy
                    .footprint()
                    .encoded
                    .implicit_unit_clobbers
                    .contains(unit)
            })
    );
    for bytes in [
        &[0x40, 0xf6, 0xc1, 15][..],
        &[0x40, 0xf6, 0xc1, 31],
        &[0x66, 0x0f, 0xe7, 0x01, 0x0f, 0xae, 0xf8],
        &[0x0f, 0x2b, 0x01, 0x0f, 0x2b, 0x49, 0x10, 0x0f, 0xae, 0xf8],
    ] {
        assert!(
            encoded
                .bytes()
                .windows(bytes.len())
                .any(|window| window == bytes)
        );
    }
    let ymm0_upper_units: Vec<_> = physical
        .model()
        .view_named("ymm0")
        .unwrap()
        .units
        .iter()
        .copied()
        .filter(|unit| {
            !physical
                .model()
                .view_named("xmm0")
                .unwrap()
                .units
                .contains(unit)
        })
        .collect();
    assert!(!ymm0_upper_units.is_empty());
    for register_names in [
        ["rax", "rcx", "rdx", "r8", "r9"],
        ["r12", "r13", "r14", "r15", "rbx"],
        ["rbp", "r11", "rdi", "rsi", "r10"],
    ] {
        let case_operands = views(physical, &register_names);
        let case_encoded =
            encode_x86_64_selected_form(physical, kind, alternative, &case_operands).unwrap();
        let case_scalar = encode_x86_64_selected_form(
            physical,
            Kind::CopyBytes,
            Key {
                family: Family::CopyBytes,
                variant: 0,
            },
            &case_operands,
        )
        .unwrap();
        assert!(
            (138..=150).contains(&case_encoded.bytes().len()),
            "StreamingCopy length {} outside declared 138..=150 for {register_names:?}",
            case_encoded.bytes().len()
        );
        assert!(
            case_encoded.bytes().ends_with(case_scalar.bytes()),
            "StreamingCopy fallback must match baseline scalar CopyBytes for {register_names:?}"
        );
        assert!(
            ymm0_upper_units.iter().all(|unit| {
                !case_encoded
                    .footprint()
                    .encoded
                    .implicit_unit_clobbers
                    .contains(unit)
            }),
            "StreamingCopy must not clobber upper ymm0 for {register_names:?}"
        );
    }
    assert_eq!(
        validate_x86_64_selected_form_encoding(
            physical,
            kind,
            alternative,
            &operands,
            encoded.bytes()
        )
        .unwrap(),
        encoded
    );
}

#[test]
fn high_multiply_preserves_both_results() {
    let physical = phys();
    for (kind, family, opcode) in [
        (Kind::MultiplyHighU64, Family::MultiplyHighU64, 0xe1),
        (Kind::MultiplyHighI64, Family::MultiplyHighI64, 0xe9),
    ] {
        let key = Key { family, variant: 0 };
        let operands = views(physical, &["rax", "rcx", "rax", "rdx"]);

        let encoding = encode_x86_64_selected_form(physical, kind, key, &operands).unwrap();
        assert_eq!(encoding.bytes(), [0x48, 0xf7, opcode]);
        assert_every_bit_flip_rejected(encoding.bytes(), |bytes| {
            validate_x86_64_selected_form_encoding(physical, kind, key, &operands, bytes).is_err()
        });
    }
}

#[test]
fn hosted_exit_omits_only_the_edi_identity_copy() {
    let physical = phys();
    let kind = Kind::HostedExitProcessI32;
    let key = Key {
        family: Family::HostedExitProcessI32,
        variant: 0,
    };
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_x64()] {
        let operands = views(physical, &["rdi"]);
        let encoded = hosted_exit_process::encode_x86_64_selected_hosted_exit_process_form(
            target, physical, kind, key, &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes().len(), 9);
        let validate = |register, bytes: &[u8]| {
            hosted_exit_process::validate_x86_64_selected_hosted_exit_process_form(
                target,
                physical,
                kind,
                key,
                &views(physical, &[register]),
                bytes,
            )
        };
        assert_eq!(validate("rdi", encoded.bytes()).unwrap(), encoded);
        assert!(validate("r15", encoded.bytes()).is_err());
        let mut redundant = vec![0x40, 0x89, 0xff];
        redundant.extend(encoded.bytes());
        assert!(validate("rdi", &redundant).is_err());
    }
}

#[test]
fn ieee_float_arithmetic_and_policy_sizes_cover_all_register_banks() {
    use selected_instructions::MachineSizeKnowledge;
    let p = phys();
    let bank_combos: [&[&str]; 4] = [
        &["rax", "rcx", "rdx", "rsi"],
        &["r12", "r13", "r14", "r15"],
        &["rax", "r13", "rdx", "r15"],
        &["r12", "rcx", "r14", "rsi"],
    ];
    let mut mismatches = Vec::new();
    for form in IeeeFloatArithmeticForm::ALL {
        let kind = Kind::NearestIeeeFloatArithmetic { form };
        let key = Key {
            family: Family::NearestIeeeFloatArithmetic(form),
            variant: 0,
        };
        let declared = target_x86_64::float_sizes::ieee_float_arithmetic_size(form);
        for combo in bank_combos {
            let ops = views(p, &combo[..form.operand_count() + 1]);
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            let actual = enc.bytes().len() as u16;
            let ok = match declared {
                MachineSizeKnowledge::ExactBytes(expected) => actual == expected,
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes,
                    maximum_bytes,
                } => actual >= minimum_bytes && maximum_bytes.is_none_or(|max| actual <= max),
            };
            if !ok {
                mismatches.push(format!(
                    "form={form:?} combo={:?} actual={actual} declared={declared:?}",
                    &combo[..form.operand_count() + 1]
                ));
            }
        }
    }
    for form in FloatResultPolicyForm::ALL {
        let kind = Kind::FloatResultPolicy { form };
        let key = Key {
            family: Family::FloatResultPolicy(form),
            variant: 0,
        };
        let declared = target_x86_64::float_sizes::float_result_policy_size(form);
        for combo in bank_combos {
            let ops = views(p, &combo[..form.operand_count() + 1]);
            let enc = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            let actual = enc.bytes().len() as u16;
            let ok = match declared {
                MachineSizeKnowledge::ExactBytes(expected) => actual == expected,
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes,
                    maximum_bytes,
                } => actual >= minimum_bytes && maximum_bytes.is_none_or(|max| actual <= max),
            };
            if !ok {
                mismatches.push(format!(
                    "policy={form:?} combo={:?} actual={actual} declared={declared:?}",
                    &combo[..form.operand_count() + 1]
                ));
            }
        }
    }
    assert!(
        mismatches.is_empty(),
        "x86-64 float size declaration mismatches ({}):
{}",
        mismatches.len(),
        mismatches.join(
            "
"
        )
    );
}

#[test]
fn compact_ieee_float_predicates_execute_exact_semantics() {
    use selected_instructions::{IeeeFloatArithmeticOperation as Op, IeeeFloatFormat as Fmt};

    // Minimal exact x86-64 interpreter for the compact IEEE-754 predicate instruction subset.
    fn run_x64_predicate(bytes: &[u8], src_reg: usize, src_val: u64, dst_reg: usize) -> u64 {
        let mut gpr = [0xDEAD_BEEF_CAFE_BABEu64; 16];
        let mut xmm = [0u64; 16];
        gpr[src_reg] = src_val;
        let mut zf = false;
        let mut cf = false;
        let mut pc = 0usize;
        let mut steps = 0usize;
        while pc < bytes.len() {
            steps += 1;
            assert!(steps <= 32, "non-terminating predicate sequence");
            let b0 = bytes[pc];
            if b0 == 0xc5 {
                // 2-byte VEX: [c5, RvvvvLpp, opcode, modrm, (imm8)]
                let v1 = bytes[pc + 1];
                let r_bit = ((v1 >> 7) ^ 1) as usize;
                let vvvv = ((!v1 >> 3) & 0xf) as usize;
                let pp = v1 & 3;
                let op = bytes[pc + 2];
                let modrm = bytes[pc + 3];
                let reg = (r_bit << 3) | (((modrm >> 3) & 7) as usize);
                let rm = (modrm & 7) as usize;
                match (pp, op) {
                    (1, 0x6e) => {
                        xmm[reg] = u64::from(gpr[rm] as u32);
                        pc += 4;
                    }
                    (1, 0x7e) => {
                        gpr[rm] = u64::from(xmm[reg] as u32);
                        pc += 4;
                    }
                    (1, 0x72) if ((modrm >> 3) & 7) == 2 => {
                        let count = bytes[pc + 4];
                        xmm[vvvv] = u64::from((xmm[rm] as u32) >> count);
                        pc += 5;
                    }
                    (1, 0x73) if ((modrm >> 3) & 7) == 2 => {
                        let count = bytes[pc + 4];
                        xmm[vvvv] = xmm[rm] >> count;
                        pc += 5;
                    }
                    (2, 0xc2) => {
                        let pred = bytes[pc + 4];
                        assert_eq!(pred, 3, "expected UNORD predicate");
                        let a = f32::from_bits(xmm[vvvv] as u32);
                        let b = f32::from_bits(xmm[rm] as u32);
                        xmm[reg] = if a.is_nan() || b.is_nan() {
                            u64::from(u32::MAX)
                        } else {
                            0
                        };
                        pc += 5;
                    }
                    (3, 0xc2) => {
                        let pred = bytes[pc + 4];
                        assert_eq!(pred, 3, "expected UNORD predicate");
                        let a = f64::from_bits(xmm[vvvv]);
                        let b = f64::from_bits(xmm[rm]);
                        xmm[reg] = if a.is_nan() || b.is_nan() {
                            u64::MAX
                        } else {
                            0
                        };
                        pc += 5;
                    }
                    _ => panic!("unexpected 2-byte VEX pp={pp} op={op:#x}"),
                }
            } else if b0 == 0xc4 {
                // 3-byte VEX: vmovd/vmovq with W=1 or r8..r15
                let v1 = bytes[pc + 1];
                let v2 = bytes[pc + 2];
                let r_bit = ((v1 >> 7) ^ 1) as usize;
                let b_bit = ((v1 >> 5) & 1 ^ 1) as usize;
                let w = (v2 >> 7) != 0;
                let op = bytes[pc + 3];
                let modrm = bytes[pc + 4];
                let reg = (r_bit << 3) | (((modrm >> 3) & 7) as usize);
                let rm = (b_bit << 3) | ((modrm & 7) as usize);
                match op {
                    0x6e => {
                        xmm[reg] = if w {
                            gpr[rm]
                        } else {
                            u64::from(gpr[rm] as u32)
                        };
                        pc += 5;
                    }
                    0x7e => {
                        gpr[rm] = if w {
                            xmm[reg]
                        } else {
                            u64::from(xmm[reg] as u32)
                        };
                        pc += 5;
                    }
                    _ => panic!("unexpected 3-byte VEX op={op:#x}"),
                }
            } else if (b0 & 0xf0) == 0x70 {
                let cc = b0 & 0xf;
                let disp = bytes[pc + 1] as i8;
                let taken = match cc {
                    4 => zf,
                    5 => !zf,
                    2 => cf,
                    _ => panic!("unexpected jcc cc={cc}"),
                };
                pc += 2;
                if taken {
                    pc = (pc as isize + disp as isize) as usize;
                }
            } else {
                let (rex, op_idx) = if (b0 & 0xf0) == 0x40 {
                    (Some(b0), pc + 1)
                } else {
                    (None, pc)
                };
                let rex_w = rex.is_some_and(|r| (r & 8) != 0);
                let rex_r = rex.map_or(0, |r| ((r >> 2) & 1) as usize);
                let rex_b = rex.map_or(0, |r| (r & 1) as usize);
                let op = bytes[op_idx];
                match op {
                    0x89 => {
                        let modrm = bytes[op_idx + 1];
                        let reg = (rex_r << 3) | (((modrm >> 3) & 7) as usize);
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        gpr[rm] = if rex_w {
                            gpr[reg]
                        } else {
                            u64::from(gpr[reg] as u32)
                        };
                        pc = op_idx + 2;
                    }
                    0xc1 => {
                        let modrm = bytes[op_idx + 1];
                        let ext = (modrm >> 3) & 7;
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        let count = bytes[op_idx + 2];
                        match (rex_w, ext) {
                            (false, 4) => {
                                let v = (gpr[rm] as u32).wrapping_shl(u32::from(count));
                                gpr[rm] = u64::from(v);
                                zf = v == 0;
                            }
                            (false, 5) => {
                                let v = (gpr[rm] as u32).wrapping_shr(u32::from(count));
                                gpr[rm] = u64::from(v);
                                zf = v == 0;
                            }
                            (true, 4) => {
                                let v = gpr[rm].wrapping_shl(u32::from(count));
                                gpr[rm] = v;
                                zf = v == 0;
                            }
                            (true, 5) => {
                                let v = gpr[rm].wrapping_shr(u32::from(count));
                                gpr[rm] = v;
                                zf = v == 0;
                            }
                            (true, 1) => {
                                gpr[rm] = gpr[rm].rotate_right(u32::from(count));
                            }
                            _ => panic!("unexpected c1 shift rex_w={rex_w} ext={ext}"),
                        }
                        pc = op_idx + 3;
                    }
                    0x83 => {
                        let modrm = bytes[op_idx + 1];
                        let ext = (modrm >> 3) & 7;
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        let imm = bytes[op_idx + 2] as i8 as i32 as u32;
                        assert_eq!(ext, 5);
                        assert!(!rex_w);
                        let a = gpr[rm] as u32;
                        let (res, borrow) = a.overflowing_sub(imm);
                        gpr[rm] = u64::from(res);
                        zf = res == 0;
                        cf = borrow;
                        pc = op_idx + 3;
                    }
                    0x81 => {
                        let modrm = bytes[op_idx + 1];
                        let ext = (modrm >> 3) & 7;
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        let imm =
                            u32::from_le_bytes(bytes[op_idx + 2..op_idx + 6].try_into().unwrap());
                        assert_eq!(ext, 7);
                        if rex_w {
                            let imm64 = imm as i32 as i64 as u64;
                            let (res, borrow) = gpr[rm].overflowing_sub(imm64);
                            zf = res == 0;
                            cf = borrow;
                        } else {
                            let (res, borrow) = (gpr[rm] as u32).overflowing_sub(imm);
                            zf = res == 0;
                            cf = borrow;
                        }
                        pc = op_idx + 6;
                    }
                    0x0f => {
                        let op2 = bytes[op_idx + 1];
                        let modrm = bytes[op_idx + 2];
                        if (op2 & 0xf0) == 0x90 {
                            assert!(rex.is_some(), "setcc must emit REX for uniform 8-bit regs");
                            let cc = op2 & 0xf;
                            let rm = (rex_b << 3) | ((modrm & 7) as usize);
                            let cond = match cc {
                                2 => cf,
                                4 => zf,
                                5 => !zf,
                                _ => panic!("unexpected setcc cc={cc}"),
                            };
                            gpr[rm] = (gpr[rm] & !0xff) | u64::from(cond);
                            pc = op_idx + 3;
                        } else if op2 == 0xb6 {
                            assert!(rex.is_some(), "movzx must emit REX for uniform 8-bit regs");
                            let reg = (rex_r << 3) | (((modrm >> 3) & 7) as usize);
                            let rm = (rex_b << 3) | ((modrm & 7) as usize);
                            gpr[reg] = gpr[rm] & 0xff;
                            pc = op_idx + 3;
                        } else {
                            panic!("unexpected 0f op2={op2:#x}");
                        }
                    }
                    _ => panic!("unexpected opcode {op:#x} at pc={pc}"),
                }
            }
        }
        gpr[dst_reg]
    }

    let p = phys();
    let reg_pairs: &[(&str, usize, &str, usize)] = &[
        ("rax", 0, "rcx", 1),
        ("rax", 0, "rsi", 6),
        ("rsi", 6, "rdi", 7),
        ("rax", 0, "rax", 0),
        ("rsi", 6, "rsi", 6),
        ("r12", 12, "r13", 13),
        ("r13", 13, "r13", 13),
        ("rax", 0, "r13", 13),
        ("r12", 12, "rsi", 6),
    ];
    let f32_cases: &[(u32, f32)] = &[
        (0x0000_0000, 0.0),
        (0x8000_0000, -0.0),
        (0x0000_0001, f32::from_bits(0x0000_0001)),
        (0x007f_ffff, f32::from_bits(0x007f_ffff)),
        (0x8000_0001, f32::from_bits(0x8000_0001)),
        (0x807f_ffff, f32::from_bits(0x807f_ffff)),
        (0x0080_0000, f32::MIN_POSITIVE),
        (0x3f80_0000, 1.0),
        (0x7f7f_ffff, f32::MAX),
        (0x8080_0000, -f32::MIN_POSITIVE),
        (0xff7f_ffff, f32::MIN),
        (0x7f80_0000, f32::INFINITY),
        (0xff80_0000, f32::NEG_INFINITY),
        (0x7f80_0001, f32::from_bits(0x7f80_0001)),
        (0x7fc0_0000, f32::NAN),
        (0xffff_ffff, f32::from_bits(0xffff_ffff)),
    ];
    let f64_cases: &[(u64, f64)] = &[
        (0x0000_0000_0000_0000, 0.0),
        (0x8000_0000_0000_0000, -0.0),
        (0x0000_0000_0000_0001, f64::from_bits(1)),
        (0x000f_ffff_ffff_ffff, f64::from_bits(0x000f_ffff_ffff_ffff)),
        (0x8000_0000_0000_0001, f64::from_bits(0x8000_0000_0000_0001)),
        (0x800f_ffff_ffff_ffff, f64::from_bits(0x800f_ffff_ffff_ffff)),
        (0x0010_0000_0000_0000, f64::MIN_POSITIVE),
        (0x3ff0_0000_0000_0000, 1.0),
        (0x7fef_ffff_ffff_ffff, f64::MAX),
        (0x8010_0000_0000_0000, -f64::MIN_POSITIVE),
        (0xffef_ffff_ffff_ffff, f64::MIN),
        (0x7ff0_0000_0000_0000, f64::INFINITY),
        (0xfff0_0000_0000_0000, f64::NEG_INFINITY),
        (0x7ff0_0000_0000_0001, f64::from_bits(0x7ff0_0000_0000_0001)),
        (0x7ff8_0000_0000_0000, f64::NAN),
        (0xffff_ffff_ffff_ffff, f64::from_bits(0xffff_ffff_ffff_ffff)),
    ];
    let preds = [
        Op::IsNan,
        Op::IsInfinite,
        Op::IsFinite,
        Op::IsNormal,
        Op::IsSubnormal,
    ];
    for op in preds {
        for &(src_name, src_id, dst_name, dst_id) in reg_pairs {
            let ops = views(p, &[src_name, dst_name]);
            let f32_form = IeeeFloatArithmeticForm {
                format: Fmt::Binary32,
                operation: op,
            };
            let f32_enc = encode_x86_64_selected_form(
                p,
                Kind::NearestIeeeFloatArithmetic { form: f32_form },
                Key {
                    family: Family::NearestIeeeFloatArithmetic(f32_form),
                    variant: 0,
                },
                &ops,
            )
            .unwrap();
            for &(bits, val) in f32_cases {
                let expected = u64::from(match op {
                    Op::IsNan => val.is_nan(),
                    Op::IsInfinite => val.is_infinite(),
                    Op::IsFinite => val.is_finite(),
                    Op::IsNormal => val.is_normal(),
                    Op::IsSubnormal => val.is_subnormal(),
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                });
                // Dirty upper 32 bits must be ignored for binary32 predicates.
                let actual = run_x64_predicate(
                    f32_enc.bytes(),
                    src_id,
                    0xABCD_EF01_0000_0000 | u64::from(bits),
                    dst_id,
                );
                assert_eq!(
                    actual, expected,
                    "f32 {op:?} ({src_name}->{dst_name}) bits={bits:#010x}"
                );
            }

            let f64_form = IeeeFloatArithmeticForm {
                format: Fmt::Binary64,
                operation: op,
            };
            let f64_enc = encode_x86_64_selected_form(
                p,
                Kind::NearestIeeeFloatArithmetic { form: f64_form },
                Key {
                    family: Family::NearestIeeeFloatArithmetic(f64_form),
                    variant: 0,
                },
                &ops,
            )
            .unwrap();
            for &(bits, val) in f64_cases {
                let expected = u64::from(match op {
                    Op::IsNan => val.is_nan(),
                    Op::IsInfinite => val.is_infinite(),
                    Op::IsFinite => val.is_finite(),
                    Op::IsNormal => val.is_normal(),
                    Op::IsSubnormal => val.is_subnormal(),
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                });
                let actual = run_x64_predicate(f64_enc.bytes(), src_id, bits, dst_id);
                assert_eq!(
                    actual, expected,
                    "f64 {op:?} ({src_name}->{dst_name}) bits={bits:#018x}"
                );
            }
        }
    }
}

/// Executes the four-opcode subset (`BSF`/`BSR`/`JNZ rel8`/`MOV r32,imm32`/`XOR r32,imm8`) that the
/// baseline bit-count sequences use, with the architectural semantics available on every x86-64
/// CPU. A leading `F3` is rejected: it would be `LZCNT`/`TZCNT`, which decodes as `BSR`/`BSF`
/// without ABM/BMI1.
fn run_baseline_bit_count(
    bytes: &[u8],
    source: u64,
    source_register: usize,
    dest_register: usize,
) -> u64 {
    let mut registers = [0xdead_beef_dead_beef_u64; 16];
    registers[source_register] = source;
    let mut zero_flag = false;
    let mut position = 0;
    while position < bytes.len() {
        assert_ne!(
            bytes[position], 0xf3,
            "no LZCNT/TZCNT encodings on a baseline target"
        );
        let rex = if bytes[position] & 0xf0 == 0x40 {
            position += 1;
            bytes[position - 1]
        } else {
            0
        };
        let wide = rex & 8 != 0;
        let opcode = bytes[position];
        position += 1;
        match opcode {
            0x0f => {
                let scan = bytes[position];
                let modrm = bytes[position + 1];
                position += 2;
                let reg = usize::from((modrm >> 3) & 7) | usize::from((rex >> 2) & 1) << 3;
                let rm = usize::from(modrm & 7) | usize::from(rex & 1) << 3;
                let value = if wide {
                    registers[rm]
                } else {
                    registers[rm] & 0xffff_ffff
                };
                zero_flag = value == 0;
                if !zero_flag {
                    let index = if scan == 0xbc {
                        value.trailing_zeros()
                    } else {
                        assert_eq!(scan, 0xbd);
                        63 - value.leading_zeros()
                    };
                    registers[reg] = u64::from(index);
                }
            }
            0x75 => {
                let displacement = usize::from(bytes[position]);
                position += 1;
                if !zero_flag {
                    position += displacement;
                }
            }
            0xb8..=0xbf => {
                let reg = usize::from(opcode & 7) | usize::from(rex & 1) << 3;
                let immediate =
                    u32::from_le_bytes(bytes[position..position + 4].try_into().unwrap());
                position += 4;
                registers[reg] = u64::from(immediate);
            }
            0x83 => {
                let modrm = bytes[position];
                assert_eq!((modrm >> 3) & 7, 6, "XOR /6");
                let reg = usize::from(modrm & 7) | usize::from(rex & 1) << 3;
                let immediate = u32::from(bytes[position + 1]);
                position += 2;
                registers[reg] = u64::from((registers[reg] as u32) ^ immediate);
            }
            other => panic!("unexpected opcode {other:#x}"),
        }
    }
    assert_eq!(position, bytes.len(), "jump must land on the sequence end");
    registers[dest_register]
}

#[test]
fn baseline_bit_counts_match_rust_for_every_one_hot_and_edge_input() {
    let p = phys();
    let constraints = crate::validate_x86_64_register_constraint_catalog(
        crate::x86_64_register_constraint_catalog(p),
        p,
    )
    .unwrap();
    let catalog =
        crate::x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    let mut inputs = vec![
        0,
        1,
        1 << 63,
        1 << 31,
        u64::MAX,
        0xffff_ffff,
        0xaaaa_aaaa_aaaa_aaaa,
        0x5555_5555_5555_5555,
        0xffff_ffff_0000_0000,
        0x0000_0001_0000_0000,
    ];
    inputs.extend((0..64).map(|bit| 1_u64 << bit));
    for (kind, family, is_64, leading) in [
        (
            Kind::TrailingZerosU64,
            Family::TrailingZerosU64,
            true,
            false,
        ),
        (
            Kind::TrailingZerosU32,
            Family::TrailingZerosU32,
            false,
            false,
        ),
        (Kind::LeadingZerosU64, Family::LeadingZerosU64, true, true),
        (Kind::LeadingZerosU32, Family::LeadingZerosU32, false, true),
    ] {
        let key = Key { family, variant: 0 };
        let planned = catalog
            .declarations
            .iter()
            .flat_map(|declaration| declaration.alternatives.iter())
            .find(|alternative| alternative.key == key)
            .unwrap();
        let _ = planned;
        for (source_name, source_register, dest_name, dest_register) in [
            ("rsi", 6, "rax", 0),
            ("rax", 0, "rax", 0),
            ("r9", 9, "r9", 9),
            ("r12", 12, "r10", 10),
            ("rdi", 7, "r15", 15),
            ("r8", 8, "rcx", 1),
        ] {
            let ops = views(p, &[source_name, dest_name]);
            let encoded = encode_x86_64_selected_form(p, kind, key, &ops).unwrap();
            let bytes = encoded.bytes();
            assert!(
                !bytes.contains(&0xf3),
                "{kind:?} {source_name}->{dest_name}"
            );
            for &input in &inputs {
                let expected = match (is_64, leading) {
                    (true, true) => input.leading_zeros(),
                    (true, false) => input.trailing_zeros(),
                    (false, true) => (input as u32).leading_zeros(),
                    (false, false) => (input as u32).trailing_zeros(),
                };
                assert_eq!(
                    run_baseline_bit_count(bytes, input, source_register, dest_register),
                    u64::from(expected),
                    "{kind:?} {source_name}->{dest_name} input {input:#x}"
                );
            }
        }
    }
}

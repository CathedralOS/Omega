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

fn physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_x86_64_physical_register_model()
}

fn register_view_ids(
    register_model: &ValidatedPhysicalRegisterModel,
    register_names: &[&str],
) -> Vec<RegisterViewId> {
    register_names
        .iter()
        .map(|register_name| register_model.model().view_named(register_name).unwrap().id)
        .collect()
}

const fn machine_alternative_key(family: Family) -> Key {
    Key { family, variant: 0 }
}

fn linux_machine_effect_catalog() -> selected_instructions::MachineEffectCatalog {
    let register_model = physical_register_model();
    let constraints = crate::validate_x86_64_register_constraint_catalog(
        crate::x86_64_register_constraint_catalog(register_model),
        register_model,
    )
    .unwrap();
    crate::x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap()
}

#[derive(Clone, Copy)]
struct Form(Kind, Family);

macro_rules! form {
    ($name:ident $({ $($fields:tt)* })?) => {
        Form(Kind::$name $({ $($fields)* })?, Family::$name)
    };
}

impl Form {
    fn encode_variant(
        self,
        variant: u32,
        register_names: &[&str],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        encode_x86_64_selected_form(
            register_model,
            self.0,
            Key {
                family: self.1,
                variant,
            },
            &operands,
        )
    }

    fn encode(
        self,
        register_names: &[&str],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        self.encode_variant(0, register_names)
    }

    fn validate_variant(
        self,
        variant: u32,
        register_names: &[&str],
        bytes: &[u8],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        validate_x86_64_selected_form_encoding(
            register_model,
            self.0,
            Key {
                family: self.1,
                variant,
            },
            &operands,
            bytes,
        )
    }

    fn validate(
        self,
        register_names: &[&str],
        bytes: &[u8],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        self.validate_variant(0, register_names, bytes)
    }

    fn check_roundtrip(self, register_names: &[&str]) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.encode(register_names).unwrap();
        assert_eq!(
            self.validate(register_names, encoded.bytes()).unwrap(),
            encoded
        );
        encoded
    }

    fn check_bytes(
        self,
        register_names: &[&str],
        expected: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_roundtrip(register_names);
        assert_eq!(encoded.bytes(), expected, "{:?} {register_names:?}", self.0);
        encoded
    }

    fn check_bits(
        self,
        register_names: &[&str],
        expected: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_bytes(register_names, expected);
        assert_every_bit_flip_rejected(expected, |mutated| {
            self.validate(register_names, mutated).is_err()
        });
        encoded
    }

    fn encode_mem(
        self,
        register_names: &[&str],
        displacement: i64,
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        encode_x86_64_selected_memory_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &operands,
            displacement,
        )
    }

    fn validate_mem(
        self,
        register_names: &[&str],
        displacement: i64,
        bytes: &[u8],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        validate_x86_64_selected_memory_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &operands,
            displacement,
            bytes,
        )
    }

    fn check_mem_roundtrip(
        self,
        register_names: &[&str],
        displacement: i64,
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.encode_mem(register_names, displacement).unwrap();
        assert_eq!(
            self.validate_mem(register_names, displacement, encoded.bytes())
                .unwrap(),
            encoded
        );
        encoded
    }

    fn check_mem_bytes(
        self,
        register_names: &[&str],
        displacement: i64,
        expected: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_mem_roundtrip(register_names, displacement);
        assert_eq!(
            encoded.bytes(),
            expected,
            "{:?} {register_names:?} disp={displacement}",
            self.0
        );
        encoded
    }

    fn encode_frame(
        self,
        register_names: &[&str],
        displacement: i64,
        alignment_bytes: u16,
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        encode_x86_64_selected_frame_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &operands,
            displacement,
            alignment_bytes,
        )
    }

    fn validate_frame(
        self,
        register_names: &[&str],
        displacement: i64,
        alignment_bytes: u16,
        bytes: &[u8],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        validate_x86_64_selected_frame_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &operands,
            displacement,
            alignment_bytes,
            bytes,
        )
    }

    fn check_frame_roundtrip(
        self,
        register_names: &[&str],
        displacement: i64,
        alignment_bytes: u16,
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self
            .encode_frame(register_names, displacement, alignment_bytes)
            .unwrap();
        assert_eq!(
            self.validate_frame(
                register_names,
                displacement,
                alignment_bytes,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
        encoded
    }

    fn check_frame_bytes(
        self,
        register_names: &[&str],
        displacement: i64,
        alignment_bytes: u16,
        expected: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_frame_roundtrip(register_names, displacement, alignment_bytes);
        assert_eq!(
            encoded.bytes(),
            expected,
            "{:?} {register_names:?} disp={displacement} align={alignment_bytes}",
            self.0
        );
        encoded
    }
}

#[test]
fn sign_extended_moves_match_assembler_and_preserve_all_immediate_bits() {
    // Each line gives the signed input and the .text bytes assembled by ml64
    // for MOV RAX, value and MOV R8, value, one row per distinct catalog gap.
    let corpus =
        include_str!("../../tests/fixtures/materialize_i64/positive/sign_extended/mov.txt");
    assert_eq!(corpus.lines().count(), 53);
    for line in corpus.lines() {
        let mut fields = line.split_ascii_whitespace();
        let signed: i64 = fields.next().unwrap().parse().unwrap();
        for register in ["rax", "r8"] {
            let expected: [u8; 7] =
                std::array::from_fn(|_| u8::from_str_radix(fields.next().unwrap(), 16).unwrap());
            let immediate = i32::from_le_bytes(expected[3..].try_into().unwrap());
            assert_eq!(i64::from(immediate), signed);
            for value in [
                IntegerValue::Signed(i128::from(signed)),
                IntegerValue::Unsigned(u128::from(signed as u64)),
            ] {
                form!(MaterializeI64 { value }).check_bits(&[register], &expected);
            }
        }
        assert!(fields.next().is_none());
    }
}

#[test]
fn ordinary_memory_forms_preserve_width_and_use_the_shortest_fixed_displacement() {
    for (form, base, displacement, expected) in [
        (
            form!(Load8 { byte_offset: 0 }),
            "rsi",
            0,
            &[0x0f, 0xb6, 0x06][..],
        ),
        (
            form!(Load16 { byte_offset: 0 }),
            "rbp",
            0,
            &[0x0f, 0xb7, 0x45, 0],
        ),
        (
            form!(Load32 { byte_offset: 0 }),
            "r13",
            0,
            &[0x41, 0x8b, 0x45, 0],
        ),
        (
            form!(Load64 { byte_offset: 0 }),
            "r12",
            0,
            &[0x49, 0x8b, 0x04, 0x24],
        ),
        (
            form!(AddressOffset { byte_offset: 128 }),
            "r12",
            128,
            &[0x49, 0x8d, 0x84, 0x24, 0x80, 0, 0, 0],
        ),
        (
            form!(AddressOffset {
                byte_offset: 1 << 31
            }),
            "r12",
            1 << 31,
            &[
                0x49, 0x8d, 0x84, 0x24, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x8d, 0x40, 1,
            ],
        ),
        (
            form!(AddressOffset {
                byte_offset: u32::MAX
            }),
            "rax",
            i64::from(u32::MAX),
            &[
                0x48, 0x8d, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x48, 0x8d, 0x80, 0xff, 0xff, 0xff, 0x7f,
                0x48, 0x8d, 0x40, 1,
            ],
        ),
        (
            form!(Store {
                byte_offset: 0,
                byte_size: 1
            }),
            "rsi",
            0,
            &[0x88, 0x06],
        ),
        (
            form!(Store {
                byte_offset: 127,
                byte_size: 2
            }),
            "r12",
            127,
            &[0x66, 0x41, 0x89, 0x44, 0x24, 0x7f],
        ),
        (
            form!(Store {
                byte_offset: 1,
                byte_size: 4
            }),
            "r13",
            1,
            &[0x41, 0x89, 0x45, 1],
        ),
        (
            form!(Store {
                byte_offset: 128,
                byte_size: 8
            }),
            "rbp",
            128,
            &[0x48, 0x89, 0x85, 0x80, 0, 0, 0],
        ),
    ] {
        let names = [base, "rax"];
        form.check_mem_bytes(&names, displacement, expected);
        let mut mutated = expected.to_vec();
        *mutated.last_mut().unwrap() ^= 1;
        assert!(form.validate_mem(&names, displacement, &mutated).is_err());
    }
}

#[test]
fn wide_address_steps_require_an_exact_projection_and_cannot_rewrite_a_load_or_store() {
    let byte_offset = 1 << 31;
    let wide = i64::from(byte_offset);
    for (form, displacement) in [
        (form!(AddressOffset { byte_offset }), wide + 1),
        (form!(Load64 { byte_offset }), wide),
        (
            form!(Store {
                byte_offset,
                byte_size: 8
            }),
            wide,
        ),
    ] {
        assert!(form.encode_mem(&["rsi", "rax"], displacement).is_err());
    }
}

#[test]
fn base_displacement_handles_stack_and_signed_byte_boundaries() {
    // RSP is reserved for the frame and cannot be passed as an ordinary virtual operand.
    for (base, displacement, expected) in [
        (4, 0, &[0x04, 0x24][..]),
        (4, -128, &[0x44, 0x24, 0x80]),
        (4, -129, &[0x84, 0x24, 0x7f, 0xff, 0xff, 0xff]),
        (5, 0, &[0x45, 0]),
        (13, 0, &[0x45, 0]),
        (12, 127, &[0x44, 0x24, 0x7f]),
        (12, 128, &[0x84, 0x24, 0x80, 0, 0, 0]),
    ] {
        let mut bytes = Vec::new();
        super::emit::append_base_displacement(&mut bytes, 0, base, displacement);
        assert_eq!(bytes, expected);
    }
}

#[test]
fn scalar_and_control_golden_vectors_round_trip_and_reject_mutations() {
    use selected_instructions::instructions::Bmi2ShiftDirection as Dir;
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};
    let register_model = physical_register_model();
    let operation_id = OperationId::new(1).unwrap();
    let place = PlaceId::new(2).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let service = ServiceId::new(1).unwrap();
    let extend_13 = |sign| {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 13).unwrap();
        Form(
            Kind::ExtendIntegerWord(
                selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
            ),
            Family::ExtendIntegerWord,
        )
    };
    macro_rules! vector {
        ($id:ident, [$($reg:expr),*] => [$($byte:expr),*]) => {
            (form!($id), 0, &[$($reg),*][..], &[$($byte),*][..])
        };
        ($id:ident, $variant:expr, [$($reg:expr),*] => [$($byte:expr),*]) => {
            (form!($id), $variant, &[$($reg),*][..], &[$($byte),*][..])
        };
        ($form:expr, [$($reg:expr),*] => [$($byte:expr),*]) => {
            ($form, 0, &[$($reg),*][..], &[$($byte),*][..])
        };
        ($form:expr, $variant:expr, [$($reg:expr),*] => [$($byte:expr),*]) => {
            ($form, $variant, &[$($reg),*][..], &[$($byte),*][..])
        };
    }
    let cases: &[(Form, u32, &[&str], &[u8])] = &[
        vector!(AtomicFence, [] => [0x0f, 0xae, 0xf0]),
        vector!(Crash, [] => [0x0f, 0x0b]),
        vector!(PrivilegedCrash, [] => [0xfa, 0xf4, 0xeb, 0xfd]),
        vector!(ReturnUnit, [] => [0xc3]),
        vector!(ReturnScalar, ["rax"] => [0xc3]),
        vector!(ReturnScalar, ["xmm0"] => [0xc3]),
        vector!(form!(ReturnAggregate { fragment_count: 2 }), ["rax", "rdx"] => [0xc3]),
        vector!(form!(PortWrite { service, port: 0x20, value: 0x20 }), [] => [0x49, 0xba, 0x20, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd2, 0x49, 0xbb, 0x20, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd8, 0xee]),
        vector!(form!(MaterializeI64 { value: IntegerValue::Signed(0) }), 1, ["rax"] => [0x31, 0xc0]),
        vector!(form!(MaterializeI64 { value: IntegerValue::Signed(-1) }), 0, ["r12"] => [0x49, 0xc7, 0xc4, 0xff, 0xff, 0xff, 0xff]),
        vector!(form!(MaterializeI64 { value: IntegerValue::Signed(-2_147_483_649) }), 0, ["r12"] => [0x49, 0xbc, 0xff, 0xff, 0xff, 0x7f, 0xff, 0xff, 0xff, 0xff]),
        vector!(form!(MaterializeI64 { value: IntegerValue::Unsigned(0x8000_0000) }), 0, ["r12"] => [0x41, 0xbc, 0, 0, 0, 0x80]),
        vector!(form!(ImageAddress { reference: SelectedImageAddressReference::ByteLiteral { operation: operation_id, place } }), ["r9"] => [0x4c, 0x8d, 0x0d, 0, 0, 0, 0]),
        vector!(MaterializeBooleanEqual, ["rax"] => [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0]),
        vector!(MaterializeBooleanNotEqual, ["rax"] => [0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0]),
        vector!(MaterializeBooleanEqual, ["rsi"] => [0x40, 0x0f, 0x94, 0xc6, 0x40, 0x0f, 0xb6, 0xf6]),
        vector!(ZeroExtendU8, ["rax", "rcx"] => [0x0f, 0xb6, 0xc8]),
        vector!(ZeroExtendU8, ["rsi", "rcx"] => [0x40, 0x0f, 0xb6, 0xce]),
        vector!(ZeroExtendU16, ["r8", "r15"] => [0x45, 0x0f, 0xb7, 0xf8]),
        vector!(ZeroExtendU32, ["rax", "rcx"] => [0x89, 0xc1]),
        vector!(extend_13(Unsigned), ["rax", "rcx"] => [0x48, 0x89, 0xc1, 0x48, 0xc1, 0xe1, 51, 0x48, 0xc1, 0xe9, 51]),
        vector!(extend_13(Signed), ["r8", "r8"] => [0x49, 0xc1, 0xe0, 51, 0x49, 0xc1, 0xf8, 51]),
        vector!(SignExtendI8, ["rax", "rcx"] => [0x48, 0x0f, 0xbe, 0xc8]),
        vector!(SignExtendI16, ["rax", "rcx"] => [0x48, 0x0f, 0xbf, 0xc8]),
        vector!(SignExtendI32, ["rax", "rcx"] => [0x48, 0x63, 0xc8]),
        vector!(CopyI64, ["r8", "r15"] => [0x4d, 0x89, 0xc7]),
        vector!(CompareI64Zero, ["r12"] => [0x4d, 0x85, 0xe4]),
        vector!(CompareI64, ["rax", "rcx"] => [0x48, 0x39, 0xc8]),
        vector!(form!(CompareI64Immediate { immediate: IntegerValue::Unsigned(4095) }), ["rax"] => [0x48, 0x81, 0xf8, 0xff, 0x0f, 0, 0]),
        vector!(WrappingAddI64, ["rbp", "r13", "r12"] => [0x4e, 0x8d, 0x64, 0x2d, 0]),
        vector!(form!(ExactAddI64Immediate { immediate: IntegerValue::Unsigned(128), obligation, accepted_fact }), ["r12", "r15"] => [0x4d, 0x8d, 0xbc, 0x24, 0x80, 0, 0, 0]),
        vector!(form!(ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(128), obligation, accepted_fact }), ["rax", "rcx"] => [0x48, 0x8d, 0x48, 0x80]),
        vector!(form!(WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(128) }), ["rax", "rcx"] => [0x48, 0x8d, 0x48, 0x80]),
        vector!(WrappingSubtractI64, 0, ["rax", "rax", "rax"] => [0x31, 0xc0]),
        vector!(WrappingSubtractI64, 1, ["r8", "r9", "r8"] => [0x4d, 0x29, 0xc8]),
        vector!(WrappingSubtractI64, 2, ["r8", "r9", "r9"] => [0x49, 0xf7, 0xd9, 0x4d, 0x01, 0xc1]),
        vector!(WrappingSubtractI64, 3, ["r8", "r9", "r10"] => [0x4d, 0x89, 0xc2, 0x4d, 0x29, 0xca]),
        vector!(WrappingMultiplyI64, 3, ["r8", "r9", "r10"] => [0x4d, 0x89, 0xc2, 0x4d, 0x0f, 0xaf, 0xd1]),
        vector!(WrappingShiftLeftI64, ["rax", "rcx", "r9"] => [0x49, 0x89, 0xc1, 0x49, 0xd3, 0xe1]),
        vector!(WrappingShiftRightU64, ["r10", "rcx", "r12"] => [0x4d, 0x89, 0xd4, 0x49, 0xd3, 0xec]),
        vector!(WrappingShiftRightI64, ["rdx", "rcx", "rdi"] => [0x48, 0x89, 0xd7, 0x48, 0xd3, 0xff]),
        vector!(form!(ExactShiftLeftI64 { obligation, accepted_fact }), ["rcx", "rcx", "r14"] => [0x49, 0x89, 0xce, 0x49, 0xd3, 0xe6]),
        vector!(form!(ExactShiftRightU64 { obligation, accepted_fact }), ["r8", "rcx", "rax"] => [0x4c, 0x89, 0xc0, 0x48, 0xd3, 0xe8]),
        vector!(form!(ExactShiftRightI64 { obligation, accepted_fact }), ["r15", "rcx", "r11"] => [0x4d, 0x89, 0xfb, 0x49, 0xd3, 0xfb]),
        vector!(Bmi1AndnI64, ["r10", "r11", "r9"] => [0xc4, 0x42, 0xa8, 0xf2, 0xcb]),
        vector!(Bmi1BlsrI64, ["r14", "r14"] => [0xc4, 0xc2, 0x88, 0xf3, 0xce]),
        vector!(Bmi1BlsrI64, ["rcx", "rax"] => [0xc4, 0xe2, 0xf8, 0xf3, 0xc9]),
        vector!(Bmi2BzhiU64, ["r10", "r11", "r9"] => [0xc4, 0x42, 0xa0, 0xf5, 0xca]),
        vector!(form!(Bmi2WrappingShiftI64 { direction: Dir::Left }), ["rax", "rdx", "r9"] => [0xc4, 0x62, 0xe9, 0xf7, 0xc8]),
        vector!(form!(Bmi2WrappingShiftI64 { direction: Dir::RightLogical }), ["r9", "r10", "r9"] => [0xc4, 0x42, 0xab, 0xf7, 0xc9]),
        vector!(form!(Bmi2ExactShiftI64 { direction: Dir::RightArithmetic, obligation, accepted_fact }), ["rdi", "rsi", "rax"] => [0xc4, 0xe2, 0xca, 0xf7, 0xc7]),
        vector!(BitwiseAndI64, ["r12", "r15", "r12"] => [0x4d, 0x21, 0xfc]),
        vector!(BitwiseNotI64, ["r12", "r12"] => [0x49, 0xf7, 0xd4]),
        vector!(Bmi1TrailingZerosU64, ["r12", "r10"] => [0xf3, 0x4d, 0x0f, 0xbc, 0xd4]),
        vector!(Bmi1TrailingZerosU32, ["rsi", "rax"] => [0xf3, 0x0f, 0xbc, 0xc6]),
        vector!(Bmi1TrailingZerosU32, ["r9", "r9"] => [0xf3, 0x45, 0x0f, 0xbc, 0xc9]),
        vector!(LzcntU64, ["r12", "r10"] => [0xf3, 0x4d, 0x0f, 0xbd, 0xd4]),
        vector!(LzcntU32, ["rsi", "rax"] => [0xf3, 0x0f, 0xbd, 0xc6]),
        vector!(LzcntU32, ["r9", "r9"] => [0xf3, 0x45, 0x0f, 0xbd, 0xc9]),
        vector!(TrailingZerosNonZeroU64, ["r12", "r10"] => [0x4d, 0x0f, 0xbc, 0xd4]),
        vector!(TrailingZerosNonZeroU32, ["rsi", "rax"] => [0x0f, 0xbc, 0xc6]),
        vector!(LeadingZerosNonZeroU64, ["r12", "r10"] => [0x4d, 0x0f, 0xbd, 0xd4, 0x41, 0x83, 0xf2, 0x3f]),
        vector!(LeadingZerosNonZeroU32, ["rsi", "rax"] => [0x0f, 0xbd, 0xc6, 0x83, 0xf0, 0x1f]),
        vector!(TrailingZerosU64, ["rsi", "rax"] => [0x48, 0x0f, 0xbc, 0xc6, 0x75, 0x05, 0xb8, 0x40, 0x00, 0x00, 0x00]),
        vector!(TrailingZerosU32, ["rsi", "rax"] => [0x0f, 0xbc, 0xc6, 0x75, 0x05, 0xb8, 0x20, 0x00, 0x00, 0x00]),
        vector!(LeadingZerosU64, ["rsi", "rax"] => [0x48, 0x0f, 0xbd, 0xc6, 0x75, 0x05, 0xb8, 0x7f, 0x00, 0x00, 0x00, 0x83, 0xf0, 0x3f]),
        vector!(LeadingZerosU32, ["rsi", "rax"] => [0x0f, 0xbd, 0xc6, 0x75, 0x05, 0xb8, 0x3f, 0x00, 0x00, 0x00, 0x83, 0xf0, 0x1f]),
        vector!(SwapBytesU64, ["rax", "rax"] => [0x48, 0x0f, 0xc8]),
        vector!(SwapBytesU32, ["rax", "rax"] => [0x0f, 0xc8]),
        vector!(ZeroBytes, ["rdi", "rcx", "rax"] => [0x40, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x14, 0x48, 0xc7, 0x44, 0x07, 0xf8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xec, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x0e, 0x40, 0xc6, 0x44, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xf2]),
        vector!(VectorZeroBytes, ["rdi", "rcx", "rax"] => [0xc5, 0xf9, 0xef, 0xc0, 0x40, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x12, 0xc4, 0xe1, 0x7e, 0x7f, 0x44, 0x07, 0xe0, 0x48, 0x83, 0xc0, 0x20, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xee, 0x48, 0x83, 0xe8, 0x18, 0x48, 0x39, 0xc8, 0x77, 0x14, 0x48, 0xc7, 0x44, 0x07, 0xf8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xec, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x0e, 0x40, 0xc6, 0x44, 0x07, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xf2]),
        vector!(CopyBytes, ["rsi", "rdi", "rcx", "rax", "rdx"] => [0x40, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x15, 0x48, 0x8b, 0x54, 0x06, 0xf8, 0x48, 0x89, 0x54, 0x07, 0xf8, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xeb, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x13, 0x48, 0x0f, 0xb6, 0x54, 0x06, 0x00, 0x40, 0x88, 0x54, 0x07, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xed]),
        vector!(VectorCopyBytes, ["rsi", "rdi", "rcx", "rax", "rdx"] => [0x40, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x77, 0x19, 0xc4, 0xe1, 0x7e, 0x6f, 0x44, 0x06, 0xe0, 0xc4, 0xe1, 0x7e, 0x7f, 0x44, 0x07, 0xe0, 0x48, 0x83, 0xc0, 0x20, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xe7, 0x48, 0x83, 0xe8, 0x18, 0x48, 0x39, 0xc8, 0x77, 0x15, 0x48, 0x8b, 0x54, 0x06, 0xf8, 0x48, 0x89, 0x54, 0x07, 0xf8, 0x48, 0x83, 0xc0, 0x08, 0x72, 0x05, 0x48, 0x39, 0xc8, 0x76, 0xeb, 0x48, 0x83, 0xe8, 0x08, 0x48, 0x39, 0xc8, 0x73, 0x13, 0x48, 0x0f, 0xb6, 0x54, 0x06, 0x00, 0x40, 0x88, 0x54, 0x07, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x39, 0xc8, 0x72, 0xed]),
        vector!(Float32ToBits, ["xmm0", "rax"] => [0x66, 0x0f, 0x7e, 0xc0]),
        vector!(BitsToFloat32, ["r9", "xmm2"] => [0x66, 0x41, 0x0f, 0x6e, 0xd1]),
        vector!(Float64ToBits, ["xmm8", "rax"] => [0x66, 0x4c, 0x0f, 0x7e, 0xc0]),
        vector!(BitsToFloat64, ["r15", "xmm15"] => [0x66, 0x4d, 0x0f, 0x6e, 0xff]),
    ];
    let catalog = linux_machine_effect_catalog();
    let mut scratch = X86_64SelectedFormScratch::new();
    for &(form, variant, register_names, expected) in cases {
        let operands = register_view_ids(register_model, register_names);
        let key = Key {
            family: form.1,
            variant,
        };
        let encoded = form.encode_variant(variant, register_names).unwrap();
        encode_x86_64_selected_form_into(register_model, form.0, key, &operands, &mut scratch)
            .unwrap();
        assert_eq!(
            scratch.encoding, encoded,
            "reused buffer for {:?} v{variant}",
            form.0
        );
        let planned = catalog
            .declarations
            .iter()
            .flat_map(|declaration| declaration.alternatives.iter())
            .find(|alternative| alternative.key == key)
            .unwrap();
        assert_eq!(
            encoded.footprint().encoded,
            planned.encoded,
            "{:?} v{variant}",
            form.0
        );
        assert_eq!(encoded.bytes(), expected, "{:?} v{variant}", form.0);
        assert_eq!(
            form.validate_variant(variant, register_names, expected)
                .unwrap(),
            encoded
        );
        assert_every_bit_flip_rejected(expected, |mutated| {
            form.validate_variant(variant, register_names, mutated)
                .is_err()
        });
        assert_byte_fragility(expected, |mutated| {
            form.validate_variant(variant, register_names, mutated)
                .is_err()
        });
    }
    assert_eq!(
        form!(ReturnScalar).encode(&["rcx"]),
        Err(X86_64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        form!(CompareI64Immediate {
            immediate: IntegerValue::Unsigned(i32::MAX as u128 + 1),
        })
        .encode(&["rax"]),
        Err(X86_64SelectedFormEncodingError::ImmediateOutsideU12)
    );
}

#[test]
fn a_same_register_copy_encodes_to_nothing_and_admits_no_bytes() {
    let copy = form!(CopyI64);
    let encoded = copy.check_bytes(&["r9", "r9"], &[]);
    assert!(encoded.bytes().is_empty());
    // `mov r9, r9` is still the wrong bytes for this row.
    assert!(copy.validate(&["r9", "r9"], &[0x4d, 0x89, 0xc9]).is_err());
    // A copy between different registers may not claim the empty encoding.
    assert_eq!(
        copy.validate(&["r8", "r15"], &[]),
        Err(X86_64SelectedFormEncodingError::MalformedEncoding)
    );
}

#[test]
fn packed_encoder_distinguishes_upper_state_from_layout_dependent_forms() {
    let register_model = physical_register_model();
    let mut scratch = X86_64SelectedFormScratch::new();
    let clear = form!(VZeroUpper).check_bytes(&[], &[0xc5, 0xf8, 0x77]);
    encode_x86_64_selected_form_into(
        register_model,
        Kind::VZeroUpper,
        machine_alternative_key(Family::VZeroUpper),
        &[],
        &mut scratch,
    )
    .unwrap();
    assert_eq!(scratch.encoding, clear);

    for form in [
        form!(PackedLoad128Frame {
            slot: FrameStorageSlotId::ActivationBase,
            byte_offset: 0,
        }),
        form!(Float64ToVector128),
        form!(PackedWidenMulI16x4ToI32x4Reg),
    ] {
        use X86_64SelectedFormEncodingError::LayoutDependentForm;
        assert_eq!(form.encode(&[]), Err(LayoutDependentForm));
        assert_eq!(
            encode_x86_64_selected_form_into(
                register_model,
                form.0,
                machine_alternative_key(form.1),
                &[],
                &mut scratch,
            ),
            Err(LayoutDependentForm)
        );
        assert_eq!(form.validate(&[], clear.bytes()), Err(LayoutDependentForm));
    }
}

#[test]
fn variable_shift_rejects_wrong_count_or_an_early_destination_alias() {
    for register_names in [
        ["rax", "rdi", "r9"],
        ["rax", "rcx", "rcx"],
        ["rax", "rcx", "rax"],
    ] {
        assert_eq!(
            form!(WrappingShiftLeftI64).encode(&register_names),
            Err(X86_64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn exhaustive_families_encode_validate_and_reject_corruptions() {
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);

    for operation in [
        SaturatingOperation::Add,
        SaturatingOperation::Subtract,
        SaturatingOperation::Divide,
        SaturatingOperation::Remainder,
        SaturatingOperation::Multiply,
    ] {
        for carrier in SaturatingCarrier::ALL {
            let form = match operation {
                SaturatingOperation::Add => Form(
                    Kind::SaturatingAdd { carrier },
                    Family::SaturatingAdd(carrier),
                ),
                SaturatingOperation::Subtract => Form(
                    Kind::SaturatingSubtract { carrier },
                    Family::SaturatingSubtract(carrier),
                ),
                SaturatingOperation::Divide => Form(
                    Kind::SaturatingDivide {
                        carrier,
                        obligation,
                        accepted_fact,
                    },
                    Family::SaturatingDivide(carrier),
                ),
                SaturatingOperation::Remainder => Form(
                    Kind::SaturatingRemainder {
                        carrier,
                        obligation,
                        accepted_fact,
                    },
                    Family::SaturatingRemainder(carrier),
                ),
                SaturatingOperation::Multiply => Form(
                    Kind::SaturatingMultiply { carrier },
                    Family::SaturatingMultiply(carrier),
                ),
            };
            let register_names: &[&str] = match operation {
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
            let encoded = form.check_roundtrip(register_names);
            if operation == SaturatingOperation::Remainder {
                assert_eq!(&encoded.bytes()[..2], &[0x31, 0xd2]);
                assert_eq!(
                    encoded.bytes().len(),
                    if carrier.is_signed() { 16 } else { 8 }
                );
            }
        }
    }

    for trapping_form in TrappingForm::ALL {
        let form = Form(
            Kind::TrappingInteger {
                form: trapping_form,
            },
            Family::TrappingInteger(trapping_form),
        );
        let found = [
            &["rdi", "r8", "r9"][..],
            &["rdi", "rsi", "r8"],
            &["rdi", "rsi", "r8", "r9"],
            &["rdi", "rcx", "r8"],
            &["rdi", "rcx", "r8", "r9"],
            &["rax", "r11", "rax", "rdx"],
        ]
        .into_iter()
        .any(|register_names| {
            form.encode(register_names).is_ok_and(|encoded| {
                form.validate(register_names, encoded.bytes()).unwrap() == encoded
            })
        });
        assert!(found, "missing trapping form {trapping_form:?}");
    }

    for atomic_form in AtomicForm::ALL {
        let register_names: &[&str] = match atomic_form.operation {
            AtomicOperation::CompareExchange
                if atomic_form.width == selected_instructions::AtomicWidth::Bits128 =>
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
        Form(
            Kind::AtomicAccess { form: atomic_form },
            Family::AtomicAccess(atomic_form),
        )
        .check_roundtrip(register_names);
    }

    for float_form in IeeeFloatArithmeticForm::ALL {
        Form(
            Kind::NearestIeeeFloatArithmetic { form: float_form },
            Family::NearestIeeeFloatArithmetic(float_form),
        )
        .check_roundtrip(&["r12", "r13", "r14", "r15"][..float_form.operand_count() + 1]);
    }

    for policy_form in FloatResultPolicyForm::ALL {
        Form(
            Kind::FloatResultPolicy { form: policy_form },
            Family::FloatResultPolicy(policy_form),
        )
        .check_roundtrip(&["r12", "r13", "r15"][..policy_form.operand_count() + 1]);
    }

    for (operation, register_names) in [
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
        (RegisterOperation::CpuNop, &[]),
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
        let family = register_access::family(operation).unwrap();
        let encoded =
            Form(Kind::RegisterAccess { operation }, family).check_roundtrip(register_names);
        if operation == RegisterOperation::CpuPause {
            assert_eq!(encoded.bytes(), &[0xf3, 0x90]);
        }
        if operation == RegisterOperation::CpuNop {
            assert_eq!(encoded.bytes(), &[0x90]);
        }
    }

    for predicate in [
        ByteSequencePredicate::NonEmpty,
        ByteSequencePredicate::NoNul,
        ByteSequencePredicate::AsciiOnly,
        ByteSequencePredicate::ValidUtf8,
    ] {
        for register_names in [
            ["r13", "r14", "r12", "r15", "r8"],
            ["rax", "rcx", "rdx", "rsi", "rdi"],
        ] {
            let encoded = form!(ScanByteSequence { predicate }).check_roundtrip(&register_names);
            assert!(
                encoded.bytes().len() >= 13,
                "ScanByteSequence {:?} with {:?} encoded {} bytes < declared min 13",
                predicate,
                register_names,
                encoded.bytes().len()
            );
        }
    }
}

#[test]
fn branches_memory_installed_and_hosted_forms_round_trip() {
    let register_model = physical_register_model();
    let operation_id = OperationId::new(1).unwrap();
    let place = PlaceId::new(2).unwrap();
    let local = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: operation_id,
        place,
    });
    let boundary = LocalStorageSlotId::Boundary {
        operation: operation_id,
    };

    let jump_key = machine_alternative_key(Family::Jump);
    let jump = encode_x86_64_selected_jump_form(register_model, jump_key, -5).unwrap();
    assert_eq!(jump.bytes(), &[0xe9, 0xfb, 0xff, 0xff, 0xff]);
    assert_eq!(
        validate_x86_64_selected_jump_form(register_model, jump_key, -5, jump.bytes()).unwrap(),
        jump
    );

    let nonzero_key = machine_alternative_key(Family::ConditionalBranchNonZero);
    let branch_nonzero =
        encode_x86_64_selected_short_nonzero_branch_form(register_model, nonzero_key, 12).unwrap();
    assert_eq!(branch_nonzero.bytes(), &[0x75, 12]);
    assert!(
        validate_x86_64_selected_short_nonzero_branch_form(
            register_model,
            nonzero_key,
            13,
            branch_nonzero.bytes(),
        )
        .is_err()
    );

    for (form, names, displacement) in [
        (form!(Load8 { byte_offset: 12 }), &["r12", "r15"][..], 12i64),
        (form!(Load64 { byte_offset: 16 }), &["r12", "r15"], 16),
        (
            form!(Store {
                byte_offset: 6,
                byte_size: 2
            }),
            &["rdi", "rax"],
            6,
        ),
        (form!(Load64Indexed), &["r13", "rcx", "r15"], 0),
        (
            Form(
                Kind::LoadPacked {
                    byte_offset: 8,
                    width: PackedByteWidth::Five,
                },
                Family::LoadPacked5,
            ),
            &["r12", "r13", "r15"],
            8,
        ),
        (
            form!(StorePacked {
                byte_offset: 8,
                width: PackedByteWidth::Three
            }),
            &["r12", "r13", "r15"],
            8,
        ),
        (form!(SaveFloatingControl { slot: boundary }), &[], 16),
    ] {
        form.check_mem_roundtrip(names, displacement);
    }
    for form in AccessorScalarForm::ALL {
        Form(
            Kind::AccessorScalarAccess {
                form,
                byte_offset: 16,
                contract: [7; 32],
            },
            Family::AccessorScalarAccess(form),
        )
        .check_mem_roundtrip(&["r12", "r15"], 16);
    }

    form!(FrameAddress {
        slot: local,
        byte_offset: 24,
    })
    .check_frame_roundtrip(&["r12"], 48, 64);

    let hosted_operands = register_view_ids(register_model, &["r11"]);
    let exit_key = machine_alternative_key(Family::HostedExitProcessI32);
    let write_kind = Kind::HostedWriteByteI32 { slot: boundary };
    let write_key = machine_alternative_key(Family::HostedWriteByteI32);
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_x64()] {
        let exit = hosted_exit_process::encode_x86_64_selected_hosted_exit_process_form(
            target,
            register_model,
            Kind::HostedExitProcessI32,
            exit_key,
            &hosted_operands,
        )
        .unwrap();
        assert_eq!(
            hosted_exit_process::validate_x86_64_selected_hosted_exit_process_form(
                target,
                register_model,
                Kind::HostedExitProcessI32,
                exit_key,
                &hosted_operands,
                exit.bytes(),
            )
            .unwrap(),
            exit
        );
        let write = encode_x86_64_selected_hosted_write_byte_form(
            target,
            register_model,
            write_kind,
            write_key,
            &hosted_operands,
            32,
        )
        .unwrap();
        assert_eq!(
            validate_x86_64_selected_hosted_write_byte_form(
                target,
                register_model,
                write_kind,
                write_key,
                &hosted_operands,
                32,
                write.bytes(),
            )
            .unwrap(),
            write
        );
    }

    form!(InstalledInterruptCpuCheck { gdt_bytes: 64 })
        .check_roundtrip(&["rdi", "rsi", "rcx", "rax"]);
}

#[test]
fn encoded_scalar_fast_paths_encode_validate_and_cover_rex_low_bytes() {
    for (form, names, needles) in [
        (
            form!(LoadEncodedScalar),
            &["r12", "r13", "r8", "r9", "r10", "rax"][..],
            &[&[0x49, 0x8b, 0x04, 0x24][..]][..],
        ),
        (
            form!(StoreEncodedScalar),
            &["rdi", "rdx", "rsi", "r8", "r9", "r10"],
            &[&[0x40, 0x88, 0x37][..], &[0x48, 0x89, 0x37][..]],
        ),
    ] {
        let encoded = form.check_roundtrip(names);
        for needle in needles {
            assert!(
                encoded
                    .bytes()
                    .windows(needle.len())
                    .any(|window| window == *needle)
            );
        }
        assert_every_bit_flip_rejected(encoded.bytes(), |mutated| {
            form.validate(names, mutated).is_err()
        });
    }
}

#[test]
fn system_call_conformance_and_callback_field_vectors() {
    let register_model = physical_register_model();
    let target = NativeTarget::linux_x64();
    let catalog = crate::x86_64_register_constraint_catalog_for(register_model);
    let kind = Kind::NormalizedForeignCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(3).unwrap(),
        ordinal: 0,
    };
    let key = machine_alternative_key(Family::NormalizedForeignCall);
    fn summarize(
        encoded: ValidatedX86_64SelectedFormEncoding,
    ) -> isa_conformance::system_call::Encoding {
        isa_conformance::system_call::Encoding {
            bytes: encoded.bytes().to_vec(),
            effects: encoded.footprint().encoded.clone(),
        }
    }
    let rows: Vec<_> = crate::x86_64_linux_system_call_keys()
        .into_iter()
        .map(|constraint_key| catalog.constraint(constraint_key).unwrap())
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
            target,
            register_model,
            kind,
            key,
            &operands,
            &accesses,
            number,
        )
        .unwrap();
        assert_eq!(encoded.bytes().len(), length);
        if length < 12 {
            let mut overlong = vec![0x48, 0xb8];
            overlong.extend(number.to_le_bytes());
            overlong.extend([0x0f, 0x05]);
            assert!(
                system_call::validate_x86_64_selected_system_call_form(
                    target,
                    register_model,
                    kind,
                    key,
                    &operands,
                    &accesses,
                    number,
                    &overlong,
                )
                .is_err()
            );
        }
    }
    isa_conformance::system_call::conformance(
        &rows,
        register_model.model().view_named("rsp").unwrap().id,
        |views, operand_accesses, syscall_number| {
            system_call::encode_x86_64_selected_system_call_form(
                target,
                register_model,
                kind,
                key,
                views,
                operand_accesses,
                syscall_number,
            )
            .map(summarize)
        },
        |views, operand_accesses, syscall_number, bytes| {
            system_call::validate_x86_64_selected_system_call_form(
                target,
                register_model,
                kind,
                key,
                views,
                operand_accesses,
                syscall_number,
                bytes,
            )
            .map(summarize)
        },
        |views, operand_accesses, syscall_number, bytes| {
            system_call::validate_x86_64_selected_system_call_form(
                NativeTarget::windows_x64(),
                register_model,
                kind,
                key,
                views,
                operand_accesses,
                syscall_number,
                bytes,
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
    use ControlRegister as ControlReg;
    use PrivilegeExitKind as Exit;
    use RegisterOperation as RegOp;
    use SystemRegister as SysReg;
    let register_form = |operation, family| Form(Kind::RegisterAccess { operation }, family);

    for (operation, family, names, expected) in [
        (
            RegOp::SwapGsBase,
            Family::SwapGsBase,
            &[][..],
            &[0x0f, 0x01, 0xf8][..],
        ),
        (
            RegOp::SoftwareInterrupt(0x30),
            Family::SoftwareInterrupt,
            &[],
            &[0xcd, 0x30],
        ),
        (
            RegOp::SoftwareInterrupt(0x80),
            Family::SoftwareInterrupt,
            &[],
            &[0xcd, 0x80],
        ),
        (
            RegOp::SystemWrite(SysReg::Control(ControlReg::Cr3)),
            Family::ControlRegisterWrite,
            &["rdi"],
            &[0x49, 0x89, 0xfa, 0x41, 0x0f, 0x22, 0xda],
        ),
        (
            RegOp::FxState(FxStateOperation::Save),
            Family::FxStateSave,
            &["rdi"],
            &[0x49, 0x89, 0xfa, 0x49, 0x0f, 0xae, 0x02],
        ),
        (
            RegOp::FxState(FxStateOperation::Restore),
            Family::FxStateRestore,
            &["rsi"],
            &[0x49, 0x89, 0xf2, 0x49, 0x0f, 0xae, 0x0a],
        ),
        (
            RegOp::PrivilegeExit(Exit::InterruptReturn),
            Family::PrivilegeInterruptReturn,
            &["rax", "rcx", "rdx", "r8", "r9"],
            &[0x41, 0x51, 0x41, 0x50, 0x52, 0x51, 0x50, 0x48, 0xcf],
        ),
        (
            RegOp::PrivilegeExit(Exit::SystemReturn),
            Family::PrivilegeSystemReturn,
            &["rcx", "r11"],
            &[0x48, 0x0f, 0x07],
        ),
        (
            RegOp::PrivilegeExit(Exit::SystemReturn),
            Family::PrivilegeSystemReturn,
            &["r11", "rcx"],
            &[
                0x4d, 0x89, 0xda, 0x49, 0x89, 0xcb, 0x4c, 0x89, 0xd1, 0x48, 0x0f, 0x07,
            ],
        ),
    ] {
        register_form(operation, family).check_bytes(names, expected);
    }

    assert_eq!(
        &register_form(
            RegOp::SystemRead(SysReg::Control(ControlReg::Cr2)),
            Family::ControlRegisterRead
        )
        .encode(&["rax"])
        .unwrap()
        .bytes()[..4],
        &[0x41, 0x0f, 0x20, 0xd2]
    );
    assert!(
        register_form(
            RegOp::SystemWrite(SysReg::Control(ControlReg::Cr2)),
            Family::ControlRegisterWrite
        )
        .encode(&["rdi"])
        .is_err(),
        "CR2 write must refuse encoding"
    );
    assert_eq!(
        &register_form(
            RegOp::SystemRead(SysReg::Control(ControlReg::Cr3)),
            Family::ControlRegisterRead
        )
        .encode(&["rax"])
        .unwrap()
        .bytes()[..4],
        &[0x41, 0x0f, 0x20, 0xda]
    );

    let iretq_full_form = register_form(
        RegOp::PrivilegeExit(Exit::InterruptReturnFullContext),
        Family::PrivilegeInterruptReturnFullContext,
    );
    let iretq_full = iretq_full_form
        .encode(&["rax", "rcx", "rdx", "r8", "r9", "rdi"])
        .unwrap();
    assert_eq!(
        &iretq_full.bytes()[..10],
        &[0x41, 0x51, 0x41, 0x50, 0x52, 0x51, 0x50, 0x48, 0x89, 0xf8]
    );
    assert_eq!(
        &iretq_full.bytes()[iretq_full.bytes().len() - 5..],
        &[0x48, 0x8b, 0x00, 0x48, 0xcf]
    );
    assert_eq!(iretq_full.bytes().len(), 10 + 14 * 4 + 5);

    let iretq_full_rax = iretq_full_form
        .encode(&["rbx", "rcx", "rdx", "r8", "r9", "rax"])
        .unwrap();
    assert_eq!(iretq_full_rax.bytes().len(), 7 + 14 * 4 + 5);
    assert_eq!(&iretq_full_rax.bytes()[7..11], &[0x48, 0x8b, 0x58, 0x08]);

    let sysret_full = register_form(
        RegOp::PrivilegeExit(Exit::SystemReturnFullContext),
        Family::PrivilegeSystemReturnFullContext,
    )
    .encode(&["r11", "rcx", "rax", "r10"])
    .unwrap();
    assert_eq!(
        &sysret_full.bytes()[..12],
        &[
            0x41, 0x52, 0x50, 0x51, 0x41, 0x53, 0x59, 0x41, 0x5b, 0x41, 0x5a, 0x58
        ]
    );
    assert_eq!(
        &sysret_full.bytes()[sysret_full.bytes().len() - 13..],
        &[
            0x4c, 0x89, 0xd4, 0x4c, 0x8b, 0x50, 0x48, 0x48, 0x8b, 0x00, 0x48, 0x0f, 0x07
        ]
    );
    assert_eq!(sysret_full.bytes().len(), 12 + 11 * 4 + 13);
}

#[test]
fn conditional_branch_zero_encodes_je_near_and_short_forms() {
    let register_model = physical_register_model();
    let key = machine_alternative_key(Family::ConditionalBranchZero);
    for (displacement, expected, invalid_bytes, near) in [
        (
            0x1234i64,
            &[0x0f, 0x84, 0x34, 0x12, 0x00, 0x00][..],
            &[0x0f, 0x85, 0x34, 0x12, 0, 0][..],
            true,
        ),
        (16, &[0x74, 0x10], &[0x75, 0x10], false),
    ] {
        let encoded = if near {
            encode_x86_64_selected_zero_branch_form(register_model, key, displacement).unwrap()
        } else {
            encode_x86_64_selected_short_zero_branch_form(register_model, key, displacement)
                .unwrap()
        };
        assert_eq!(encoded.bytes(), expected);
        let check = |bytes: &[u8]| {
            if near {
                validate_x86_64_selected_zero_branch_form(register_model, key, displacement, bytes)
            } else {
                validate_x86_64_selected_short_zero_branch_form(
                    register_model,
                    key,
                    displacement,
                    bytes,
                )
            }
        };
        assert_eq!(check(encoded.bytes()).unwrap(), encoded);
        assert!(check(invalid_bytes).is_err());
    }
}

#[test]
fn conditional_branch_u64_less_or_equal_and_greater_than_encode_jbe_and_ja() {
    let register_model = physical_register_model();
    let less_or_equal = Family::ConditionalBranchU64LessOrEqual;
    let greater_than = Family::ConditionalBranchU64GreaterThan;
    for (family, variant, displacement, expected, invalid_bytes) in [
        (
            less_or_equal,
            0u32,
            0x1234i64,
            &[0x0f, 0x86, 0x34, 0x12, 0x00, 0x00][..],
            &[0x0f, 0x87, 0x34, 0x12, 0, 0][..],
        ),
        (less_or_equal, 1, 16, &[0x76, 0x10], &[0x77, 0x10]),
        (
            greater_than,
            0,
            0x1234,
            &[0x0f, 0x87, 0x34, 0x12, 0x00, 0x00],
            &[0x0f, 0x86, 0x34, 0x12, 0, 0],
        ),
        (greater_than, 1, -16, &[0x77, 0xf0], &[0x76, 0xf0]),
    ] {
        let key = Key { family, variant };
        let is_less_or_equal = family == less_or_equal;
        let encoded = if is_less_or_equal {
            encode_x86_64_selected_u64_less_or_equal_branch_form(register_model, key, displacement)
                .unwrap()
        } else {
            encode_x86_64_selected_u64_greater_than_branch_form(register_model, key, displacement)
                .unwrap()
        };
        assert_eq!(encoded.bytes(), expected);
        let check = |bytes: &[u8]| {
            if is_less_or_equal {
                validate_x86_64_selected_u64_less_or_equal_branch_form(
                    register_model,
                    key,
                    displacement,
                    bytes,
                )
            } else {
                validate_x86_64_selected_u64_greater_than_branch_form(
                    register_model,
                    key,
                    displacement,
                    bytes,
                )
            }
        };
        assert_eq!(check(encoded.bytes()).unwrap(), encoded);
        assert!(check(invalid_bytes).is_err());
    }
}

#[test]
fn add_shifted_left_i64_encodes_scaled_lea_and_rejects_out_of_range() {
    form!(AddShiftedLeftI64 { shift: 1 })
        .check_bytes(&["rdi", "rsi", "rax"], &[0x48, 0x8d, 0x04, 0x77]);
    form!(AddShiftedLeftI64 { shift: 3 })
        .check_bytes(&["rbp", "r12", "r8"], &[0x4e, 0x8d, 0x44, 0xe5, 0x00]);
    // Negative: shifts outside 1..=3 and `rsp` as the scaled index must reject.
    for (shift, names) in [
        (0, ["rdi", "rsi", "rax"]),
        (4, ["rdi", "rsi", "rax"]),
        (1, ["rdi", "rsp", "rax"]),
    ] {
        assert!(form!(AddShiftedLeftI64 { shift }).encode(&names).is_err());
    }
}

#[test]
fn immediate_products_use_the_shortest_signed_width_and_preserve_the_binding() {
    let register_model = physical_register_model();
    let flags = register_model
        .model()
        .view_named("condition_flags")
        .unwrap();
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
        let operands = register_view_ids(register_model, &registers);
        for form in [
            form!(ExactMultiplyI64Immediate {
                immediate,
                obligation,
                accepted_fact,
            }),
            form!(WrappingMultiplyI64Immediate { immediate }),
        ] {
            let encoded = form.check_bits(&registers, expected);
            let footprint = encoded.footprint();
            assert_eq!(footprint.register_reads, [operands[0]]);
            assert_eq!(footprint.register_writes, [operands[1]]);
            assert_eq!(footprint.encoded.implicit_unit_clobbers, flags.units);
            assert!(footprint.writes_rflags);
            if expected.len() == 4 {
                let mut overlong = vec![expected[0], 0x69, expected[2]];
                overlong.extend(immediate.to_le_bytes());
                assert!(form.validate(&registers, &overlong).is_err());
            }
            assert!(form.encode_variant(1, &registers).is_err());
            assert!(form.encode(&registers[..1]).is_err());
        }
    }
}

#[test]
fn compact_imm8_compare_mask_and_load8_indexed_round_trip_and_reject_overlong() {
    // CompareI64Immediate uses TEST for zero. 1..=127 uses 4-byte 0x83 imm8; 128..=4095 uses 7-byte 0x81 imm32.
    for (immediate, register, expected) in [
        (0u128, "rax", &[0x48, 0x85, 0xc0][..]),
        (0, "r11", &[0x4d, 0x85, 0xdb]),
        (127, "r11", &[0x49, 0x83, 0xfb, 0x7f]),
        (128, "rax", &[0x48, 0x81, 0xf8, 0x80, 0x00, 0x00, 0x00]),
    ] {
        form!(CompareI64Immediate {
            immediate: IntegerValue::Unsigned(immediate),
        })
        .check_bytes(&[register], expected);
    }
    let zero_compare = form!(CompareI64Immediate {
        immediate: IntegerValue::Signed(0),
    });
    for invalid in [
        &[0x49, 0x83, 0xfb, 0][..],
        &[0x45, 0x85, 0xdb],
        &[0x4d, 0x85, 0xda],
    ] {
        assert!(zero_compare.validate(&["r11"], invalid).is_err());
    }
    // Overlong imm32 encoding for immediate=127 must be rejected.
    assert!(
        form!(CompareI64Immediate {
            immediate: IntegerValue::Unsigned(127),
        })
        .validate(&["rax"], &[0x48, 0x81, 0xf8, 0x7f, 0, 0, 0])
        .is_err()
    );

    // Low-width masks prefer sign-extended imm8, then the accumulator encoding.
    for (width, names, expected) in [
        (7u8, ["rax", "rax"], &[0x83, 0xe0, 0x7f][..]),
        (7, ["rcx", "rax"], &[0x89, 0xc8, 0x83, 0xe0, 0x7f]),
        (8, ["rax", "rax"], &[0x25, 0xff, 0x00, 0x00, 0x00]),
    ] {
        form!(BitwiseAndI64Mask { width }).check_bytes(&names, expected);
    }

    // Load8Indexed: ordinary low-register base uses 4-byte mod=00 without REX;
    // rbp/r13 uses 6-byte mod=01 disp8=0 without REX.W.
    for (names, expected) in [
        (["rcx", "rax", "rax"], &[0x0f, 0xb6, 0x04, 0x01][..]),
        (["r13", "rcx", "r15"], &[0x45, 0x0f, 0xb6, 0x7c, 0x0d, 0x00]),
    ] {
        form!(Load8Indexed).check_mem_bytes(&names, 0, expected);
    }
    // Overlong disp32=0 and redundant REX.W encodings for Load8Indexed must be rejected.
    for rejected in [
        &[0x48, 0x0f, 0xb6, 0x84, 0x01, 0, 0, 0, 0][..],
        &[0x48, 0x0f, 0xb6, 0x04, 0x01],
    ] {
        assert!(
            form!(Load8Indexed)
                .validate_mem(&["rcx", "rax", "rax"], 0, rejected)
                .is_err()
        );
    }

    // Store byte keeps REX=0x40 when storing sil/dil/bpl, elides it for al/cl/dl/bl.
    let store_byte = form!(Store {
        byte_offset: 0,
        byte_size: 1,
    });
    store_byte.check_mem_bytes(&["rax", "rsi"], 0, &[0x40, 0x88, 0x30]);
    store_byte.check_mem_bytes(&["rsi", "rax"], 0, &[0x88, 0x06]);
    assert!(
        store_byte
            .validate_mem(&["rsi", "rax"], 0, &[0x40, 0x88, 0x06])
            .is_err()
    );

    // Scalar QWORD-loop CopyBytes (60 B) and ZeroBytes (54 B) and AVX2-vectorized
    // VectorCopyBytes (94 B) and VectorZeroBytes (85 B) stay at their exact declared sizes
    // across ordinary and rbp/r13/sil register combinations and round-trip validate.
    for (form, expected_len, register_sets) in [
        (
            form!(CopyBytes),
            60,
            [
                &["rdi", "rsi", "rdx", "rcx", "rax"][..],
                &["rbp", "r13", "r8", "r9", "rsi"],
            ],
        ),
        (
            form!(VectorCopyBytes),
            94,
            [
                &["rdi", "rsi", "rdx", "rcx", "rax"][..],
                &["rbp", "r13", "r8", "r9", "rsi"],
            ],
        ),
        (
            form!(ZeroBytes),
            54,
            [&["rdi", "rsi", "rcx"][..], &["r13", "r8", "r9"]],
        ),
        (
            form!(VectorZeroBytes),
            85,
            [&["rdi", "rsi", "rcx"][..], &["r13", "r8", "r9"]],
        ),
    ] {
        for names in register_sets {
            assert_eq!(form.check_roundtrip(names).bytes().len(), expected_len);
        }
    }
}

#[test]
fn direct_frame_loads_and_stores_encode_compact_rsp_forms_and_reject_overlong() {
    let local = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
        register: selected_instructions::VirtualRegisterId(0),
    });
    let incoming = FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };
    let activation = FrameStorageSlotId::ActivationBase;
    macro_rules! frame_case {
        ($id:ident, $offset:expr, [$($register:expr),*], $displacement:expr => [$($byte:expr),*]) => {
            (
                form!($id { slot: local, byte_offset: $offset }),
                &[$($register),*][..],
                $displacement,
                &[$($byte),*][..],
            )
        };
    }
    let cases: &[(Form, &[&str], i64, &[u8])] = &[
        frame_case!(Load8Frame, 0, ["rax"], 0 => [0x0f, 0xb6, 0x04, 0x24]),
        frame_case!(Load16Frame, 2, ["r8"], 16 => [0x44, 0x0f, 0xb7, 0x44, 0x24, 0x10]),
        frame_case!(Load32Frame, 0, ["rax"], 0 => [0x8b, 0x04, 0x24]),
        frame_case!(Load64Frame, 0, ["rax"], 0 => [0x48, 0x8b, 0x04, 0x24]),
        frame_case!(Load64Frame, 0, ["r12"], -8 => [0x4c, 0x8b, 0x64, 0x24, 0xf8]),
        frame_case!(Load64Frame, 0, ["rcx"], 256 => [0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00]),
        frame_case!(Store8Frame, 0, ["rax", "rcx"], 0 => [0x88, 0x04, 0x24]),
        frame_case!(Store8Frame, 1, ["rdi", "rcx"], 16 => [0x40, 0x88, 0x7c, 0x24, 0x10]),
        frame_case!(Store16Frame, 0, ["rax", "rcx"], 0 => [0x66, 0x89, 0x04, 0x24]),
        frame_case!(Store32Frame, 0, ["rax", "rcx"], 0 => [0x89, 0x04, 0x24]),
        frame_case!(Store64, 0, ["rax", "rcx"], 0 => [0x48, 0x89, 0x04, 0x24]),
        frame_case!(Store64, 0, ["r9", "rcx"], -16 => [0x4c, 0x89, 0x4c, 0x24, 0xf0]),
        frame_case!(LoadFloat64Frame, 0, ["xmm0", "rax"], 0 => [0xf2, 0x0f, 0x10, 0x04, 0x24]),
        frame_case!(StoreFloat64Frame, 0, ["xmm8", "rax"], 32 => [0xf2, 0x44, 0x0f, 0x11, 0x44, 0x24, 0x20]),
        frame_case!(PackedLoad256Frame, 0, ["ymm0"], 127 => [0xc5, 0xfe, 0x6f, 0x44, 0x24, 0x7f]),
        frame_case!(PackedStore256Frame, 0, ["ymm8"], 128 => [0xc5, 0x7e, 0x7f, 0x84, 0x24, 0x80, 0, 0, 0]),
        frame_case!(PackedLoad512Frame, 0, ["zmm31"], -8192 => [0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7c, 0x24, 0x80]),
        frame_case!(PackedStore512Frame, 0, ["zmm0"], 48 => [0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x84, 0x24, 48, 0, 0, 0]),
        frame_case!(PackedLoad128Frame, 0, ["xmm0", "rax"], 0 => [0x0f, 0x10, 0x04, 0x24]),
        frame_case!(PackedStore128Frame, 0, ["xmm8", "rax"], 32 => [0x44, 0x0f, 0x11, 0x44, 0x24, 0x20]),
        frame_case!(PackedLoad128Frame, 0, ["xmm15", "rax"], -256 => [0x44, 0x0f, 0x10, 0xbc, 0x24, 0x00, 0xff, 0xff, 0xff]),
    ];
    for &(form, register_names, displacement, expected) in cases {
        let encoded = form.check_frame_bytes(register_names, displacement, 1, expected);
        assert_eq!(
            form.encode_mem(register_names, displacement).unwrap(),
            encoded
        );
    }

    let wide = form!(PackedLoad512Frame {
        slot: local,
        byte_offset: 0,
    });
    for (names, offset, alignment) in [
        (&["ymm0"][..], 0, 1),
        (&["zmm0", "rax"], 0, 1),
        (&["zmm0"], 0, 64),
        (&["zmm0"], i64::from(i32::MAX) + 1, 1),
        (&["zmm0"], i64::from(i32::MIN) - 1, 1),
    ] {
        assert!(wide.encode_frame(names, offset, alignment).is_err());
    }
    assert!(
        wide.validate_frame(
            &["zmm0"],
            48,
            1,
            &[0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x44, 0x24, 48],
        )
        .is_err()
    );

    // Over-aligned slots first form the aligned address. XMM transfers use r13 as scratch.
    for (form, register_names, _, suffix) in [
        frame_case!(Load64Frame, 16, ["r12"], 48 => [0x4d, 0x8b, 0x24, 0x24]),
        frame_case!(Store64, 16, ["rax", "r12"], 48 => [0x49, 0x89, 0x04, 0x24]),
        frame_case!(LoadFloat64Frame, 16, ["xmm8", "r13"], 48 => [0xf2, 0x45, 0x0f, 0x10, 0x45, 0]),
        frame_case!(StoreFloat64Frame, 16, ["xmm8", "r13"], 48 => [0xf2, 0x45, 0x0f, 0x11, 0x45, 0]),
        frame_case!(PackedLoad128Frame, 16, ["xmm8", "r13"], 48 => [0x45, 0x0f, 0x10, 0x45, 0]),
        frame_case!(PackedStore128Frame, 16, ["xmm8", "r13"], 48 => [0x45, 0x0f, 0x11, 0x45, 0]),
    ] {
        let encoded = form.check_frame_roundtrip(register_names, 48, 64);
        assert!(encoded.footprint().writes_rflags);
        assert!(encoded.bytes().len() <= 28);
        assert!(encoded.bytes().ends_with(suffix), "{:?}", form.0);
    }

    // Negative controls: reject overlong disp32, ActivationBase, and Incoming stores.
    assert!(
        form!(Load64Frame {
            slot: local,
            byte_offset: 0
        })
        .validate_frame(&["rax"], 0, 1, &[0x48, 0x8b, 0x84, 0x24, 0, 0, 0, 0])
        .is_err()
    );
    assert!(
        form!(Load64Frame {
            slot: activation,
            byte_offset: 0
        })
        .encode_frame(&["rax"], 0, 1)
        .is_err()
    );
    assert!(
        form!(Store64 {
            slot: incoming,
            byte_offset: 0
        })
        .encode_frame(&["rax", "rcx"], 16, 1)
        .is_err()
    );
}

const GENERAL_REGISTERS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];

#[test]
fn bitwise_immediate_widths_match_assembler_and_preserve_flags() {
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
        for form in [
            form!(BitwiseAndI64Immediate { mask }),
            form!(BitwiseOrI64Immediate { mask }),
            form!(BitwiseXorI64Immediate { mask }),
        ] {
            for source in GENERAL_REGISTERS {
                for destination in GENERAL_REGISTERS {
                    let operands = [source, destination];
                    let encoded = form.encode(&operands);
                    if source == "rsp" || destination == "rsp" {
                        assert!(encoded.is_err(), "stack pointer must stay reserved");
                        continue;
                    }
                    let encoded = encoded.unwrap();
                    let bytes = encoded.bytes();
                    actual.extend_from_slice(bytes);
                    assert!(encoded.footprint().writes_rflags);
                    assert_eq!(form.validate(&operands, bytes).unwrap(), encoded);
                    let mut wrong_mask = bytes.to_vec();
                    *wrong_mask.last_mut().unwrap() ^= 1;
                    assert!(form.validate(&operands, &wrong_mask).is_err());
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
    for (source, destination) in [
        ("rax", "rax"),
        ("r15", "rax"),
        ("rdi", "rdx"),
        ("rcx", "r8"),
        ("r13", "r15"),
    ] {
        let operands = [source, destination];
        for width in 1..=31 {
            let mask = (1u64 << width) - 1;
            let low = form!(BitwiseAndI64Mask { width })
                .encode(&operands)
                .unwrap();
            let immediate = form!(BitwiseAndI64Immediate { mask })
                .encode(&operands)
                .unwrap();
            assert_eq!(low.bytes(), immediate.bytes());
            assert_eq!(low.footprint(), immediate.footprint());
        }
        for width in [0, 32, 63, 64] {
            assert!(
                form!(BitwiseAndI64Mask { width })
                    .encode(&operands)
                    .is_err()
            );
        }
        // Not the sign extension of a signed imm32.
        for mask in [0x8000_0000, 0xffff_ffff, 1u64 << 32] {
            assert!(
                form!(BitwiseAndI64Immediate { mask })
                    .encode(&operands)
                    .is_err()
            );
        }
    }
}

#[test]
fn group_two_immediate_shifts_and_rotations_match_assembler_for_all_register_pairs() {
    let register_model = physical_register_model();
    let registers =
        GENERAL_REGISTERS.map(|name| (name, register_model.model().view_named(name).unwrap().id));
    let mut actual = Vec::new();
    for shift in 0..=u8::MAX {
        for form in [
            form!(ShiftLeftI64Immediate { shift }),
            form!(ShiftRightU64Immediate { shift }),
            form!(ShiftRightI64Immediate { shift }),
            form!(RotateRightI64Immediate { shift }),
            form!(RotateRightI32Immediate { shift }),
        ] {
            let key = machine_alternative_key(form.1);
            let width = if form.1 == Family::RotateRightI32Immediate {
                32
            } else {
                64
            };
            let outside_width = shift == 0 || shift >= width;
            for (source, source_view) in registers {
                for (destination, destination_view) in registers {
                    let operands = [source_view, destination_view];
                    let encoded =
                        encode_x86_64_selected_form(register_model, form.0, key, &operands);
                    if outside_width || source == "rsp" || destination == "rsp" {
                        assert!(encoded.is_err(), "{:?} {source} -> {destination}", form.0);
                        continue;
                    }
                    let encoded = encoded.unwrap();
                    let bytes = encoded.bytes();
                    actual.extend_from_slice(bytes);
                    assert!(encoded.footprint().writes_rflags);
                    let validate = |candidate: &[u8]| {
                        validate_x86_64_selected_form_encoding(
                            register_model,
                            form.0,
                            key,
                            &operands,
                            candidate,
                        )
                    };
                    assert_eq!(validate(bytes).unwrap(), encoded);
                    let is_lea_shift_left = form.1 == Family::ShiftLeftI64Immediate
                        && (1..=3).contains(&shift)
                        && source != destination;
                    if is_lea_shift_left {
                        assert_eq!(bytes[1], 0x8d, "{:?} {source} -> {destination}", form.0);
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
    // Distinct registers with shift in 1..=3 emit three-operand `lea` without a `mov`.
    for &(shift, source, destination, expected) in &[
        (1u8, "rax", "rcx", &[0x48, 0x8d, 0x0c, 0x00][..]),
        (1, "rbp", "rax", &[0x48, 0x8d, 0x44, 0x2d, 0x00]),
        (1, "r12", "r8", &[0x4f, 0x8d, 0x04, 0x24]),
        (1, "r13", "r9", &[0x4f, 0x8d, 0x4c, 0x2d, 0x00]),
        (2, "rax", "rcx", &[0x48, 0x8d, 0x0c, 0x85, 0, 0, 0, 0]),
        (2, "rbp", "rax", &[0x48, 0x8d, 0x04, 0xad, 0, 0, 0, 0]),
        (2, "r8", "r10", &[0x4e, 0x8d, 0x14, 0x85, 0, 0, 0, 0]),
        (3, "r12", "r15", &[0x4e, 0x8d, 0x3c, 0xe5, 0, 0, 0, 0]),
        (3, "r13", "r8", &[0x4e, 0x8d, 0x04, 0xed, 0, 0, 0, 0]),
        (3, "r15", "rdx", &[0x4a, 0x8d, 0x14, 0xfd, 0, 0, 0, 0]),
        // Same register with shift in 1..=3 keeps compact in-place `shl`.
        (1, "rax", "rax", &[0x48, 0xd1, 0xe0]),
        (2, "rcx", "rcx", &[0x48, 0xc1, 0xe1, 0x02]),
        (3, "r12", "r12", &[0x49, 0xc1, 0xe4, 0x03]),
        // Shift >= 4 with distinct registers still emits `mov dst, src; shl dst, shift`.
        (4, "r8", "r11", &[0x4d, 0x89, 0xc3, 0x49, 0xc1, 0xe3, 0x04]),
    ] {
        form!(ShiftLeftI64Immediate { shift }).check_bytes(&[source, destination], expected);
    }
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
    for (sign, final_operand) in [(Signed, 0xf8), (Unsigned, 0xe8)] {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 63).unwrap();
        let form = Form(
            Kind::ExtendIntegerWord(
                selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
            ),
            Family::ExtendIntegerWord,
        );
        for source in ["r8", "rax"] {
            let mut expected = Vec::new();
            if source != "r8" {
                expected.extend([0x49, 0x89, 0xc0]);
            }
            expected.extend([0x49, 0xd1, 0xe0, 0x49, 0xd1, final_operand]);
            form.check_bytes(&[source, "r8"], &expected);
        }
    }
}

#[test]
fn rotate_right_i64_immediate_encodes_rorq_and_rejects_out_of_range_shift() {
    form!(RotateRightI64Immediate { shift: 17 })
        .check_bytes(&["rax", "rax"], &[0x48, 0xc1, 0xc8, 0x11]);
    form!(RotateRightI64Immediate { shift: 51 })
        .check_bytes(&["rax", "r12"], &[0x49, 0x89, 0xc4, 0x49, 0xc1, 0xcc, 0x33]);
    for shift in [0, 64] {
        assert!(
            form!(RotateRightI64Immediate { shift })
                .encode(&["rax", "rax"])
                .is_err()
        );
    }
}

#[test]
fn rotate_right_i32_immediate_encodes_rorl_and_rejects_out_of_range_shift() {
    form!(RotateRightI32Immediate { shift: 25 }).check_bytes(&["rax", "rax"], &[0xc1, 0xc8, 0x19]);
    form!(RotateRightI32Immediate { shift: 17 })
        .check_bytes(&["rax", "r12"], &[0x41, 0x89, 0xc4, 0x41, 0xc1, 0xcc, 0x11]);
    for shift in [0, 32] {
        assert!(
            form!(RotateRightI32Immediate { shift })
                .encode(&["rax", "rax"])
                .is_err()
        );
    }
}

#[test]
fn r1b_indexed_mem_alu_and_vex_xmm_shift_forms_encode_and_validate() {
    macro_rules! mem_cases {
        (@family $kind:ident) => { Family::$kind };
        (@family $kind:ident as $family:ident) => { Family::$family };
        ($( $kind:ident $({ $($fields:tt)* })? $(as $family:ident)? [$($reg:literal),*] @ $disp:expr => $bytes:expr; )+) => {
            &[$((
                Form(Kind::$kind $({ $($fields)* })?, mem_cases!(@family $kind $(as $family)?)),
                &[$($reg),*][..],
                $disp as i64,
                &($bytes)[..],
            ),)+]
        };
    }
    // `LoadIndexed` / `StoreIndexed` with nonzero disp, scale, and base=r13 SIB edge case.
    for &(form, register_names, displacement, expected) in mem_cases! {
        LoadIndexed { byte_offset: 0, byte_size: 8, scale: 8, signed: false } as LoadIndexed64 ["rdx", "rax", "rbx"] @ 0 => [0x48, 0x8b, 0x1c, 0xc2];
        LoadIndexed { byte_offset: 24, byte_size: 1, scale: 2, signed: false } as LoadIndexed8 ["r13", "rcx", "r15"] @ 24 => [0x45, 0x0f, 0xb6, 0x7c, 0x4d, 0x18];
        LoadIndexed { byte_offset: 0x810, byte_size: 4, scale: 4, signed: true } as LoadIndexed32 ["rbp", "r15", "r15"] @ 0x810 => [0x4e, 0x63, 0xbc, 0xbd, 0x10, 0x08, 0x00, 0x00];
        LoadIndexed { byte_offset: 0, byte_size: 2, scale: 2, signed: true } as LoadIndexed16 ["r13", "rax", "rax"] @ 0 => [0x49, 0x0f, 0xbf, 0x44, 0x45, 0x00];
        LoadIndexed { byte_offset: 8, byte_size: 1, scale: 1, signed: true } as LoadIndexed8 ["rdx", "rcx", "rsi"] @ 8 => [0x48, 0x0f, 0xbe, 0x74, 0x0a, 0x08];
        StoreIndexed { byte_offset: 256, byte_size: 8, scale: 8 } ["rdx", "rax", "rdi"] @ 256 => [0x48, 0x89, 0xbc, 0xc2, 0x00, 0x01, 0x00, 0x00];
        CompareMemI64 { byte_offset: 16, mem_on_left: false } ["rax", "rcx"] @ 16 => [0x48, 0x3b, 0x41, 0x10];
        CompareMemI64 { byte_offset: 16, mem_on_left: true } ["rax", "rcx"] @ 16 => [0x48, 0x39, 0x41, 0x10];
        CompareMemI64Immediate { immediate: IntegerValue::Unsigned(0x41), byte_offset: 4, byte_size: 1 } as CompareMemByteImmediate ["rsi"] @ 4 => [0x80, 0x7e, 0x04, 0x41];
        CompareMemI64Immediate { immediate: IntegerValue::Signed(-1), byte_offset: 8, byte_size: 8 } ["rsi"] @ 8 => [0x48, 0x83, 0x7e, 0x08, 0xff];
        AddMemI64 { byte_offset: 16 } ["rax", "rcx", "rax"] @ 16 => [0x48, 0x03, 0x41, 0x10];
        AddMemI64 { byte_offset: 16 } ["rax", "rcx", "rdx"] @ 16 => [0x48, 0x89, 0xc2, 0x48, 0x03, 0x51, 0x10];
        AddMemI64 { byte_offset: 16 } ["rax", "rcx", "rcx"] @ 16 => [0x48, 0x8b, 0x49, 0x10, 0x48, 0x01, 0xc1];
    } {
        form.check_mem_bytes(register_names, displacement, expected);
    }

    // CompareMemByteImmediate must reject out-of-u8 immediates; LoadIndexed rejects rsp index and signed 64-bit.
    assert!(
        Form(
            Kind::CompareMemI64Immediate {
                immediate: IntegerValue::Unsigned(256),
                byte_offset: 0,
                byte_size: 1,
            },
            Family::CompareMemByteImmediate,
        )
        .encode_mem(&["rsi"], 0)
        .is_err()
    );
    for (signed, register_names) in [
        (false, &["rax", "rsp", "rcx"]),
        (true, &["rdx", "rax", "rbx"]),
    ] {
        assert!(
            Form(
                Kind::LoadIndexed {
                    byte_offset: 0,
                    byte_size: 8,
                    scale: 8,
                    signed,
                },
                Family::LoadIndexed64,
            )
            .encode_mem(register_names, 0)
            .is_err()
        );
    }

    // IEEE float ops that shift XMM bitfields (Negate / FromInteger(U64)) emit VEX, never legacy 66 0f 72/73.
    use selected_instructions::{
        IeeeFloatArithmeticOperation as FloatOp, IeeeFloatFormat as FloatFmt,
        IeeeFloatIntegerCarrier as IntCarrier,
    };
    for (operation, format) in [
        (FloatOp::Negate, FloatFmt::Binary32),
        (FloatOp::FromInteger(IntCarrier::U64), FloatFmt::Binary64),
    ] {
        let form = IeeeFloatArithmeticForm { operation, format };
        let encoded = Form(
            Kind::NearestIeeeFloatArithmetic { form },
            Family::NearestIeeeFloatArithmetic(form),
        )
        .check_roundtrip(&["rax", "rcx"]);
        assert!(
            !encoded
                .bytes()
                .windows(3)
                .any(|window| window == [0x66, 0x0f, 0x72] || window == [0x66, 0x0f, 0x73]),
            "legacy 66 0f 72/73 leaked into {operation:?}: {:02x?}",
            encoded.bytes()
        );
    }

    // Sub-32-bit int-to-float uses packed VEX.128.F3.0F E6 (vcvtdq2pd), whose vvvv must be 1111 (0xfa), not !LEFT (0xda).
    for carrier in [
        IntCarrier::U8,
        IntCarrier::I8,
        IntCarrier::U16,
        IntCarrier::I16,
    ] {
        for format in [FloatFmt::Binary32, FloatFmt::Binary64] {
            let form = IeeeFloatArithmeticForm {
                operation: FloatOp::FromInteger(carrier),
                format,
            };
            let encoded = Form(
                Kind::NearestIeeeFloatArithmetic { form },
                Family::NearestIeeeFloatArithmetic(form),
            )
            .check_roundtrip(&["rax", "rcx"]);
            assert!(
                encoded
                    .bytes()
                    .windows(4)
                    .any(|window| window == [0xc5, 0xfa, 0xe6, 0xe4]),
                "missing valid vcvtdq2pd (vvvv=1111) for {carrier:?}/{format:?}: {:02x?}",
                encoded.bytes()
            );
            assert!(
                !encoded
                    .bytes()
                    .windows(4)
                    .any(|window| window == [0xc5, 0xda, 0xe6, 0xe4]),
                "invalid vcvtdq2pd vvvv leaked for {carrier:?}/{format:?}: {:02x?}",
                encoded.bytes()
            );
        }
    }
}

#[test]
fn sse_integer_binary_forms_overwrite_only_the_left_xmm() {
    use selected_instructions::instructions::SseIntegerOp;
    let operands = &["xmm9", "xmm15", "xmm9"];
    let untied = &["xmm9", "xmm15", "xmm15"];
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
        let form = form!(PackedSseBinary128Reg { operation });
        let expected = [&[0x66, 0x45, 0x0f][..], opcode, &[0xcf]].concat();
        let encoding = form.check_bits(operands, &expected);
        assert_eq!(encoding.footprint().encoded.external_operand_reads, [0, 1]);
        assert_eq!(encoding.footprint().encoded.external_operand_writes, [2]);
        assert!(form.encode(untied).is_err());
    }
    for (names, expected) in [
        (["xmm11", "xmm1"], &[0x66, 0x41, 0x0f, 0x6f, 0xcb][..]),
        (["xmm5", "xmm5"], &[]),
    ] {
        form!(PackedCopy128Reg).check_bytes(&names, expected);
    }
}

#[test]
fn wrapping_halfwords_use_sse2_and_store_exactly_eight_bytes() {
    // Independently assembled with clang -cc1as -triple x86_64-apple-darwin
    // -show-encoding. All register banks and the SIB index need extension bits.
    for (form, names, expected) in [
        (
            form!(PackedFromGpr64ZeroExtend),
            &["r12", "xmm15"][..],
            &[0x66, 0x4d, 0x0f, 0x6e, 0xfc][..],
        ),
        (
            form!(PackedNarrowI32x4ToI16x4WrappingReg),
            &["xmm2", "xmm9"],
            &[
                0xf2, 0x44, 0x0f, 0x70, 0xca, 0x88, 0xf3, 0x45, 0x0f, 0x70, 0xc9, 0x88, 0x66, 0x45,
                0x0f, 0x70, 0xc9, 0x88, 0xf3, 0x45, 0x0f, 0x7e, 0xc9,
            ],
        ),
        (
            form!(PackedShiftLeftUniformI16x8Reg),
            &["xmm9", "xmm15", "xmm9"],
            &[0x66, 0x45, 0x0f, 0xf1, 0xcf],
        ),
        (
            form!(PackedStore64Indexed {
                byte_offset: 16,
                scale: 2,
            }),
            &["r13", "r12", "xmm9"],
            &[0x66, 0x47, 0x0f, 0xd6, 0x4c, 0x65, 0x10],
        ),
    ] {
        let encoding = form.check_bits(names, expected);
        let effects = &encoding.footprint().encoded;
        assert!(effects.implicit_unit_clobbers.is_empty());
        if form.1 == Family::PackedStore64Indexed {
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
    }
    assert!(
        form!(PackedShiftLeftUniformI16x8Reg)
            .encode(&["xmm1", "xmm2", "xmm2"])
            .is_err()
    );
}

#[test]
fn packed_broadcast_gpr_encodes_and_validates_all_lane_widths() {
    for (lane_bytes, half_width) in [
        (1u8, false),
        (2, false),
        (4, false),
        (8, false),
        (1, true),
        (2, true),
        (4, true),
    ] {
        let form = form!(PackedBroadcastGpr {
            lane_bytes,
            half_width,
        });
        for names in [&["rax", "xmm0"][..], &["r12", "xmm15"]] {
            let encoded = form.check_roundtrip(names);
            assert!(
                (9..=21).contains(&encoded.bytes().len()),
                "lane_bytes={lane_bytes} names={names:?} len={}",
                encoded.bytes().len()
            );
            let mut mutated = encoded.bytes().to_vec();
            *mutated.last_mut().unwrap() ^= 1;
            assert!(form.validate(names, &mutated).is_err());
        }
    }
    for (lane_bytes, half_width) in [(0u8, false), (3, false), (16, false), (8, true)] {
        assert_eq!(
            form!(PackedBroadcastGpr {
                lane_bytes,
                half_width,
            })
            .encode(&["rax", "xmm0"]),
            Err(X86_64SelectedFormEncodingError::MalformedEncoding)
        );
    }
    assert_eq!(
        form!(PackedBroadcastGpr {
            lane_bytes: 2,
            half_width: false,
        })
        .encode(&["rax"]),
        Err(X86_64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn x86_64_immediate_alu_and_packed_indexed_forms_encode_and_validate() {
    for (form, register_names) in [
        (
            form!(WrappingAddI64Immediate { offset: 128 }),
            &["rax", "rcx"][..],
        ),
        (
            form!(WrappingAddI64Immediate { offset: -128 }),
            &["rdx", "rdx"],
        ),
        (
            form!(BitwiseAndI64Immediate { mask: 0x3f }),
            &["rsi", "rsi"],
        ),
        (
            form!(BitwiseAndI64Immediate { mask: 0xff_0000 }),
            &["r13", "rdx"],
        ),
        (
            form!(BitwiseXorI64Immediate { mask: 0x80 }),
            &["rdx", "rdx"],
        ),
        (form!(BitwiseOrI64Immediate { mask: 1 }), &["rax", "rax"]),
        (
            form!(BitwiseOrI64Immediate { mask: 0x00ff_0000 }),
            &["r9", "rcx"],
        ),
        (
            form!(CompareI64Immediate {
                immediate: IntegerValue::Signed(-32768)
            }),
            &["r8"],
        ),
        (form!(PackedSanitizeTblIndicesU8x16Reg), &["xmm1", "xmm2"]),
        (form!(PackedTblU8x16RawReg), &["xmm0", "xmm2", "xmm4"]),
        (
            form!(PackedLoad32ZeroExtendIndexed),
            &["rdi", "rax", "xmm3"],
        ),
        (form!(PackedStore32Indexed), &["rdi", "rcx", "xmm8"]),
        (
            form!(PackedLoad128Indexed {
                byte_offset: 0,
                scale: 1
            }),
            &["rdi", "rax", "xmm3"],
        ),
        (
            form!(PackedLoad128Indexed {
                byte_offset: 16,
                scale: 4
            }),
            &["rbp", "r9", "xmm11"],
        ),
        (
            form!(PackedStore128Indexed {
                byte_offset: 0,
                scale: 8
            }),
            &["r13", "rcx", "xmm8"],
        ),
        (
            form!(PackedStore128Indexed {
                byte_offset: 512,
                scale: 2
            }),
            &["rdi", "rsi", "xmm2"],
        ),
    ] {
        form.check_roundtrip(register_names);
    }
    // MOVDQU xmm3, [rdi + rax] and MOVDQU [rdi + rsi*2 + 512], xmm2.
    form!(PackedLoad128Indexed {
        byte_offset: 0,
        scale: 1,
    })
    .check_bytes(&["rdi", "rax", "xmm3"], &[0xf3, 0x0f, 0x6f, 0x1c, 0x07]);
    form!(PackedStore128Indexed {
        byte_offset: 512,
        scale: 2,
    })
    .check_bytes(
        &["rdi", "rsi", "xmm2"],
        &[0xf3, 0x0f, 0x7f, 0x94, 0x77, 0x00, 0x02, 0x00, 0x00],
    );
    // Reject unsupported SIB scale 16 on x86-64.
    assert!(
        form!(PackedLoad128Indexed {
            byte_offset: 0,
            scale: 16,
        })
        .encode(&["rdi", "rax", "xmm3"])
        .is_err()
    );
}

#[test]
fn ordinary_xmm_transfers_use_movdqu_without_avx() {
    let register_model = physical_register_model();
    for (form, names, expected) in [
        (
            form!(PackedLoad128 { byte_offset: 0 }),
            ["rdi", "xmm3"],
            &[0xf3, 0x0f, 0x6f, 0x1f][..],
        ),
        (
            form!(PackedLoad128 { byte_offset: 0 }),
            ["r13", "xmm8"],
            &[0xf3, 0x45, 0x0f, 0x6f, 0x45, 0],
        ),
        (
            form!(PackedStore128 { byte_offset: 127 }),
            ["rsi", "xmm2"],
            &[0xf3, 0x0f, 0x7f, 0x56, 0x7f],
        ),
        (
            form!(PackedStore128 { byte_offset: 512 }),
            ["r12", "xmm15"],
            &[0xf3, 0x45, 0x0f, 0x7f, 0xbc, 0x24, 0, 2, 0, 0],
        ),
    ] {
        let encoded = form.check_bytes(&names, expected);
        let operands = register_view_ids(register_model, &names);
        let inputs = if form.1 == Family::PackedLoad128 {
            1
        } else {
            2
        };
        assert_eq!(encoded.footprint().register_reads, operands[..inputs]);
        assert_eq!(encoded.footprint().register_writes, operands[inputs..]);
    }
    assert!(
        form!(PackedLoad128 { byte_offset: 0 })
            .validate(&["rdi", "xmm3"], &[0xc5, 0xfa, 0x6f, 0x1f])
            .is_err()
    );
    assert!(
        form!(PackedLoad128 {
            byte_offset: u32::MAX,
        })
        .encode(&["rdi", "xmm3"])
        .is_err()
    );
}

#[test]
fn indexed_vectors_use_sse_or_avx2_with_exact_sib_displacements() {
    // Clang's x86_64 integrated assembler, covering both VEX prefix lengths,
    // REX.R/X/B, forced disp8 zero, signed disp8 and disp32.
    for (form, names, expected) in [
        (
            form!(PackedLoad128Indexed {
                byte_offset: 16,
                scale: 4
            }),
            ["rbp", "r9", "xmm11"],
            &[0xf3, 0x46, 0x0f, 0x6f, 0x5c, 0x8d, 0x10][..],
        ),
        (
            form!(PackedStore128Indexed {
                byte_offset: 0,
                scale: 8
            }),
            ["r13", "r12", "xmm9"],
            &[0xf3, 0x47, 0x0f, 0x7f, 0x4c, 0xe5, 0x00],
        ),
        (
            form!(PackedLoad256Indexed {
                byte_offset: 0,
                scale: 1
            }),
            ["rdi", "rax", "ymm3"],
            &[0xc5, 0xfe, 0x6f, 0x1c, 0x07],
        ),
        (
            form!(PackedStore256Indexed {
                byte_offset: 512,
                scale: 2
            }),
            ["rdi", "rsi", "ymm2"],
            &[0xc5, 0xfe, 0x7f, 0x94, 0x77, 0x00, 0x02, 0x00, 0x00],
        ),
        (
            form!(PackedLoad256Indexed {
                byte_offset: -128,
                scale: 4
            }),
            ["rbp", "r9", "ymm11"],
            &[0xc4, 0x21, 0x7e, 0x6f, 0x5c, 0x8d, 0x80],
        ),
        (
            form!(PackedStore256Indexed {
                byte_offset: 0,
                scale: 8
            }),
            ["r13", "r12", "ymm9"],
            &[0xc4, 0x01, 0x7e, 0x7f, 0x4c, 0xe5, 0x00],
        ),
    ] {
        form.check_bytes(&names, expected);
        let mut corrupted = expected.to_vec();
        *corrupted.last_mut().unwrap() ^= 1;
        assert!(form.validate(&names, &corrupted).is_err());
    }

    for (scale, index, destination) in [
        (0, "rcx", "ymm1"),
        (3, "rcx", "ymm1"),
        (16, "rcx", "ymm1"),
        (4, "rsp", "ymm1"),
        (4, "rcx", "xmm1"),
    ] {
        assert!(
            form!(PackedLoad256Indexed {
                byte_offset: 0,
                scale,
            })
            .encode(&["rdi", index, destination])
            .is_err()
        );
    }
}

#[test]
fn memory_and_accessor_encodings_fit_declared_catalog_size_bounds() {
    use selected_instructions::MachineSizeKnowledge;

    let catalog = linux_machine_effect_catalog();
    let check_size = |family: Family, actual: usize, label: &str| {
        let key = machine_alternative_key(family);
        let alternative = catalog
            .declarations
            .iter()
            .flat_map(|declaration| declaration.alternatives.iter())
            .find(|alternative| alternative.key == key)
            .unwrap_or_else(|| panic!("missing catalog declaration for {label} ({key:?})"));
        let actual_u16 = u16::try_from(actual).expect("encoded byte count fits u16");
        match alternative.size {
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
                if let Some(maximum) = maximum_bytes {
                    assert!(
                        actual_u16 <= maximum,
                        "{label}: actual {actual_u16} > declared max {maximum}"
                    );
                }
            }
        }
    };

    // Every AccessorScalarForm across low-GPR disp=0 (shortest REX-elided form)
    // and SIB/high-GPR disp32 (longest form).
    for form in AccessorScalarForm::ALL {
        let family = Family::AccessorScalarAccess(form);
        for (register_names, displacement) in
            [(&["rax", "rcx"][..], 0i64), (&["r12", "r15"], 0x1000)]
        {
            let encoded = Form(
                Kind::AccessorScalarAccess {
                    form,
                    byte_offset: displacement as u32,
                    contract: [7; 32],
                },
                family,
            )
            .encode_mem(register_names, displacement)
            .unwrap();
            check_size(
                family,
                encoded.bytes().len(),
                &format!("AccessorScalarAccess({form:?}, {register_names:?}, disp={displacement})"),
            );
        }
    }

    // Only address projections can expand beyond one signed displacement.
    // Reusing r12 forces the longest base encoding on every step.
    for (byte_offset, expected_len) in [(1 << 31, 13), (u32::MAX - 1, 16), (u32::MAX, 21)] {
        let form = form!(AddressOffset { byte_offset });
        let encoded = form
            .encode_mem(&["r12", "r12"], i64::from(byte_offset))
            .unwrap();
        assert_eq!(encoded.bytes().len(), expected_len);
        check_size(form.1, encoded.bytes().len(), &format!("{:?}", form.0));
    }

    // Ordinary loads, stores, indexed accesses, and byte loops across low and high GPRs.
    let check_mem = |form: Form, register_names: &[&str], displacement: i64| {
        let encoded = form.encode_mem(register_names, displacement).unwrap();
        check_size(
            form.1,
            encoded.bytes().len(),
            &format!("{:?} {register_names:?} d={displacement}", form.0),
        );
    };
    for (register_names, displacement) in [(&["rax", "rcx"][..], 0i64), (&["r12", "r15"], 0x1000)] {
        let byte_offset = displacement as u32;
        for form in [
            form!(Load8 { byte_offset }),
            form!(Load16 { byte_offset }),
            form!(Load32 { byte_offset }),
            form!(Load64 { byte_offset }),
            form!(AddressOffset { byte_offset }),
        ] {
            check_mem(form, register_names, displacement);
        }
        for byte_size in [1, 2, 4, 8] {
            check_mem(
                form!(Store {
                    byte_offset,
                    byte_size
                }),
                register_names,
                displacement,
            );
        }
    }

    for (register_names, displacement) in [
        (&["rax", "rcx", "rdx"][..], 0i64),
        (&["r13", "r14", "r15"], 0x1000),
    ] {
        let byte_offset = displacement as i32;
        for form in [
            form!(Load8Indexed),
            form!(Load16Indexed),
            form!(Load32Indexed),
            form!(Load64Indexed),
        ] {
            check_mem(form, register_names, 0);
        }
        for (byte_size, signed, family) in [
            (1, false, Family::LoadIndexed8),
            (2, true, Family::LoadIndexed16),
            (4, false, Family::LoadIndexed32),
            (8, false, Family::LoadIndexed64),
        ] {
            check_mem(
                Form(
                    Kind::LoadIndexed {
                        byte_offset,
                        byte_size,
                        scale: byte_size,
                        signed,
                    },
                    family,
                ),
                register_names,
                displacement,
            );
            check_mem(
                form!(StoreIndexed {
                    byte_offset,
                    byte_size,
                    scale: byte_size
                }),
                register_names,
                displacement,
            );
        }
    }

    for (form, register_sets) in [
        (
            form!(CompareByteSequences),
            [
                &["rax", "rcx", "rdx", "rsi", "rdi", "rbx", "rbp", "r8"][..],
                &["r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"],
            ],
        ),
        (
            form!(CopyBytes),
            [
                &["rax", "rcx", "rdx", "rsi", "rdi"][..],
                &["r8", "r9", "r10", "r11", "r12"],
            ],
        ),
        (
            form!(ZeroBytes),
            [&["rax", "rcx", "rdx"][..], &["r8", "r9", "r10"]],
        ),
    ] {
        for register_names in register_sets {
            let encoded = form.encode(register_names).unwrap();
            check_size(
                form.1,
                encoded.bytes().len(),
                &format!("{:?} {register_names:?}", form.0),
            );
        }
    }
}

#[test]
fn wave_z2_simd_reg_ops_encode_validate_and_fit_max_bytes() {
    use selected_instructions::{
        PackedFloatReduceOp as FloatReduce, PackedIntReduceOp as IntReduce,
    };

    let check = |form: Form, register_names: &[&str]| {
        let encoded = form.check_roundtrip(register_names);
        assert!(
            !encoded.bytes().is_empty(),
            "{:?} {register_names:?}",
            form.0
        );
    };

    for register_names in [&["xmm1", "xmm2", "xmm0"][..], &["xmm14", "xmm15", "xmm13"]] {
        for form in [
            form!(PackedCmpGeU16x8Reg),
            form!(PackedCmpGtU16x8Reg),
            form!(PackedSubHalvingU16x8Reg),
            form!(PackedShiftLanesI16x8Reg),
            form!(PackedShiftLanesU16x8Reg),
        ] {
            check(form, register_names);
        }
    }

    for register_names in [&["xmm1", "xmm0"][..], &["xmm14", "xmm15"]] {
        for form in [
            form!(PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 4 }),
            form!(PackedAbsF32x4Reg),
            form!(PackedAbsF64x2Reg),
            form!(PackedNegF64x2Reg),
        ] {
            check(form, register_names);
        }
        for op in [
            FloatReduce::SumF32x4,
            FloatReduce::MinF32x4,
            FloatReduce::MaxF32x4,
            FloatReduce::SumF64x2,
            FloatReduce::MinF64x2,
            FloatReduce::MaxF64x2,
        ] {
            check(form!(PackedReduceFloatReg { op }), register_names);
        }
    }

    for register_names in [&["xmm1", "rax"][..], &["xmm15", "r12"]] {
        for op in [
            IntReduce::AddU8x16,
            IntReduce::MinU8x16,
            IntReduce::MaxU8x16,
            IntReduce::AddI16x8,
            IntReduce::MinI16x8,
            IntReduce::MaxI16x8,
            IntReduce::MinU16x8,
            IntReduce::MaxU16x8,
            IntReduce::AddI32x4,
            IntReduce::MinI32x4,
            IntReduce::MaxI32x4,
            IntReduce::MinU32x4,
            IntReduce::MaxU32x4,
        ] {
            check(form!(PackedReduceIntReg { op }), register_names);
        }
    }
}

#[test]
fn prefetch_encodes_both_localities_and_extended_base() {
    for (streaming, base, expected) in [
        (false, "rax", &[0x0f, 0x18, 0x08][..]),
        (true, "r13", &[0x41, 0x0f, 0x18, 0x45, 0x00]),
    ] {
        Form(
            Kind::RegisterAccess {
                operation: RegisterOperation::PrefetchRead { streaming },
            },
            Family::PrefetchRead,
        )
        .check_bytes(&[base], expected);
    }
}

#[test]
fn streaming_copy_encodes_alignment_checks_and_both_non_temporal_stores() {
    let register_model = physical_register_model();
    let operands = &["rax", "rcx", "rdx", "r8", "r9"];
    let encoded = form!(StreamingCopy).check_roundtrip(operands);
    let view_units = |name| {
        register_model
            .model()
            .view_named(name)
            .unwrap()
            .units
            .iter()
            .copied()
    };
    let expected_clobbers = register_model::sorted_units(
        ["condition_flags", "xmm0", "xmm1"]
            .into_iter()
            .flat_map(view_units),
    );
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
    let scalar_copy = form!(CopyBytes).encode(operands).unwrap();
    assert!(
        encoded.bytes().ends_with(scalar_copy.bytes()),
        "StreamingCopy fallback must match baseline scalar CopyBytes"
    );
    // Contrast with VectorCopyBytes (selected only when AVX2 is guaranteed):
    // it emits 3-byte VEX (0xc4) vmovdqu ymm0 and clobbers ymm0.
    let vector_copy = form!(VectorCopyBytes).encode(operands).unwrap();
    assert!(
        vector_copy.bytes().contains(&0xc4),
        "VectorCopyBytes must emit VEX/AVX bytes"
    );
    assert!(view_units("ymm0").all(|unit| {
        vector_copy
            .footprint()
            .encoded
            .implicit_unit_clobbers
            .contains(&unit)
    }));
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
    let xmm0_units: Vec<_> = view_units("xmm0").collect();
    let ymm0_upper_units: Vec<_> = view_units("ymm0")
        .filter(|unit| !xmm0_units.contains(unit))
        .collect();
    assert!(!ymm0_upper_units.is_empty());
    for register_names in [
        ["rax", "rcx", "rdx", "r8", "r9"],
        ["r12", "r13", "r14", "r15", "rbx"],
        ["rbp", "r11", "rdi", "rsi", "r10"],
    ] {
        let case_encoded = form!(StreamingCopy).encode(&register_names).unwrap();
        let case_scalar = form!(CopyBytes).encode(&register_names).unwrap();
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
}

#[test]
fn high_multiply_preserves_both_results() {
    for (form, opcode) in [
        (form!(MultiplyHighU64), 0xe1),
        (form!(MultiplyHighI64), 0xe9),
    ] {
        form.check_bits(&["rax", "rcx", "rax", "rdx"], &[0x48, 0xf7, opcode]);
    }
}

#[test]
fn hosted_exit_omits_only_the_edi_identity_copy() {
    let register_model = physical_register_model();
    let kind = Kind::HostedExitProcessI32;
    let key = machine_alternative_key(Family::HostedExitProcessI32);
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_x64()] {
        let operands = register_view_ids(register_model, &["rdi"]);
        let encoded = hosted_exit_process::encode_x86_64_selected_hosted_exit_process_form(
            target,
            register_model,
            kind,
            key,
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes().len(), 9);
        let validate = |register, bytes: &[u8]| {
            hosted_exit_process::validate_x86_64_selected_hosted_exit_process_form(
                target,
                register_model,
                kind,
                key,
                &register_view_ids(register_model, &[register]),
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
    let bank_combos: [&[&str]; 4] = [
        &["rax", "rcx", "rdx", "rsi"],
        &["r12", "r13", "r14", "r15"],
        &["rax", "r13", "rdx", "r15"],
        &["r12", "rcx", "r14", "rsi"],
    ];
    let mut mismatches = Vec::new();
    let mut check_float =
        |label: String, form: Form, arity: usize, declared: MachineSizeKnowledge| {
            for combo in bank_combos {
                let names = &combo[..arity];
                let actual = form.encode(names).unwrap().bytes().len() as u16;
                let matches_declared = match declared {
                    MachineSizeKnowledge::ExactBytes(expected) => actual == expected,
                    MachineSizeKnowledge::EncoderResolved {
                        minimum_bytes,
                        maximum_bytes,
                    } => actual >= minimum_bytes && maximum_bytes.is_none_or(|max| actual <= max),
                };
                if !matches_declared {
                    mismatches.push(format!(
                        "{label} combo={names:?} actual={actual} declared={declared:?}"
                    ));
                }
            }
        };
    for form in IeeeFloatArithmeticForm::ALL {
        check_float(
            format!("form={form:?}"),
            Form(
                Kind::NearestIeeeFloatArithmetic { form },
                Family::NearestIeeeFloatArithmetic(form),
            ),
            form.operand_count() + 1,
            target_x86_64::float_sizes::ieee_float_arithmetic_size(form),
        );
    }
    for form in FloatResultPolicyForm::ALL {
        check_float(
            format!("policy={form:?}"),
            Form(
                Kind::FloatResultPolicy { form },
                Family::FloatResultPolicy(form),
            ),
            form.operand_count() + 1,
            target_x86_64::float_sizes::float_result_policy_size(form),
        );
    }
    assert!(
        mismatches.is_empty(),
        "x86-64 float size declaration mismatches ({}):\n{}",
        mismatches.len(),
        mismatches.join("\n")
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
            let first = bytes[pc];
            if first == 0xc5 {
                let vex_byte = bytes[pc + 1];
                let r_bit = ((vex_byte >> 7) ^ 1) as usize;
                let vvvv = ((!vex_byte >> 3) & 0xf) as usize;
                let pp = vex_byte & 3;
                let opcode = bytes[pc + 2];
                let modrm = bytes[pc + 3];
                let reg = (r_bit << 3) | (((modrm >> 3) & 7) as usize);
                let rm = (modrm & 7) as usize;
                match (pp, opcode) {
                    (1, 0x6e) => {
                        xmm[reg] = u64::from(gpr[rm] as u32);
                        pc += 4;
                    }
                    (1, 0x7e) => {
                        gpr[rm] = u64::from(xmm[reg] as u32);
                        pc += 4;
                    }
                    (1, 0x72) if ((modrm >> 3) & 7) == 2 => {
                        xmm[vvvv] = u64::from((xmm[rm] as u32) >> bytes[pc + 4]);
                        pc += 5;
                    }
                    (1, 0x73) if ((modrm >> 3) & 7) == 2 => {
                        xmm[vvvv] = xmm[rm] >> bytes[pc + 4];
                        pc += 5;
                    }
                    (2, 0xc2) => {
                        assert_eq!(bytes[pc + 4], 3, "expected UNORD predicate");
                        let unordered = f32::from_bits(xmm[vvvv] as u32).is_nan()
                            || f32::from_bits(xmm[rm] as u32).is_nan();
                        xmm[reg] = if unordered { u64::from(u32::MAX) } else { 0 };
                        pc += 5;
                    }
                    (3, 0xc2) => {
                        assert_eq!(bytes[pc + 4], 3, "expected UNORD predicate");
                        let unordered =
                            f64::from_bits(xmm[vvvv]).is_nan() || f64::from_bits(xmm[rm]).is_nan();
                        xmm[reg] = if unordered { u64::MAX } else { 0 };
                        pc += 5;
                    }
                    _ => panic!("unexpected 2-byte VEX pp={pp} op={opcode:#x}"),
                }
            } else if first == 0xc4 {
                let vex1 = bytes[pc + 1];
                let vex2 = bytes[pc + 2];
                let r_bit = ((vex1 >> 7) ^ 1) as usize;
                let b_bit = ((vex1 >> 5) & 1 ^ 1) as usize;
                let wide = (vex2 >> 7) != 0;
                let opcode = bytes[pc + 3];
                let modrm = bytes[pc + 4];
                let reg = (r_bit << 3) | (((modrm >> 3) & 7) as usize);
                let rm = (b_bit << 3) | ((modrm & 7) as usize);
                match opcode {
                    0x6e => {
                        xmm[reg] = if wide {
                            gpr[rm]
                        } else {
                            u64::from(gpr[rm] as u32)
                        }
                    }
                    0x7e => {
                        gpr[rm] = if wide {
                            xmm[reg]
                        } else {
                            u64::from(xmm[reg] as u32)
                        }
                    }
                    _ => panic!("unexpected 3-byte VEX op={opcode:#x}"),
                }
                pc += 5;
            } else if (first & 0xf0) == 0x70 {
                let cc = first & 0xf;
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
                let (rex, op_idx) = if (first & 0xf0) == 0x40 {
                    (Some(first), pc + 1)
                } else {
                    (None, pc)
                };
                let rex_w = rex.is_some_and(|prefix| (prefix & 8) != 0);
                let rex_r = rex.map_or(0, |prefix| ((prefix >> 2) & 1) as usize);
                let rex_b = rex.map_or(0, |prefix| (prefix & 1) as usize);
                let opcode = bytes[op_idx];
                match opcode {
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
                        let count = u32::from(bytes[op_idx + 2]);
                        match (rex_w, ext) {
                            (false, 4) => {
                                let shifted = (gpr[rm] as u32).wrapping_shl(count);
                                gpr[rm] = u64::from(shifted);
                                zf = shifted == 0;
                            }
                            (false, 5) => {
                                let shifted = (gpr[rm] as u32).wrapping_shr(count);
                                gpr[rm] = u64::from(shifted);
                                zf = shifted == 0;
                            }
                            (true, 4) => {
                                gpr[rm] = gpr[rm].wrapping_shl(count);
                                zf = gpr[rm] == 0;
                            }
                            (true, 5) => {
                                gpr[rm] = gpr[rm].wrapping_shr(count);
                                zf = gpr[rm] == 0;
                            }
                            (true, 1) => gpr[rm] = gpr[rm].rotate_right(count),
                            _ => panic!("unexpected c1 shift rex_w={rex_w} ext={ext}"),
                        }
                        pc = op_idx + 3;
                    }
                    0x83 => {
                        let modrm = bytes[op_idx + 1];
                        assert_eq!((modrm >> 3) & 7, 5);
                        assert!(!rex_w);
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        let imm = bytes[op_idx + 2] as i8 as i32 as u32;
                        let (result, borrow) = (gpr[rm] as u32).overflowing_sub(imm);
                        gpr[rm] = u64::from(result);
                        zf = result == 0;
                        cf = borrow;
                        pc = op_idx + 3;
                    }
                    0x81 => {
                        let modrm = bytes[op_idx + 1];
                        assert_eq!((modrm >> 3) & 7, 7);
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        let imm =
                            u32::from_le_bytes(bytes[op_idx + 2..op_idx + 6].try_into().unwrap());
                        let (is_zero, borrow) = if rex_w {
                            let (result, borrow) =
                                gpr[rm].overflowing_sub(imm as i32 as i64 as u64);
                            (result == 0, borrow)
                        } else {
                            let (result, borrow) = (gpr[rm] as u32).overflowing_sub(imm);
                            (result == 0, borrow)
                        };
                        zf = is_zero;
                        cf = borrow;
                        pc = op_idx + 6;
                    }
                    0x0f => {
                        let op2 = bytes[op_idx + 1];
                        let modrm = bytes[op_idx + 2];
                        let rm = (rex_b << 3) | ((modrm & 7) as usize);
                        if (op2 & 0xf0) == 0x90 {
                            assert!(rex.is_some(), "setcc must emit REX for uniform 8-bit regs");
                            let cond = match op2 & 0xf {
                                2 => cf,
                                4 => zf,
                                5 => !zf,
                                other => panic!("unexpected setcc cc={other}"),
                            };
                            gpr[rm] = (gpr[rm] & !0xff) | u64::from(cond);
                        } else if op2 == 0xb6 {
                            assert!(rex.is_some(), "movzx must emit REX for uniform 8-bit regs");
                            let reg = (rex_r << 3) | (((modrm >> 3) & 7) as usize);
                            gpr[reg] = gpr[rm] & 0xff;
                        } else {
                            panic!("unexpected 0f op2={op2:#x}");
                        }
                        pc = op_idx + 3;
                    }
                    _ => panic!("unexpected opcode {opcode:#x} at pc={pc}"),
                }
            }
        }
        gpr[dst_reg]
    }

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
    let f32_bits_cases: &[u32] = &[
        0x0000_0000,
        0x8000_0000,
        0x0000_0001,
        0x007f_ffff,
        0x8000_0001,
        0x807f_ffff,
        0x0080_0000,
        0x3f80_0000,
        0x7f7f_ffff,
        0x8080_0000,
        0xff7f_ffff,
        0x7f80_0000,
        0xff80_0000,
        0x7f80_0001,
        0x7fc0_0000,
        0xffff_ffff,
    ];
    let f64_bits_cases: &[u64] = &[
        0x0000_0000_0000_0000,
        0x8000_0000_0000_0000,
        0x0000_0000_0000_0001,
        0x000f_ffff_ffff_ffff,
        0x8000_0000_0000_0001,
        0x800f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
        0x8010_0000_0000_0000,
        0xffef_ffff_ffff_ffff,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0x7ff8_0000_0000_0000,
        0xffff_ffff_ffff_ffff,
    ];
    let predicates = [
        Op::IsNan,
        Op::IsInfinite,
        Op::IsFinite,
        Op::IsNormal,
        Op::IsSubnormal,
    ];
    let f32_samples: Vec<(u64, [bool; 5])> = f32_bits_cases
        .iter()
        .map(|&bits| {
            let value = f32::from_bits(bits);
            // Dirty upper 32 bits must be ignored for binary32 predicates.
            (
                0xABCD_EF01_0000_0000 | u64::from(bits),
                [
                    value.is_nan(),
                    value.is_infinite(),
                    value.is_finite(),
                    value.is_normal(),
                    value.is_subnormal(),
                ],
            )
        })
        .collect();
    let f64_samples: Vec<(u64, [bool; 5])> = f64_bits_cases
        .iter()
        .map(|&bits| {
            let value = f64::from_bits(bits);
            (
                bits,
                [
                    value.is_nan(),
                    value.is_infinite(),
                    value.is_finite(),
                    value.is_normal(),
                    value.is_subnormal(),
                ],
            )
        })
        .collect();
    for (predicate_index, operation) in predicates.into_iter().enumerate() {
        for &(source_name, source_id, destination_name, destination_id) in reg_pairs {
            for (format, samples) in [
                (Fmt::Binary32, f32_samples.as_slice()),
                (Fmt::Binary64, f64_samples.as_slice()),
            ] {
                let form = IeeeFloatArithmeticForm { format, operation };
                let encoded = Form(
                    Kind::NearestIeeeFloatArithmetic { form },
                    Family::NearestIeeeFloatArithmetic(form),
                )
                .encode(&[source_name, destination_name])
                .unwrap();
                for &(input_bits, flags) in samples {
                    let actual =
                        run_x64_predicate(encoded.bytes(), source_id, input_bits, destination_id);
                    assert_eq!(
                        actual,
                        u64::from(flags[predicate_index]),
                        "{format:?} {operation:?} ({source_name}->{destination_name}) bits={input_bits:#018x}"
                    );
                }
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
                let register = usize::from((modrm >> 3) & 7) | usize::from((rex >> 2) & 1) << 3;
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
                    registers[register] = u64::from(index);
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
                let register = usize::from(opcode & 7) | usize::from(rex & 1) << 3;
                let immediate =
                    u32::from_le_bytes(bytes[position..position + 4].try_into().unwrap());
                position += 4;
                registers[register] = u64::from(immediate);
            }
            0x83 => {
                let modrm = bytes[position];
                assert_eq!((modrm >> 3) & 7, 6, "XOR /6");
                let register = usize::from(modrm & 7) | usize::from(rex & 1) << 3;
                let immediate = u32::from(bytes[position + 1]);
                position += 2;
                registers[register] = u64::from((registers[register] as u32) ^ immediate);
            }
            other => panic!("unexpected opcode {other:#x}"),
        }
    }
    assert_eq!(position, bytes.len(), "jump must land on the sequence end");
    registers[dest_register]
}

#[test]
fn baseline_bit_counts_match_rust_for_every_one_hot_and_edge_input() {
    let catalog = linux_machine_effect_catalog();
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
    for (form, is_64, leading, guard_zero) in [
        (form!(TrailingZerosU64), true, false, true),
        (form!(TrailingZerosU32), false, false, true),
        (form!(LeadingZerosU64), true, true, true),
        (form!(LeadingZerosU32), false, true, true),
        (form!(TrailingZerosNonZeroU64), true, false, false),
        (form!(TrailingZerosNonZeroU32), false, false, false),
        (form!(LeadingZerosNonZeroU64), true, true, false),
        (form!(LeadingZerosNonZeroU32), false, true, false),
    ] {
        let key = machine_alternative_key(form.1);
        let planned = catalog
            .declarations
            .iter()
            .flat_map(|declaration| declaration.alternatives.iter())
            .find(|alternative| alternative.key == key)
            .unwrap();
        for (source_name, source_register, dest_name, dest_register) in [
            ("rsi", 6, "rax", 0),
            ("rax", 0, "rax", 0),
            ("r9", 9, "r9", 9),
            ("r12", 12, "r10", 10),
            ("rdi", 7, "r15", 15),
            ("r8", 8, "rcx", 1),
        ] {
            let encoded = form.encode(&[source_name, dest_name]).unwrap();
            let bytes = encoded.bytes();
            assert_eq!(encoded.footprint().encoded, planned.encoded);
            assert_eq!(bytes.contains(&0x75), guard_zero, "JNZ for {:?}", form.0);
            assert!(
                !bytes.contains(&0xf3),
                "{:?} {source_name}->{dest_name}",
                form.0
            );
            for &input in &inputs {
                if !guard_zero && (if is_64 { input == 0 } else { input as u32 == 0 }) {
                    continue;
                }
                let expected = match (is_64, leading) {
                    (true, true) => input.leading_zeros(),
                    (true, false) => input.trailing_zeros(),
                    (false, true) => (input as u32).leading_zeros(),
                    (false, false) => (input as u32).trailing_zeros(),
                };
                assert_eq!(
                    run_baseline_bit_count(bytes, input, source_register, dest_register),
                    u64::from(expected),
                    "{:?} {source_name}->{dest_name} input {input:#x}",
                    form.0
                );
            }
        }
    }
}

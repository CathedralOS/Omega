// Golden-word, single-bit-flip rejection, and optional GNU `as`/Clang replay
// tests covering every AArch64 selected-form encoder and validator.
use super::*;
use crate::saturating_forms::SaturatingRealization;
use crate::test_support::{reject_every_bit_flip, rejects_every_bit_flip};
use optimization_core::AcceptedObligationFactIdentity;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    AtomicForm, AtomicOperation, AtomicWidth, ByteSequencePredicate, FloatResultPolicyForm,
    FloatResultPolicyKind, FrameStorageSlotId, IeeeFloatArithmeticForm,
    IeeeFloatArithmeticOperation, IeeeFloatFormat, IeeeFloatIntegerCarrier,
    IeeeFloatToIntegerDomain, LocalStorageSlotId, MachineAlternativeFamily, MachineAlternativeKey,
    MachineEncodedControlEffect, MachineEncodedMemoryEffect, MachineSizeKnowledge, MemoryFenceKind,
    PackedByteWidth, RegisterOperation, SaturatingCarrier, SaturatingOperation, SelectedCallTarget,
    SelectedImageAddressReference, SelectedInstructionKind, SystemRegister, TrappingForm,
    TrappingOperation,
};
use semantic_vocabulary::{
    IntegerSign, IntegerValue, MachineId, ObligationId, OperationId, PlaceId,
};
use target::NativeTarget;

fn physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_aarch64_physical_register_model()
}

fn register_view_id(
    register_model: &ValidatedPhysicalRegisterModel,
    register_name: &str,
) -> RegisterViewId {
    register_model.model().view_named(register_name).unwrap().id
}

fn register_view_ids(
    register_model: &ValidatedPhysicalRegisterModel,
    register_names: &[&str],
) -> Vec<RegisterViewId> {
    register_names
        .iter()
        .map(|register_name| register_view_id(register_model, register_name))
        .collect()
}

fn machine_alternative_key(family: MachineAlternativeFamily) -> MachineAlternativeKey {
    MachineAlternativeKey { family, variant: 0 }
}

fn little_endian_bytes(instruction_words: &[u32]) -> Vec<u8> {
    instruction_words
        .iter()
        .flat_map(|instruction_word| instruction_word.to_le_bytes())
        .collect()
}

fn words_of(bytes: &[u8]) -> Vec<u32> {
    assert_eq!(
        bytes.len() % 4,
        0,
        "AArch64 instruction stream must be 4-byte aligned"
    );
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect()
}

#[track_caller]
fn verify_assembler_reference(env_var: &str, actual: &[u8], expected_digest: u64) {
    if let Some(path) = std::env::var_os(env_var) {
        let reference = std::fs::read(path).unwrap();
        assert_eq!(actual.len(), reference.len(), "{env_var} length mismatch");
        for (index, (encoded, assembled)) in actual
            .as_chunks::<4>()
            .0
            .iter()
            .zip(reference.as_chunks::<4>().0)
            .enumerate()
        {
            assert_eq!(encoded, assembled, "{env_var} word {index}");
        }
    }
    let checksum = actual.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
    });
    assert_eq!(checksum, expected_digest, "{env_var} digest mismatch");
}

fn test_obligation_id() -> ObligationId {
    ObligationId::new(1).unwrap()
}

fn accepted_obligation_fact() -> AcceptedObligationFactIdentity {
    AcceptedObligationFactIdentity::from_bytes([3; 32])
}

fn structural_frame_slot() -> FrameStorageSlotId {
    FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    })
}

fn atomic_operand_names(form: AtomicForm) -> &'static [&'static str] {
    match form.operation {
        AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
            &["x1", "x2", "x3", "x4", "x5", "x6", "x7"]
        }
        AtomicOperation::Load | AtomicOperation::Store => &["x1", "x2"],
        AtomicOperation::CompareExchange => &["x9", "x10", "x11", "x12"],
        AtomicOperation::CompareExchangeOnce => &["x1", "x2", "x3", "x4", "x5"],
        AtomicOperation::FetchAdd
        | AtomicOperation::FetchSub
        | AtomicOperation::FetchAnd
        | AtomicOperation::FetchOr
        | AtomicOperation::FetchXor
        | AtomicOperation::Swap => &["x9", "x10", "x11"],
    }
}

// Keep the selected instruction, the expected alternative and the assembler
// words in the test. Only the mechanics of the round trip are shared.
#[derive(Clone, Copy)]
struct Form(SelectedInstructionKind, MachineAlternativeFamily);

macro_rules! form {
    ($name:ident $({ $($fields:tt)* })?) => {
        Form(SelectedInstructionKind::$name $({ $($fields)* })?, MachineAlternativeFamily::$name)
    };
}

impl Form {
    fn encode_variant(
        self,
        variant: u32,
        register_names: &[&str],
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        encode_aarch64_selected_form(
            register_model,
            self.0,
            MachineAlternativeKey {
                family: self.1,
                variant,
            },
            &register_view_ids(register_model, register_names),
        )
    }

    fn encode(
        self,
        register_names: &[&str],
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        self.encode_variant(0, register_names)
    }

    fn validate_variant(
        self,
        variant: u32,
        register_names: &[&str],
        bytes: &[u8],
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        validate_aarch64_selected_form_encoding(
            register_model,
            self.0,
            MachineAlternativeKey {
                family: self.1,
                variant,
            },
            &register_view_ids(register_model, register_names),
            bytes,
        )
    }

    fn validate(
        self,
        register_names: &[&str],
        bytes: &[u8],
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        self.validate_variant(0, register_names, bytes)
    }

    #[track_caller]
    fn check_words(
        self,
        register_names: &[&str],
        instruction_words: &[u32],
    ) -> ValidatedAarch64SelectedFormEncoding {
        let expected = little_endian_bytes(instruction_words);
        let encoded = self.encode(register_names).unwrap();
        assert_eq!(encoded.bytes(), expected, "{:?} {register_names:?}", self.0);
        assert_eq!(self.validate(register_names, &expected).unwrap(), encoded);
        encoded
    }

    #[track_caller]
    fn check_bits(
        self,
        register_names: &[&str],
        instruction_words: &[u32],
    ) -> ValidatedAarch64SelectedFormEncoding {
        let register_model = physical_register_model();
        let encoded = self.check_words(register_names, instruction_words);
        rejects_every_bit_flip(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &register_view_ids(register_model, register_names),
            encoded.bytes(),
        );
        encoded
    }

    #[track_caller]
    fn check_roundtrip(self, register_names: &[&str]) -> ValidatedAarch64SelectedFormEncoding {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        let alternative = machine_alternative_key(self.1);
        let encoded =
            encode_aarch64_selected_form(register_model, self.0, alternative, &operands).unwrap();
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                self.0,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
        rejects_every_bit_flip(
            register_model,
            self.0,
            alternative,
            &operands,
            encoded.bytes(),
        );
        encoded
    }

    #[track_caller]
    fn check_variant_roundtrip(
        self,
        variant: u32,
        register_names: &[&str],
    ) -> ValidatedAarch64SelectedFormEncoding {
        let encoded = self.encode_variant(variant, register_names).unwrap();
        assert_eq!(
            self.validate_variant(variant, register_names, encoded.bytes())
                .unwrap(),
            encoded
        );
        encoded
    }

    fn encode_mem(
        self,
        register_names: &[&str],
        byte_displacement: i64,
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        encode_aarch64_selected_memory_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &register_view_ids(register_model, register_names),
            byte_displacement,
        )
    }

    #[track_caller]
    fn check_mem_bits(
        self,
        register_names: &[&str],
        byte_displacement: i64,
        expected_words: &[u32],
    ) -> ValidatedAarch64SelectedFormEncoding {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        let alternative = machine_alternative_key(self.1);
        let encoded = encode_aarch64_selected_memory_form(
            register_model,
            self.0,
            alternative,
            &operands,
            byte_displacement,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes(),
            little_endian_bytes(expected_words),
            "{:?}",
            self.0
        );
        reject_every_bit_flip(encoded.bytes(), "memory form", |mutated_bytes| {
            validate_aarch64_selected_memory_form(
                register_model,
                self.0,
                alternative,
                &operands,
                byte_displacement,
                mutated_bytes,
            )
            .is_err()
        });
        encoded
    }

    fn encode_frame(
        self,
        register_names: &[&str],
        byte_displacement: u32,
        alignment: u16,
    ) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
        let register_model = physical_register_model();
        encode_aarch64_selected_frame_form(
            register_model,
            self.0,
            machine_alternative_key(self.1),
            &register_view_ids(register_model, register_names),
            byte_displacement,
            alignment,
        )
    }

    #[track_caller]
    fn check_frame_bits(
        self,
        register_names: &[&str],
        byte_displacement: u32,
        alignment: u16,
        expected_words: Option<&[u32]>,
    ) -> ValidatedAarch64SelectedFormEncoding {
        let register_model = physical_register_model();
        let operands = register_view_ids(register_model, register_names);
        let alternative = machine_alternative_key(self.1);
        let encoded = encode_aarch64_selected_frame_form(
            register_model,
            self.0,
            alternative,
            &operands,
            byte_displacement,
            alignment,
        )
        .unwrap();
        if let Some(words) = expected_words {
            assert_eq!(
                encoded.bytes(),
                little_endian_bytes(words),
                "{:?} disp={byte_displacement}",
                self.0
            );
        }
        assert_eq!(
            validate_aarch64_selected_frame_form(
                register_model,
                self.0,
                alternative,
                &operands,
                byte_displacement,
                alignment,
                encoded.bytes(),
            )
            .unwrap(),
            encoded
        );
        reject_every_bit_flip(encoded.bytes(), "frame form", |mutated_bytes| {
            validate_aarch64_selected_frame_form(
                register_model,
                self.0,
                alternative,
                &operands,
                byte_displacement,
                alignment,
                mutated_bytes,
            )
            .is_err()
        });
        encoded
    }
}

#[track_caller]
fn check_golden_words(
    cases: &[(
        SelectedInstructionKind,
        MachineAlternativeFamily,
        &[&str],
        &[u32],
    )],
    check_bits: bool,
) {
    for &(kind, family, register_names, expected_words) in cases {
        let form = Form(kind, family);
        if check_bits {
            form.check_bits(register_names, expected_words);
        } else {
            form.check_words(register_names, expected_words);
        }
    }
}

#[track_caller]
fn check_conditional_branch(
    family: MachineAlternativeFamily,
    form: Aarch64ConditionalBranchForm,
    branch_displacement: i64,
    expected_words: &[u32],
) -> ValidatedAarch64SelectedFormEncoding {
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(family);
    let branch = encode_aarch64_selected_conditional_branch_form(
        register_model,
        alternative,
        family,
        form,
        branch_displacement,
    )
    .unwrap();
    assert_eq!(branch.bytes(), little_endian_bytes(expected_words));
    assert_eq!(
        validate_aarch64_selected_conditional_branch_form(
            register_model,
            alternative,
            family,
            form,
            branch_displacement,
            branch.bytes(),
        )
        .unwrap(),
        branch
    );
    reject_every_bit_flip(branch.bytes(), "branch", |mutated_bytes| {
        validate_aarch64_selected_conditional_branch_form(
            register_model,
            alternative,
            family,
            form,
            branch_displacement,
            mutated_bytes,
        )
        .is_err()
    });
    branch
}

#[track_caller]
fn check_zero_branch(
    family: MachineAlternativeFamily,
    form: Aarch64ConditionalBranchForm,
    source_register: RegisterViewId,
    branch_displacement: i64,
    expected_words: &[u32],
) -> ValidatedAarch64SelectedFormEncoding {
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(family);
    let branch = encode_aarch64_selected_branch_if_zero_form(
        register_model,
        alternative,
        family,
        form,
        source_register,
        branch_displacement,
    )
    .unwrap();
    assert_eq!(branch.bytes(), little_endian_bytes(expected_words));
    assert_eq!(
        validate_aarch64_selected_branch_if_zero_form(
            register_model,
            alternative,
            family,
            form,
            source_register,
            branch_displacement,
            branch.bytes(),
        )
        .unwrap(),
        branch
    );
    reject_every_bit_flip(branch.bytes(), "zero branch", |mutated_bytes| {
        validate_aarch64_selected_branch_if_zero_form(
            register_model,
            alternative,
            family,
            form,
            source_register,
            branch_displacement,
            mutated_bytes,
        )
        .is_err()
    });
    branch
}

fn check_vector_to_gpr(form: Form, cases: &[([&str; 2], u32)]) {
    for (registers, word) in cases {
        form.check_bits(registers, &[*word]);
    }
    assert_eq!(
        form.encode(&["x0", "q1"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        form.encode(&["q0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

// GNU as 2.42, little endian. Assemble ADD x2,x1,#value, SUB x2,x1,#value
// and CMP x0,#value in order for each unshifted value, then each nonzero
// shifted value. The optional .text section enables a byte-for-byte replay.
#[test]
fn add_sub_compare_match_gnu_as_for_both_immediate_ranges() {
    let register_model = physical_register_model();
    let arithmetic = register_view_ids(register_model, &["x1", "x2"]);
    let comparison = register_view_ids(register_model, &["x0"]);
    let mut actual = Vec::with_capacity(8191 * 12);
    for value in (0..=4095_u128).chain((1..=4095_u128).map(|field| field << 12)) {
        let immediate = IntegerValue::Unsigned(value);
        for (form, registers) in [
            (
                form!(ExactAddI64Immediate {
                    immediate,
                    obligation: test_obligation_id(),
                    accepted_fact: accepted_obligation_fact(),
                }),
                &arithmetic,
            ),
            (
                form!(WrappingSubtractI64Immediate { immediate }),
                &arithmetic,
            ),
            (form!(CompareI64Immediate { immediate }), &comparison),
        ] {
            let encoded = encode_aarch64_selected_form(
                register_model,
                form.0,
                machine_alternative_key(form.1),
                registers,
            )
            .unwrap();
            assert_eq!(encoded.bytes().len(), 4);
            actual.extend_from_slice(encoded.bytes());
        }
    }
    verify_assembler_reference(
        "OMEGA_AARCH64_GNU_IMMEDIATES",
        &actual,
        0x8b5c_934b_0eb5_78c9,
    );
    for value in [4097, 8191, 4096 << 12, u128::MAX] {
        let immediate = IntegerValue::Unsigned(value);
        assert!(
            form!(WrappingSubtractI64Immediate { immediate })
                .encode(&["x1", "x2"])
                .is_err()
        );
    }
    for offset in [4097, -4097, i32::MIN] {
        assert!(
            form!(WrappingAddI64Immediate { offset })
                .encode(&["x1", "x2"])
                .is_err()
        );
    }
}

#[test]
fn scalar_forms_match_golden_words_and_reject_bit_flips() {
    use selected_instructions::SelectI64Condition::{Equal, NotEqual};
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};
    let extend_thirteen = |sign| {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 13).unwrap();
        Form(
            SelectedInstructionKind::ExtendIntegerWord(
                selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
            ),
            MachineAlternativeFamily::ExtendIntegerWord,
        )
    };
    let reg_access = |operation, family| {
        Form(
            SelectedInstructionKind::RegisterAccess { operation },
            family,
        )
    };
    let obligation = test_obligation_id();
    let accepted_fact = accepted_obligation_fact();
    macro_rules! scalar_cases {
        (@nzcv) => { false };
        (@nzcv nzcv) => { true };
        (@form $name:ident $({ $($fields:tt)* })?) => { form!($name $({ $($fields)* })?) };
        (@form ($expr:expr)) => { $expr };
        ($( $form:tt $( { $($fields:tt)* } )? [$($reg:literal),*] => $words:expr $(, $flag:ident)?; )+) => {
            &[$((
                scalar_cases!(@form $form $({ $($fields)* })?),
                &[$($reg),*][..],
                &($words)[..],
                scalar_cases!(@nzcv $($flag)?),
            ),)+]
        };
    }
    let cases: &[(Form, &[&str], &[u32], bool)] = scalar_cases! {
        AtomicFence [] => [0xd503_3fbf];
        (reg_access(RegisterOperation::CpuPause, MachineAlternativeFamily::CpuPause)) [] => [0xd503_203f];
        (reg_access(RegisterOperation::PrefetchRead { streaming: false }, MachineAlternativeFamily::PrefetchRead)) ["x3"] => [0xf980_0060];
        (reg_access(RegisterOperation::PrefetchRead { streaming: true }, MachineAlternativeFamily::PrefetchRead)) ["x4"] => [0xf980_0081];
        Crash [] => [0xd420_0000];
        (reg_access(RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Load), MachineAlternativeFamily::MemoryFence)) [] => [0xd503_3dbf];
        (reg_access(RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Store), MachineAlternativeFamily::MemoryFence)) [] => [0xd503_3ebf];
        (reg_access(RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Full), MachineAlternativeFamily::MemoryFence)) [] => [0xd503_3fbf];
        (reg_access(RegisterOperation::SystemRead(SystemRegister::SctlrEl1), MachineAlternativeFamily::SystemRegisterRead)) ["x3"] => [0xd538_1003];
        (reg_access(RegisterOperation::SystemWrite(SystemRegister::TpidrEl1), MachineAlternativeFamily::SystemRegisterWrite)) ["x4"] => [0xd518_d084];
        ReturnUnit [] => [0xd65f_03c0];
        ReturnScalar ["x0"] => [0xd65f_03c0];
        ReturnScalar ["d0"] => [0xd65f_03c0];
        ReturnAggregate { fragment_count: 2 } ["x0", "x1"] => [0xd65f_03c0];
        MaterializeBooleanEqual ["x2"] => [0x9a9f_17e2];
        MaterializeBooleanNotEqual ["x2"] => [0x9a9f_07e2];
        MaterializeBooleanU64LessThan ["x2"] => [0x9a9f_27e2];
        MaterializeBooleanI64LessThan ["x2"] => [0x9a9f_a7e2];
        MaterializeBooleanU64LessOrEqual ["x2"] => [0x9a9f_87e2];
        MaterializeBooleanI64LessOrEqual ["x2"] => [0x9a9f_c7e2];
        MaterializeI64 { value: IntegerValue::Unsigned(0x1234_0000_5678_9abc) } ["x5"] => [0xd293_5785, 0xf2aa_cf05, 0xf2e2_4685];
        ImageAddress { reference: SelectedImageAddressReference::RetainedEntryStorageStart } ["x3"] => [0x9000_0003, 0x9100_0063];
        CopyI64 ["x1", "x2"] => [0xaa01_03e2];
        BitwiseNotI64 ["x1", "x2"] => [0xaa21_03e2];
        TrailingZerosU64 ["x1", "x2"] => [0xdac0_0022, 0xdac0_1042];
        TrailingZerosU32 ["x1", "x2"] => [0x5ac0_0022, 0x5ac0_1042];
        LeadingZerosU64 ["x1", "x2"] => [0xdac0_1022];
        LeadingZerosU32 ["x1", "x2"] => [0x5ac0_1022];
        SwapBytesU64 ["x1", "x2"] => [0xdac0_0c22];
        SwapBytesU32 ["x1", "x2"] => [0x5ac0_0822];
        ZeroExtendU8 ["x1", "x2"] => [0xd340_1c22];
        ZeroExtendU16 ["x1", "x2"] => [0xd340_3c22];
        ZeroExtendU32 ["x1", "x2"] => [0xd340_7c22];
        (extend_thirteen(Unsigned)) ["x1", "x2"] => [0xd340_3022];
        (extend_thirteen(Signed)) ["x1", "x1"] => [0x9340_3021];
        SignExtendI8 ["x1", "x2"] => [0x9340_1c22];
        SignExtendI16 ["x1", "x2"] => [0x9340_3c22];
        SignExtendI32 ["x1", "x2"] => [0x9340_7c22];
        CompareI64Zero ["x3"] => [0xf100_007f], nzcv;
        CompareI64Immediate { immediate: IntegerValue::Unsigned(42) } ["x3"] => [0xf100_a87f], nzcv;
        CompareI64 ["x1", "x2"] => [0xeb02_003f], nzcv;
        ConditionalCompareI64Immediate { immediate: 10, condition: NotEqual, nzcv: 4 } ["x0"] => [0xfa4a_1804], nzcv;
        ConditionalCompareI64 { condition: Equal, nzcv: 0 } ["x3", "x5"] => [0xfa45_0060], nzcv;
        ByteViewAddress ["x1", "x2", "x3"] => [0x8b02_0023];
        AddShiftedLeftI64 { shift: 1 } ["x1", "x2", "x3"] => [0x8b02_0423];
        AddShiftedLeftI64 { shift: 4 } ["x1", "x2", "x3"] => [0x8b02_1023];
        WrappingAddI64 ["x1", "x2", "x3"] => [0x8b02_0023];
        WrappingSubtractI64 ["x1", "x2", "x3"] => [0xcb02_0023];
        WrappingMultiplyI64 ["x1", "x2", "x3"] => [0x9b02_7c23];
        MultiplyAddI64 ["x1", "x2", "x4", "x3"] => [0x9b02_1023];
        BitwiseAndI64 ["x1", "x2", "x3"] => [0x8a02_0023];
        BitwiseOrI64 ["x1", "x2", "x3"] => [0xaa02_0023];
        BitwiseXorI64 ["x1", "x2", "x3"] => [0xca02_0023];
        ExactAddI64Immediate { immediate: IntegerValue::Unsigned(16), obligation, accepted_fact } ["x1", "x2"] => [0x9100_4022];
        ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(16), obligation, accepted_fact } ["x1", "x2"] => [0xd100_4022];
        WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(55) } ["x1", "x2"] => [0xd100_dc22];
        ExactAddI64Immediate { immediate: IntegerValue::Unsigned(4096), obligation, accepted_fact } ["x1", "x2"] => [0x9140_0422];
        ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12), obligation, accepted_fact } ["x1", "x2"] => [0xd17f_fc22];
        WrappingAddI64Immediate { offset: 42 << 12 } ["x30", "x30"] => [0x9140_abde];
        WrappingAddI64Immediate { offset: -(42 << 12) } ["x1", "x2"] => [0xd140_a822];
        WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(4096) } ["x1", "x2"] => [0xd140_0422];
        CompareI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12) } ["x0"] => [0xf17f_fc1f], nzcv;
        ExactDivideU64 { obligation, accepted_fact } ["x9", "x10", "x11"] => [0x9aca_092b];
        MultiplyHighU64 ["x9", "x10", "x11"] => [0x9bca_7d2b];
        MultiplyHighI64 ["x9", "x10", "x11"] => [0x9b4a_7d2b];
        ExactDivideI64 { obligation, accepted_fact } ["x9", "x10", "x11"] => [0x9aca_0d2b];
        ExactRemainderU64 { obligation, accepted_fact } ["x9", "x10", "x11"] => [0x9aca_092b, 0x9b0a_a56b];
        WrappingRemainderI64 { obligation, accepted_fact } ["x9", "x10", "x11"] => [0x9aca_0d2b, 0x9b0a_a56b];
        WrappingShiftLeftI64 ["x1", "x2", "x3"] => [0x9ac2_2023];
        WrappingShiftRightU64 ["x1", "x2", "x3"] => [0x9ac2_2423];
        WrappingShiftRightI64 ["x1", "x2", "x3"] => [0x9ac2_2823];
    };
    for &(form, register_names, expected, writes_nzcv) in cases {
        let encoded = form.check_bits(register_names, expected);
        assert_eq!(encoded.footprint().writes_nzcv, writes_nzcv, "{:?}", form.0);
    }
    let copy_form = form!(CopyI64);
    assert!(copy_form.check_words(&["x1", "x1"], &[]).bytes().is_empty());
    assert!(
        copy_form
            .validate(&["x1", "x1"], &little_endian_bytes(&[0xaa01_03e1]))
            .is_err()
    );
    assert!(form!(ReturnScalar).encode(&["x1"]).is_err());
    assert!(
        form!(ExactRemainderU64 {
            obligation,
            accepted_fact,
        })
        .encode(&["x1", "x2", "x1"])
        .is_err()
    );
    for (rejected_form, register_names, expected_error) in [
        (
            form!(CompareI64Immediate {
                immediate: IntegerValue::Unsigned(4097)
            }),
            &["x0"][..],
            Aarch64SelectedFormEncodingError::ImmediateOutsideU12,
        ),
        (
            form!(ConditionalCompareI64Immediate {
                immediate: 32,
                condition: NotEqual,
                nzcv: 4
            }),
            &["x0"],
            Aarch64SelectedFormEncodingError::EncodedFormMismatch,
        ),
        (
            form!(ConditionalCompareI64 {
                condition: Equal,
                nzcv: 16
            }),
            &["x0", "x1"],
            Aarch64SelectedFormEncodingError::EncodedFormMismatch,
        ),
        (
            Form(
                SelectedInstructionKind::PackedAddI16x8,
                MachineAlternativeFamily::CopyI64,
            ),
            &[],
            Aarch64SelectedFormEncodingError::AlternativeMismatch,
        ),
        (
            form!(Jump),
            &[],
            Aarch64SelectedFormEncodingError::LayoutDependentForm,
        ),
    ] {
        assert_eq!(rejected_form.encode(register_names), Err(expected_error));
    }
}

#[test]
fn saturating_forms_match_all_forty_clang_golden_vectors() {
    #[rustfmt::skip]
    const GOLDEN_CASES: [(SaturatingOperation, SaturatingCarrier, &[u32]); 40] = [
        (SaturatingOperation::Add, SaturatingCarrier::I8, &[0x8b02_0023, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Add, SaturatingCarrier::I16, &[0x8b02_0023, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Add, SaturatingCarrier::I32, &[0x8b02_0023, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Add, SaturatingCarrier::I64, &[0x937f_fc24, 0xd240_f884, 0xab02_0023, 0x9a83_6083]),
        (SaturatingOperation::Add, SaturatingCarrier::U8, &[0x8b02_0023, 0xb240_1fe4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Add, SaturatingCarrier::U16, &[0x8b02_0023, 0xb240_3fe4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Add, SaturatingCarrier::U32, &[0x8b02_0023, 0xb240_7fe4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Add, SaturatingCarrier::U64, &[0xab02_0023, 0xda9f_3063]),
        (SaturatingOperation::Subtract, SaturatingCarrier::I8, &[0xcb02_0023, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Subtract, SaturatingCarrier::I16, &[0xcb02_0023, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Subtract, SaturatingCarrier::I32, &[0xcb02_0023, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Subtract, SaturatingCarrier::I64, &[0x937f_fc24, 0xd240_f884, 0xeb02_0023, 0x9a83_6083]),
        (SaturatingOperation::Subtract, SaturatingCarrier::U8, &[0xeb02_0023, 0x9a9f_2063]),
        (SaturatingOperation::Subtract, SaturatingCarrier::U16, &[0xeb02_0023, 0x9a9f_2063]),
        (SaturatingOperation::Subtract, SaturatingCarrier::U32, &[0xeb02_0023, 0x9a9f_2063]),
        (SaturatingOperation::Subtract, SaturatingCarrier::U64, &[0xeb02_0023, 0x9a9f_2063]),
        (SaturatingOperation::Divide, SaturatingCarrier::I8, &[0x9ac2_0c23, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Divide, SaturatingCarrier::I16, &[0x9ac2_0c23, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Divide, SaturatingCarrier::I32, &[0x9ac2_0c23, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083]),
        (SaturatingOperation::Divide, SaturatingCarrier::I64, &[0x9ac2_0c23, 0xb241_03e4, 0xeb04_007f, 0xba41_0840, 0xb240_fbe4, 0x9a83_0083]),
        (SaturatingOperation::Divide, SaturatingCarrier::U8, &[0x9ac2_0823]),
        (SaturatingOperation::Divide, SaturatingCarrier::U16, &[0x9ac2_0823]),
        (SaturatingOperation::Divide, SaturatingCarrier::U32, &[0x9ac2_0823]),
        (SaturatingOperation::Divide, SaturatingCarrier::U64, &[0x9ac2_0823]),
        (SaturatingOperation::Remainder, SaturatingCarrier::I8, &[0x9ac2_0c23, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::I16, &[0x9ac2_0c23, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::I32, &[0x9ac2_0c23, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::I64, &[0x9ac2_0c23, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::U8, &[0x9ac2_0823, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::U16, &[0x9ac2_0823, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::U32, &[0x9ac2_0823, 0x9b02_8463]),
        (SaturatingOperation::Remainder, SaturatingCarrier::U64, &[0x9ac2_0823, 0x9b02_8463]),
        (SaturatingOperation::Multiply, SaturatingCarrier::I8, &[0x9b02_7c23, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::I16, &[0x9b02_7c23, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::I32, &[0x9b02_7c23, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::I64, &[0x9b42_7c24, 0x9b02_7c23, 0xeb83_fc9f, 0x937f_fc84, 0xd240_f884, 0x9a83_1083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::U8, &[0x9b02_7c23, 0xb240_1fe4, 0xeb04_007f, 0x9a83_8083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::U16, &[0x9b02_7c23, 0xb240_3fe4, 0xeb04_007f, 0x9a83_8083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::U32, &[0x9b02_7c23, 0xb240_7fe4, 0xeb04_007f, 0x9a83_8083]),
        (SaturatingOperation::Multiply, SaturatingCarrier::U64, &[0x9bc2_7c24, 0x9b02_7c23, 0xf100_009f, 0xda9f_0063]),
    ];
    for (operation, carrier, expected) in GOLDEN_CASES {
        let form = match operation {
            SaturatingOperation::Add => Form(
                SelectedInstructionKind::SaturatingAdd { carrier },
                MachineAlternativeFamily::SaturatingAdd(carrier),
            ),
            SaturatingOperation::Subtract => Form(
                SelectedInstructionKind::SaturatingSubtract { carrier },
                MachineAlternativeFamily::SaturatingSubtract(carrier),
            ),
            SaturatingOperation::Divide => Form(
                SelectedInstructionKind::SaturatingDivide {
                    carrier,
                    obligation: test_obligation_id(),
                    accepted_fact: accepted_obligation_fact(),
                },
                MachineAlternativeFamily::SaturatingDivide(carrier),
            ),
            SaturatingOperation::Remainder => Form(
                SelectedInstructionKind::SaturatingRemainder {
                    carrier,
                    obligation: test_obligation_id(),
                    accepted_fact: accepted_obligation_fact(),
                },
                MachineAlternativeFamily::SaturatingRemainder(carrier),
            ),
            SaturatingOperation::Multiply => Form(
                SelectedInstructionKind::SaturatingMultiply { carrier },
                MachineAlternativeFamily::SaturatingMultiply(carrier),
            ),
        };
        let operand_count = SaturatingRealization::of(operation, carrier).operand_count();
        form.check_bits(&["x1", "x2", "x3", "x4"][..operand_count], expected);
        if operand_count == 4 {
            assert!(form.encode(&["x1", "x2", "x3", "x3"]).is_err());
        }
    }
}

#[test]
fn trapping_forms_match_all_seventy_two_clang_golden_vectors() {
    const fn conversion_case(
        source: IntegerSign,
        carrier: SaturatingCarrier,
        expected_words: &'static [u32],
    ) -> (TrappingOperation, SaturatingCarrier, &'static [u32]) {
        (
            TrappingOperation::Convert { source },
            carrier,
            expected_words,
        )
    }
    #[rustfmt::skip]
    const GOLDEN_CASES: [(TrappingOperation, SaturatingCarrier, &[u32]); 72] = [
        (TrappingOperation::Add, SaturatingCarrier::I8, &[0x8b02_0023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::I16, &[0x8b02_0023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::I32, &[0x8b02_0023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::I64, &[0xab02_0023, 0x5400_0047, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::U8, &[0x8b02_0023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::U16, &[0x8b02_0023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::U32, &[0x8b02_0023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Add, SaturatingCarrier::U64, &[0xab02_0023, 0x5400_0043, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::I8, &[0xcb02_0023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::I16, &[0xcb02_0023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::I32, &[0xcb02_0023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::I64, &[0xeb02_0023, 0x5400_0047, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::U8, &[0xcb02_0023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::U16, &[0xcb02_0023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::U32, &[0xcb02_0023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Subtract, SaturatingCarrier::U64, &[0xeb02_0023, 0x5400_0042, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::I8, &[0x9b02_7c23, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::I16, &[0x9b02_7c23, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::I32, &[0x9b02_7c23, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::I64, &[0x9b42_7c24, 0x9b02_7c23, 0xeb83_fc9f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::U8, &[0x9b02_7c23, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::U16, &[0x9b02_7c23, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::U32, &[0x9b02_7c23, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Multiply, SaturatingCarrier::U64, &[0x9bc2_7c24, 0x9b02_7c23, 0xb400_0044, 0xd420_0000]),
        (TrappingOperation::Divide, SaturatingCarrier::I8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Divide, SaturatingCarrier::I16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Divide, SaturatingCarrier::I32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::Divide, SaturatingCarrier::I64, &[0xb500_0042, 0xd420_0000, 0xb100_045f, 0xfa41_0820, 0x5400_0047, 0xd420_0000, 0x9ac2_0c23]),
        (TrappingOperation::Divide, SaturatingCarrier::U8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrappingOperation::Divide, SaturatingCarrier::U16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrappingOperation::Divide, SaturatingCarrier::U32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrappingOperation::Divide, SaturatingCarrier::U64, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrappingOperation::Remainder, SaturatingCarrier::I8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_809f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::I16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_a09f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::I32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_c09f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::I64, &[0xb500_0042, 0xd420_0000, 0xb100_045f, 0xfa41_0820, 0x5400_0047, 0xd420_0000, 0x9ac2_0c24, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::U8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::U16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::U32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrappingOperation::Remainder, SaturatingCarrier::U64, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::I8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::I16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::I32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::I64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0x9ac2_2864, 0xeb01_009f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::U8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::U16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::U32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::U64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0x9ac2_2464, 0xeb01_009f, 0x5400_0040, 0xd420_0000]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::I8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::I16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::I32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::I64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::U8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::U16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::U32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrappingOperation::ShiftRight, SaturatingCarrier::U64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::I8, &[0xeb21_803f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::I16, &[0xeb21_a03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::I32, &[0xeb21_c03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::I64, &[0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::U8, &[0xf278_dc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::U16, &[0xf270_bc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::U32, &[0xf260_7c3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Signed, SaturatingCarrier::U64, &[0xb6f8_0041, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::I8, &[0xf279_e03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::I16, &[0xf271_c03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::I32, &[0xf261_803f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::I64, &[0xb6f8_0041, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::U8, &[0xf278_dc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::U16, &[0xf270_bc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::U32, &[0xf260_7c3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conversion_case(IntegerSign::Unsigned, SaturatingCarrier::U64, &[0xaa01_03e3]),
    ];
    assert_eq!(TrappingForm::ALL.len(), GOLDEN_CASES.len());
    for (operation, carrier, expected) in GOLDEN_CASES {
        let form = TrappingForm { operation, carrier };
        let registers = if form.source_count() == 1 {
            &["x1", "x3", "x4"][..]
        } else {
            &["x1", "x2", "x3", "x4"][..]
        };
        let encoded = Form(
            SelectedInstructionKind::TrappingInteger { form },
            MachineAlternativeFamily::TrappingInteger(form),
        )
        .check_bits(registers, expected);
        assert_eq!(
            usize::from(target_aarch64::form_effects::trapping_forms::byte_size(
                form
            )),
            encoded.bytes().len()
        );
    }
}

#[test]
fn atomic_forms_match_golden_vectors_and_reject_bit_flips() {
    for (width, load, store) in [
        (AtomicWidth::Bits8, 0x085f_fd2b_u32, 0x0811_fd30_u32),
        (AtomicWidth::Bits16, 0x485f_fd2b, 0x4811_fd30),
        (AtomicWidth::Bits32, 0x885f_fd2b, 0x8811_fd30),
        (AtomicWidth::Bits64, 0xc85f_fd2b, 0xc811_fd30),
    ] {
        for (atomic_operation, narrow_arithmetic_word, wide_arithmetic_word) in [
            (AtomicOperation::FetchAdd, 0x0b0a_0170_u32, 0x8b0a_0170_u32),
            (AtomicOperation::FetchSub, 0x4b0a_0170, 0xcb0a_0170),
            (AtomicOperation::Swap, 0x2a0a_03f0, 0xaa0a_03f0),
            (AtomicOperation::FetchAnd, 0x0a0a_0170, 0x8a0a_0170),
            (AtomicOperation::FetchOr, 0x2a0a_0170, 0xaa0a_0170),
            (AtomicOperation::FetchXor, 0x4a0a_0170, 0xca0a_0170),
        ] {
            let form = AtomicForm {
                operation: atomic_operation,
                width,
            };
            let arithmetic_word = if width == AtomicWidth::Bits64 {
                wide_arithmetic_word
            } else {
                narrow_arithmetic_word
            };
            Form(
                SelectedInstructionKind::AtomicAccess { form },
                MachineAlternativeFamily::AtomicAccess(form),
            )
            .check_bits(
                &["x9", "x10", "x11"],
                &[
                    0xd503_3fbf,
                    load,
                    arithmetic_word,
                    store,
                    0x35ff_ffb1,
                    0xd503_3fbf,
                ],
            );
        }
    }
    for form in AtomicForm::ALL {
        Form(
            SelectedInstructionKind::AtomicAccess { form },
            MachineAlternativeFamily::AtomicAccess(form),
        )
        .check_roundtrip(atomic_operand_names(form));
    }
}

#[test]
fn float_arithmetic_policy_and_bit_transfers_match_golden_words_and_declared_lengths() {
    use IeeeFloatFormat::{Binary32, Binary64};
    #[rustfmt::skip]
    const GOLDEN_CASES: &[(IeeeFloatArithmeticForm, &[&str], &[u32])] = &[
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::Add, format: Binary64 }, &["x1", "x2", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x1e71_2a10, 0x9e66_0200]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::Divide, format: Binary32 }, &["x3", "x4", "x5"], &[0x1e27_0070, 0x1e27_0091, 0x1e31_1a10, 0x1e26_0205]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::Minimum, format: Binary64 }, &["x1", "x2", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x7ef0_e632, 0x2e71_1e12, 0x9e66_0240]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::MultiplyThenAdd, format: Binary64 }, &["x1", "x2", "x3", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x1e71_0a10, 0x9e67_0071, 0x1e71_2a10, 0x9e66_0200]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::ConvertFormat, format: Binary64 }, &["x3", "x4"], &[0x1e27_0070, 0x1e22_c210, 0x9e66_0204]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::I8), format: Binary64 }, &["x3", "x4"], &[0x1300_1c64, 0x1e62_0090, 0x9e66_0204]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::TruncateToInteger { target: IeeeFloatIntegerCarrier::I32, domain: IeeeFloatToIntegerDomain::Trapping }, format: Binary64 }, &["x3", "x4"], &[0x9e67_0070, 0xd2f8_3c04, 0xf2a0_0404, 0x9e67_0091, 0x7ef1_e612, 0x9e66_0244, 0xb500_0044, 0xd420_0000, 0xd2e8_3c04, 0x9e67_0091, 0x7ef0_e632, 0x9e66_0244, 0xb500_0044, 0xd420_0000, 0x1e78_0204, 0x9340_7c84]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::TruncateToInteger { target: IeeeFloatIntegerCarrier::I8, domain: IeeeFloatToIntegerDomain::Saturating }, format: Binary64 }, &["x3", "x4"], &[0x9e67_0070, 0xd2f8_0c04, 0x9e67_0091, 0x1e71_4a10, 0xd2e8_0be4, 0xf2d8_0004, 0x9e67_0091, 0x1e71_5a10, 0x1e78_0204, 0x9340_7c84]),
        (IeeeFloatArithmeticForm { operation: IeeeFloatArithmeticOperation::Classify, format: Binary64 }, &["x0", "x0"], &[0x9e67_0010, 0xd374_f800, 0xb400_00a0, 0xd11f_fc00, 0xb400_0140, 0xd280_0040, 0x1400_000e, 0x9e66_0200, 0xd340_f800, 0xb400_0060, 0xd280_0060, 0x1400_0009, 0xd280_0080, 0x1400_0007, 0x9e66_0200, 0xd340_cc00, 0xb400_0060, 0xd280_0000, 0x1400_0002, 0xd280_0020, 0xb400_0100, 0x9e67_0011, 0x9e66_0200, 0xd37f_fc00, 0xd360_7c00, 0x9e67_0010, 0x0eb1_1e10, 0x9e66_0200]),
    ];
    for &(form, register_names, expected) in GOLDEN_CASES {
        Form(
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
            MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
        )
        .check_words(register_names, expected);
    }
    for form in IeeeFloatArithmeticForm::ALL {
        let encoded = Form(
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
            MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
        )
        .check_roundtrip(&["x6", "x7", "x30", "x12"][4 - form.operand_count() - 1..]);
        if let MachineSizeKnowledge::ExactBytes(declared_byte_count) =
            target_aarch64::float_sizes::ieee_float_arithmetic_size(form)
        {
            assert_eq!(
                encoded.bytes().len(),
                usize::from(declared_byte_count),
                "{form:?}"
            );
        }
    }
    for form in FloatResultPolicyForm::ALL {
        let registers = if form.can_trap() {
            &["x3", "x4"][..]
        } else {
            &["x1", "x3", "x4"][..]
        };
        let encoded = Form(
            SelectedInstructionKind::FloatResultPolicy { form },
            MachineAlternativeFamily::FloatResultPolicy(form),
        )
        .check_roundtrip(registers);
        if form
            == (FloatResultPolicyForm {
                format: Binary64,
                policy: FloatResultPolicyKind::Trapping,
            })
        {
            assert_eq!(
                encoded.bytes(),
                little_endian_bytes(&[
                    0x9e67_0070,
                    0x9e66_0204,
                    0xd374_f884,
                    0xf11f_fc9f,
                    0x5400_0041,
                    0xd420_0000,
                    0x9e66_0204
                ])
            );
        }
        if let MachineSizeKnowledge::ExactBytes(declared_byte_count) =
            target_aarch64::float_sizes::float_result_policy_size(form)
        {
            assert_eq!(
                encoded.bytes().len(),
                usize::from(declared_byte_count),
                "{form:?}"
            );
        }
    }
    for (transfer_form, register_names, expected) in [
        (form!(Float32ToBits), &["d3", "x4"], 0x1e26_0064_u32),
        (form!(Float64ToBits), &["d3", "x4"], 0x9e66_0064),
        (form!(BitsToFloat32), &["x3", "d4"], 0x1e27_0064),
        (form!(BitsToFloat64), &["x3", "d4"], 0x9e67_0064),
    ] {
        transfer_form.check_bits(register_names, &[expected]);
    }
}

#[test]
fn byte_sequences_and_encoded_scalar_match_golden_bytes_and_reject_mutations() {
    let register_model = physical_register_model();
    form!(ZeroBytes).check_bits(
        &["x0", "x1", "x2"],
        &[
            0xd280_0402,
            0xeb01_005f,
            0x5400_0128,
            0x8b00_0042,
            0xa93e_7c5f,
            0xa93f_7c5f,
            0xcb00_0042,
            0xb100_8042,
            0x5400_0062,
            0xeb01_005f,
            0x54ff_ff29,
            0xd100_4042,
            0xeb01_005f,
            0x5400_00a8,
            0x8b00_0042,
            0xa93f_7c5f,
            0xcb00_0042,
            0x9100_4042,
            0xd100_2042,
            0xeb01_005f,
            0x5400_0088,
            0xd100_2042,
            0xf822_681f,
            0x9100_4042,
            0xd100_2042,
            0xeb01_005f,
            0x5400_00a0,
            0x3822_681f,
            0x9100_0442,
            0xeb01_005f,
            0x54ff_ffa1,
        ],
    );

    let copy_registers = &["x0", "x1", "x2", "x3", "x4"];
    let aliased_copy_registers = &["x0", "x1", "x2", "x0", "x4"];
    form!(CopyBytes).check_roundtrip(copy_registers);
    assert!(form!(CopyBytes).encode(aliased_copy_registers).is_err());

    let vector_copy = form!(VectorCopyBytes).check_roundtrip(copy_registers);
    assert_eq!(vector_copy.bytes().len(), 176);
    assert!(
        form!(VectorCopyBytes)
            .encode(aliased_copy_registers)
            .is_err()
    );

    form!(CompareByteSequences).check_roundtrip(&["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]);

    for scan_predicate in ByteSequencePredicate::ALL {
        Form(
            SelectedInstructionKind::ScanByteSequence {
                predicate: scan_predicate,
            },
            MachineAlternativeFamily::ScanByteSequence,
        )
        .check_roundtrip(copy_registers);
    }

    let codec_operands: [RegisterViewId; 6] =
        register_view_ids(register_model, &["x0", "x1", "x2", "x3", "x4", "x5"])
            .try_into()
            .unwrap();
    encoded_scalar_plan::harness::rejects_every_single_bit_mutation(
        codec_operands,
        |instruction_kind, alternative, operands| {
            encode_aarch64_selected_form(register_model, instruction_kind, alternative, operands)
                .map(|encoding| encoding.bytes)
        },
        |instruction_kind, alternative, operands, bytes| {
            validate_aarch64_selected_form_encoding(
                register_model,
                instruction_kind,
                alternative,
                operands,
                bytes,
            )
            .is_err()
        },
    );
}

#[test]
fn control_memory_frame_and_hosted_forms_match_golden_bytes_and_reject_mutations() {
    let register_model = physical_register_model();
    let jump_key = machine_alternative_key(MachineAlternativeFamily::Jump);
    let jump = encode_aarch64_selected_jump_form(register_model, jump_key, -16).unwrap();
    assert_eq!(jump.bytes(), 0x17ff_fffc_u32.to_le_bytes());
    reject_every_bit_flip(jump.bytes(), "jump", |mutated_bytes| {
        validate_aarch64_selected_jump_form(register_model, jump_key, -16, mutated_bytes).is_err()
    });
    assert_eq!(
        encode_aarch64_selected_jump_form(register_model, jump_key, 2),
        Err(Aarch64SelectedFormEncodingError::BranchDisplacementMisaligned)
    );

    use Aarch64ConditionalBranchForm::{CanonicalWordV1 as Canonical, WidenedPairV1 as Widened};
    use MachineAlternativeFamily as Family;
    for (family, branch_displacement, form, expected) in [
        (
            Family::ConditionalBranchNonZero,
            16,
            Canonical,
            &[0x5400_0081_u32][..],
        ),
        (
            Family::ConditionalBranchU64LessThan,
            -8,
            Canonical,
            &[0x54ff_ffc3][..],
        ),
        (
            Family::ConditionalBranchI64LessThan,
            12,
            Canonical,
            &[0x5400_006b][..],
        ),
        (
            Family::ConditionalBranchU64GreaterOrEqual,
            -8,
            Canonical,
            &[0x54ff_ffc2][..],
        ),
        (
            Family::ConditionalBranchI64GreaterOrEqual,
            12,
            Canonical,
            &[0x5400_006a][..],
        ),
        (
            Family::ConditionalBranchU64GreaterOrEqual,
            1 << 20,
            Widened,
            &[0x5400_0043, 0x1403_ffff][..],
        ),
        (
            Family::ConditionalBranchU64LessOrEqual,
            -8,
            Canonical,
            &[0x54ff_ffc9][..],
        ),
        (
            Family::ConditionalBranchU64GreaterThan,
            12,
            Canonical,
            &[0x5400_0068][..],
        ),
        (
            Family::ConditionalBranchU64LessOrEqual,
            1 << 20,
            Widened,
            &[0x5400_0048, 0x1403_ffff][..],
        ),
        (
            Family::ConditionalBranchU64GreaterThan,
            1 << 20,
            Widened,
            &[0x5400_0049, 0x1403_ffff][..],
        ),
        (
            Family::ConditionalBranchNonZero,
            1 << 20,
            Widened,
            &[0x5400_0040, 0x1403_ffff][..],
        ),
    ] {
        check_conditional_branch(family, form, branch_displacement, expected);
    }

    let source_x5 = register_view_id(register_model, "x5");
    let branch_if_nonzero = encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
        register_model,
        source_x5,
        20,
    )
    .unwrap();
    assert_eq!(branch_if_nonzero.bytes(), 0xb500_00a5_u32.to_le_bytes());
    reject_every_bit_flip(branch_if_nonzero.bytes(), "cbnz", |mutated_bytes| {
        validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
            register_model,
            source_x5,
            20,
            mutated_bytes,
        )
        .is_err()
    });

    let load_footprint =
        |encoding: ValidatedAarch64SelectedFormEncoding| isa_conformance::narrow_load::Footprint {
            bytes: encoding.bytes().to_vec(),
            register_reads: encoding.footprint().register_reads.clone(),
            register_writes: encoding.footprint().register_writes.clone(),
            memory: encoding.footprint().encoded.memory,
            stack: encoding.footprint().encoded.stack,
            trap: encoding.footprint().encoded.trap,
            flags_untouched: !encoding.footprint().writes_nzcv,
        };
    isa_conformance::narrow_load::conformance(
        register_model,
        &isa_conformance::narrow_load::Roster {
            bases: &["x0", "x1", "x15", "x28"],
            destination: "x2",
            offsets: |access_width| {
                vec![0, u32::from(access_width), 4095 * u32::from(access_width)]
            },
        },
        &isa_conformance::narrow_load::Exact {
            operands: ["x1", "x2"],
            expected: [(1, &[0x22, 0, 0x40, 0x39]), (2, &[0x22, 0, 0x40, 0x79])],
            signed_opcode: (2, [0x80, 0x80]),
            invalid_views: &["sp", "w1", "d0"],
            invalid_offsets: &[(2, 1), (2, 8192), (1, 4096)],
        },
        |instruction_kind, alternative, operands, byte_displacement| {
            encode_aarch64_selected_memory_form(
                register_model,
                instruction_kind,
                alternative,
                operands,
                byte_displacement,
            )
            .map(load_footprint)
        },
        |instruction_kind, alternative, operands, byte_displacement, encoded_bytes| {
            validate_aarch64_selected_memory_form(
                register_model,
                instruction_kind,
                alternative,
                operands,
                byte_displacement,
                encoded_bytes,
            )
            .map(load_footprint)
        },
    );
    assert_eq!(
        form!(Load32 { byte_offset: 4 })
            .encode_mem(&["x1", "x2"], 4)
            .unwrap()
            .bytes(),
        &[0x22, 0x04, 0x40, 0xb9]
    );
    assert_eq!(
        form!(Load8Indexed)
            .encode_mem(&["x1", "x2", "x3"], 0)
            .unwrap()
            .bytes(),
        0x3862_6823_u32.to_le_bytes()
    );
    let packed_load_form = Form(
        SelectedInstructionKind::LoadPacked {
            byte_offset: 2,
            width: PackedByteWidth::Three,
        },
        Family::LoadPacked3,
    );
    let packed_load = packed_load_form.encode_mem(&["x1", "x2", "x3"], 2).unwrap();
    let packed_load_operands = register_view_ids(register_model, &["x1", "x2", "x3"]);
    reject_every_bit_flip(packed_load.bytes(), "packed", |mutated_bytes| {
        validate_aarch64_selected_memory_form(
            register_model,
            packed_load_form.0,
            machine_alternative_key(packed_load_form.1),
            &packed_load_operands,
            2,
            mutated_bytes,
        )
        .is_err()
    });
    assert_eq!(
        form!(Store {
            byte_offset: 16,
            byte_size: 8,
        })
        .encode_mem(&["x1", "x2"], 16)
        .unwrap()
        .bytes(),
        0xf900_0822_u32.to_le_bytes()
    );
    form!(Store64 {
        slot: structural_frame_slot(),
        byte_offset: 8,
    })
    .check_frame_bits(&["x9", "x10"], 64, 32, None);

    let boundary_slot = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let save_kind = SelectedInstructionKind::SaveFloatingControl {
        slot: boundary_slot,
    };
    let save_key = machine_alternative_key(Family::SaveFloatingControl);
    let save_floating_control =
        encode_aarch64_selected_floating_control_form(register_model, save_kind, save_key, &[], 16)
            .unwrap();
    reject_every_bit_flip(save_floating_control.bytes(), "fpcr", |mutated_bytes| {
        validate_aarch64_selected_memory_form(
            register_model,
            save_kind,
            save_key,
            &[],
            16,
            mutated_bytes,
        )
        .is_err()
    });

    let hosted_operands = register_view_ids(register_model, &["x1"]);
    let exit_key = machine_alternative_key(Family::HostedExitProcessI32);
    let write_kind = SelectedInstructionKind::HostedWriteByteI32 {
        slot: boundary_slot,
    };
    let write_key = machine_alternative_key(Family::HostedWriteByteI32);
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let hosted_exit = hosted_exit_process::encode_aarch64_selected_hosted_exit_process_form(
            target,
            register_model,
            SelectedInstructionKind::HostedExitProcessI32,
            exit_key,
            &hosted_operands,
        )
        .unwrap();
        reject_every_bit_flip(hosted_exit.bytes(), "hosted_exit", |mutated_bytes| {
            hosted_exit_process::validate_aarch64_selected_hosted_exit_process_form(
                target,
                register_model,
                SelectedInstructionKind::HostedExitProcessI32,
                exit_key,
                &hosted_operands,
                mutated_bytes,
            )
            .is_err()
        });
        let hosted_write = encode_aarch64_selected_hosted_write_byte_form(
            target,
            register_model,
            write_kind,
            write_key,
            &hosted_operands,
            16,
        )
        .unwrap();
        reject_every_bit_flip(hosted_write.bytes(), "hosted_write", |mutated_bytes| {
            validate_aarch64_selected_hosted_write_byte_form(
                target,
                register_model,
                write_kind,
                write_key,
                &hosted_operands,
                16,
                mutated_bytes,
            )
            .is_err()
        });
    }
}

#[test]
fn call_templates_and_callback_fields_cover_linux_macos_and_windows_arm64() {
    let register_model = physical_register_model();
    let constraints = crate::validate_aarch64_register_constraint_catalog(
        crate::aarch64_register_constraint_catalog(register_model),
        register_model,
    )
    .unwrap();
    let target_machine = MachineId::new(7).unwrap();
    let kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(target_machine),
    };
    let call_key = machine_alternative_key(MachineAlternativeFamily::CallScalar);
    assert!(
        crate::AARCH64_REQUIRED_REGISTER_CONSTRAINTS
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    );
    for target in [
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let catalog = crate::aarch64_machine_effect_catalog(target, &constraints).unwrap();
        let operands = register_view_ids(register_model, &["x0", "x1", "x0"]);
        let call_effect = &catalog
            .declarations
            .iter()
            .find(|declaration| {
                declaration.semantic == selected_instructions::MachineSemanticKind::CallScalar
                    && declaration.alternatives[0]
                        .encoded
                        .external_operand_reads
                        .len()
                        == 2
            })
            .unwrap()
            .alternatives[0]
            .encoded;
        let call_template = encode_aarch64_selected_scalar_call_template(
            target,
            register_model,
            kind,
            call_key,
            &operands,
            call_effect,
        )
        .unwrap();
        assert_eq!(call_template.bytes(), &crate::ORDINARY_DIRECT_CALL_BYTES);
        assert_eq!(
            call_template.fixup(),
            scalar_call::canonical_fixup(target_machine)
        );
        assert!(
            validate_aarch64_selected_scalar_call_template(
                target,
                register_model,
                kind,
                call_key,
                &operands,
                call_effect,
                &[0, 0, 0, 0],
                call_template.fixup()
            )
            .is_err()
        );
        assert_eq!(
            call_template.effects().control,
            MachineEncodedControlEffect::DirectRelativeCallV1
        );
        assert_eq!(
            call_template.effects().memory,
            MachineEncodedMemoryEffect::NoneV1
        );

        for arguments in [
            [
                "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x0",
            ],
            [
                "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "q0", "q1", "x0",
            ],
        ] {
            let views = register_view_ids(register_model, &arguments);
            let template = catalog
                .declarations
                .iter()
                .filter(|declaration| {
                    declaration.semantic == selected_instructions::MachineSemanticKind::CallScalar
                })
                .flat_map(|declaration| declaration.alternatives.iter())
                .map(|alternative| &alternative.encoded)
                .filter(|effect| effect.external_operand_reads.len() == arguments.len() - 1)
                .find_map(|effect| {
                    encode_aarch64_selected_scalar_call_template(
                        target,
                        register_model,
                        kind,
                        call_key,
                        &views,
                        effect,
                    )
                    .ok()
                })
                .expect("register arguments have a matching direct call effect");
            assert_eq!(template.bytes(), &crate::ORDINARY_DIRECT_CALL_BYTES);
            assert_eq!(
                template.effects().memory,
                MachineEncodedMemoryEffect::NoneV1
            );
        }
    }

    use calling_conventions::{MachineRegister, PrivateCallbackPlacements};
    use layout_plans::LayoutPlacementReport::{At, Bits};
    let field = Aarch64CallbackMaterializationDestination::RecordField {
        root_register: MachineRegister::Aarch64X(0),
        placements: PrivateCallbackPlacements::new(&[Bits {
            container: 4,
            container_width: 32,
            destination_lsb: 5,
            source_lsb: 17,
            width: 10,
        }]),
    };
    assert_eq!(
        normalized_foreign_call::callback_group_bytes(&field).unwrap(),
        [
            0x10, 0x00, 0x00, 0x90, 0x10, 0x02, 0x00, 0x91, 0x11, 0x04, 0x40, 0xb9, 0x0f, 0x6a,
            0x51, 0xd3, 0xf1, 0x25, 0x7b, 0xb3, 0x11, 0x04, 0x00, 0xb9
        ]
    );
    for root in [
        MachineRegister::Aarch64X(0),
        MachineRegister::Aarch64X(15),
        MachineRegister::Aarch64X(30),
        MachineRegister::X86Rdi,
    ] {
        for placements in [
            vec![],
            vec![At { offset: 0 }],
            vec![At { offset: 4096 }],
            vec![Bits {
                container: 8,
                container_width: 64,
                destination_lsb: 1,
                source_lsb: 3,
                width: 4,
            }],
        ] {
            let destination = Aarch64CallbackMaterializationDestination::RecordField {
                root_register: root,
                placements: PrivateCallbackPlacements::new(&placements),
            };
            let actual = normalized_foreign_call::callback_group_bytes(&destination)
                .map(|callback_bytes| u16::try_from(callback_bytes.len()).unwrap());
            assert_eq!(
                target_aarch64::callback_geometry::callback_field_bytes(root, &placements),
                actual
            );
        }
    }
}

// Pair a selected kind with the same-named family. The expected words
// and physical register names are independent of the encoder's tables.
macro_rules! golden_words {
    ($( $kind:ident $({ $($fields:tt)* })? [$($register:literal),*] => $words:expr; )+) => {
        &[$((
            SelectedInstructionKind::$kind $({ $($fields)* })?,
            MachineAlternativeFamily::$kind,
            &[$($register),*],
            &$words,
        ),)+]
    };
}

#[test]
fn u8x16_byte_compare_bit_and_movemask_neon_words_match_golden() {
    for &(form, word) in &[
        (form!(PackedCmpEqU8x16), 0x6e21_8c00u32),
        (form!(PackedCmpGtI8x16), 0x4e21_3400),
        (form!(PackedBitAndU8x16), 0x4e21_1c00),
        (form!(PackedSubU8x16), 0x6e21_8400),
        (form!(PackedMinU8x16), 0x6e21_6c00),
        (form!(PackedMaxU8x16), 0x6e21_6400),
        (form!(PackedCmpEqU32x4), 0x6ea1_8c00),
        (form!(PackedCmpGtI32x4), 0x4ea1_3400),
        (form!(PackedDivF32x4), 0x6e21_fc00),
        (form!(PackedAddF64x2), 0x4e61_d400),
        (form!(PackedSubF64x2), 0x4ee1_d400),
        (form!(PackedMulF64x2), 0x6e61_dc00),
        (form!(PackedDivF64x2), 0x6e61_fc00),
        (form!(PackedMinF32x4), 0x4ea1_c400),
        (form!(PackedMaxF32x4), 0x4e21_c400),
        (form!(PackedMinF64x2), 0x4ee1_c400),
        (form!(PackedMaxF64x2), 0x4e61_c400),
        (form!(PackedCmpEqF32x4), 0x4e21_e400),
        (form!(PackedCmpLtF32x4), 0x6ea0_e420),
        (form!(PackedCmpLeF32x4), 0x6e20_e420),
        (form!(PackedCmpEqF64x2), 0x4e61_e400),
        (form!(PackedCmpLtF64x2), 0x6ee0_e420),
        (form!(PackedCmpLeF64x2), 0x6e60_e420),
        (form!(PackedMulHighRoundScaleI16x8), 0x6e61_b400),
        (form!(PackedAddU64x2), 0x4ee1_8400),
        (form!(PackedSubU64x2), 0x6ee1_8400),
        (form!(PackedMaxI16x8), 0x4e61_6400),
        (form!(PackedCmpEqI16x8), 0x6e61_8c00),
        (form!(PackedSaturatingAddU8x16), 0x6e21_0c00),
        (form!(PackedSaturatingSubU8x16), 0x6e21_2c00),
        (form!(PackedSaturatingAddI8x16), 0x4e21_0c00),
        (form!(PackedSaturatingSubI8x16), 0x4e21_2c00),
        (form!(PackedSaturatingAddI16x8), 0x4e61_0c00),
        (form!(PackedSaturatingSubI16x8), 0x4e61_2c00),
        (form!(PackedSaturatingAddU16x8), 0x6e61_0c00),
        (form!(PackedSaturatingSubU16x8), 0x6e61_2c00),
        (form!(PackedMinI8x16), 0x4e21_6c00),
        (form!(PackedMaxI8x16), 0x4e21_6400),
        (form!(PackedMinU16x8), 0x6e61_6c00),
        (form!(PackedMaxU16x8), 0x6e61_6400),
        (form!(PackedMinI32x4), 0x4ea1_6c00),
        (form!(PackedMaxI32x4), 0x4ea1_6400),
        (form!(PackedMinU32x4), 0x6ea1_6c00),
        (form!(PackedMaxU32x4), 0x6ea1_6400),
        (form!(PackedAvgU8x16), 0x6e21_1400),
        (form!(PackedAvgU16x8), 0x6e61_1400),
        (form!(PackedCmpEqU64x2), 0x6ee1_8c00),
        (form!(PackedCmpGtI64x2), 0x4ee1_3400),
    ] {
        form.check_words(
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, word, 0x3d80_0040],
        );
    }
    for &(form, word) in &[
        (form!(PackedCmpEqU8x16Reg), 0x6e22_8c20u32),
        (form!(PackedCmpGtI8x16Reg), 0x4e22_3420),
        (form!(PackedAddI16x8Reg), 0x4e62_8420),
        (form!(PackedSubI16x8Reg), 0x6e62_8420),
        (form!(PackedMulI16x8Reg), 0x4e62_9c20),
        (form!(PackedAddU8x16Reg), 0x4e22_8420),
        (form!(PackedBitXorU64x2Reg), 0x6e22_1c20),
        (form!(PackedBitOrU8x16Reg), 0x4ea2_1c20),
        (form!(PackedBitAndU8x16Reg), 0x4e22_1c20),
        (form!(PackedSubU8x16Reg), 0x6e22_8420),
        (form!(PackedMinU8x16Reg), 0x6e22_6c20),
        (form!(PackedMaxU8x16Reg), 0x6e22_6420),
        (form!(PackedCmpEqU32x4Reg), 0x6ea2_8c20),
        (form!(PackedCmpGtI32x4Reg), 0x4ea2_3420),
        (form!(PackedMinF32x4Reg), 0x4ea2_c420),
        (form!(PackedMaxF32x4Reg), 0x4e22_c420),
        (form!(PackedMinF64x2Reg), 0x4ee2_c420),
        (form!(PackedMaxF64x2Reg), 0x4e62_c420),
        (form!(PackedDivF32x4Reg), 0x6e22_fc20),
        (form!(PackedAddF64x2Reg), 0x4e62_d420),
        (form!(PackedSubF64x2Reg), 0x4ee2_d420),
        (form!(PackedMulF64x2Reg), 0x6e62_dc20),
        (form!(PackedDivF64x2Reg), 0x6e62_fc20),
        (form!(PackedCmpEqF32x4Reg), 0x4e22_e420),
        (form!(PackedCmpLtF32x4Reg), 0x6ea1_e440),
        (form!(PackedCmpLeF32x4Reg), 0x6e21_e440),
        (form!(PackedCmpEqF64x2Reg), 0x4e62_e420),
        (form!(PackedCmpLtF64x2Reg), 0x6ee1_e440),
        (form!(PackedCmpLeF64x2Reg), 0x6e61_e440),
        (form!(PackedMulHighRoundScaleI16x8Reg), 0x6e62_b420),
        (form!(PackedAddU64x2Reg), 0x4ee2_8420),
        (form!(PackedSubU64x2Reg), 0x6ee2_8420),
        (form!(PackedMaxI16x8Reg), 0x4e62_6420),
        (form!(PackedCmpEqI16x8Reg), 0x6e62_8c20),
        (form!(PackedSaturatingAddU8x16Reg), 0x6e22_0c20),
        (form!(PackedSaturatingSubU8x16Reg), 0x6e22_2c20),
        (form!(PackedSaturatingAddI8x16Reg), 0x4e22_0c20),
        (form!(PackedSaturatingSubI8x16Reg), 0x4e22_2c20),
        (form!(PackedSaturatingAddI16x8Reg), 0x4e62_0c20),
        (form!(PackedSaturatingSubI16x8Reg), 0x4e62_2c20),
        (form!(PackedSaturatingAddU16x8Reg), 0x6e62_0c20),
        (form!(PackedSaturatingSubU16x8Reg), 0x6e62_2c20),
        (form!(PackedMinI8x16Reg), 0x4e22_6c20),
        (form!(PackedMaxI8x16Reg), 0x4e22_6420),
        (form!(PackedMinU16x8Reg), 0x6e62_6c20),
        (form!(PackedMaxU16x8Reg), 0x6e62_6420),
        (form!(PackedMinI32x4Reg), 0x4ea2_6c20),
        (form!(PackedMaxI32x4Reg), 0x4ea2_6420),
        (form!(PackedMinU32x4Reg), 0x6ea2_6c20),
        (form!(PackedMaxU32x4Reg), 0x6ea2_6420),
        (form!(PackedAvgU8x16Reg), 0x6e22_1420),
        (form!(PackedAvgU16x8Reg), 0x6e62_1420),
        (form!(PackedCmpEqU64x2Reg), 0x6ee2_8c20),
        (form!(PackedCmpGtI64x2Reg), 0x4ee2_3420),
        (form!(PackedWidenMulHighU8x16ToU16x8Reg), 0x6e22_c020),
        (form!(PackedWidenMulHighI16x8ToI32x4Reg), 0x4e62_c020),
        (form!(PackedWidenMulI16x4ToI32x4Reg), 0x0e62_c020),
    ] {
        form.check_words(&["q1", "q2", "q0"], &[word]);
    }
    for &(form, word) in &[
        (form!(PackedSqrtF32x4), 0x6ea1_f800u32),
        (form!(PackedSqrtF64x2), 0x6ee1_f800),
        (form!(PackedNegF32x4), 0x6ea0_f800),
        (form!(PackedConvertI32x4ToF32x4), 0x4e21_d800),
        (form!(PackedConvertF32x4ToI32x4Saturating), 0x4ea1_b800),
        (form!(PackedShiftLeftI16x8 { count: 7 }), 0x4f17_5400),
        (
            form!(PackedShiftRightLogicalI16x8 { count: 15 }),
            0x6f11_0400,
        ),
        (form!(PackedShiftLeftU64x2 { count: 40 }), 0x4f68_5400),
        (
            form!(PackedShiftRightLogicalU64x2 { count: 63 }),
            0x6f41_0400,
        ),
    ] {
        form.check_words(&["x0", "x1"], &[0x3dc0_0000, word, 0x3d80_0020]);
    }
    for &(form, word) in &[
        (form!(PackedSqrtF32x4Reg), 0x6ea1_f820u32),
        (form!(PackedNegF32x4Reg), 0x6ea0_f820),
        (form!(PackedNarrowI32x4ToI16x4WrappingReg), 0x0e61_2820),
        (form!(PackedNarrowI32x4ToI16x4SaturatingReg), 0x0e61_4820),
        (form!(PackedNarrowI16x8ToU8x8SaturatingReg), 0x2e21_2820),
        (form!(PackedWidenHighU8x16ToI16x8Reg), 0x6f08_a420),
        (form!(PackedSqrtF64x2Reg), 0x6ee1_f820),
        (form!(PackedConvertI32x4ToF32x4Reg), 0x4e21_d820),
        (form!(PackedConvertF32x4ToI32x4SaturatingReg), 0x4ea1_b820),
        (form!(PackedShiftLeftI16x8Reg { count: 7 }), 0x4f17_5420),
        (
            form!(PackedShiftRightLogicalI16x8Reg { count: 15 }),
            0x6f11_0420,
        ),
        (form!(PackedShiftLeftU64x2Reg { count: 40 }), 0x4f68_5420),
        (
            form!(PackedShiftRightLogicalU64x2Reg { count: 63 }),
            0x6f41_0420,
        ),
        (form!(PackedShuffleU32x4Reg { control: 0x55 }), 0x4e0c_0420),
        (form!(PackedShuffleU32x4Reg { control: 0xe4 }), 0x4ea1_1c20),
        (form!(PackedShuffleU32x4Reg { control: 0xb1 }), 0x4ea0_0820),
        (form!(PackedShuffleU32x4Reg { control: 0x4e }), 0x6e01_4020),
    ] {
        form.check_words(&["q1", "q0"], &[word]);
    }
    let cases: &[(
        SelectedInstructionKind,
        MachineAlternativeFamily,
        &[&str],
        &[u32],
    )] = golden_words! {
        PackedMovemaskU8x16 ["x0", "x1", "x9"] => [
            0x3dc0_0000, 0x4f09_0400, 0xd280_4029, 0xf2a1_0089, 0xf2c4_0209, 0xf2f0_0809,
            0x4e08_0d21, 0x4e21_1c00, 0x4f00_0401, 0x4e21_bc00, 0x4e21_bc00, 0x4e21_bc00,
            0xbd00_0020,
        ];
        PackedTblU8x16RawReg ["q1", "q2", "q0"] => [0x4f04_e5ff, 0x4e3f_1c5f, 0x4e1f_0020];
        PackedMulHighI16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x0e61_c002, 0x4e61_c003, 0x4e43_5840, 0x3d80_0040];
        PackedMulHighI16x8Reg ["q1", "q2", "q0"] => [0x0e62_c03c, 0x4e62_c03d, 0x4e5d_5b80];
        PackedMulHighU16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x2e61_c002, 0x6e61_c003, 0x4e43_5840, 0x3d80_0040];
        PackedMulAddWordsToI32x4 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x0e61_c002, 0x4e61_c003, 0x4ea3_bc40, 0x3d80_0040];
        PackedMulAddBytesU8I8SatToI16x8 ["x0", "x1", "x2"] => [
            0x3dc0_0000, 0x3dc0_0021, 0x2f08_a402, 0x0f08_a423, 0x4e63_9c42, 0x6f08_a403,
            0x4f08_a420, 0x4e60_9c63, 0x4e43_1840, 0x4e43_5841, 0x4e61_0c00, 0x3d80_0040,
        ];
        PackedMulHighU16x8Reg ["q1", "q2", "q0"] => [0x2e62_c03c, 0x6e62_c03d, 0x4e5d_5b80];
        PackedMulAddWordsToI32x4Reg ["q1", "q2", "q0"] => [0x0e62_c03c, 0x4e62_c03d, 0x4ebd_bf80];
        PackedMulAddBytesU8I8SatToI16x8Reg ["q1", "q2", "q0"] => [
            0x2f08_a43c, 0x0f08_a45d, 0x4e7d_9f9c, 0x6f08_a43d, 0x4f08_a45e, 0x4e7e_9fbd,
            0x4e5d_1b9e, 0x4e5d_5b9d, 0x4e7d_0fc0,
        ];
        PackedBitSelectF32x4 ["x0", "x1", "x2", "x3"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x3dc0_0042, 0x6e62_1c20, 0x3d80_0060];
        PackedBitSelectF32x4Reg ["q0", "q1", "q2", "q0"] => [0x6e62_1c20];
        PackedBitSelectF32x4Reg ["q2", "q1", "q0", "q0"] => [0x6ea2_1c20];
        PackedBitSelectF32x4Reg ["q2", "q0", "q1", "q0"] => [0x6ee2_1c20];
        PackedBitSelectF32x4Reg ["q3", "q1", "q2", "q0"] => [0x4ea3_1c60, 0x6e62_1c20];
        PackedLoad32ZeroExtendIndexed ["x1", "x2", "q0"] => [0xbc62_7820];
        PackedStore32Indexed ["x1", "x2", "q0"] => [0xbc22_7820];
        PackedLoad64ZeroExtendIndexed { byte_offset: 0, scale: 1 } ["x1", "x2", "q0"] =>
            [0xfc62_6820];
        PackedLoad64ZeroExtendIndexed { byte_offset: 0, scale: 8 } ["x1", "x2", "q0"] =>
            [0xfc62_7820];
        PackedWidenMulAddHighU8x16ToU16x8Reg ["q1", "q2", "q0", "q0"] => [0x6e22_8020];
        PackedWidenMulAddHighI16x8ToI32x4Reg ["q1", "q2", "q0", "q0"] => [0x4e62_8020];
        PackedWidenMulAddI16x4ToI32x4Reg ["q1", "q2", "q0", "q0"] => [0x0e62_8020];
        PackedWidenMulAddI16x4ToI32x4Reg ["q1", "q2", "q3", "q0"] => [0x4ea3_1c60, 0x0e62_8020];
        PackedWidenMulAddI16x4ToI32x4Reg ["q1", "q2", "q3", "q1"] =>
            [0x4ea3_1c7f, 0x0e62_803f, 0x4ebf_1fe1];
        PackedStore64Indexed { byte_offset: 0, scale: 1 } ["x1", "x2", "q0"] => [0xfc22_6820];
        PackedStore64Indexed { byte_offset: 0, scale: 8 } ["x1", "x2", "q0"] => [0xfc22_7820];
        PackedLoad128Indexed { byte_offset: 0, scale: 1 } ["x1", "x2", "q0"] => [0x3ce2_6820];
        PackedLoad128Indexed { byte_offset: 0, scale: 16 } ["x1", "x2", "q0"] => [0x3ce2_7820];
        PackedStore128Indexed { byte_offset: 0, scale: 1 } ["x1", "x2", "q0"] => [0x3ca2_6820];
        PackedStore128Indexed { byte_offset: 0, scale: 16 } ["x1", "x2", "q0"] => [0x3ca2_7820];
        PackedShiftLeftBytesU8x16 { count: 4 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f00_e401, 0x6e00_6020, 0x3d80_0020];
        PackedShiftRightBytesU8x16 { count: 15 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f00_e401, 0x6e01_7800, 0x3d80_0020];
        PackedShiftLeftBytesU8x16Reg { count: 4 } ["q1", "q0"] => [0x6f00_e41f, 0x6e01_63e0];
        PackedShiftLeftBytesU8x16Reg { count: 0 } ["q1", "q0"] => [0x6f00_e41f, 0x6e1f_0020];
        PackedShiftRightBytesU8x16Reg { count: 15 } ["q1", "q0"] => [0x6f00_e41f, 0x6e1f_7820];
        PackedShuffleU32x4 { control: 0x00 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x4e04_0401, 0x3d80_0021];
        PackedShuffleU32x4Reg { control: 0x1b } ["q1", "q0"] => [0x4ea0_0820, 0x6e00_4000];
        PackedShuffleU32x4Reg { control: 0x72 } ["q1", "q0"] =>
            [0x6e04_4420, 0x6e0c_0420, 0x6e14_6420, 0x6e1c_2420];
    };
    check_golden_words(cases, false);
    assert!(
        form!(PackedShuffleU32x4Reg { control: 0x72 })
            .encode(&["q0", "q0"])
            .is_err()
    );
}

#[test]
fn u32x4_shift_and_bitwise_neon_words_match_golden() {
    let cases: &[(
        SelectedInstructionKind,
        MachineAlternativeFamily,
        &[&str],
        &[u32],
    )] = golden_words! {
        PackedShiftLeftU32x4 { count: 0 } ["x0", "x1"] => [0x3dc0_0000, 0xd503_201f, 0x3d80_0020];
        PackedShiftLeftU32x4 { count: 31 } ["x0", "x1"] => [0x3dc0_0000, 0x4f3f_5400, 0x3d80_0020];
        PackedShiftRightLogicalU32x4 { count: 0 } ["x0", "x1"] =>
            [0x3dc0_0000, 0xd503_201f, 0x3d80_0020];
        PackedShiftRightLogicalU32x4 { count: 31 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f21_0400, 0x3d80_0020];
        PackedBitAndU32x4 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e21_1c00, 0x3d80_0040];
        // vpandn_u32x4(mask, value) = !mask & value = bic v0.16b, v1.16b, v0.16b (Rn=1, Rm=0)
        PackedBitAndNotU32x4 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e60_1c20, 0x3d80_0040];
        PackedBitXorU32x4 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e21_1c00, 0x3d80_0040];
        PackedBitOrU32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ea1_1c00, 0x3d80_0040];
        PackedShiftLeftU32x4Reg { count: 0 } ["q1", "q0"] => [0x4ea1_1c20];
        PackedShiftLeftU32x4Reg { count: 31 } ["q1", "q0"] => [0x4f3f_5420];
        PackedShiftRightLogicalU32x4Reg { count: 0 } ["q1", "q0"] => [0x4ea1_1c20];
        PackedShiftRightLogicalU32x4Reg { count: 31 } ["q1", "q0"] => [0x6f21_0420];
        PackedBitAndU32x4Reg ["q1", "q2", "q0"] => [0x4e22_1c20];
        // XOR blend before and after, with the mask assigned to the destination.
        PackedBitXorU32x4Reg ["q1", "q2", "q3"] => [0x6e22_1c23];
        PackedBitAndU32x4Reg ["q3", "q0", "q3"] => [0x4e20_1c63];
        PackedBitXorU32x4Reg ["q2", "q3", "q0"] => [0x6e23_1c40];
        PackedBitSelectI16x8Reg ["q0", "q1", "q2", "q0"] => [0x6e62_1c20];
        // XOR with an all-ones vector, followed by AND.
        PackedBitXorU32x4Reg ["q1", "q4", "q3"] => [0x6e24_1c23];
        PackedBitAndU32x4Reg ["q2", "q3", "q0"] => [0x4e23_1c40];
        PackedBitAndNotI16x8Reg ["q1", "q2", "q0"] => [0x4e61_1c40];
        // bic v0.16b, v2.16b, v1.16b (Rn=q2=value, Rm=q1=mask)
        PackedBitAndNotU32x4Reg ["q1", "q2", "q0"] => [0x4e61_1c40];
        PackedBitXorU32x4Reg ["q1", "q2", "q0"] => [0x6e22_1c20];
        PackedBitOrU32x4Reg ["q1", "q2", "q0"] => [0x4ea2_1c20];
    };
    check_golden_words(cases, false);
    for (form, register_names) in [
        (form!(PackedShiftLeftU32x4 { count: 32 }), &["x0", "x1"][..]),
        (
            form!(PackedShiftRightLogicalU32x4 { count: 32 }),
            &["x0", "x1"],
        ),
        (form!(PackedShiftLeftU32x4Reg { count: 32 }), &["q1", "q0"]),
        (
            form!(PackedShiftRightLogicalU32x4Reg { count: 32 }),
            &["q1", "q0"],
        ),
    ] {
        assert!(form.encode(register_names).is_err(), "{:?}", form.0);
    }
}

#[test]
fn packed_memory_offsets_match_aarch64_scaled_and_unscaled_boundaries() {
    let operands = &["x3", "q1"];
    // LLVM's AArch64 assembler supplies the words for these five displacements.
    for (form, word) in [
        (form!(PackedLoad128 { byte_offset: 255 }), 0x3ccf_f061u32),
        (form!(PackedStore128 { byte_offset: 256 }), 0x3d80_4061),
        (form!(PackedLoad128 { byte_offset: 65520 }), 0x3dff_fc61),
        (form!(PackedStore64 { byte_offset: 32760 }), 0xfd3f_fc61),
        (
            form!(PackedLoad32ZeroExtend { byte_offset: 16380 }),
            0xbd7f_fc61,
        ),
    ] {
        form.check_words(operands, &[word]);
    }
    for (byte_offset, scale) in [(8, 1), (0, 2), (0, 4), (0, 16)] {
        for form in [
            form!(PackedStore64Indexed { byte_offset, scale }),
            form!(PackedLoad64ZeroExtendIndexed { byte_offset, scale }),
        ] {
            assert_eq!(
                form.encode(&["x1", "x2", "q0"]),
                Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            );
        }
    }
    for byte_offset in [257, 65536] {
        assert_eq!(
            form!(PackedLoad128 { byte_offset }).encode(operands),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
        );
    }
}

/// Replay the `orr vD.16b, vN.16b, vN.16b` moves of an encoded structure
/// transpose on symbolic register contents and return the final register file
/// plus the trailing structure load/store word.
fn replay_vector_moves(bytes: &[u8]) -> ([u32; 32], u32) {
    let mut contents: [u32; 32] = std::array::from_fn(|register| register as u32);
    let words = words_of(bytes);
    let (structure_word, moves) = words.split_last().unwrap();
    for &word in moves {
        assert_eq!(
            word & 0xffe0_fc00,
            0x4ea0_1c00,
            "only vector moves precede st3/st4"
        );
        let destination = (word & 0x1f) as usize;
        let source = ((word >> 5) & 0x1f) as usize;
        assert_eq!(
            source,
            ((word >> 16) & 0x1f) as usize,
            "orr reads one source twice"
        );
        contents[destination] = contents[source];
    }
    (contents, *structure_word)
}

#[test]
fn structure_transposes_encode_direct_ld3_ld4_st3_st4_and_stage_safely() {
    // Consecutive registers: one `ld3`/`ld4`/`st3`/`st4` word, no moves.
    check_golden_words(
        golden_words! {
            PackedDeinterleave3U8x16MemToRegs ["x1", "q0", "q1", "q2"] => [0x4c40_4020];
            PackedDeinterleave4U8x16MemToRegs ["x2", "q4", "q5", "q6", "q7"] => [0x4c40_0044];
            PackedInterleave3U8x16RegsToMem ["x3", "q5", "q6", "q7"] => [0x4c00_4065];
            PackedInterleave4U8x16RegsToMem ["x0", "q0", "q1", "q2", "q3"] => [0x4c00_0000];
            PackedInterleave4U8x8RegsToMem ["x0", "q0", "q1", "q2", "q3"] => [0x0c00_0000];
        },
        true,
    );

    // `st4` from registers that form a cycle inside the staging window
    // `v28..v31` must break the cycle through the `v27` scratch, never
    // overwrite a plane before it is moved.
    let interleave4 = form!(PackedInterleave4U8x16RegsToMem);
    for register_names in [
        &["x0", "q29", "q30", "q31", "q28"][..],
        &["x0", "q31", "q28", "q29", "q30"],
        &["x0", "q30", "q31", "q28", "q29"],
        &["x0", "q1", "q0", "q3", "q2"],
        &["x0", "q28", "q0", "q31", "q29"],
    ] {
        let encoded = interleave4.encode(register_names).unwrap();
        let (contents, structure_word) = replay_vector_moves(encoded.bytes());
        assert_eq!(structure_word, 0x4c00_001c, "st4 {{v28-v31}}, [x0]");
        for (plane, register_name) in register_names[1..].iter().enumerate() {
            let original: u32 = register_name[1..].parse().unwrap();
            assert_eq!(
                contents[28 + plane],
                original,
                "plane {plane} of {register_names:?}"
            );
        }
    }

    // `ld3`/`ld4` outputs must be distinct and outside the `v28..v31` staging
    // window the non-consecutive form clobbers.
    for register_names in [
        &["x1", "q0", "q0", "q2"][..],
        &["x1", "q28", "q1", "q2"],
        &["x1", "q0", "q1", "q30"],
    ] {
        assert_eq!(
            form!(PackedDeinterleave3U8x16MemToRegs).encode(register_names),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "{register_names:?}"
        );
    }
    assert_eq!(
        interleave4.encode(&["x0", "q0", "q1", "q2"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        Form(
            interleave4.0,
            MachineAlternativeFamily::PackedInterleave3U8x16RegsToMem,
        )
        .encode(&["x0", "q0", "q1", "q2", "q3"]),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_to_gpr64_encodes_fmov_x_from_d_and_rejects_bad_operands() {
    check_vector_to_gpr(
        form!(PackedToGpr64),
        &[(["q1", "x0"], 0x9e66_0020), (["q3", "x5"], 0x9e66_0065)],
    );
}

#[test]
fn packed_f32_preserves_source_order_and_reads_fpcr() {
    let fpcr_units = &physical_register_model()
        .model()
        .view_named("fpcr")
        .unwrap()
        .units;
    // Apple Clang integrated assembler, op.4s v5, v3, v17.
    for (form, word) in [
        (form!(PackedAddF32x4Reg), 0x4e31_d465u32),
        (form!(PackedSubF32x4Reg), 0x4eb1_d465),
        (form!(PackedMulF32x4Reg), 0x6e31_dc65),
    ] {
        let encoded = form.check_bits(&["q3", "q17", "q5"], &[word]);
        assert_eq!(&encoded.footprint().encoded.implicit_unit_uses, fpcr_units);
    }
}

#[test]
fn packed_broadcast_gpr_encodes_dup_for_all_lane_widths_and_rejects_bad_inputs() {
    for (lane_bytes, half_width, register_names, word) in [
        (1u8, false, &["x0", "q0"][..], 0x4e01_0c00_u32),
        (1u8, false, &["x5", "q3"], 0x4e01_0ca3),
        (2u8, false, &["x0", "q0"], 0x4e02_0c00),
        (2u8, false, &["x19", "q15"], 0x4e02_0e6f),
        (4u8, false, &["x1", "q2"], 0x4e04_0c22),
        (8u8, false, &["x7", "q4"], 0x4e08_0ce4),
        (1u8, true, &["x0", "q0"], 0x0e01_0c00),
        (2u8, true, &["x1", "q2"], 0x0e02_0c22),
        (4u8, true, &["x7", "q4"], 0x0e04_0ce4),
    ] {
        form!(PackedBroadcastGpr {
            lane_bytes,
            half_width
        })
        .check_bits(register_names, &[word]);
    }

    for (lane_bytes, half_width) in [(0u8, false), (3, false), (16, false), (8, true)] {
        assert_eq!(
            form!(PackedBroadcastGpr {
                lane_bytes,
                half_width
            })
            .encode(&["x0", "q0"]),
            Err(Aarch64SelectedFormEncodingError::MalformedEncoding)
        );
    }
    let broadcast = form!(PackedBroadcastGpr {
        lane_bytes: 2,
        half_width: false
    });
    assert_eq!(
        broadcast.encode(&["q0", "x0"]),
        Err(Aarch64SelectedFormEncodingError::UnknownOrNonGpr64View(
            register_view_id(physical_register_model(), "q0")
        ))
    );
    assert_eq!(
        broadcast.encode(&["x0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_high_to_gpr64_encodes_umov_x_from_vd1_and_rejects_bad_operands() {
    check_vector_to_gpr(
        form!(PackedHighToGpr64),
        &[(["q0", "x1"], 0x4e18_3c01), (["q15", "x19"], 0x4e18_3df3)],
    );
}

#[test]
fn packed_movemask_u8x16_reg_encodes_neon_words_and_rejects_bad_operands() {
    let movemask = form!(PackedMovemaskU8x16Reg);
    movemask.check_words(
        &["q0", "x0"],
        &[
            0x4f09_041f, // sshr v31.16b, v0.16b, #7
            0xd280_4020, // movz x0, #0x0201
            0xf2a1_0080, // movk x0, #0x0804, lsl #16
            0xf2c4_0200, // movk x0, #0x2010, lsl #32
            0xf2f0_0800, // movk x0, #0x8040, lsl #48
            0x4e08_0c1e, // dup v30.2d, x0
            0x4e3e_1fff, // and v31.16b, v31.16b, v30.16b
            0x4e3f_bfff, // addp v31.16b, v31.16b, v31.16b
            0x4e3f_bfff, // addp v31.16b, v31.16b, v31.16b
            0x4e3f_bfff, // addp v31.16b, v31.16b, v31.16b
            0x0e02_3fe0, // umov w0, v31.h[0]
        ],
    );
    assert_eq!(
        movemask.encode(&["x0", "q1"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        movemask.encode(&["q0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_movemask_u32x4_and_u64x2_reg_encode_neon_words_and_reject_bad_operands() {
    let movemask32 = form!(PackedMovemaskU32x4Reg);
    let movemask64 = form!(PackedMovemaskU64x2Reg);
    movemask32.check_words(
        &["q0", "x0"],
        &[
            0x4f21_041f, // sshr v31.4s, v0.4s, #31
            0xd280_0020, // movz x0, #1
            0xf2c0_0040, // movk x0, #2, lsl #32
            0x4e08_1c1e, // ins v30.d[0], x0
            0xd280_0080, // movz x0, #4
            0xf2c0_0100, // movk x0, #8, lsl #32
            0x4e18_1c1e, // ins v30.d[1], x0
            0x4e3e_1fff, // and v31.16b, v31.16b, v30.16b
            0x4eb1_bbff, // addv s31, v31.4s
            0x0e04_3fe0, // umov w0, v31.s[0]
        ],
    );
    movemask64.check_words(
        &["q0", "x0"],
        &[
            0x4f41_041f, // sshr v31.2d, v0.2d, #63
            0xd280_0020, // movz x0, #1
            0x4e08_1c1e, // ins v30.d[0], x0
            0xd280_0040, // movz x0, #2
            0x4e18_1c1e, // ins v30.d[1], x0
            0x4e3e_1fff, // and v31.16b, v31.16b, v30.16b
            0x4eff_bfff, // addp v31.2d, v31.2d, v31.2d
            0x0e04_3fe0, // umov w0, v31.s[0]
        ],
    );
    assert_eq!(
        movemask32.encode(&["x0", "q1"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        movemask64.encode(&["q0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn float64_vector128_bridges_elide_same_index_and_encode_fmov_d() {
    let to_vec = form!(Float64ToVector128);
    let to_f64 = form!(Vector128ToFloat64);
    // Same-register-number bridges elide to 0 bytes; distinct indices emit `fmov d(dst), d(src)`.
    to_vec.check_words(&["d0", "q0"], &[]);
    to_f64.check_words(&["q0", "d0"], &[]);
    to_vec.check_words(&["d2", "q0"], &[0x1e60_4040]);
    to_f64.check_words(&["q2", "d0"], &[0x1e60_4040]);
    // Swapped operand classes must fail closed.
    assert_eq!(
        to_vec.encode(&["q0", "d0"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        to_f64.encode(&["d0", "q0"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn conditional_branch_zero_encodes_beq_canonical_and_widened_forms() {
    let family = MachineAlternativeFamily::ConditionalBranchZero;
    // Canonical: `b.eq +8` (cond=EQ=0x0, imm19=2 -> 0x5400_0040).
    check_conditional_branch(
        family,
        Aarch64ConditionalBranchForm::CanonicalWordV1,
        8,
        &[0x5400_0040],
    );
    // Negative: `b.ne +8` bytes must not validate as `ConditionalBranchZero`.
    assert!(
        validate_aarch64_selected_conditional_branch_form(
            physical_register_model(),
            machine_alternative_key(family),
            family,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            8,
            &little_endian_bytes(&[0x5400_0041]),
        )
        .is_err()
    );
    // Widened: `b.ne +8; b +12` (offset from word 1 at +4 to +16 is +12 -> imm26=3).
    check_conditional_branch(
        family,
        Aarch64ConditionalBranchForm::WidenedPairV1,
        16,
        &[0x5400_0041, 0x1400_0003],
    );
}

#[test]
fn materialize_scalar_float_immediate_encodes_movi_zero_and_fmov_imm8() {
    use semantic_vocabulary::IeeeFloatFormat;
    for (format, bits, register_name, expected_word) in [
        (IeeeFloatFormat::Binary64, 0u64, "d0", 0x2f00_e400_u32), // movi d0, #0
        (IeeeFloatFormat::Binary32, 0u64, "d31", 0x2f00_e41f_u32), // movi d31, #0
        (
            IeeeFloatFormat::Binary64,
            1.0_f64.to_bits(),
            "d0",
            0x1e6e_1000_u32,
        ), // fmov d0, #1.0
        (
            IeeeFloatFormat::Binary64,
            1.5_f64.to_bits(),
            "d1",
            0x1e6f_1001_u32,
        ), // fmov d1, #1.5
        (
            IeeeFloatFormat::Binary64,
            (-1.5_f64).to_bits(),
            "d1",
            0x1e7f_1001_u32,
        ), // fmov d1, #-1.5
        (
            IeeeFloatFormat::Binary64,
            0.125_f64.to_bits(),
            "d1",
            0x1e68_1001_u32,
        ), // fmov d1, #0.125
        (
            IeeeFloatFormat::Binary32,
            u64::from(1.5_f32.to_bits()),
            "d1",
            0x1e2f_1001_u32,
        ), // fmov s1, #1.5
    ] {
        form!(MaterializeScalarFloatImmediate { format, bits })
            .check_words(&[register_name], &[expected_word]);
    }
    // Negative: non-imm8 constant (-0.0625, exponent 2^-4) and -0.0 must fail closed.
    for (format, bits) in [
        (IeeeFloatFormat::Binary64, (-0.0625_f64).to_bits()),
        (IeeeFloatFormat::Binary64, (-0.0_f64).to_bits()),
        (IeeeFloatFormat::Binary32, u64::from((-0.0_f32).to_bits())),
    ] {
        assert_eq!(
            form!(MaterializeScalarFloatImmediate { format, bits }).encode(&["d0"]),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
    // Negative: GPR or VECTOR128 operand instead of FLOAT64 must fail closed.
    let valid_float = form!(MaterializeScalarFloatImmediate {
        format: IeeeFloatFormat::Binary64,
        bits: 1.5_f64.to_bits(),
    });
    for invalid_register in ["x0", "q0"] {
        assert_eq!(
            valid_float.encode(&[invalid_register]),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn scalar_float_compare_flags_encodes_single_fcmp_word_defining_nzcv() {
    use semantic_vocabulary::IeeeFloatFormat;
    let register_model = physical_register_model();
    let f64_form = form!(ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary64,
    });
    let f32_form = form!(ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary32,
    });

    // fcmp d0, d1: 0x1e60_2000 | (1 << 16) | (0 << 5) = 0x1e61_2000
    let encoded_f64 = f64_form.check_words(&["d0", "d1"], &[0x1e61_2000]);
    assert!(encoded_f64.footprint().writes_nzcv);
    assert!(encoded_f64.footprint().register_writes.is_empty());
    assert_eq!(
        encoded_f64.footprint().register_reads,
        register_view_ids(register_model, &["d0", "d1"])
    );
    assert_eq!(
        encoded_f64.footprint().encoded.implicit_unit_defs,
        register_model.model().view_named("nzcv").unwrap().units
    );

    // fcmp s0, s1: 0x1e20_2000 | (1 << 16) | (0 << 5) = 0x1e21_2000
    f32_form.check_words(&["d0", "d1"], &[0x1e21_2000]);

    // Negative: wrong operand count or non-FLOAT64 operand must fail closed.
    assert_eq!(
        f64_form.encode(&["d0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    for invalid in [["x0", "d1"], ["q0", "d1"]] {
        assert_eq!(
            f64_form.encode(&invalid),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn branch_if_zero_and_nonzero_encode_canonical_cbz_cbnz_and_widened_pairs() {
    let register_model = physical_register_model();
    let source_register = register_view_id(register_model, "x5");
    for (family, canonical_word, skip_word) in [
        (
            MachineAlternativeFamily::BranchIfZeroI64,
            0xb400_0085u32,
            0xb500_0045u32,
        ),
        (
            MachineAlternativeFamily::BranchIfNonZeroI64,
            0xb500_0085u32,
            0xb400_0045u32,
        ),
    ] {
        let canonical = check_zero_branch(
            family,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            source_register,
            16,
            &[canonical_word],
        );
        assert_eq!(canonical.footprint().register_reads, vec![source_register]);
        assert_eq!(
            canonical.footprint().encoded.external_operand_reads,
            vec![0]
        );
        assert!(!canonical.footprint().writes_nzcv);

        // Widened pair for disp = +24 from instruction (second word at +4 jumps +20 = +5 words).
        check_zero_branch(
            family,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            source_register,
            24,
            &[skip_word, 0x1400_0005],
        );
    }
}

#[test]
fn select_i64_encodes_single_csel_word_reading_nzcv_for_all_conditions() {
    use selected_instructions::{SelectArmTransform, SelectI64Condition};
    let register_model = physical_register_model();
    let expected_reads = register_view_ids(register_model, &["x1", "x2"]);
    let expected_writes = register_view_ids(register_model, &["x0"]);
    let nzcv = &register_model.model().view_named("nzcv").unwrap().units;
    let operands = &["x1", "x2", "x0"];

    // csel x0, x1, x2, <cond>: 0x9a82_0020 | (cond << 12)
    for (condition, expected_word) in [
        (SelectI64Condition::Equal, 0x9a82_0020u32),
        (SelectI64Condition::NotEqual, 0x9a82_1020),
        (SelectI64Condition::U64LessThan, 0x9a82_3020),
        (SelectI64Condition::I64LessThan, 0x9a82_b020),
        (SelectI64Condition::U64GreaterOrEqual, 0x9a82_2020),
        (SelectI64Condition::I64GreaterOrEqual, 0x9a82_a020),
        (SelectI64Condition::U64LessOrEqual, 0x9a82_9020),
        (SelectI64Condition::I64LessOrEqual, 0x9a82_d020),
        (SelectI64Condition::U64GreaterThan, 0x9a82_8020),
        (SelectI64Condition::I64GreaterThan, 0x9a82_c020),
    ] {
        for (transform, bits) in [
            (SelectArmTransform::Increment, 0x400),
            (SelectArmTransform::Invert, 0x4000_0000),
            (SelectArmTransform::Negate, 0x4000_0400),
        ] {
            let transformed = Form(
                SelectedInstructionKind::SelectTransformedI64 {
                    condition,
                    transform,
                },
                MachineAlternativeFamily::SelectI64,
            );
            let encoded = transformed.check_words(operands, &[expected_word | bits]);
            assert_eq!(encoded.footprint().register_reads, expected_reads);
            assert_eq!(encoded.footprint().register_writes, expected_writes);
            assert_eq!(&encoded.footprint().encoded.implicit_unit_uses, nzcv);
            assert!(!encoded.footprint().writes_nzcv);
            assert!(
                transformed
                    .validate(operands, &little_endian_bytes(&[expected_word]))
                    .is_err()
            );
        }
        let select = form!(SelectI64 { condition });
        let encoded = select.check_bits(operands, &[expected_word]);
        assert!(!encoded.footprint().writes_nzcv);
        assert_eq!(&encoded.footprint().encoded.implicit_unit_uses, nzcv);
        assert_eq!(encoded.footprint().register_reads, expected_reads);
        assert_eq!(encoded.footprint().register_writes, expected_writes);
    }
}

#[test]
fn copy_float64_elides_same_register_and_encodes_fmov_between_d_registers() {
    let copy_float = form!(CopyFloat64);
    // Same register (`d8 -> d8`) elides to 0 bytes; distinct (`d8 -> d9`) emits `fmov d9, d8`.
    copy_float.check_words(&["d8", "d8"], &[]);
    copy_float.check_words(&["d8", "d9"], &[0x1e60_4109]);
    // Negative: non-FLOAT64 operand must fail closed.
    assert_eq!(
        copy_float.encode(&["q8", "d9"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn materialize_i64_uses_minimal_movz_and_movn_sequences() {
    let evaluate_materialization = |bytes: &[u8]| -> u64 {
        assert!(!bytes.is_empty());
        let mut value = 0_u64;
        for word in words_of(bytes) {
            assert_eq!(word & 0x1f, 5, "unexpected destination register");
            let opcode = word & 0xff80_0000;
            let shift = ((word >> 21) & 3) * 16;
            let immediate = u64::from((word >> 5) & 0xffff);
            match opcode {
                0xd280_0000 => value = immediate << shift,
                0x9280_0000 => value = !(immediate << shift),
                0xf280_0000 => {
                    value = (value & !(0xffff_u64 << shift)) | (immediate << shift);
                }
                _ => panic!("unexpected opcode {word:#010x}"),
            }
        }
        value
    };

    for (expected, expected_word_count) in [
        (0_u64, 1_usize),
        (0xbfb0_0000_0000_0000_u64, 1), // -0.0625 f64 bits: single shifted movz
        (0x3f90_0000_0000_0000_u64, 1), // +0.015625 f64 bits: single shifted movz
        (0x0000_0001_0000_0000_u64, 1), // 1 << 32: single shifted movz
        (u64::MAX, 1),                  // -1: single movn x5, #0
        ((-42_i64) as u64, 1),          // -42: single movn x5, #41
        (0xffff_fffe_ffff_ffff_u64, 1), // single shifted movn
        (0xffff_1234_ffff_5678_u64, 2), // movn + 1 movk
        (0x1234_0000_5678_0000_u64, 2), // shifted movz + 1 movk
        (0x1234_0000_5678_9abc_u64, 3), // movz + 2 movk
        (0x0123_4567_89ab_cdef_u64, 4), // full 4-chunk constant
    ] {
        let encoded = form!(MaterializeI64 {
            value: IntegerValue::Unsigned(u128::from(expected)),
        })
        .check_variant_roundtrip(0, &["x5"]);
        assert_eq!(
            encoded.bytes().len(),
            expected_word_count * 4,
            "value {expected:#018x}"
        );
        assert_eq!(
            evaluate_materialization(encoded.bytes()),
            expected,
            "value {expected:#018x}"
        );
    }

    // Exact bit checks for shifted movz (`-0.0625`) and movn (`-1`).
    form!(MaterializeI64 {
        value: IntegerValue::Unsigned(0xbfb0_0000_0000_0000),
    })
    .check_words(&["x5"], &[0xd2f7_f605]); // movz x5, #0xbfb0, lsl #48
    form!(MaterializeI64 {
        value: IntegerValue::Signed(-1),
    })
    .check_words(&["x5"], &[0x9280_0005]); // movn x5, #0
}

fn arm64_reference_seeds(include_w_aliases: bool) -> Vec<(u64, u32)> {
    // Generate every element width, run length and right rotation. Logical W
    // constants with a single nonwrapping run are already in the X set.
    let mut candidates = Vec::new();
    for width in [64u32, 32] {
        for size in [2u32, 4, 8, 16, 32, 64] {
            if size > width {
                break;
            }
            for ones in 1..size {
                for rotation in 0..size {
                    let mut value = 0u64;
                    for bit in 0..width {
                        if (bit + rotation) % size < ones {
                            value |= 1u64 << bit;
                        }
                    }
                    if !include_w_aliases
                        && width == 32
                        && (value >> value.trailing_zeros()).trailing_ones() == value.count_ones()
                    {
                        continue;
                    }
                    let opcode = if width == 64 {
                        0xb200_03e2
                    } else {
                        0x3200_03e2
                    };
                    let size_bit = u32::from(size == 64);
                    let length = (128 - 2 * size + ones - 1) % 64;
                    candidates.push((
                        value,
                        opcode | size_bit << 22 | rotation << 16 | length << 10,
                    ));
                }
            }
        }
    }
    let logical_count = if include_w_aliases { 6636 } else { 6109 };
    assert_eq!(candidates.len(), logical_count);
    for halfword in 0..=1 {
        let first = if halfword == 0 { 0 } else { 1 };
        for immediate in first..0xffffu32 {
            let value = u64::from(!(immediate << (16 * halfword)));
            candidates.push((value, 0x1280_0002 | halfword << 21 | immediate << 5));
        }
    }
    assert_eq!(candidates.len(), logical_count + 131_069);
    candidates
}

#[test]
fn arm64_materialization_repairs_are_minimal_for_each_seed_and_lane_pattern() {
    use super::movn_materialization::canonical_materialization_words;
    use selected_instructions::instructions::aarch64_materialization;

    // Independent oracle. Project every possible ORR X/W and MOVN W value
    // on every subset of at least two retained halfwords. The complement
    // costs one MOVK per lane. One retained lane can only tie MOVZ X.
    let mut seeds = arm64_reference_seeds(true);
    let mut masks = Vec::new();
    for subset in 0..16u32 {
        if subset.count_ones() < 2 {
            continue;
        }
        let mut mask = 0u64;
        for lane in 0..4 {
            if subset & (1 << lane) != 0 {
                mask |= 0xffffu64 << (lane * 16);
            }
        }
        let mut values: Vec<u64> = seeds.iter().map(|&(seed, _)| seed & mask).collect();
        values.sort_unstable();
        values.dedup();
        masks.push((mask, 5 - subset.count_ones() as usize, values));
    }
    seeds.sort_unstable_by_key(|entry| entry.1);
    let check = |value: u64| {
        let differing = |fill: u16| {
            (0..4)
                .filter(|lane| (value >> (16 * lane)) as u16 != fill)
                .count()
        };
        let wide = differing(0).min(differing(u16::MAX)).max(1);
        let mut expected = wide;
        for (mask, cost, values) in &masks {
            if *cost < expected && values.binary_search(&(value & mask)).is_ok() {
                expected = *cost;
            }
        }
        let (instructions, count) = canonical_materialization_words(2, value);
        assert_eq!(count, expected, "constant {value:#018x}");
        assert_eq!(
            usize::from(aarch64_materialization(value, 2).word_count()),
            count
        );
        let first = instructions[0];
        let immediate = u64::from((first >> 5) & 65535) << (((first >> 21) & 3) * 16);
        let mut decoded = if expected == wide {
            // A tie must stay a move-wide X sequence.
            assert_eq!(first & 31, 2);
            match first & 0xff80_0000 {
                0xd280_0000 => immediate,
                0x9280_0000 => !immediate,
                _ => panic!("lost wide tie for {value:#018x}"),
            }
        } else {
            let index = seeds
                .binary_search_by_key(&first, |entry| entry.1)
                .expect("legal seed");
            seeds[index].0
        };
        let mut previous_shift = None;
        for word in &instructions[1..count] {
            assert_eq!(word & 0xff80_001f, 0xf280_0002);
            let shift = ((word >> 21) & 3) * 16;
            assert!(previous_shift.is_none_or(|previous| previous < shift));
            previous_shift = Some(shift);
            decoded = (decoded & !(0xffffu64 << shift)) | (u64::from((word >> 5) & 65535) << shift);
        }
        assert_eq!(decoded, value, "constant {value:#018x}");
        assert_eq!(canonical_materialization_words(31, value).1, wide);
        count
    };

    // Try each singleton and pair of changed lanes on every logical seed
    // and each upper halfword on every narrow move seed.
    for &(seed, word) in &seeds {
        if word & 0xff80_0000 == 0x1280_0000 {
            check(seed | 0x1234_0000_0000);
            check(seed | 0x5678_0000_0000_0000);
        } else {
            for first_lane in 0..4 {
                let changed = seed ^ (0x1234u64 << (16 * first_lane));
                check(changed);
                for second_lane in (first_lane + 1)..4 {
                    check(changed ^ (0x9abcu64 << (16 * second_lane)));
                }
            }
        }
    }
    for (value, words) in [
        (0x0000_0001_5555_5555, 2),
        (0x0000_0001_ffff_1234, 2),
        (0x1234_5555_5555_5555, 2),
        (0x5555_1234_5555_9abc, 3),
        (0x0123_4567_89ab_cdef, 4),
        // Distinct missed constants in the historical compiler and sample graphs.
        (0x400b_3333_3333_3333, 2),
        (0x400c_cccc_cccc_cccd, 3),
        (0x4013_9999_9999_999a, 3),
        (0x4014_6666_6666_6666, 2),
        (0x400f_3333_3333_3333, 2),
        (0x4010_6666_6666_6666, 2),
        (0x1999_9999_9999_9999, 2),
        (0x0000_0001_0100_0001, 2),
        (0x0000_0001_0300_0001, 2),
        (0x0600_0001_0000_0001, 2),
        (0x0000_0001_0001_0001, 2),
        (0x1999_9999_9999_9998, 3),
        (0x0000_0002_0001_0002, 2),
        (0x0003_8d7e_a4c6_8000, 3),
    ] {
        assert_eq!(check(value), words);
    }
}

#[test]
fn arm64_materialization_covers_all_logical_masks_and_zero_extended_movn() {
    use super::movn_materialization::canonical_materialization_words;
    let mut candidates = arm64_reference_seeds(false);
    // Optional GNU as replay in the same order. Check every alternative,
    // including masks which tie the existing MOVZ or MOVN forms.
    let generated: Vec<u8> = candidates
        .iter()
        .flat_map(|(_, word)| word.to_le_bytes())
        .collect();
    verify_assembler_reference(
        "OMEGA_AARCH64_GNU_MATERIALIZATION",
        &generated,
        0x19c9_5da4_74c4_0c98,
    );
    // On ties retain X logical over W logical, and logical over W MOVN.
    candidates.sort_by_key(|&(value, _)| value);
    candidates.dedup_by_key(|entry| entry.0);
    assert_eq!(candidates.len(), 6109 + 131_069 - 271);
    let mut reduced = 0;
    for (value, word) in candidates {
        let (actual, count) = canonical_materialization_words(2, value);
        assert_eq!(count, 1, "value {value:#018x}");
        let wide = (0..4).find_map(|halfword| {
            let shift = 16 * halfword;
            let mask = !(0xffffu64 << shift);
            let chunk = (value >> shift) as u16;
            if value & mask == 0 {
                Some(0xd280_0002 | halfword << 21 | u32::from(chunk) << 5)
            } else if value & mask == mask {
                Some(0x9280_0002 | halfword << 21 | u32::from(!chunk) << 5)
            } else {
                None
            }
        });
        if wide.is_none() {
            reduced += 1;
        }
        assert_eq!(actual[0], wide.unwrap_or(word), "value {value:#018x}");
    }
    assert_eq!(reduced, 135_819);
    // A logical-immediate Rd of 31 would write SP. Never substitute it for ZR.
    assert_eq!(
        canonical_materialization_words(31, 0x5555_5555_5555_5555).1,
        4
    );
}

#[test]
fn arm64_move_wide_one_word_ties_keep_their_original_encoding() {
    use super::movn_materialization::canonical_materialization_words;

    for halfword in 0..4 {
        for immediate in 0..=u16::MAX {
            let shifted = u64::from(immediate) << (16 * halfword);
            let canonical = if immediate == 0 { 0 } else { halfword };
            let fields = canonical << 21 | u32::from(immediate) << 5 | 2;
            for (value, opcode) in [(shifted, 0xd280_0000), (!shifted, 0x9280_0000)] {
                let (actual, count) = canonical_materialization_words(2, value);
                assert_eq!(count, 1);
                assert_eq!(actual[0], opcode | fields);
            }
        }
    }
}

#[test]
fn vfmaddpd_and_vpabsb_vpabsd_neon_words_match_golden() {
    check_golden_words(
        golden_words! {
            PackedFmaF64x2 ["x0", "x1", "x2", "x3"] =>
                [0x3dc0_0040, 0x3dc0_0001, 0x3dc0_0022, 0x4e62_cc20, 0x3d80_0060];
            PackedFmaF64x2Reg ["q1", "q2", "q3", "q0"] => [0x4ea3_1c60, 0x4e62_cc20];
            PackedAbsI8x16 ["x0", "x1"] => [0x3dc0_0000, 0x4e20_b800, 0x3d80_0020];
            PackedAbsI8x16Reg ["q1", "q0"] => [0x4e20_b820];
            PackedAbsI32x4 ["x0", "x1"] => [0x3dc0_0000, 0x4ea0_b800, 0x3d80_0020];
            PackedAbsI32x4Reg ["q1", "q0"] => [0x4ea0_b820];
            PackedAlignRightBytesU8x16 { count: 4 } ["x0", "x1", "x2"] =>
                [0x3dc0_0000, 0x3dc0_0021, 0x6e00_2020, 0x3d80_0040];
            PackedAlignRightBytesU8x16Reg { count: 4 } ["q1", "q2", "q0"] => [0x6e01_2040];
            // In-place accumulator (`d == c`) elides the leading copy; aliasing stages via q31.
            PackedFmaF64x2Reg ["q1", "q2", "q0", "q0"] => [0x4e62_cc20];
            PackedFmaF64x2Reg ["q0", "q2", "q3", "q0"] => [0x4ea3_1c7f, 0x4e62_cc1f, 0x4ebf_1fe0];
        },
        false,
    );
}

#[test]
fn store64_uses_direct_sp_offset_through_32760_and_page_steps_above() {
    let store = form!(Store64 {
        slot: structural_frame_slot(),
        byte_offset: 0,
    });
    // Direct 4-byte `str xReg, [sp, #disp]` at 0, 0x90, and max scaled offset 32760 (4095 * 8).
    for (operands, byte_displacement, expected) in [
        (&["x0", "x1"][..], 0_u32, 0xf900_03e0_u32),
        (&["x0", "x1"][..], 0x90_u32, 0xf900_4be0_u32),
        (&["x9", "x10"][..], 32760_u32, 0xf93f_ffe9_u32),
    ] {
        store.check_frame_bits(operands, byte_displacement, 1, Some(&[expected]));
    }
    // Above 32760 bytes (32768 = 8 * 4096), falls back to page-step add + str (8 bytes).
    store.check_frame_bits(&["x9", "x10"], 32768, 1, Some(&[0x9140_23ea, 0xf900_0149]));
}

#[test]
fn encodes_sqshrun_pair_and_unary_and_rejects_out_of_range_counts() {
    check_golden_words(
        golden_words! {
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 } ["q1", "q2", "q0"] =>
                [0x2f0b_8420, 0x6f0b_8440];
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 } ["q1", "q2", "q0"] =>
                [0x2f0b_8c20, 0x6f0b_8c40];
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 1 } ["q4", "q5", "q3"] =>
                [0x2f0f_8c83, 0x6f0f_8ca3];
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 8 } ["q4", "q5", "q3"] =>
                [0x2f08_8c83, 0x6f08_8ca3];
            // Destination aliases right operand: must save rhs into v31 first.
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 } ["q1", "q2", "q2"] =>
                [0x4ea2_1c5f, 0x2f0b_8c22, 0x6f0b_8fe2];
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 1 } ["q4", "q5", "q3"] =>
                [0x2f0f_8483, 0x6f0f_84a3];
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 8 } ["q4", "q5", "q3"] =>
                [0x2f08_8483, 0x6f08_84a3];
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 } ["q1", "q2", "q2"] =>
                [0x4ea2_1c5f, 0x2f0b_8422, 0x6f0b_87e2];
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 5 } ["q1", "q0"] => [0x2f0b_8420];
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 1 } ["q4", "q3"] => [0x2f0f_8483];
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 8 } ["q4", "q3"] => [0x2f08_8483];
        },
        false,
    );

    // Negative: shift counts outside 1..=8 must be rejected.
    for count in [0_u8, 9_u8, 16_u8] {
        assert!(
            form!(PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count })
                .encode(&["q1", "q2", "q0"])
                .is_err()
        );
        assert!(
            form!(PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count })
                .encode(&["q1", "q2", "q0"])
                .is_err()
        );
        assert!(
            form!(PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count })
                .encode(&["q1", "q0"])
                .is_err()
        );
    }
    form!(PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 })
        .check_roundtrip(&["q1", "q2", "q0"]);

    // Verify bit-exactness of `sshr.8h #k + sqxtun.8b` vs `sqshrun.8b #k` on edge cases
    // (including i16::MIN, -1, 0, 255<<5, i16::MAX) and on hardware NEON on AArch64 hosts.
    let lower_edge_cases: [i16; 8] = [i16::MIN, -33, -32, -1, 0, 31, 32, 255 << 5];
    let upper_edge_cases: [i16; 8] = [
        (255 << 5) + 31,
        256 << 5,
        16384,
        i16::MAX,
        -1000,
        1000,
        8160,
        8192,
    ];
    let expected_scalar = |lanes: [i16; 8], shift: u32| -> [u8; 8] {
        lanes.map(|lane| (lane >> shift).clamp(0, 255) as u8)
    };
    assert_eq!(
        expected_scalar(lower_edge_cases, 5),
        [0, 0, 0, 0, 0, 0, 1, 255]
    );
    assert_eq!(
        expected_scalar(upper_edge_cases, 5),
        [255, 255, 255, 255, 0, 31, 255, 255]
    );
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::{
            vcombine_u8, vld1q_s16, vqmovun_s16, vqshrun_n_s16, vshrq_n_s16, vst1q_u8,
        };
        let mut fused_output = [0_u8; 16];
        let mut unfused_output = [0_u8; 16];
        // SAFETY: NEON is mandatory on AArch64 and all buffers are valid stack arrays.
        unsafe {
            let lower_lanes = vld1q_s16(lower_edge_cases.as_ptr());
            let upper_lanes = vld1q_s16(upper_edge_cases.as_ptr());
            let fused = vcombine_u8(
                vqshrun_n_s16::<5>(lower_lanes),
                vqshrun_n_s16::<5>(upper_lanes),
            );
            let unfused = vcombine_u8(
                vqmovun_s16(vshrq_n_s16::<5>(lower_lanes)),
                vqmovun_s16(vshrq_n_s16::<5>(upper_lanes)),
            );
            vst1q_u8(fused_output.as_mut_ptr(), fused);
            vst1q_u8(unfused_output.as_mut_ptr(), unfused);
        }
        assert_eq!(fused_output, unfused_output);
        assert_eq!(&fused_output[..8], &expected_scalar(lower_edge_cases, 5));
        assert_eq!(&fused_output[8..], &expected_scalar(upper_edge_cases, 5));
    }
}

#[test]
fn frame_loads_and_stores_encode_single_sp_offset_word_for_8_16_32_64_128_bits() {
    let slot = structural_frame_slot();
    macro_rules! frame_cases {
        ($( $kind:ident @ $offset:expr, [$($reg:literal),+] => $word:expr; )+) => {
            &[$((form!($kind { slot, byte_offset: $offset }), $offset, &[$($reg),+][..], $word),)+]
        };
    }
    // Scaled unsigned offsets use Rn = 31 (sp); unaligned Load64Frame uses ldur.
    for &(frame_form, offset, registers, word) in frame_cases! {
        Load8Frame @ 13, ["x0"] => 0x3940_0000_u32 | (13 << 10) | (31 << 5);
        Load16Frame @ 14, ["x0"] => 0x7940_0000 | ((14 / 2) << 10) | (31 << 5);
        Load32Frame @ 28, ["x0"] => 0xb940_0000 | ((28 / 4) << 10) | (31 << 5);
        Load64Frame @ 64, ["x0"] => 0xf940_0000 | ((64 / 8) << 10) | (31 << 5);
        Store8Frame @ 9, ["x0", "x1"] => 0x3900_0000 | (9 << 10) | (31 << 5);
        Store16Frame @ 18, ["x0", "x1"] => 0x7900_0000 | ((18 / 2) << 10) | (31 << 5);
        Store32Frame @ 36, ["x0", "x1"] => 0xb900_0000 | ((36 / 4) << 10) | (31 << 5);
        LoadFloat64Frame @ 40, ["d0", "x1"] => 0xfd40_0000 | ((40 / 8) << 10) | (31 << 5);
        StoreFloat64Frame @ 48, ["d0", "x1"] => 0xfd00_0000 | ((48 / 8) << 10) | (31 << 5);
        PackedLoad128Frame @ 48, ["q0", "x1"] => 0x3dc0_0000 | ((48 / 16) << 10) | (31 << 5);
        PackedStore128Frame @ 64, ["q0", "x1"] => 0x3d80_0000 | ((64 / 16) << 10) | (31 << 5);
        Load64Frame @ 5, ["x0"] => 0xf840_0000 | (5 << 12) | (31 << 5);
    } {
        frame_form.check_frame_bits(registers, offset, 1, Some(&[word]));
    }

    // Above 4095 * 8 the load needs a separate page step.
    let byte_offset = 4096 * 8;
    let large = form!(Load64Frame { slot, byte_offset })
        .encode_frame(&["x0"], byte_offset, 1)
        .expect("large displacement");
    assert_eq!(large.bytes().len(), 8);
}

#[test]
fn packed_table_lookup_2_u8x16_encodes_tbl_and_alias_safe_fallback() {
    // Memory form, consecutive registers, and wrap-around (v31, v0).
    form!(PackedTableLookup2U8x16).check_words(
        &["x0", "x1", "x2", "x3"],
        &[
            0x3dc0_0000,
            0x3dc0_0021,
            0x3dc0_0042,
            0x4e02_2000,
            0x3d80_0060,
        ],
    );
    let table_lookup_reg = form!(PackedTableLookup2U8x16Reg);
    table_lookup_reg.check_words(&["q4", "q5", "q6", "q7"], &[0x4e06_2087]);
    table_lookup_reg.check_words(&["q31", "q0", "q2", "q3"], &[0x4e02_23e3]);

    // Non-consecutive fallback: (q2, q7, idx=q6 -> q5) moves q2->q29, q7->q30, then tbl v5,{v29,v30},v6
    let nonconsecutive_words = words_of(
        table_lookup_reg
            .encode(&["q2", "q7", "q6", "q5"])
            .expect("non-consecutive vtbl2")
            .bytes(),
    );
    assert_eq!(nonconsecutive_words.len(), 3);
    assert_eq!(nonconsecutive_words[2], 0x4e06_23a5);

    // Worst-case alias & cycle: t0=q30, t1=q29, idx=q29 -> dst=q1 (must save idx->q28 and swap q30<->q29 via q31)
    let aliased_words = words_of(
        table_lookup_reg
            .encode(&["q30", "q29", "q29", "q1"])
            .expect("aliased cycle vtbl2")
            .bytes(),
    );
    assert!(
        aliased_words.len() <= 5,
        "must fit in 20-byte max size: {aliased_words:08x?}"
    );
    // Simulate register moves on 32-slot register file to prove exact alias safety!
    let mut register_contents: [u8; 32] =
        std::array::from_fn(|register_index| register_index as u8);
    let (original_first_table, original_second_table, original_indices) = (
        register_contents[30],
        register_contents[29],
        register_contents[29],
    );
    for &instruction_word in &aliased_words[..aliased_words.len() - 1] {
        assert_eq!(
            instruction_word & 0xffe0_fc00,
            0x4ea0_1c00,
            "expected orr move: {instruction_word:08x}"
        );
        let move_destination = (instruction_word & 31) as usize;
        let first_move_source = ((instruction_word >> 5) & 31) as usize;
        let second_move_source = ((instruction_word >> 16) & 31) as usize;
        assert_eq!(first_move_source, second_move_source);
        assert!(
            (28..=31).contains(&move_destination),
            "move must stay in q28..=q31: rd={move_destination}"
        );
        register_contents[move_destination] = register_contents[first_move_source];
    }
    let lookup_word = *aliased_words.last().unwrap();
    assert_eq!(
        lookup_word & 0xffe0_fc00,
        0x4e00_2000,
        "expected tbl2: {lookup_word:08x}"
    );
    assert_eq!(lookup_word & 31, 1);
    assert_eq!((lookup_word >> 5) & 31, 29);
    let indices_register = ((lookup_word >> 16) & 31) as usize;
    assert_eq!(register_contents[29], original_first_table);
    assert_eq!(register_contents[30], original_second_table);
    assert_eq!(register_contents[indices_register], original_indices);
}

#[test]
fn rotate_right_i64_immediate_encodes_extr_and_rejects_out_of_range_shift() {
    let rotate = |shift| form!(RotateRightI64Immediate { shift });
    let tied = &["x0", "x0"];
    rotate(17).check_words(tied, &[0x93c0_4400]);
    rotate(51).check_words(&["x5", "x3"], &[0x93c5_cca3]);
    assert!(rotate(0).encode(tied).is_err());
    assert!(rotate(64).encode(tied).is_err());
}

#[test]
fn rotate_right_i32_immediate_encodes_extr_w_and_rejects_out_of_range_shift() {
    let rotate = |shift| form!(RotateRightI32Immediate { shift });
    let tied = &["x0", "x0"];
    rotate(25).check_words(tied, &[0x1380_6400]);
    rotate(17).check_words(&["x5", "x3"], &[0x1385_44a3]);
    assert!(rotate(0).encode(tied).is_err());
    assert!(rotate(32).encode(tied).is_err());
}

#[test]
fn shifted_alu_i64_encodes_all_fifteen_forms_and_rejects_out_of_range_shift() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};
    let operands = &["x1", "x2", "x3"];
    for (op, base_opcode) in [
        (ShiftedAluOp::Add, 0x8b00_0000u32),
        (ShiftedAluOp::Subtract, 0xcb00_0000),
        (ShiftedAluOp::BitwiseAnd, 0x8a00_0000),
        (ShiftedAluOp::BitwiseOr, 0xaa00_0000),
        (ShiftedAluOp::BitwiseXor, 0xca00_0000),
    ] {
        for (shift_kind, direction_bits) in [
            (ShiftDirection::Left, 0u32),
            (ShiftDirection::RightUnsigned, 1u32),
            (ShiftDirection::RightSigned, 2u32),
        ] {
            for shift in [0u8, 1, 31, 32, 63, 64] {
                let result = form!(ShiftedAluI32 {
                    op,
                    shift_kind,
                    shift
                })
                .encode(operands);
                if shift < 32 {
                    let expected = (base_opcode & 0x7fff_ffff)
                        | (direction_bits << 22)
                        | (2 << 16)
                        | (u32::from(shift) << 10)
                        | (1 << 5)
                        | 3;
                    assert_eq!(result.unwrap().bytes, expected.to_le_bytes());
                } else {
                    assert!(result.is_err());
                }
            }
            for shift in [0u8, 1, 17, 63] {
                let expected = base_opcode
                    | (direction_bits << 22)
                    | (2 << 16)
                    | (u32::from(shift) << 10)
                    | (1 << 5)
                    | 3;
                form!(ShiftedAluI64 {
                    op,
                    shift_kind,
                    shift
                })
                .check_words(operands, &[expected]);
            }
        }
    }
    for shift in [64u8, 255] {
        assert!(
            form!(ShiftedAluI64 {
                op: ShiftedAluOp::BitwiseXor,
                shift_kind: ShiftDirection::RightUnsigned,
                shift,
            })
            .encode(operands)
            .is_err()
        );
    }
}

#[test]
fn shifted_compare_and_test_encode_both_widths_and_preserve_operand_order() {
    use selected_instructions::ShiftDirection;
    let inputs = &["x1", "x2"];
    for (shift_kind, direction_bits) in [
        (ShiftDirection::Left, 0u32),
        (ShiftDirection::RightUnsigned, 1),
        (ShiftDirection::RightSigned, 2),
    ] {
        for shift in [0u8, 1, 31, 32, 63, 64, 255] {
            for (form, base_opcode, width) in [
                (
                    form!(CompareShiftedI32 { shift_kind, shift }),
                    0x6b02_003fu32,
                    32u8,
                ),
                (form!(TestShiftedI32 { shift_kind, shift }), 0x6a02_003f, 32),
                (
                    form!(CompareShiftedI64 { shift_kind, shift }),
                    0xeb02_003f,
                    64,
                ),
                (form!(TestShiftedI64 { shift_kind, shift }), 0xea02_003f, 64),
            ] {
                let result = form.encode(inputs);
                if shift < width {
                    assert_eq!(
                        result.unwrap().bytes,
                        (base_opcode | (direction_bits << 22) | (u32::from(shift) << 10))
                            .to_le_bytes()
                    );
                } else {
                    assert!(result.is_err());
                }
            }
        }
    }
}

#[test]
fn indexed_load_and_store_encode_all_aarch64_forms_and_reject_invalid_modes() {
    let operands = &["x0", "x1", "x2"];
    for (byte_size, scale, family, expected) in [
        (
            1u8,
            1u8,
            MachineAlternativeFamily::LoadIndexed8,
            0x3861_6802_u32,
        ),
        (2, 1, MachineAlternativeFamily::LoadIndexed16, 0x7861_6802),
        (2, 2, MachineAlternativeFamily::LoadIndexed16, 0x7861_7802),
        (4, 1, MachineAlternativeFamily::LoadIndexed32, 0xb861_6802),
        (4, 4, MachineAlternativeFamily::LoadIndexed32, 0xb861_7802),
        (8, 1, MachineAlternativeFamily::LoadIndexed64, 0xf861_6802),
        (8, 8, MachineAlternativeFamily::LoadIndexed64, 0xf861_7802),
    ] {
        Form(
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size,
                scale,
                signed: false,
            },
            family,
        )
        .check_mem_bits(operands, 0, &[expected]);
    }
    // LDRSB, LDRSH and LDRSW X2, [X0, X1{, LSL #shift}].
    for (byte_size, scale, family, expected) in [
        (
            1,
            1,
            MachineAlternativeFamily::LoadIndexed8,
            0x38a1_6802_u32,
        ),
        (2, 1, MachineAlternativeFamily::LoadIndexed16, 0x78a1_6802),
        (2, 2, MachineAlternativeFamily::LoadIndexed16, 0x78a1_7802),
        (4, 1, MachineAlternativeFamily::LoadIndexed32, 0xb8a1_6802),
        (4, 4, MachineAlternativeFamily::LoadIndexed32, 0xb8a1_7802),
    ] {
        Form(
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size,
                scale,
                signed: true,
            },
            family,
        )
        .check_mem_bits(operands, 0, &[expected]);
    }
    for (byte_size, scale, byte_offset, family) in [
        (8, 8, 0, MachineAlternativeFamily::LoadIndexed64),
        (4, 2, 0, MachineAlternativeFamily::LoadIndexed32),
        (2, 1, 2, MachineAlternativeFamily::LoadIndexed16),
        (1, 1, 0, MachineAlternativeFamily::LoadIndexed32),
    ] {
        assert!(
            Form(
                SelectedInstructionKind::LoadIndexed {
                    byte_offset,
                    byte_size,
                    scale,
                    signed: true,
                },
                family,
            )
            .encode_mem(operands, i64::from(byte_offset))
            .is_err()
        );
    }
    for (byte_size, scale, expected) in [
        (1u8, 1u8, 0x3821_6802_u32),
        (2, 1, 0x7821_6802),
        (2, 2, 0x7821_7802),
        (4, 1, 0xb821_6802),
        (4, 4, 0xb821_7802),
        (8, 1, 0xf821_6802),
        (8, 8, 0xf821_7802),
    ] {
        form!(StoreIndexed {
            byte_offset: 0,
            byte_size,
            scale,
        })
        .check_mem_bits(operands, 0, &[expected]);
    }
    // Reject nonzero byte_offset / disp and unsupported scale/width combinations.
    assert!(
        form!(StoreIndexed {
            byte_offset: 8,
            byte_size: 8,
            scale: 8
        })
        .encode_mem(operands, 8)
        .is_err()
    );
    assert!(
        Form(
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 4,
                signed: false,
            },
            MachineAlternativeFamily::LoadIndexed64,
        )
        .encode_mem(operands, 0)
        .is_err()
    );
    assert!(
        form!(StoreIndexed {
            byte_offset: 0,
            byte_size: 1,
            scale: 2
        })
        .encode_mem(operands, 0)
        .is_err()
    );
}

#[test]
fn packed_f16x8_widening_preserves_the_source_and_restores_fpcr_once() {
    let register_model = physical_register_model();
    let widening = form!(PackedConvertF16x8ToF32x8Reg);
    for (registers, first, second) in [
        (["q3", "q1", "q2"], 0x0e21_7861, 0x4e21_7862),
        (["q3", "q3", "q2"], 0x4e21_7862, 0x0e21_7863),
        (["q31", "q1", "q31"], 0x0e21_7be1, 0x4e21_7bff),
    ] {
        let operands = register_view_ids(register_model, &registers);
        let encoded = widening.check_bits(
            &registers,
            &[
                0xd53b_4409, // Save the caller's FPCR in x9.
                0xb400_00c9, // Zero FPCR jumps directly to the final pair.
                0xd51b_441f,
                first,
                second,
                0xd51b_4409,
                0x1400_0003, // The restored path skips the final pair.
                first,
                second,
            ],
        );
        let footprint = encoded.footprint();
        assert_eq!(footprint.register_reads, operands[..1]);
        assert_eq!(footprint.register_writes, operands[1..]);
        assert!(!footprint.writes_nzcv);
        assert_eq!(footprint.encoded.external_operand_reads, [0]);
        assert_eq!(footprint.encoded.external_operand_writes, [1, 2]);
        assert_eq!(
            footprint.encoded.implicit_unit_clobbers,
            register_model.model().view_named("x9").unwrap().units
        );
        assert_eq!(footprint.encoded.memory, MachineEncodedMemoryEffect::NoneV1);
    }
}

#[test]
fn packed_f16x8_widening_rejects_invalid_operands_and_alternatives() {
    let widening = form!(PackedConvertF16x8ToF32x8Reg);
    for registers in [
        &["q0", "q1"][..],
        &["q0", "q1", "q1"],
        &["x0", "q1", "q2"],
        &["q0", "x1", "q2"],
        &["q0", "q1", "x2"],
    ] {
        assert!(widening.encode(registers).is_err());
    }
    let valid_registers = &["q0", "q1", "q2"];
    assert!(
        Form(
            widening.0,
            MachineAlternativeFamily::PackedConvertF16x4ToF32x4Reg,
        )
        .encode(valid_registers)
        .is_err()
    );
    assert!(widening.encode_variant(1, valid_registers).is_err());
}

#[test]
fn absolute_difference_and_pair_accumulation_preserve_signedness_and_register_aliases() {
    use selected_instructions::{PackedDifferenceOp, PackedIntReduceOp};
    // Golden words from clang -arch arm64 -x assembler and otool -tVj.
    for (operation, word) in [
        (PackedDifferenceOp::AbsDiffU8x16, 0x6e22_7420),
        (PackedDifferenceOp::AbsDiffU16x8, 0x6e62_7420),
        (PackedDifferenceOp::AbsDiffI32x4, 0x4ea2_7420),
        (PackedDifferenceOp::AbsDiffU32x4, 0x6ea2_7420),
    ] {
        form!(PackedDifferenceReg { op: operation }).check_bits(&["q1", "q2", "q0"], &[word]);
    }
    form!(PackedAbsDiffI16x8Reg).check_bits(&["q1", "q2", "q0"], &[0x4e62_7420]);
    for (operation, tied, separate, overwrite_source) in [
        (
            PackedDifferenceOp::AccumulatePairsU8x16,
            0x6e20_6822,
            [0x6e20_2820, 0x4e62_8400],
            [0x6e20_2821, 0x4e62_8421],
        ),
        (
            PackedDifferenceOp::AccumulatePairsU16x8,
            0x6e60_6822,
            [0x6e60_2820, 0x4ea2_8400],
            [0x6e60_2821, 0x4ea2_8421],
        ),
        (
            PackedDifferenceOp::AccumulatePairsI16x8,
            0x4e60_6822,
            [0x4e60_2820, 0x4ea2_8400],
            [0x4e60_2821, 0x4ea2_8421],
        ),
    ] {
        let diff = form!(PackedDifferenceReg { op: operation });
        diff.check_bits(&["q1", "q2", "q2"], &[tied]);
        diff.check_bits(&["q1", "q2", "q0"], &separate);
        diff.check_bits(&["q1", "q2", "q1"], &overwrite_source);
    }
    form!(PackedReduceIntReg {
        op: PackedIntReduceOp::WidenAddU16x8,
    })
    .check_bits(&["q1", "x0"], &[0x6e70_383f, 0x1e26_03e0]);
}

#[test]
fn packed_i16x8_mla_mls_and_uaddl_encode_exact_neon_words() {
    let multiply_add = form!(PackedMulAddI16x8Reg);
    let multiply_subtract = form!(PackedMulSubI16x8Reg);

    // Tied accumulator, untied destination and destination aliasing an input.
    multiply_add.check_words(&["q0", "q1", "q2", "q2"], &[0x4e61_9402]);
    multiply_subtract.check_words(&["q0", "q1", "q2", "q2"], &[0x6e61_9402]);
    multiply_add.check_words(&["q0", "q1", "q2", "q3"], &[0x4ea2_1c43, 0x4e61_9403]);
    multiply_subtract.check_words(
        &["q0", "q1", "q2", "q0"],
        &[0x4ea2_1c5f, 0x6e61_941f, 0x4ebf_1fe0],
    );

    let operands = &["q1", "q2", "q3"];
    form!(PackedWidenAddU8x8ToI16x8Reg).check_words(operands, &[0x2e22_0023]);
    form!(PackedWidenAddHighU8x16ToI16x8Reg).check_words(operands, &[0x6e22_0023]);

    // Memory forms: 16 bytes each (ldr + ldr + uaddl/uaddl2 + str)
    for memory_form in [
        form!(PackedWidenAddU8x8ToI16x8),
        form!(PackedWidenAddLowU8x16ToI16x8),
        form!(PackedWidenAddHighU8x16ToI16x8),
    ] {
        let encoded = memory_form.check_variant_roundtrip(0, &["x0", "x1", "x2"]);
        assert_eq!(encoded.bytes().len(), 16);
    }
}

#[test]
fn every_legal_ubfx_field_matches_the_arm64_assembler() {
    let register_model = physical_register_model();
    let extraction_alternative = machine_alternative_key(MachineAlternativeFamily::ExtractBitsU64);
    let registers = [["x1", "x2"], ["x12", "x12"], ["x9", "x14"]]
        .map(|pair| register_view_ids(register_model, &pair));
    let mut bytes = Vec::new();
    for shift in 1..=63 {
        for width in 1..=64 - shift {
            let kind = SelectedInstructionKind::ExtractBitsU64 { shift, width };
            for operands in &registers {
                let encoded = encode_aarch64_selected_form(
                    register_model,
                    kind,
                    extraction_alternative,
                    operands,
                )
                .unwrap();
                assert_eq!(encoded.bytes().len(), 4);
                bytes.extend_from_slice(encoded.bytes());
                assert_eq!(
                    validate_aarch64_selected_form_encoding(
                        register_model,
                        kind,
                        extraction_alternative,
                        operands,
                        encoded.bytes()
                    )
                    .unwrap(),
                    encoded
                );
            }
        }
        for width in [0, 65 - shift] {
            assert!(
                form!(ExtractBitsU64 { shift, width })
                    .encode(&["x1", "x2"])
                    .is_err()
            );
        }
    }
    // Apple clang -cc1as -triple arm64-apple-macos -show-encoding.
    // Emit "ubfx destination, source, #shift, #width" in the order above.
    assert_eq!(bytes.len(), 24_192);
    verify_assembler_reference("OMEGA_ARM64_UBFX_REFERENCE", &bytes, 0x3235_97d9_8040_1c25);
}

#[test]
fn logical_immediates_and_extract_bits_encode_validate_and_reject_invalid() {
    // and x2, x1, #0x3c (N=1, immr=62, imms=3 -> imm13=0x1f83 -> 0x927e_0c22)
    // orr x2, x1, #1 (N=1, immr=0, imms=0 -> imm13=0x1000 -> 0xb240_0022)
    // eor x2, x1, #0x8000_0000_0000_0000 (N=1, immr=1, imms=0 -> imm13=0x1040 -> 0xd241_0022)
    // ubfx x2, x1, #10, #10 (immr=10, imms=19 -> 0xd34a_4c22)
    let operands = &["x1", "x2"];
    for (form, expected) in [
        (
            form!(BitwiseAndI64Immediate { mask: 0x3c }),
            0x927e_0c22_u32,
        ),
        (form!(BitwiseOrI64Immediate { mask: 1 }), 0xb240_0022),
        (
            form!(BitwiseXorI64Immediate {
                mask: 0x8000_0000_0000_0000
            }),
            0xd241_0022,
        ),
        (
            form!(ExtractBitsU64 {
                shift: 10,
                width: 10
            }),
            0xd34a_4c22,
        ),
        (form!(ExtractBitsU64 { shift: 2, width: 2 }), 0xd342_0c22),
    ] {
        form.check_words(operands, &[expected]);
    }
    // Reject unencodable logical immediates and out-of-range bitfield extracts.
    for form in [
        form!(BitwiseAndI64Immediate { mask: 0 }),
        form!(BitwiseOrI64Immediate { mask: 0xa5 }),
        form!(BitwiseXorI64Immediate { mask: u64::MAX }),
        form!(ExtractBitsU64 { shift: 0, width: 8 }),
        form!(ExtractBitsU64 {
            shift: 60,
            width: 8
        }),
    ] {
        assert!(form.encode(operands).is_err());
    }
}

#[test]
fn packed_u8x8_umull_umlal_and_uqrshrn_encode_exact_neon_words() {
    form!(PackedWidenMulU8x8ToU16x8Reg).check_words(&["q1", "q2", "q0"], &[0x2e22_c020]);
    let accumulate = form!(PackedWidenMulAddU8x8ToU16x8Reg);
    accumulate.check_words(&["q1", "q2", "q0", "q0"], &[0x2e22_8020]);
    // An untied destination needs a copy. An alias also needs a scratch register.
    assert_eq!(
        accumulate
            .encode(&["q1", "q2", "q3", "q0"])
            .unwrap()
            .bytes()
            .len(),
        8
    );
    assert_eq!(
        accumulate
            .encode(&["q1", "q2", "q3", "q1"])
            .unwrap()
            .bytes()
            .len(),
        12
    );

    let narrow =
        |count| form!(PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count });
    let operands = &["q1", "q0"];
    narrow(6).check_words(operands, &[0x2f0a_9c20]); // uqrshrn
    narrow(0).check_words(operands, &[0x2e21_4820]); // uqxtn
    assert!(narrow(9).encode(operands).is_err());
}

#[test]
fn load_and_store_pair_forms_encode_and_reject_invalid_operands() {
    let load = |byte_offset| form!(Load64Pair { byte_offset });
    let store = |byte_offset| form!(Store64Pair { byte_offset });
    let integer_pair_operands = &["x0", "x1", "x2"];
    load(16).check_words(integer_pair_operands, &[0xa941_0801]);
    store(504).check_words(integer_pair_operands, &[0xa91f_8801]);

    // Duplicate sources are legal for STP. Repeated destinations are unpredictable for LDP.
    let duplicate_integer_registers = &["x4", "x3", "x3"];
    store(0).check_words(duplicate_integer_registers, &[0xa900_0c83]);
    assert!(load(0).encode(duplicate_integer_registers).is_err());
    assert!(load(4).encode(integer_pair_operands).is_err());
    assert!(store(512).encode(integer_pair_operands).is_err());

    let vector_load = |byte_offset| form!(PackedLoad128Pair { byte_offset });
    let vector_store = |byte_offset, streaming| {
        form!(PackedStore128Pair {
            byte_offset,
            streaming
        })
    };
    let vector_load_operands = &["x3", "q1", "q2"];
    let vector_store_operands = &["x6", "q4", "q5"];
    vector_load(32).check_words(vector_load_operands, &[0xad41_0861]);
    vector_store(1008, false).check_words(vector_store_operands, &[0xad1f_94c4]);

    // mov d31, v4.d[1] followed by stnp. A source in v31 forces scratch to v30.
    let streaming_store = |byte_offset| form!(PackedStore128Streaming { byte_offset });
    streaming_store(504).check_bits(&["x6", "q4"], &[0x5e18_049f, 0x6c1f_fcc4]);
    streaming_store(0).check_words(&["x1", "q31"], &[0x5e18_07fe, 0x6c00_783f]);
    for offset in [4, 512] {
        assert!(streaming_store(offset).encode(&["x6", "q4"]).is_err());
    }
    vector_store(1008, true).check_bits(vector_store_operands, &[0xac1f_94c4]);
    assert!(vector_load(0).encode(&["x3", "q1", "q1"]).is_err());
    assert!(vector_load(8).encode(vector_load_operands).is_err());
    assert!(
        vector_store(1024, false)
            .encode(vector_store_operands)
            .is_err()
    );
}

#[test]
fn aarch64_paired_128_loads_stores_and_dot_add_encode_validate_and_reject_invalid() {
    let load = |byte_offset| form!(PackedLoad128Pair { byte_offset });
    let load_pair_operands = &["x2", "q0", "q1"];
    load(32).check_bits(load_pair_operands, &[0xad41_0440]);
    for offset in [8, 1024] {
        assert!(load(offset).encode(load_pair_operands).is_err());
    }
    let same_register_operands = &["x2", "q0", "q0"];
    assert!(load(0).encode(same_register_operands).is_err());
    form!(PackedStore128Pair {
        byte_offset: 32,
        streaming: false
    })
    .check_bits(same_register_operands, &[0xad01_0040]);

    // Frame-relative pairs use a single instruction when the displacement fits.
    let slot = structural_frame_slot();
    let frame_load_form = form!(PackedLoad128FramePair {
        slot,
        byte_offset: 0
    });
    let frame_load_pair = frame_load_form
        .encode_frame(&["q0", "q1", "x9"], 64, 1)
        .unwrap();
    assert_eq!(frame_load_pair.bytes(), &0xad42_07e0_u32.to_le_bytes());
    assert!(
        frame_load_form
            .encode_frame(&["q0", "q1", "x9"], 2048, 1)
            .unwrap()
            .bytes()
            .len()
            > 4
    );
    let frame_store_pair = form!(PackedStore128FramePair {
        slot,
        byte_offset: 0
    })
    .encode_frame(&["q0", "q0", "x9"], 32, 1)
    .unwrap();
    assert_eq!(frame_store_pair.bytes(), &0xad01_03e0_u32.to_le_bytes());

    // DotProd encodes tied destinations directly. The baseline NEON sequence
    // must also support aliased inputs in six instructions.
    let tied_dot_product_operands = &["q1", "q2", "q0", "q0"];
    for (operation, word) in [
        (form!(PackedUdotAddU8x16ToU32x4Reg), 0x6e82_9420),
        (form!(PackedSdotAddI8x16ToI32x4Reg), 0x4e82_9420),
    ] {
        operation.check_bits(tied_dot_product_operands, &[word]);
        for register_names in [
            tied_dot_product_operands,
            &["q1", "q2", "q3", "q1"],
            &["q0", "q0", "q0", "q0"],
        ] {
            assert_eq!(
                operation
                    .check_variant_roundtrip(1, register_names)
                    .bytes()
                    .len(),
                24
            );
        }
    }

    // Memory-form dot-add across both DotProd (variant 0) and baseline NEON (variant 1).
    for form in [
        form!(PackedUdotAddU8x16ToU32x4),
        form!(PackedSdotAddI8x16ToI32x4),
    ] {
        for variant in [0, 1] {
            form.check_variant_roundtrip(variant, &["x0", "x1", "x2", "x3"]);
        }
    }
}

#[test]
fn wave_z2_simd_reg_ops_and_half_width_broadcast_encode_exact_neon_words() {
    use selected_instructions::{PackedFloatReduceOp, PackedIntReduceOp};

    // 1. Half-width dup.{8b,4h,2s} for PackedBroadcastGpr { half_width: true }.
    for (lane_bytes, expected_word) in [
        (1u8, 0x0e01_0c22_u32), // dup v2.8b, w1
        (2u8, 0x0e02_0c22_u32), // dup v2.4h, w1
        (4u8, 0x0e04_0c22_u32), // dup v2.2s, w1
    ] {
        form!(PackedBroadcastGpr {
            lane_bytes,
            half_width: true
        })
        .check_words(&["x1", "q2"], &[expected_word]);
    }

    // 2. 1-insn dup.2d for shuffle_u32x4 0x44 (lane 0) and 0xee (lane 1).
    for (control, expected_word) in [
        (0x44u8, 0x4e08_0422_u32), // dup v2.2d, v1.d[0]
        (0xeeu8, 0x4e18_0422_u32), // dup v2.2d, v1.d[1]
    ] {
        form!(PackedShuffleU32x4Reg { control }).check_words(&["q1", "q2"], &[expected_word]);
    }

    // 3. Binary & unary AV1/FP NEON ops (1-insn exact words).
    check_golden_words(
        golden_words! {
            PackedCmpGeU16x8Reg ["q1", "q2", "q0"] => [0x6e62_3c20]; // cmhs v0.8h, v1.8h, v2.8h
            PackedCmpGtU16x8Reg ["q1", "q2", "q0"] => [0x6e62_3420]; // cmhi v0.8h, v1.8h, v2.8h
            PackedSubHalvingU16x8Reg ["q1", "q2", "q0"] => [0x6e62_2420]; // uhsub v0.8h, v1.8h, v2.8h
            PackedShiftLanesI16x8Reg ["q1", "q2", "q0"] => [0x4e62_4420]; // sshl v0.8h, v1.8h, v2.8h
            PackedShiftLanesU16x8Reg ["q1", "q2", "q0"] => [0x6e62_4420]; // ushl v0.8h, v1.8h, v2.8h
            PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 4 } ["q1", "q0"] => [0x2f0c_8c20];
            PackedAbsF32x4Reg ["q1", "q0"] => [0x4ea0_f820]; // fabs v0.4s, v1.4s
            PackedAbsF64x2Reg ["q1", "q0"] => [0x4ee0_f820]; // fabs v0.2d, v1.2d
            PackedNegF64x2Reg ["q1", "q0"] => [0x6ee0_f820]; // fneg v0.2d, v1.2d
        },
        true,
    );

    // 4. Same-width integer reductions (q1 -> x0) and float reductions (q1 -> q0).
    for operation in [
        PackedIntReduceOp::AddU8x16,
        PackedIntReduceOp::MinU8x16,
        PackedIntReduceOp::MaxU8x16,
        PackedIntReduceOp::AddI16x8,
        PackedIntReduceOp::MinI16x8,
        PackedIntReduceOp::MaxI16x8,
        PackedIntReduceOp::MinU16x8,
        PackedIntReduceOp::MaxU16x8,
        PackedIntReduceOp::AddI32x4,
        PackedIntReduceOp::MinI32x4,
        PackedIntReduceOp::MaxI32x4,
        PackedIntReduceOp::MinU32x4,
        PackedIntReduceOp::MaxU32x4,
    ] {
        let encoded =
            form!(PackedReduceIntReg { op: operation }).check_variant_roundtrip(0, &["q1", "x0"]);
        assert_eq!(
            encoded.bytes().len(),
            8,
            "{operation:?}: 2 NEON words (across + umov)"
        );
    }

    for (operation, expected_word_count) in [
        (PackedFloatReduceOp::SumF32x4, 2usize),
        (PackedFloatReduceOp::MinF32x4, 1),
        (PackedFloatReduceOp::MaxF32x4, 1),
        (PackedFloatReduceOp::SumF64x2, 1),
        (PackedFloatReduceOp::MinF64x2, 1),
        (PackedFloatReduceOp::MaxF64x2, 1),
    ] {
        let encoded =
            form!(PackedReduceFloatReg { op: operation }).check_variant_roundtrip(0, &["q1", "q0"]);
        assert_eq!(
            encoded.bytes().len(),
            expected_word_count * 4,
            "{operation:?}"
        );
    }
}

#[test]
fn streaming_copy_encodes_non_temporal_pairs() {
    let encoded = form!(StreamingCopy).check_variant_roundtrip(0, &["x0", "x1", "x2", "x3", "x4"]);
    assert_eq!(encoded.bytes().len(), 104);
    assert_eq!(
        words_of(&encoded.bytes()[16..32]),
        [0xa941_0c04, 0xa801_0c24, 0xa940_0c04, 0xa800_0c24]
    );
}

#[test]
fn packed_neon_scratch_regs_never_clobber_live_v31_inputs() {
    // Pair-narrowing ops when `dst == right` and `left` or `right` occupies `q31`/`q30`.
    let pair_cases = [
        (
            form!(PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 12 }),
            0x0f14_9c00_u32,
            0x4f14_9c00_u32,
        ),
        (
            form!(PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 4 }),
            0x2f0c_8400_u32,
            0x6f0c_8400_u32,
        ),
        (
            form!(PackedPackI32x4PairToI16x8SaturatingReg),
            0x0e61_4800_u32,
            0x4e61_4800_u32,
        ),
        (
            form!(PackedNarrowPairI16x8ToU8x16SaturatingReg),
            0x2e21_2800_u32,
            0x6e21_2800_u32,
        ),
    ];
    for (form, lower_opcode, upper_opcode) in pair_cases {
        // l=q31, r=q14, d=q14 -> assemble in v31 (read l first, then r), then mov v14, v31.
        form.check_words(
            &["q31", "q14", "q14"],
            &[
                lower_opcode | (31 << 5) | 31,
                upper_opcode | (14 << 5) | 31,
                0x4ea0_1c00 | (31 << 16) | (31 << 5) | 14,
            ],
        );
        // l=q30, r=q31, d=q31 -> assemble in v30, then mov v31, v30.
        form.check_words(
            &["q30", "q31", "q31"],
            &[
                lower_opcode | (30 << 5) | 30,
                upper_opcode | (31 << 5) | 30,
                0x4ea0_1c00 | (30 << 16) | (30 << 5) | 31,
            ],
        );
        // l=q31, r=q31, d=q31 -> narrow once + dup.2d v31, v31[0].
        form.check_words(
            &["q31", "q31", "q31"],
            &[lower_opcode | (31 << 5) | 31, 0x4e08_0400 | (31 << 5) | 31],
        );
    }

    // Byte shift with source in q31 must zero q30 instead of clobbering q31.
    let shift_encoded = form!(PackedShiftLeftBytesU8x16Reg { count: 4 })
        .encode(&["q31", "q0"])
        .unwrap();
    assert_eq!(words_of(shift_encoded.bytes())[0], 0x6f00_e400 | 30);

    // Table lookup with inputs in q31/q30 must use q29 as scratch.
    let lookup_encoded = form!(PackedTblU8x16RawReg)
        .encode(&["q31", "q30", "q0"])
        .unwrap();
    assert_eq!(words_of(lookup_encoded.bytes())[0], 0x4f04_e5e0 | 29);

    // FMA with a=q31, b=q30, c=q29, d=q31 must use q28 as scratch.
    let fma_encoded = form!(PackedFmaF32x4Reg)
        .encode(&["q31", "q30", "q29", "q31"])
        .unwrap();
    assert_eq!(
        words_of(fma_encoded.bytes())[0],
        0x4ea0_1c00 | (29 << 16) | (29 << 5) | 28
    );
}

#[test]
fn zero_branches_validate_signed_word_limits_and_every_encoded_bit() {
    let register_model = physical_register_model();
    let source = register_view_id(register_model, "x5");
    let branch_form = Aarch64ConditionalBranchForm::CanonicalWordV1;
    for (family, opcode) in [
        (MachineAlternativeFamily::BranchIfZeroI64, 0xb400_0005),
        (MachineAlternativeFamily::BranchIfNonZeroI64, 0xb500_0005),
    ] {
        for (distance, bits) in [(-1_048_576, 0x0080_0000), (1_048_572, 0x007f_ffe0)] {
            check_zero_branch(family, branch_form, source, distance, &[opcode | bits]);
        }
        for distance in [-1_048_580, -2, 1_048_576] {
            assert!(
                encode_aarch64_selected_branch_if_zero_form(
                    register_model,
                    machine_alternative_key(family),
                    family,
                    branch_form,
                    source,
                    distance,
                )
                .is_err()
            );
        }
    }
}

#[test]
fn aarch64_atomic_ordering_instructions_emit_acquire_release_and_full_barriers() {
    const DMB_SY: u32 = 0xd503_3fbf;
    const DMB_LD: u32 = 0xd503_3dbf;
    const DMB_ST: u32 = 0xd503_3ebf;

    for form in AtomicForm::ALL {
        let encoded = Form(
            SelectedInstructionKind::AtomicAccess { form },
            MachineAlternativeFamily::AtomicAccess(form),
        )
        .encode(atomic_operand_names(form))
        .expect("every AArch64 AtomicForm must encode");
        let words = words_of(encoded.bytes());
        assert!(!words.is_empty());

        match form.operation {
            AtomicOperation::Load => {
                assert_eq!(words.len(), 1);
                let expected_size = u32::from(form.width.ordinal()) << 30;
                // LDARB/LDARH/LDAR: size | 0x08df_fc00 | (rn << 5) | rt — never plain LDR.
                assert_eq!(
                    words[0] & 0xffff_fc00,
                    expected_size | 0x08df_fc00,
                    "atomic load {form:?} must emit LDAR*, got {:#010x}",
                    words[0]
                );
                assert_ne!(
                    words[0] & 0x3fc0_0000,
                    0x3940_0000,
                    "atomic load {form:?} must never emit plain LDR"
                );
            }
            AtomicOperation::Store => {
                assert_eq!(words.len(), 1);
                let expected_size = u32::from(form.width.ordinal()) << 30;
                // STLRB/STLRH/STLR: size | 0x089f_fc00 | (rn << 5) | rt — never plain STR.
                assert_eq!(
                    words[0] & 0xffff_fc00,
                    expected_size | 0x089f_fc00,
                    "atomic store {form:?} must emit STLR*, got {:#010x}",
                    words[0]
                );
                assert_ne!(
                    words[0] & 0x3fc0_0000,
                    0x3900_0000,
                    "atomic store {form:?} must never emit plain STR"
                );
            }
            AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
                assert_eq!(words.first().copied(), Some(DMB_SY));
                assert_eq!(words.last().copied(), Some(DMB_SY));
                assert!(
                    words.iter().any(|word| (word & 0xffff_8000) == 0xc87f_8000),
                    "128-bit CAS must emit LDAXP"
                );
                assert!(
                    words.iter().any(|word| (word & 0xffe0_8000) == 0xc820_8000),
                    "128-bit CAS must emit STLXP"
                );
            }
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap
            | AtomicOperation::CompareExchange
            | AtomicOperation::CompareExchangeOnce => {
                let expected_size = u32::from(form.width.ordinal()) << 30;
                assert_eq!(
                    words.first().copied(),
                    Some(DMB_SY),
                    "atomic RMW/CAS {form:?} must begin with full DMB barrier"
                );
                assert_eq!(
                    words.last().copied(),
                    Some(DMB_SY),
                    "atomic RMW/CAS {form:?} must end with full DMB barrier"
                );
                assert!(
                    words
                        .iter()
                        .any(|word| (word & 0xffff_fc00) == (expected_size | 0x085f_fc00)),
                    "atomic RMW/CAS {form:?} must emit LDAXR*"
                );
                assert!(
                    words
                        .iter()
                        .any(|word| (word & 0xffe0_fc00) == (expected_size | 0x0800_fc00)),
                    "atomic RMW/CAS {form:?} must emit STLXR*"
                );
            }
        }
    }

    form!(AtomicFence).check_words(&[], &[DMB_SY]);
    for (fence_kind, expected_word) in [
        (MemoryFenceKind::Aarch64Load, DMB_LD),
        (MemoryFenceKind::Aarch64Store, DMB_ST),
        (MemoryFenceKind::Aarch64Full, DMB_SY),
    ] {
        Form(
            SelectedInstructionKind::RegisterAccess {
                operation: RegisterOperation::MemoryFence(fence_kind),
            },
            MachineAlternativeFamily::MemoryFence,
        )
        .check_words(&[], &[expected_word]);
    }
}

#[test]
fn compact_ieee_float_predicates_and_compares_execute_exact_semantics() {
    use semantic_vocabulary::IeeeFloatComparisonOperation;

    // Minimal exact A64 instruction simulator for the emitted float predicate/compare subset.
    fn execute_float_instructions(
        bytes: &[u8],
        initial_integer_registers: &[(u8, u64)],
        output_register: u8,
    ) -> u64 {
        let words = words_of(bytes);
        let mut integer_registers = [0u64; 32];
        let mut vector_registers = [0u64; 32];
        for &(register_index, register_value) in initial_integer_registers {
            integer_registers[register_index as usize] = register_value;
        }
        let mut program_counter: isize = 0;
        let mut steps = 0usize;
        while program_counter >= 0 && (program_counter as usize) < words.len() {
            steps += 1;
            assert!(steps <= 64, "loop did not terminate");
            let instruction_word = words[program_counter as usize];
            let destination_register = (instruction_word & 0x1f) as usize;
            let first_source_register = ((instruction_word >> 5) & 0x1f) as usize;
            let second_source_register = ((instruction_word >> 16) & 0x1f) as usize;
            if (instruction_word & 0xffff_fc00) == 0x9e67_0000 {
                vector_registers[destination_register] = integer_registers[first_source_register];
            } else if (instruction_word & 0xffff_fc00) == 0x1e27_0000 {
                vector_registers[destination_register] =
                    u64::from(integer_registers[first_source_register] as u32);
            } else if (instruction_word & 0xffff_fc00) == 0x9e66_0000 {
                integer_registers[destination_register] = vector_registers[first_source_register];
            } else if (instruction_word & 0xffff_fc00) == 0x1e26_0000 {
                integer_registers[destination_register] =
                    u64::from(vector_registers[first_source_register] as u32);
            } else if matches!(
                instruction_word & 0xffa0_fc00,
                0x5e20_e400 | 0x7e20_e400 | 0x7ea0_e400
            ) {
                let is_double_precision = ((instruction_word >> 22) & 1) != 0;
                let opcode = instruction_word & 0xffa0_fc00;
                let (left_value, right_value) = if is_double_precision {
                    (
                        f64::from_bits(vector_registers[first_source_register]),
                        f64::from_bits(vector_registers[second_source_register]),
                    )
                } else {
                    (
                        f64::from(f32::from_bits(
                            vector_registers[first_source_register] as u32,
                        )),
                        f64::from(f32::from_bits(
                            vector_registers[second_source_register] as u32,
                        )),
                    )
                };
                let comparison_holds = match opcode {
                    0x5e20_e400 => left_value == right_value,
                    0x7e20_e400 => left_value >= right_value,
                    0x7ea0_e400 => left_value > right_value,
                    _ => unreachable!(),
                };
                vector_registers[destination_register] = if comparison_holds {
                    if is_double_precision {
                        u64::MAX
                    } else {
                        u64::from(u32::MAX)
                    }
                } else {
                    0
                };
            } else if (instruction_word & 0xffc0_0000) == 0xd340_0000
                || (instruction_word & 0xffc0_0000) == 0x5300_0000
            {
                // ubfm (64-bit or 32-bit, immr <= imms bitfield extract)
                let is_64_bit = (instruction_word >> 31) != 0;
                let least_significant_bit = (instruction_word >> 16) & 0x3f;
                let most_significant_bit = (instruction_word >> 10) & 0x3f;
                assert!(
                    most_significant_bit >= least_significant_bit,
                    "unexpected ubfm shift form {instruction_word:#010x}"
                );
                let width = most_significant_bit - least_significant_bit + 1;
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                let source_bits = if is_64_bit {
                    integer_registers[first_source_register]
                } else {
                    u64::from(integer_registers[first_source_register] as u32)
                };
                integer_registers[destination_register] =
                    (source_bits >> least_significant_bit) & mask;
            } else if (instruction_word & 0xffe0_0000) == 0x93c0_0000
                || (instruction_word & 0xffe0_0000) == 0x1380_0000
            {
                let is_64_bit = (instruction_word >> 31) != 0;
                let shift = (instruction_word >> 10) & 0x3f;
                assert_eq!(first_source_register, second_source_register);
                integer_registers[destination_register] = if is_64_bit {
                    integer_registers[first_source_register].rotate_right(shift)
                } else {
                    u64::from((integer_registers[first_source_register] as u32).rotate_right(shift))
                };
            } else if (instruction_word & 0x7fc0_0000) == 0x1100_0000
                || (instruction_word & 0x7fc0_0000) == 0x5100_0000
            {
                let is_64_bit = (instruction_word >> 31) != 0;
                let is_subtract = ((instruction_word >> 30) & 1) != 0;
                let immediate = u64::from((instruction_word >> 10) & 0xfff);
                integer_registers[destination_register] = if is_64_bit {
                    if is_subtract {
                        integer_registers[first_source_register].wrapping_sub(immediate)
                    } else {
                        integer_registers[first_source_register].wrapping_add(immediate)
                    }
                } else {
                    let source_value = integer_registers[first_source_register] as u32;
                    let immediate_value = immediate as u32;
                    u64::from(if is_subtract {
                        source_value.wrapping_sub(immediate_value)
                    } else {
                        source_value.wrapping_add(immediate_value)
                    })
                };
            } else if (instruction_word & 0xff00_0000) == 0xb400_0000 {
                let encoded_offset = ((instruction_word >> 5) & 0x7ffff) as i32;
                let word_offset = ((encoded_offset << 13) >> 13) as isize;
                if integer_registers[destination_register] == 0 {
                    program_counter += word_offset;
                    continue;
                }
            } else if (instruction_word & 0xfc00_0000) == 0x1400_0000 {
                let encoded_offset = (instruction_word & 0x03ff_ffff) as i32;
                let word_offset = ((encoded_offset << 6) >> 6) as isize;
                program_counter += word_offset;
                continue;
            } else if (instruction_word & 0xff80_0000) == 0xd280_0000 {
                let halfword_shift = ((instruction_word >> 21) & 3) * 16;
                let immediate = u64::from((instruction_word >> 5) & 0xffff);
                integer_registers[destination_register] = immediate << halfword_shift;
            } else {
                panic!("unsupported A64 word in float test simulator: {instruction_word:#010x}");
            }
            program_counter += 1;
        }
        assert_eq!(
            program_counter as usize,
            words.len(),
            "branched past end of sequence"
        );
        integer_registers[output_register as usize]
    }

    let f64_samples: Vec<(u64, [bool; 5])> = [
        0.0f64,
        -0.0,
        f64::from_bits(1),
        f64::from_bits((1u64 << 63) | 1),
        f64::MIN_POSITIVE,
        1.5,
        -42.25,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0x7ff0_0000_0000_0001),
        f64::from_bits(0xfff8_0000_0000_0001),
    ]
    .into_iter()
    .map(|sample| {
        (
            sample.to_bits(),
            [
                sample.is_nan(),
                sample.is_finite(),
                sample.is_normal(),
                sample.is_infinite(),
                sample.is_subnormal(),
            ],
        )
    })
    .collect();
    let f32_samples: Vec<(u64, [bool; 5])> = [
        0.0f32,
        -0.0,
        f32::from_bits(1),
        f32::from_bits((1u32 << 31) | 1),
        f32::MIN_POSITIVE,
        1.5,
        -42.25,
        f32::MAX,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
        f32::from_bits(0x7f80_0001),
        f32::from_bits(0xffc0_0001),
    ]
    .into_iter()
    .map(|sample| {
        // Populate dirty upper 32 bits to verify f32 ignores bits [63:32].
        (
            0xdead_beef_0000_0000u64 | u64::from(sample.to_bits()),
            [
                sample.is_nan(),
                sample.is_finite(),
                sample.is_normal(),
                sample.is_infinite(),
                sample.is_subnormal(),
            ],
        )
    })
    .collect();

    for (predicate_index, (predicate_operation, expected_bytes)) in [
        (IeeeFloatArithmeticOperation::IsNan, 16usize),
        (IeeeFloatArithmeticOperation::IsFinite, 16),
        (IeeeFloatArithmeticOperation::IsNormal, 20),
        (IeeeFloatArithmeticOperation::IsInfinite, 28),
        (IeeeFloatArithmeticOperation::IsSubnormal, 28),
    ]
    .into_iter()
    .enumerate()
    {
        for (format, samples) in [
            (IeeeFloatFormat::Binary32, f32_samples.as_slice()),
            (IeeeFloatFormat::Binary64, f64_samples.as_slice()),
        ] {
            let form = IeeeFloatArithmeticForm {
                operation: predicate_operation,
                format,
            };
            for (register_pair, source_register, destination_register) in
                [(&["x1", "x2"][..], 1u8, 2u8), (&["x0", "x0"][..], 0, 0)]
            {
                let encoded = Form(
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                    MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
                )
                .encode(register_pair)
                .unwrap();
                assert_eq!(encoded.bytes().len(), expected_bytes, "{form:?}");
                for &(sample_bits, flags) in samples {
                    let actual = execute_float_instructions(
                        encoded.bytes(),
                        &[(source_register, sample_bits)],
                        destination_register,
                    );
                    assert_eq!(
                        actual,
                        u64::from(flags[predicate_index]),
                        "{form:?} on {sample_bits:#018x} ({register_pair:?})"
                    );
                }
            }
        }
    }

    let compare_holds =
        |comparison: IeeeFloatComparisonOperation, left: f64, right: f64| match comparison {
            IeeeFloatComparisonOperation::Equal => left == right,
            IeeeFloatComparisonOperation::NotEqual => left != right,
            IeeeFloatComparisonOperation::Less => left < right,
            IeeeFloatComparisonOperation::LessOrEqual => left <= right,
            IeeeFloatComparisonOperation::Greater => left > right,
            IeeeFloatComparisonOperation::GreaterOrEqual => left >= right,
        };
    let compare_values = [0.0f64, -0.0, -1.0, 1.0, f64::INFINITY, f64::NAN];
    for comparison in [
        IeeeFloatComparisonOperation::Equal,
        IeeeFloatComparisonOperation::NotEqual,
        IeeeFloatComparisonOperation::Less,
        IeeeFloatComparisonOperation::LessOrEqual,
        IeeeFloatComparisonOperation::Greater,
        IeeeFloatComparisonOperation::GreaterOrEqual,
    ] {
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let form = IeeeFloatArithmeticForm {
                operation: IeeeFloatArithmeticOperation::Compare(comparison),
                format,
            };
            let encoded = Form(
                SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
            )
            .encode(&["x1", "x2", "x0"])
            .unwrap();
            assert_eq!(encoded.bytes().len(), 20, "{form:?}");
            for &left_value in &compare_values {
                for &right_value in &compare_values {
                    let expected = compare_holds(comparison, left_value, right_value);
                    let (left_bits, right_bits) = if format == IeeeFloatFormat::Binary64 {
                        (left_value.to_bits(), right_value.to_bits())
                    } else {
                        (
                            0xaaaa_0000_0000_0000 | u64::from((left_value as f32).to_bits()),
                            0x5555_0000_0000_0000 | u64::from((right_value as f32).to_bits()),
                        )
                    };
                    let actual = execute_float_instructions(
                        encoded.bytes(),
                        &[(1, left_bits), (2, right_bits)],
                        0,
                    );
                    assert_eq!(
                        actual,
                        u64::from(expected),
                        "{form:?} on ({left_value:?}, {right_value:?})"
                    );
                }
            }
        }
    }
}

#[test]
fn count_ones_u64_and_u32_encode_exact_neon_words_and_reject_bad_operands() {
    // fmov, cnt, addv and umov. Only the register width of the fmov changes.
    let registers = &["x1", "x2"];
    form!(CountOnesU64).check_words(
        registers,
        &[0x9e67_003f, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2],
    );
    form!(CountOnesU32).check_words(
        registers,
        &[0x1e27_003f, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2],
    );
    assert!(form!(CountOnesU64).encode(&["q0", "x2"]).is_err());
}

#[test]
fn packed_clmul_step_and_xor_avoid_clobbering_live_operands() {
    // Step with left == q16 (which previously collided with scratch 16 + (16 & 7) == 16):
    // pmull must write a scratch distinct from q16, q0, q1 so pmull2 reads intact q16.
    let step_encoded =
        form!(PackedClmulStepU64x2Reg).check_variant_roundtrip(0, &["q16", "q0", "q1"]);
    let step_words = words_of(step_encoded.bytes());
    assert_eq!(step_words.len(), 3);
    let scratch = (step_words[0] & 31) as u8;
    assert!((16..24).contains(&scratch));
    assert!(!matches!(scratch, 16 | 0 | 1));
    assert_eq!(step_words[1] & 31, 1);
    assert_eq!((step_words[2] >> 16) & 31, u32::from(scratch));

    // Xor with left == q16 and dst == xor == q17:
    // pmull and pmull2 must both write distinct scratches outside {q16, q0, q17},
    // leaving q17 intact for eor3.
    let xor_encoded =
        form!(PackedClmulXorU64x2Reg).check_variant_roundtrip(0, &["q16", "q0", "q17", "q17"]);
    let xor_words = words_of(xor_encoded.bytes());
    assert_eq!(xor_words.len(), 3);
    let low_scratch = (xor_words[0] & 31) as u8;
    let high_scratch = (xor_words[1] & 31) as u8;
    assert!((16..24).contains(&low_scratch) && (16..24).contains(&high_scratch));
    assert_ne!(low_scratch, high_scratch);
    for operand in [16_u8, 0, 17] {
        assert_ne!(low_scratch, operand);
        assert_ne!(high_scratch, operand);
    }
    // eor3 Vd.16B, Vn.16B, Vm.16B, Va.16B -> Rd=17, Rn=high_scratch, Rm=low_scratch, Ra=17
    assert_eq!(xor_words[2] & 31, 17);
    assert_eq!((xor_words[2] >> 5) & 31, u32::from(high_scratch));
    assert_eq!((xor_words[2] >> 10) & 31, 17);
    assert_eq!((xor_words[2] >> 16) & 31, u32::from(low_scratch));
}

#[test]
fn multi_word_neon_macro_ops_never_clobber_live_inputs_or_undeclared_registers() {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum RegisterProvenance {
        Unassigned,
        InputMask(u8),
        Computed,
    }

    fn decode_neon_word_reads_and_write(word: u32) -> (Vec<u8>, u8, bool) {
        let destination_register = (word & 31) as u8;
        let first_source_register = ((word >> 5) & 31) as u8;
        let second_source_register = ((word >> 16) & 31) as u8;
        let third_source_register = ((word >> 10) & 31) as u8;

        // `mov.16b vd, vn` encoded as `orr vd.16b, vn.16b, vn.16b`
        if (word & 0xffff_fc00) == 0x4ea0_1c00 && first_source_register == second_source_register {
            return (vec![first_source_register], destination_register, true);
        }
        // `movi` immediate (no vector source registers)
        if (word & 0x9ff8_fc00) == 0x0f00_e400 || (word & 0xffff_ffe0) == 0x4f04_e5e0 {
            return (vec![], destination_register, false);
        }
        // `eor3.16b vd, vn, vm, va`
        if (word & 0xff00_8000) == 0xce00_0000 {
            return (
                vec![
                    first_source_register,
                    second_source_register,
                    third_source_register,
                ],
                destination_register,
                false,
            );
        }
        // 2-register `tbl.16b vd, {vn, vn+1}, vm`
        if (word & 0xffe0_fc00) == 0x4e00_2000 {
            return (
                vec![
                    first_source_register,
                    (first_source_register + 1) & 31,
                    second_source_register,
                ],
                destination_register,
                false,
            );
        }
        // 1-register `tbl.16b vd, {vn}, vm`
        if (word & 0xffe0_fc00) == 0x4e00_0000 {
            return (
                vec![first_source_register, second_source_register],
                destination_register,
                false,
            );
        }
        // Accumulating ops that read `rd` in addition to `rn` and `rm`:
        // mla/mls/fmla/udot/sdot/smlal/smlal2/umlal/umlal2
        let three_register_opcode = word & 0xffe0_fc00;
        if matches!(
            three_register_opcode,
            0x4ea0_9400
                | 0x4e60_9400
                | 0x6e60_9400
                | 0x0e60_8000
                | 0x4e60_8000
                | 0x2e20_8000
                | 0x6e20_8000
                | 0x4e20_cc00
                | 0x4e60_cc00
                | 0x4e80_9400
                | 0x6e80_9400
        ) {
            return (
                vec![
                    first_source_register,
                    second_source_register,
                    destination_register,
                ],
                destination_register,
                false,
            );
        }
        // High-half narrowing instructions read the low 64 bits of `rd` + `rn`
        let two_register_opcode = word & 0xffff_fc00;
        let shift_opcode = word & 0xff80_fc00;
        if matches!(two_register_opcode, 0x4e61_4800 | 0x4e21_4800)
            || matches!(shift_opcode, 0x4f00_9c00 | 0x4f00_8400)
        {
            return (
                vec![first_source_register, destination_register],
                destination_register,
                false,
            );
        }
        // 1-source NEON ops (`uxtl`/`sxtl`/`uxtl2`/`sxtl2`/`addlp`/`dup`/low narrow)
        if matches!(
            two_register_opcode,
            0x2f08_a400
                | 0x0f08_a400
                | 0x6f08_a400
                | 0x4f08_a400
                | 0x4e60_2800
                | 0x6e60_2800
                | 0x4e08_0400
                | 0x0e61_4800
                | 0x0e21_4800
        ) || matches!(shift_opcode, 0x0f00_9c00 | 0x0f00_8400)
        {
            return (vec![first_source_register], destination_register, false);
        }
        // `ext.16b vd, vn, vm, #imm` or default 2-source NEON RRR (`pmull`, `pmull2`, `eor`, `and`, `add`, `mul`, `smull`, `umull`, `uzp`, `addp`, `sqadd`)
        (
            vec![first_source_register, second_source_register],
            destination_register,
            false,
        )
    }

    fn verify_no_input_clobber(
        form: Form,
        variant: u32,
        input_registers: &[u8],
        destination_register: u8,
        declared_scratch_start: u8,
        declared_scratch_count: u8,
    ) {
        let mut operand_names: Vec<String> = input_registers
            .iter()
            .map(|register_index| format!("q{register_index}"))
            .collect();
        operand_names.push(format!("q{destination_register}"));
        let operand_name_refs: Vec<&str> = operand_names.iter().map(String::as_str).collect();
        let encoded = form.check_variant_roundtrip(variant, &operand_name_refs);

        let mut provenance = [RegisterProvenance::Unassigned; 32];
        for (input_index, &register) in input_registers.iter().enumerate() {
            let bit = 1_u8 << input_index;
            provenance[usize::from(register)] = match provenance[usize::from(register)] {
                RegisterProvenance::InputMask(existing) => {
                    RegisterProvenance::InputMask(existing | bit)
                }
                RegisterProvenance::Unassigned | RegisterProvenance::Computed => {
                    RegisterProvenance::InputMask(bit)
                }
            };
        }
        let mut inputs_seen_mask = 0_u8;
        let expected_inputs_mask = (1_u8 << input_registers.len()) - 1;
        let scratch_end = declared_scratch_start + declared_scratch_count;

        for (word_index, word) in words_of(encoded.bytes()).into_iter().enumerate() {
            let (reads, written_register, is_move) = decode_neon_word_reads_and_write(word);
            let mut moved_value = RegisterProvenance::Computed;
            for read_register in reads {
                match provenance[usize::from(read_register)] {
                    RegisterProvenance::Unassigned => {
                        panic!(
                            "{:?} (inputs={input_registers:?} dst={destination_register}) word {word_index} (0x{word:08x}) reads unassigned v{read_register}",
                            form.0
                        );
                    }
                    RegisterProvenance::InputMask(mask) => {
                        if is_move {
                            moved_value = RegisterProvenance::InputMask(mask);
                        } else {
                            inputs_seen_mask |= mask;
                        }
                    }
                    RegisterProvenance::Computed => {}
                }
            }
            let in_scratch =
                written_register >= declared_scratch_start && written_register < scratch_end;
            assert!(
                written_register == destination_register || in_scratch,
                "{:?} (inputs={input_registers:?} dst={destination_register}) word {word_index} (0x{word:08x}) writes undeclared v{written_register}",
                form.0
            );
            provenance[usize::from(written_register)] = if is_move {
                moved_value
            } else {
                RegisterProvenance::Computed
            };
        }
        assert_eq!(
            inputs_seen_mask, expected_inputs_mask,
            "{:?} (inputs={input_registers:?} dst={destination_register}) clobbered an input before reading it (seen=0b{inputs_seen_mask:b}, expected=0b{expected_inputs_mask:b})",
            form.0
        );
    }

    let check_binary_pool = |pool: &[u8], forms: &[(Form, u8, u8)]| {
        for &left in pool {
            for &right in pool {
                for &destination_register in pool {
                    for &(form, scratch_start, scratch_count) in forms {
                        verify_no_input_clobber(
                            form,
                            0,
                            &[left, right],
                            destination_register,
                            scratch_start,
                            scratch_count,
                        );
                    }
                }
            }
        }
    };
    let check_ternary_pool = |pool: &[u8], forms: &[(Form, u32, u8, u8)]| {
        for &first in pool {
            for &second in pool {
                for &third in pool {
                    for &destination_register in pool {
                        for &(form, variant, scratch_start, scratch_count) in forms {
                            verify_no_input_clobber(
                                form,
                                variant,
                                &[first, second, third],
                                destination_register,
                                scratch_start,
                                scratch_count,
                            );
                        }
                    }
                }
            }
        }
    };
    check_binary_pool(
        &[0, 16, 17, 18, 23],
        &[(form!(PackedClmulStepU64x2Reg), 16, 8)],
    );
    check_ternary_pool(
        &[0, 16, 17, 23],
        &[(form!(PackedClmulXorU64x2Reg), 0, 16, 8)],
    );
    check_binary_pool(
        &[0, 28, 29, 30, 31],
        &[
            (form!(PackedTblU8x16RawReg), 29, 3),
            (form!(PackedMulHighI16x8Reg), 28, 4),
            (form!(PackedMulAddWordsToI32x4Reg), 28, 4),
            (form!(PackedMulAddBytesU8I8SatToI16x8Reg), 28, 4),
            (form!(PackedPackI32x4PairToI16x8SaturatingReg), 30, 2),
            (
                form!(PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 16 }),
                30,
                2,
            ),
        ],
    );
    check_ternary_pool(
        &[0, 27, 28, 30, 31],
        &[
            (form!(PackedMulAddI32x4Reg), 0, 28, 4),
            (form!(PackedUdotAddU8x16ToU32x4Reg), 1, 27, 5),
            (form!(PackedTableLookup2U8x16Reg), 0, 28, 4),
        ],
    );
}

#[test]
fn packed_lane_to_gpr_encodes_umov_and_smov_and_refuses_impossible_lanes() {
    // Words cross-checked against the system assembler (`clang -arch arm64`).
    for (lane_bytes, lane_index, sign_extend, register_names, word) in [
        (2_u8, 3_u8, false, &["q0", "x1"][..], 0x0e0e_3c01_u32), // umov w1, v0.h[3]
        (1, 15, true, &["q5", "x2"], 0x4e1f_2ca2),               // smov x2, v5.b[15]
        (8, 1, false, &["q7", "x3"], 0x4e18_3ce3),               // umov x3, v7.d[1]
        (4, 2, true, &["q1", "x4"], 0x4e14_2c24),                // smov x4, v1.s[2]
        (4, 3, false, &["q2", "x5"], 0x0e1c_3c45),               // umov w5, v2.s[3]
        (1, 0, false, &["q9", "x6"], 0x0e01_3d26),               // umov w6, v9.b[0]
        (2, 7, true, &["q3", "x7"], 0x4e1e_2c67),                // smov x7, v3.h[7]
    ] {
        form!(PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend
        })
        .check_bits(register_names, &[word]);
    }
    // Reject out-of-bounds lanes, unsupported widths and sign-extending a 64-bit lane.
    for (lane_bytes, lane_index, sign_extend) in [
        (1, 16, false),
        (2, 8, false),
        (4, 4, true),
        (8, 2, false),
        (8, 0, true),
        (3, 0, false),
        (16, 0, false),
    ] {
        let operation = form!(PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend
        });
        assert_eq!(
            operation.encode(&["q0", "x1"]),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "{:?}",
            operation.0
        );
    }
    let valid = form!(PackedLaneToGpr {
        lane_bytes: 2,
        lane_index: 1,
        sign_extend: false
    });
    assert_eq!(
        valid.encode(&["x0", "q1"]),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        valid.encode(&["q0"]),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        Form(valid.0, MachineAlternativeFamily::PackedToGpr64).encode(&["q0", "x1"]),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_mul_sub_i32x4_encodes_mls_4s() {
    let subtract = form!(PackedMulSubI32x4Reg);
    let tied = &["q0", "q1", "q2", "q2"];
    subtract.check_words(tied, &[0x6ea1_9402]);
    assert_eq!(
        Form(subtract.0, MachineAlternativeFamily::PackedMulAddI32x4Reg).encode(tied),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
    // d == a: mov v31, vc; mls v31, va, vb; mov vd, v31.
    subtract.check_words(
        &["q0", "q1", "q2", "q0"],
        &[0x4ea2_1c5f, 0x6ea1_941f, 0x4ebf_1fe0],
    );
}

#[test]
fn packed_widen_mul_32_to_64_encodes_smull_umull_smlal_umlal_2d() {
    // Reference words assembled with clang -arch arm64. Each valid form
    // must reject the corresponding 16-bit widening alternative.
    for (operation, word) in [
        (form!(PackedWidenMulI32x2ToI64x2Reg), 0x0ea2_c023),
        (form!(PackedWidenMulHighI32x4ToI64x2Reg), 0x4ea2_c023),
        (form!(PackedWidenMulU32x2ToU64x2Reg), 0x2ea2_c023),
        (form!(PackedWidenMulHighU32x4ToU64x2Reg), 0x6ea2_c023),
    ] {
        let registers = &["q1", "q2", "q3"];
        operation.check_bits(registers, &[word]);
        assert_eq!(
            Form(
                operation.0,
                MachineAlternativeFamily::PackedWidenMulI16x4ToI32x4Reg
            )
            .encode(registers),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }
    for (operation, word) in [
        (form!(PackedWidenMulAddI32x2ToI64x2Reg), 0x0ea2_8023),
        (form!(PackedWidenMulAddHighI32x4ToI64x2Reg), 0x4ea2_8023),
        (form!(PackedWidenMulAddU32x2ToU64x2Reg), 0x2ea2_8023),
        (form!(PackedWidenMulAddHighU32x4ToU64x2Reg), 0x6ea2_8023),
    ] {
        let tied = &["q1", "q2", "q3", "q3"];
        operation.check_bits(tied, &[word]);
        assert_eq!(
            Form(
                operation.0,
                MachineAlternativeFamily::PackedWidenMulAddI16x4ToI32x4Reg
            )
            .encode(tied),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }

    // Untied and aliased smlal.2d destinations.
    let accumulate = form!(PackedWidenMulAddI32x2ToI64x2Reg);
    accumulate.check_words(&["q1", "q2", "q3", "q4"], &[0x4ea3_1c64, 0x0ea2_8024]);
    accumulate.check_words(
        &["q1", "q2", "q3", "q1"],
        &[0x4ea3_1c7f, 0x0ea2_803f, 0x4ebf_1fe1],
    );
}

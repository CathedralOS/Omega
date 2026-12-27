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

fn test_obligation_id() -> ObligationId {
    ObligationId::new(1).unwrap()
}

fn accepted_obligation_fact() -> AcceptedObligationFactIdentity {
    AcceptedObligationFactIdentity::from_bytes([3; 32])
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
        let add = SelectedInstructionKind::ExactAddI64Immediate {
            immediate,
            obligation: test_obligation_id(),
            accepted_fact: accepted_obligation_fact(),
        };
        let subtract = SelectedInstructionKind::WrappingSubtractI64Immediate { immediate };
        let compare = SelectedInstructionKind::CompareI64Immediate { immediate };
        for (kind, family, registers) in [
            (
                add,
                MachineAlternativeFamily::ExactAddI64Immediate,
                &arithmetic,
            ),
            (
                subtract,
                MachineAlternativeFamily::WrappingSubtractI64Immediate,
                &arithmetic,
            ),
            (
                compare,
                MachineAlternativeFamily::CompareI64Immediate,
                &comparison,
            ),
        ] {
            let encoded = encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(family),
                registers,
            )
            .unwrap();
            assert_eq!(encoded.bytes().len(), 4);
            actual.extend_from_slice(encoded.bytes());
        }
    }
    if let Some(path) = std::env::var_os("OMEGA_AARCH64_GNU_IMMEDIATES") {
        let reference = std::fs::read(path).unwrap();
        assert_eq!(actual.len(), reference.len());
        for (index, (bytes, expected)) in actual
            .as_chunks::<4>()
            .0
            .iter()
            .zip(reference.as_chunks::<4>().0)
            .enumerate()
        {
            assert_eq!(bytes, expected, "GNU as word {index}");
        }
    }
    let checksum = actual.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
    });
    assert_eq!(checksum, 0x8b5c_934b_0eb5_78c9);
    for value in [4097, 8191, 4096 << 12, u128::MAX] {
        let kind = SelectedInstructionKind::WrappingSubtractI64Immediate {
            immediate: IntegerValue::Unsigned(value),
        };
        assert!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::WrappingSubtractI64Immediate),
                &arithmetic
            )
            .is_err()
        );
    }
    for offset in [4097, -4097, i32::MIN] {
        let kind = SelectedInstructionKind::WrappingAddI64Immediate { offset };
        assert!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::WrappingAddI64Immediate),
                &arithmetic
            )
            .is_err()
        );
    }
}

#[test]
fn scalar_forms_match_golden_words_and_reject_bit_flips() {
    let extend_thirteen = |sign| {
        let integer = semantic_vocabulary::ClosedIntegerType::new(sign, 13).unwrap();
        SelectedInstructionKind::ExtendIntegerWord(
            selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
        )
    };
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

    let register_model = physical_register_model();
    #[rustfmt::skip]
    let cases: Vec<(SelectedInstructionKind, MachineAlternativeFamily, &[&str], &[u32], bool)> = vec![
        (SelectedInstructionKind::AtomicFence, MachineAlternativeFamily::AtomicFence, &[], &[0xd503_3fbf], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::CpuPause }, MachineAlternativeFamily::CpuPause, &[], &[0xd503_203f], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::PrefetchRead { streaming: false } }, MachineAlternativeFamily::PrefetchRead, &["x3"], &[0xf980_0060], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::PrefetchRead { streaming: true } }, MachineAlternativeFamily::PrefetchRead, &["x4"], &[0xf980_0081], false),
        (SelectedInstructionKind::Crash, MachineAlternativeFamily::Crash, &[], &[0xd420_0000], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Load) }, MachineAlternativeFamily::MemoryFence, &[], &[0xd503_3dbf], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Store) }, MachineAlternativeFamily::MemoryFence, &[], &[0xd503_3ebf], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Full) }, MachineAlternativeFamily::MemoryFence, &[], &[0xd503_3fbf], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::SystemRead(SystemRegister::SctlrEl1) }, MachineAlternativeFamily::SystemRegisterRead, &["x3"], &[0xd538_1003], false),
        (SelectedInstructionKind::RegisterAccess { operation: RegisterOperation::SystemWrite(SystemRegister::TpidrEl1) }, MachineAlternativeFamily::SystemRegisterWrite, &["x4"], &[0xd518_d084], false),
        (SelectedInstructionKind::ReturnUnit, MachineAlternativeFamily::ReturnUnit, &[], &[0xd65f_03c0], false),
        (SelectedInstructionKind::ReturnScalar, MachineAlternativeFamily::ReturnScalar, &["x0"], &[0xd65f_03c0], false),
        (SelectedInstructionKind::ReturnScalar, MachineAlternativeFamily::ReturnScalar, &["d0"], &[0xd65f_03c0], false),
        (SelectedInstructionKind::ReturnAggregate { fragment_count: 2 }, MachineAlternativeFamily::ReturnAggregate, &["x0", "x1"], &[0xd65f_03c0], false),
        (SelectedInstructionKind::MaterializeBooleanEqual, MachineAlternativeFamily::MaterializeBooleanEqual, &["x2"], &[0x9a9f_17e2], false),
        (SelectedInstructionKind::MaterializeBooleanNotEqual, MachineAlternativeFamily::MaterializeBooleanNotEqual, &["x2"], &[0x9a9f_07e2], false),
        (SelectedInstructionKind::MaterializeBooleanU64LessThan, MachineAlternativeFamily::MaterializeBooleanU64LessThan, &["x2"], &[0x9a9f_27e2], false),
        (SelectedInstructionKind::MaterializeBooleanI64LessThan, MachineAlternativeFamily::MaterializeBooleanI64LessThan, &["x2"], &[0x9a9f_a7e2], false),
        (SelectedInstructionKind::MaterializeBooleanU64LessOrEqual, MachineAlternativeFamily::MaterializeBooleanU64LessOrEqual, &["x2"], &[0x9a9f_87e2], false),
        (SelectedInstructionKind::MaterializeBooleanI64LessOrEqual, MachineAlternativeFamily::MaterializeBooleanI64LessOrEqual, &["x2"], &[0x9a9f_c7e2], false),
        (SelectedInstructionKind::MaterializeI64 { value: IntegerValue::Unsigned(0x1234_0000_5678_9abc) }, MachineAlternativeFamily::MaterializeI64, &["x5"], &[0xd293_5785, 0xf2aa_cf05, 0xf2e2_4685], false),
        (SelectedInstructionKind::ImageAddress { reference: SelectedImageAddressReference::RetainedEntryStorageStart }, MachineAlternativeFamily::ImageAddress, &["x3"], &[0x9000_0003, 0x9100_0063], false),
        (SelectedInstructionKind::CopyI64, MachineAlternativeFamily::CopyI64, &["x1", "x2"], &[0xaa01_03e2], false),
        (SelectedInstructionKind::BitwiseNotI64, MachineAlternativeFamily::BitwiseNotI64, &["x1", "x2"], &[0xaa21_03e2], false),
        (SelectedInstructionKind::TrailingZerosU64, MachineAlternativeFamily::TrailingZerosU64, &["x1", "x2"], &[0xdac0_0022, 0xdac0_1042], false),
        (SelectedInstructionKind::TrailingZerosU32, MachineAlternativeFamily::TrailingZerosU32, &["x1", "x2"], &[0x5ac0_0022, 0x5ac0_1042], false),
        (SelectedInstructionKind::LeadingZerosU64, MachineAlternativeFamily::LeadingZerosU64, &["x1", "x2"], &[0xdac0_1022], false),
        (SelectedInstructionKind::LeadingZerosU32, MachineAlternativeFamily::LeadingZerosU32, &["x1", "x2"], &[0x5ac0_1022], false),
        (SelectedInstructionKind::SwapBytesU64, MachineAlternativeFamily::SwapBytesU64, &["x1", "x2"], &[0xdac0_0c22], false),
        (SelectedInstructionKind::SwapBytesU32, MachineAlternativeFamily::SwapBytesU32, &["x1", "x2"], &[0x5ac0_0822], false),
        (SelectedInstructionKind::ZeroExtendU8, MachineAlternativeFamily::ZeroExtendU8, &["x1", "x2"], &[0xd340_1c22], false),
        (SelectedInstructionKind::ZeroExtendU16, MachineAlternativeFamily::ZeroExtendU16, &["x1", "x2"], &[0xd340_3c22], false),
        (SelectedInstructionKind::ZeroExtendU32, MachineAlternativeFamily::ZeroExtendU32, &["x1", "x2"], &[0xd340_7c22], false),
        (extend_thirteen(Unsigned), MachineAlternativeFamily::ExtendIntegerWord, &["x1", "x2"], &[0xd340_3022], false),
        (extend_thirteen(Signed), MachineAlternativeFamily::ExtendIntegerWord, &["x1", "x1"], &[0x9340_3021], false),
        (SelectedInstructionKind::SignExtendI8, MachineAlternativeFamily::SignExtendI8, &["x1", "x2"], &[0x9340_1c22], false),
        (SelectedInstructionKind::SignExtendI16, MachineAlternativeFamily::SignExtendI16, &["x1", "x2"], &[0x9340_3c22], false),
        (SelectedInstructionKind::SignExtendI32, MachineAlternativeFamily::SignExtendI32, &["x1", "x2"], &[0x9340_7c22], false),
        (SelectedInstructionKind::CompareI64Zero, MachineAlternativeFamily::CompareI64Zero, &["x3"], &[0xf100_007f], true),
        (SelectedInstructionKind::CompareI64Immediate { immediate: IntegerValue::Unsigned(42) }, MachineAlternativeFamily::CompareI64Immediate, &["x3"], &[0xf100_a87f], true),
        (SelectedInstructionKind::CompareI64, MachineAlternativeFamily::CompareI64, &["x1", "x2"], &[0xeb02_003f], true),
        (
            SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: 10,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            MachineAlternativeFamily::ConditionalCompareI64Immediate,
            &["x0"],
            &[0xfa4a_1804],
            true,
        ),
        (
            SelectedInstructionKind::ConditionalCompareI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
                nzcv: 0,
            },
            MachineAlternativeFamily::ConditionalCompareI64,
            &["x3", "x5"],
            &[0xfa45_0060],
            true,
        ),
        (SelectedInstructionKind::ByteViewAddress, MachineAlternativeFamily::ByteViewAddress, &["x1", "x2", "x3"], &[0x8b02_0023], false),
        (SelectedInstructionKind::AddShiftedLeftI64 { shift: 1 }, MachineAlternativeFamily::AddShiftedLeftI64, &["x1", "x2", "x3"], &[0x8b02_0423], false),
        (SelectedInstructionKind::AddShiftedLeftI64 { shift: 4 }, MachineAlternativeFamily::AddShiftedLeftI64, &["x1", "x2", "x3"], &[0x8b02_1023], false),
        (SelectedInstructionKind::WrappingAddI64, MachineAlternativeFamily::WrappingAddI64, &["x1", "x2", "x3"], &[0x8b02_0023], false),
        (SelectedInstructionKind::WrappingSubtractI64, MachineAlternativeFamily::WrappingSubtractI64, &["x1", "x2", "x3"], &[0xcb02_0023], false),
        (SelectedInstructionKind::WrappingMultiplyI64, MachineAlternativeFamily::WrappingMultiplyI64, &["x1", "x2", "x3"], &[0x9b02_7c23], false),
        (SelectedInstructionKind::MultiplyAddI64, MachineAlternativeFamily::MultiplyAddI64, &["x1", "x2", "x4", "x3"], &[0x9b02_1023], false),
        (SelectedInstructionKind::BitwiseAndI64, MachineAlternativeFamily::BitwiseAndI64, &["x1", "x2", "x3"], &[0x8a02_0023], false),
        (SelectedInstructionKind::BitwiseOrI64, MachineAlternativeFamily::BitwiseOrI64, &["x1", "x2", "x3"], &[0xaa02_0023], false),
        (SelectedInstructionKind::BitwiseXorI64, MachineAlternativeFamily::BitwiseXorI64, &["x1", "x2", "x3"], &[0xca02_0023], false),
        (SelectedInstructionKind::ExactAddI64Immediate { immediate: IntegerValue::Unsigned(16), obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactAddI64Immediate, &["x1", "x2"], &[0x9100_4022], false),
        (SelectedInstructionKind::ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(16), obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactSubtractI64Immediate, &["x1", "x2"], &[0xd100_4022], false),
        (SelectedInstructionKind::WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(55) }, MachineAlternativeFamily::WrappingSubtractI64Immediate, &["x1", "x2"], &[0xd100_dc22], false),
        (SelectedInstructionKind::ExactAddI64Immediate { immediate: IntegerValue::Unsigned(4096), obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactAddI64Immediate, &["x1", "x2"], &[0x9140_0422], false),
        (SelectedInstructionKind::ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12), obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactSubtractI64Immediate, &["x1", "x2"], &[0xd17f_fc22], false),
        (SelectedInstructionKind::WrappingAddI64Immediate { offset: 42 << 12 }, MachineAlternativeFamily::WrappingAddI64Immediate, &["x30", "x30"], &[0x9140_abde], false),
        (SelectedInstructionKind::WrappingAddI64Immediate { offset: -(42 << 12) }, MachineAlternativeFamily::WrappingAddI64Immediate, &["x1", "x2"], &[0xd140_a822], false),
        (SelectedInstructionKind::WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(4096) }, MachineAlternativeFamily::WrappingSubtractI64Immediate, &["x1", "x2"], &[0xd140_0422], false),
        (SelectedInstructionKind::CompareI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12) }, MachineAlternativeFamily::CompareI64Immediate, &["x0"], &[0xf17f_fc1f], true),
        (SelectedInstructionKind::ExactDivideU64 { obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactDivideU64, &["x9", "x10", "x11"], &[0x9aca_092b], false),
        (SelectedInstructionKind::MultiplyHighU64, MachineAlternativeFamily::MultiplyHighU64, &["x9", "x10", "x11"], &[0x9bca_7d2b], false),
        (SelectedInstructionKind::MultiplyHighI64, MachineAlternativeFamily::MultiplyHighI64, &["x9", "x10", "x11"], &[0x9b4a_7d2b], false),
        (SelectedInstructionKind::ExactDivideI64 { obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactDivideI64, &["x9", "x10", "x11"], &[0x9aca_0d2b], false),
        (SelectedInstructionKind::ExactRemainderU64 { obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::ExactRemainderU64, &["x9", "x10", "x11"], &[0x9aca_092b, 0x9b0a_a56b], false),
        (SelectedInstructionKind::WrappingRemainderI64 { obligation: test_obligation_id(), accepted_fact: accepted_obligation_fact() }, MachineAlternativeFamily::WrappingRemainderI64, &["x9", "x10", "x11"], &[0x9aca_0d2b, 0x9b0a_a56b], false),
        (SelectedInstructionKind::WrappingShiftLeftI64, MachineAlternativeFamily::WrappingShiftLeftI64, &["x1", "x2", "x3"], &[0x9ac2_2023], false),
        (SelectedInstructionKind::WrappingShiftRightU64, MachineAlternativeFamily::WrappingShiftRightU64, &["x1", "x2", "x3"], &[0x9ac2_2423], false),
        (SelectedInstructionKind::WrappingShiftRightI64, MachineAlternativeFamily::WrappingShiftRightI64, &["x1", "x2", "x3"], &[0x9ac2_2823], false),
    ];
    for (kind, family, register_names, expected, writes_nzcv) in cases {
        let operands = register_view_ids(register_model, register_names);
        let alternative = machine_alternative_key(family);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(expected), "{kind:?}");
        assert_eq!(encoded.footprint().writes_nzcv, writes_nzcv, "{kind:?}");
        validate_aarch64_selected_form_encoding(
            register_model,
            kind,
            alternative,
            &operands,
            encoded.bytes(),
        )
        .unwrap();
        rejects_every_bit_flip(
            register_model,
            kind,
            alternative,
            &operands,
            encoded.bytes(),
        );
    }
    let same_register_operands = register_view_ids(register_model, &["x1", "x1"]);
    let same_register_copy = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CopyI64,
        machine_alternative_key(MachineAlternativeFamily::CopyI64),
        &same_register_operands,
    )
    .unwrap();
    assert!(same_register_copy.bytes().is_empty());
    validate_aarch64_selected_form_encoding(
        register_model,
        SelectedInstructionKind::CopyI64,
        machine_alternative_key(MachineAlternativeFamily::CopyI64),
        &same_register_operands,
        &[],
    )
    .unwrap();
    assert!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::CopyI64,
            machine_alternative_key(MachineAlternativeFamily::CopyI64),
            &same_register_operands,
            &little_endian_bytes(&[0xaa01_03e1]),
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::ReturnScalar,
            machine_alternative_key(MachineAlternativeFamily::ReturnScalar),
            &register_view_ids(register_model, &["x1"])
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::ExactRemainderU64 {
                obligation: test_obligation_id(),
                accepted_fact: accepted_obligation_fact()
            },
            machine_alternative_key(MachineAlternativeFamily::ExactRemainderU64),
            &register_view_ids(register_model, &["x1", "x2", "x1"])
        )
        .is_err()
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(4097)
            },
            machine_alternative_key(MachineAlternativeFamily::CompareI64Immediate),
            &register_view_ids(register_model, &["x0"])
        ),
        Err(Aarch64SelectedFormEncodingError::ImmediateOutsideU12)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: 32,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            machine_alternative_key(MachineAlternativeFamily::ConditionalCompareI64Immediate),
            &register_view_ids(register_model, &["x0"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::ConditionalCompareI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
                nzcv: 16,
            },
            machine_alternative_key(MachineAlternativeFamily::ConditionalCompareI64),
            &register_view_ids(register_model, &["x0", "x1"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedAddI16x8,
            machine_alternative_key(MachineAlternativeFamily::CopyI64),
            &[]
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Jump,
            machine_alternative_key(MachineAlternativeFamily::Jump),
            &[]
        ),
        Err(Aarch64SelectedFormEncodingError::LayoutDependentForm)
    );
}

#[test]
fn saturating_forms_match_all_forty_clang_golden_vectors() {
    let register_model = physical_register_model();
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
        let (kind, family) = match operation {
            SaturatingOperation::Add => (
                SelectedInstructionKind::SaturatingAdd { carrier },
                MachineAlternativeFamily::SaturatingAdd(carrier),
            ),
            SaturatingOperation::Subtract => (
                SelectedInstructionKind::SaturatingSubtract { carrier },
                MachineAlternativeFamily::SaturatingSubtract(carrier),
            ),
            SaturatingOperation::Divide => (
                SelectedInstructionKind::SaturatingDivide {
                    carrier,
                    obligation: test_obligation_id(),
                    accepted_fact: accepted_obligation_fact(),
                },
                MachineAlternativeFamily::SaturatingDivide(carrier),
            ),
            SaturatingOperation::Remainder => (
                SelectedInstructionKind::SaturatingRemainder {
                    carrier,
                    obligation: test_obligation_id(),
                    accepted_fact: accepted_obligation_fact(),
                },
                MachineAlternativeFamily::SaturatingRemainder(carrier),
            ),
            SaturatingOperation::Multiply => (
                SelectedInstructionKind::SaturatingMultiply { carrier },
                MachineAlternativeFamily::SaturatingMultiply(carrier),
            ),
        };
        let operand_count = SaturatingRealization::of(operation, carrier).operand_count();
        let operands =
            register_view_ids(register_model, &["x1", "x2", "x3", "x4"][..operand_count]);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes(),
            little_endian_bytes(expected),
            "{operation:?} {carrier:?}"
        );
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            encoded.bytes(),
        );
        if operand_count == 4 {
            assert!(
                encode_aarch64_selected_form(
                    register_model,
                    kind,
                    machine_alternative_key(family),
                    &register_view_ids(register_model, &["x1", "x2", "x3", "x3"])
                )
                .is_err()
            );
        }
    }
}

#[test]
fn trapping_forms_match_all_seventy_two_clang_golden_vectors() {
    let register_model = physical_register_model();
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
        let kind = SelectedInstructionKind::TrappingInteger { form };
        let operands = register_view_ids(
            register_model,
            if form.source_count() == 1 {
                &["x1", "x3", "x4"]
            } else {
                &["x1", "x2", "x3", "x4"]
            },
        );
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::TrappingInteger(form)),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(expected), "{form:?}");
        assert_eq!(
            usize::from(target_aarch64::form_effects::trapping_forms::byte_size(
                form
            )),
            encoded.bytes().len()
        );
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::TrappingInteger(form)),
            &operands,
            encoded.bytes(),
        );
    }
}

#[test]
fn atomic_forms_match_golden_vectors_and_reject_bit_flips() {
    let register_model = physical_register_model();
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
            let kind = SelectedInstructionKind::AtomicAccess { form };
            let operands = register_view_ids(register_model, &["x9", "x10", "x11"]);
            let encoded = encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
                &operands,
            )
            .unwrap();
            let arithmetic_word = if width == AtomicWidth::Bits64 {
                wide_arithmetic_word
            } else {
                narrow_arithmetic_word
            };
            assert_eq!(
                encoded.bytes(),
                little_endian_bytes(&[
                    0xd503_3fbf,
                    load,
                    arithmetic_word,
                    store,
                    0x35ff_ffb1,
                    0xd503_3fbf
                ])
            );
            rejects_every_bit_flip(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
                &operands,
                encoded.bytes(),
            );
        }
    }
    for form in AtomicForm::ALL {
        let kind = SelectedInstructionKind::AtomicAccess { form };
        let operands = match form.operation {
            AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
                register_view_ids(register_model, &["x1", "x2", "x3", "x4", "x5", "x6", "x7"])
            }
            AtomicOperation::Load | AtomicOperation::Store => {
                register_view_ids(register_model, &["x1", "x2"])
            }
            AtomicOperation::CompareExchange => {
                register_view_ids(register_model, &["x9", "x10", "x11", "x12"])
            }
            AtomicOperation::CompareExchangeOnce => {
                register_view_ids(register_model, &["x1", "x2", "x3", "x4", "x5"])
            }
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap => register_view_ids(register_model, &["x9", "x10", "x11"]),
        };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
            &operands,
        )
        .unwrap();
        validate_aarch64_selected_form_encoding(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
            &operands,
            encoded.bytes(),
        )
        .unwrap();
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
            &operands,
            encoded.bytes(),
        );
    }
}

#[test]
fn float_arithmetic_policy_and_bit_transfers_match_golden_words_and_declared_lengths() {
    let register_model = physical_register_model();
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
        let operands = register_view_ids(register_model, register_names);
        let encoded = encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
            machine_alternative_key(MachineAlternativeFamily::NearestIeeeFloatArithmetic(form)),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(expected), "{form:?}");
    }
    for form in IeeeFloatArithmeticForm::ALL {
        let operands = register_view_ids(
            register_model,
            &["x6", "x7", "x30", "x12"][4 - form.operand_count() - 1..],
        );
        let kind = SelectedInstructionKind::NearestIeeeFloatArithmetic { form };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::NearestIeeeFloatArithmetic(form)),
            &operands,
        )
        .unwrap();
        if let MachineSizeKnowledge::ExactBytes(declared_byte_count) =
            target_aarch64::float_sizes::ieee_float_arithmetic_size(form)
        {
            assert_eq!(
                encoded.bytes().len(),
                usize::from(declared_byte_count),
                "{form:?}"
            );
        }
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::NearestIeeeFloatArithmetic(form)),
            &operands,
            encoded.bytes(),
        );
    }
    for form in FloatResultPolicyForm::ALL {
        let operands = register_view_ids(
            register_model,
            if form.can_trap() {
                &["x3", "x4"]
            } else {
                &["x1", "x3", "x4"]
            },
        );
        let kind = SelectedInstructionKind::FloatResultPolicy { form };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::FloatResultPolicy(form)),
            &operands,
        )
        .unwrap();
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
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::FloatResultPolicy(form)),
            &operands,
            encoded.bytes(),
        );
    }
    for (kind, family, register_names, expected) in [
        (
            SelectedInstructionKind::Float32ToBits,
            MachineAlternativeFamily::Float32ToBits,
            &["d3", "x4"],
            0x1e26_0064_u32,
        ),
        (
            SelectedInstructionKind::Float64ToBits,
            MachineAlternativeFamily::Float64ToBits,
            &["d3", "x4"],
            0x9e66_0064,
        ),
        (
            SelectedInstructionKind::BitsToFloat32,
            MachineAlternativeFamily::BitsToFloat32,
            &["x3", "d4"],
            0x1e27_0064,
        ),
        (
            SelectedInstructionKind::BitsToFloat64,
            MachineAlternativeFamily::BitsToFloat64,
            &["x3", "d4"],
            0x9e67_0064,
        ),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            encoded.bytes(),
        );
    }
}

#[test]
fn byte_sequences_and_encoded_scalar_match_golden_bytes_and_reject_mutations() {
    let register_model = physical_register_model();
    let zero_fill_operands = register_view_ids(register_model, &["x0", "x1", "x2"]);
    let zero = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::ZeroBytes,
        machine_alternative_key(MachineAlternativeFamily::ZeroBytes),
        &zero_fill_operands,
    )
    .unwrap();
    assert_eq!(
        zero.bytes(),
        little_endian_bytes(&[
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
        ])
    );
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::ZeroBytes,
        machine_alternative_key(MachineAlternativeFamily::ZeroBytes),
        &zero_fill_operands,
        zero.bytes(),
    );

    let copy_operands = register_view_ids(register_model, &["x0", "x1", "x2", "x3", "x4"]);
    let copy = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CopyBytes,
        machine_alternative_key(MachineAlternativeFamily::CopyBytes),
        &copy_operands,
    )
    .unwrap();
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::CopyBytes,
        machine_alternative_key(MachineAlternativeFamily::CopyBytes),
        &copy_operands,
        copy.bytes(),
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::CopyBytes,
            machine_alternative_key(MachineAlternativeFamily::CopyBytes),
            &register_view_ids(register_model, &["x0", "x1", "x2", "x0", "x4"])
        )
        .is_err()
    );

    let vector_copy = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::VectorCopyBytes,
        machine_alternative_key(MachineAlternativeFamily::VectorCopyBytes),
        &copy_operands,
    )
    .unwrap();
    assert_eq!(vector_copy.bytes().len(), 176);
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::VectorCopyBytes,
        machine_alternative_key(MachineAlternativeFamily::VectorCopyBytes),
        &copy_operands,
        vector_copy.bytes(),
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::VectorCopyBytes,
            machine_alternative_key(MachineAlternativeFamily::VectorCopyBytes),
            &register_view_ids(register_model, &["x0", "x1", "x2", "x0", "x4"])
        )
        .is_err()
    );

    let comparison_operands = register_view_ids(
        register_model,
        &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
    );
    let comparison = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CompareByteSequences,
        machine_alternative_key(MachineAlternativeFamily::CompareByteSequences),
        &comparison_operands,
    )
    .unwrap();
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::CompareByteSequences,
        machine_alternative_key(MachineAlternativeFamily::CompareByteSequences),
        &comparison_operands,
        comparison.bytes(),
    );

    for scan_predicate in ByteSequencePredicate::ALL {
        let kind = SelectedInstructionKind::ScanByteSequence {
            predicate: scan_predicate,
        };
        let scan = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::ScanByteSequence),
            &copy_operands,
        )
        .unwrap();
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::ScanByteSequence),
            &copy_operands,
            scan.bytes(),
        );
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
    let jump = encode_aarch64_selected_jump_form(
        register_model,
        machine_alternative_key(MachineAlternativeFamily::Jump),
        -16,
    )
    .unwrap();
    assert_eq!(jump.bytes(), 0x17ff_fffc_u32.to_le_bytes());
    reject_every_bit_flip(jump.bytes(), "jump", |mutated_bytes| {
        validate_aarch64_selected_jump_form(
            register_model,
            machine_alternative_key(MachineAlternativeFamily::Jump),
            -16,
            mutated_bytes,
        )
        .is_err()
    });
    assert_eq!(
        encode_aarch64_selected_jump_form(
            register_model,
            machine_alternative_key(MachineAlternativeFamily::Jump),
            2
        ),
        Err(Aarch64SelectedFormEncodingError::BranchDisplacementMisaligned)
    );

    for (family, branch_displacement, form, expected) in [
        (
            MachineAlternativeFamily::ConditionalBranchNonZero,
            16,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_0081_u32][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64LessThan,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc3][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchI64LessThan,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_006b][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc2][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_006a][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0043, 0x1403_ffff][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc9][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_0068][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0048, 0x1403_ffff][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0049, 0x1403_ffff][..],
        ),
        (
            MachineAlternativeFamily::ConditionalBranchNonZero,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0040, 0x1403_ffff][..],
        ),
    ] {
        let branch = encode_aarch64_selected_conditional_branch_form(
            register_model,
            machine_alternative_key(family),
            family,
            form,
            branch_displacement,
        )
        .unwrap();
        assert_eq!(branch.bytes(), little_endian_bytes(expected));
        reject_every_bit_flip(branch.bytes(), "branch", |mutated_bytes| {
            validate_aarch64_selected_conditional_branch_form(
                register_model,
                machine_alternative_key(family),
                family,
                form,
                branch_displacement,
                mutated_bytes,
            )
            .is_err()
        });
    }
    let branch_if_nonzero = encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
        register_model,
        register_view_id(register_model, "x5"),
        20,
    )
    .unwrap();
    assert_eq!(branch_if_nonzero.bytes(), 0xb500_00a5_u32.to_le_bytes());
    reject_every_bit_flip(branch_if_nonzero.bytes(), "cbnz", |mutated_bytes| {
        validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
            register_model,
            register_view_id(register_model, "x5"),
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
    let load_32_bits = encode_aarch64_selected_memory_form(
        register_model,
        SelectedInstructionKind::Load32 { byte_offset: 4 },
        machine_alternative_key(MachineAlternativeFamily::Load32),
        &register_view_ids(register_model, &["x1", "x2"]),
        4,
    )
    .unwrap();
    assert_eq!(load_32_bits.bytes(), &[0x22, 0x04, 0x40, 0xb9]);
    let indexed_byte_load = encode_aarch64_selected_memory_form(
        register_model,
        SelectedInstructionKind::Load8Indexed,
        machine_alternative_key(MachineAlternativeFamily::Load8Indexed),
        &register_view_ids(register_model, &["x1", "x2", "x3"]),
        0,
    )
    .unwrap();
    assert_eq!(indexed_byte_load.bytes(), 0x3862_6823_u32.to_le_bytes());
    let packed_load_kind = SelectedInstructionKind::LoadPacked {
        byte_offset: 2,
        width: PackedByteWidth::Three,
    };
    let packed_load_operands = register_view_ids(register_model, &["x1", "x2", "x3"]);
    let packed_load = encode_aarch64_selected_memory_form(
        register_model,
        packed_load_kind,
        machine_alternative_key(MachineAlternativeFamily::LoadPacked3),
        &packed_load_operands,
        2,
    )
    .unwrap();
    reject_every_bit_flip(packed_load.bytes(), "packed", |mutated_bytes| {
        validate_aarch64_selected_memory_form(
            register_model,
            packed_load_kind,
            machine_alternative_key(MachineAlternativeFamily::LoadPacked3),
            &packed_load_operands,
            2,
            mutated_bytes,
        )
        .is_err()
    });
    let store = encode_aarch64_selected_memory_form(
        register_model,
        SelectedInstructionKind::Store {
            byte_offset: 16,
            byte_size: 8,
        },
        machine_alternative_key(MachineAlternativeFamily::Store),
        &register_view_ids(register_model, &["x1", "x2"]),
        16,
    )
    .unwrap();
    assert_eq!(store.bytes(), 0xf900_0822_u32.to_le_bytes());
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let frame_store = encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::Store64 {
            slot,
            byte_offset: 8,
        },
        machine_alternative_key(MachineAlternativeFamily::Store64),
        &register_view_ids(register_model, &["x9", "x10"]),
        64,
        32,
    )
    .unwrap();
    reject_every_bit_flip(frame_store.bytes(), "aligned frame", |mutated_bytes| {
        validate_aarch64_selected_frame_form(
            register_model,
            SelectedInstructionKind::Store64 {
                slot,
                byte_offset: 8,
            },
            machine_alternative_key(MachineAlternativeFamily::Store64),
            &register_view_ids(register_model, &["x9", "x10"]),
            64,
            32,
            mutated_bytes,
        )
        .is_err()
    });

    let boundary_slot = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let save_floating_control = encode_aarch64_selected_floating_control_form(
        register_model,
        SelectedInstructionKind::SaveFloatingControl {
            slot: boundary_slot,
        },
        machine_alternative_key(MachineAlternativeFamily::SaveFloatingControl),
        &[],
        16,
    )
    .unwrap();
    reject_every_bit_flip(save_floating_control.bytes(), "fpcr", |mutated_bytes| {
        validate_aarch64_selected_memory_form(
            register_model,
            SelectedInstructionKind::SaveFloatingControl {
                slot: boundary_slot,
            },
            machine_alternative_key(MachineAlternativeFamily::SaveFloatingControl),
            &[],
            16,
            mutated_bytes,
        )
        .is_err()
    });

    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let hosted_exit = hosted_exit_process::encode_aarch64_selected_hosted_exit_process_form(
            target,
            register_model,
            SelectedInstructionKind::HostedExitProcessI32,
            machine_alternative_key(MachineAlternativeFamily::HostedExitProcessI32),
            &register_view_ids(register_model, &["x1"]),
        )
        .unwrap();
        reject_every_bit_flip(hosted_exit.bytes(), "hosted_exit", |mutated_bytes| {
            hosted_exit_process::validate_aarch64_selected_hosted_exit_process_form(
                target,
                register_model,
                SelectedInstructionKind::HostedExitProcessI32,
                machine_alternative_key(MachineAlternativeFamily::HostedExitProcessI32),
                &register_view_ids(register_model, &["x1"]),
                mutated_bytes,
            )
            .is_err()
        });
        let hosted_write = encode_aarch64_selected_hosted_write_byte_form(
            target,
            register_model,
            SelectedInstructionKind::HostedWriteByteI32 {
                slot: boundary_slot,
            },
            machine_alternative_key(MachineAlternativeFamily::HostedWriteByteI32),
            &register_view_ids(register_model, &["x1"]),
            16,
        )
        .unwrap();
        reject_every_bit_flip(hosted_write.bytes(), "hosted_write", |mutated_bytes| {
            validate_aarch64_selected_hosted_write_byte_form(
                target,
                register_model,
                SelectedInstructionKind::HostedWriteByteI32 {
                    slot: boundary_slot,
                },
                machine_alternative_key(MachineAlternativeFamily::HostedWriteByteI32),
                &register_view_ids(register_model, &["x1"]),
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
    let kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(MachineId::new(7).unwrap()),
    };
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
            machine_alternative_key(MachineAlternativeFamily::CallScalar),
            &operands,
            call_effect,
        )
        .unwrap();
        assert_eq!(call_template.bytes(), &crate::ORDINARY_DIRECT_CALL_BYTES);
        assert_eq!(
            call_template.fixup(),
            scalar_call::canonical_fixup(MachineId::new(7).unwrap())
        );
        assert!(
            validate_aarch64_selected_scalar_call_template(
                target,
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::CallScalar),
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
            let effect = catalog
                .declarations
                .iter()
                .filter(|declaration| {
                    declaration.semantic == selected_instructions::MachineSemanticKind::CallScalar
                })
                .flat_map(|declaration| declaration.alternatives.iter())
                .map(|alternative| &alternative.encoded)
                .find(|effect| {
                    effect.external_operand_reads.len() == arguments.len() - 1
                        && encode_aarch64_selected_scalar_call_template(
                            target,
                            register_model,
                            kind,
                            machine_alternative_key(MachineAlternativeFamily::CallScalar),
                            &views,
                            effect,
                        )
                        .is_ok()
                })
                .expect("register arguments have a matching direct call effect");
            let template = encode_aarch64_selected_scalar_call_template(
                target,
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::CallScalar),
                &views,
                effect,
            )
            .unwrap();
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
    let register_model = physical_register_model();
    let cases: &[(
        SelectedInstructionKind,
        MachineAlternativeFamily,
        &[&str],
        &[u32],
    )] = golden_words! {
        PackedCmpEqU8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_8c00, 0x3d80_0040];
        PackedCmpGtI8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e21_3400, 0x3d80_0040];
        PackedBitAndU8x16 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e21_1c00, 0x3d80_0040];
        PackedMovemaskU8x16 ["x0", "x1", "x9"] => [
            0x3dc0_0000, 0x4f09_0400, 0xd280_4029, 0xf2a1_0089, 0xf2c4_0209, 0xf2f0_0809,
            0x4e08_0d21, 0x4e21_1c00, 0x4f00_0401, 0x4e21_bc00, 0x4e21_bc00, 0x4e21_bc00,
            0xbd00_0020,
        ];
        PackedCmpEqU8x16Reg ["q1", "q2", "q0"] => [0x6e22_8c20];
        PackedCmpGtI8x16Reg ["q1", "q2", "q0"] => [0x4e22_3420];
        PackedAddI16x8Reg ["q1", "q2", "q0"] => [0x4e62_8420];
        PackedSubI16x8Reg ["q1", "q2", "q0"] => [0x6e62_8420];
        PackedMulI16x8Reg ["q1", "q2", "q0"] => [0x4e62_9c20];
        PackedAddU8x16Reg ["q1", "q2", "q0"] => [0x4e22_8420];
        PackedBitXorU64x2Reg ["q1", "q2", "q0"] => [0x6e22_1c20];
        PackedBitOrU8x16Reg ["q1", "q2", "q0"] => [0x4ea2_1c20];
        PackedBitAndU8x16Reg ["q1", "q2", "q0"] => [0x4e22_1c20];
        PackedSubU8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_8400, 0x3d80_0040];
        PackedMinU8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_6c00, 0x3d80_0040];
        PackedMaxU8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_6400, 0x3d80_0040];
        PackedCmpEqU32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ea1_8c00, 0x3d80_0040];
        PackedCmpGtI32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ea1_3400, 0x3d80_0040];
        PackedSubU8x16Reg ["q1", "q2", "q0"] => [0x6e22_8420];
        PackedMinU8x16Reg ["q1", "q2", "q0"] => [0x6e22_6c20];
        PackedTblU8x16RawReg ["q1", "q2", "q0"] => [0x4f04_e5ff, 0x4e3f_1c5f, 0x4e1f_0020];
        PackedMaxU8x16Reg ["q1", "q2", "q0"] => [0x6e22_6420];
        PackedCmpEqU32x4Reg ["q1", "q2", "q0"] => [0x6ea2_8c20];
        PackedCmpGtI32x4Reg ["q1", "q2", "q0"] => [0x4ea2_3420];
        PackedDivF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_fc00, 0x3d80_0040];
        PackedAddF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e61_d400, 0x3d80_0040];
        PackedSubF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ee1_d400, 0x3d80_0040];
        PackedMulF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_dc00, 0x3d80_0040];
        PackedDivF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_fc00, 0x3d80_0040];
        PackedMinF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ea1_c400, 0x3d80_0040];
        PackedMaxF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e21_c400, 0x3d80_0040];
        PackedMinF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ee1_c400, 0x3d80_0040];
        PackedMaxF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e61_c400, 0x3d80_0040];
        PackedMinF32x4Reg ["q1", "q2", "q0"] => [0x4ea2_c420];
        PackedMaxF32x4Reg ["q1", "q2", "q0"] => [0x4e22_c420];
        PackedMinF64x2Reg ["q1", "q2", "q0"] => [0x4ee2_c420];
        PackedMaxF64x2Reg ["q1", "q2", "q0"] => [0x4e62_c420];
        PackedDivF32x4Reg ["q1", "q2", "q0"] => [0x6e22_fc20];
        PackedAddF64x2Reg ["q1", "q2", "q0"] => [0x4e62_d420];
        PackedSubF64x2Reg ["q1", "q2", "q0"] => [0x4ee2_d420];
        PackedMulF64x2Reg ["q1", "q2", "q0"] => [0x6e62_dc20];
        PackedDivF64x2Reg ["q1", "q2", "q0"] => [0x6e62_fc20];
        PackedCmpEqF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e21_e400, 0x3d80_0040];
        PackedCmpLtF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ea0_e420, 0x3d80_0040];
        PackedCmpLeF32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e20_e420, 0x3d80_0040];
        PackedCmpEqF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e61_e400, 0x3d80_0040];
        PackedCmpLtF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ee0_e420, 0x3d80_0040];
        PackedCmpLeF64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e60_e420, 0x3d80_0040];
        PackedCmpEqF32x4Reg ["q1", "q2", "q0"] => [0x4e22_e420];
        PackedCmpLtF32x4Reg ["q1", "q2", "q0"] => [0x6ea1_e440];
        PackedCmpLeF32x4Reg ["q1", "q2", "q0"] => [0x6e21_e440];
        PackedCmpEqF64x2Reg ["q1", "q2", "q0"] => [0x4e62_e420];
        PackedCmpLtF64x2Reg ["q1", "q2", "q0"] => [0x6ee1_e440];
        PackedCmpLeF64x2Reg ["q1", "q2", "q0"] => [0x6e61_e440];
        PackedMulHighI16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x0e61_c002, 0x4e61_c003, 0x4e43_5840, 0x3d80_0040];
        PackedMulHighI16x8Reg ["q1", "q2", "q0"] => [0x0e62_c03c, 0x4e62_c03d, 0x4e5d_5b80];
        PackedMulHighRoundScaleI16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e61_b400, 0x3d80_0040];
        PackedMulHighRoundScaleI16x8Reg ["q1", "q2", "q0"] => [0x6e62_b420];
        PackedAddU64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ee1_8400, 0x3d80_0040];
        PackedSubU64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ee1_8400, 0x3d80_0040];
        PackedMaxI16x8 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e61_6400, 0x3d80_0040];
        PackedCmpEqI16x8 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_8c00, 0x3d80_0040];
        PackedAddU64x2Reg ["q1", "q2", "q0"] => [0x4ee2_8420];
        PackedSubU64x2Reg ["q1", "q2", "q0"] => [0x6ee2_8420];
        PackedMaxI16x8Reg ["q1", "q2", "q0"] => [0x4e62_6420];
        PackedCmpEqI16x8Reg ["q1", "q2", "q0"] => [0x6e62_8c20];
        PackedSaturatingAddU8x16 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e21_0c00, 0x3d80_0040];
        PackedSaturatingSubU8x16 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e21_2c00, 0x3d80_0040];
        PackedSaturatingAddI8x16 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e21_0c00, 0x3d80_0040];
        PackedSaturatingSubI8x16 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e21_2c00, 0x3d80_0040];
        PackedSaturatingAddI16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e61_0c00, 0x3d80_0040];
        PackedSaturatingSubI16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x4e61_2c00, 0x3d80_0040];
        PackedSaturatingAddU16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e61_0c00, 0x3d80_0040];
        PackedSaturatingSubU16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x6e61_2c00, 0x3d80_0040];
        PackedSaturatingAddU8x16Reg ["q1", "q2", "q0"] => [0x6e22_0c20];
        PackedSaturatingSubU8x16Reg ["q1", "q2", "q0"] => [0x6e22_2c20];
        PackedSaturatingAddI8x16Reg ["q1", "q2", "q0"] => [0x4e22_0c20];
        PackedSaturatingSubI8x16Reg ["q1", "q2", "q0"] => [0x4e22_2c20];
        PackedSaturatingAddI16x8Reg ["q1", "q2", "q0"] => [0x4e62_0c20];
        PackedSaturatingSubI16x8Reg ["q1", "q2", "q0"] => [0x4e62_2c20];
        PackedSaturatingAddU16x8Reg ["q1", "q2", "q0"] => [0x6e62_0c20];
        PackedSaturatingSubU16x8Reg ["q1", "q2", "q0"] => [0x6e62_2c20];
        PackedMinI8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e21_6c00, 0x3d80_0040];
        PackedMaxI8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4e21_6400, 0x3d80_0040];
        PackedMinU16x8 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_6c00, 0x3d80_0040];
        PackedMaxU16x8 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_6400, 0x3d80_0040];
        PackedMinI32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ea1_6c00, 0x3d80_0040];
        PackedMaxI32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ea1_6400, 0x3d80_0040];
        PackedMinU32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ea1_6c00, 0x3d80_0040];
        PackedMaxU32x4 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ea1_6400, 0x3d80_0040];
        PackedMinI8x16Reg ["q1", "q2", "q0"] => [0x4e22_6c20];
        PackedMaxI8x16Reg ["q1", "q2", "q0"] => [0x4e22_6420];
        PackedMinU16x8Reg ["q1", "q2", "q0"] => [0x6e62_6c20];
        PackedMaxU16x8Reg ["q1", "q2", "q0"] => [0x6e62_6420];
        PackedMinI32x4Reg ["q1", "q2", "q0"] => [0x4ea2_6c20];
        PackedMaxI32x4Reg ["q1", "q2", "q0"] => [0x4ea2_6420];
        PackedMinU32x4Reg ["q1", "q2", "q0"] => [0x6ea2_6c20];
        PackedMaxU32x4Reg ["q1", "q2", "q0"] => [0x6ea2_6420];
        PackedAvgU8x16 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e21_1400, 0x3d80_0040];
        PackedAvgU16x8 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6e61_1400, 0x3d80_0040];
        PackedMulHighU16x8 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x2e61_c002, 0x6e61_c003, 0x4e43_5840, 0x3d80_0040];
        PackedMulAddWordsToI32x4 ["x0", "x1", "x2"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x0e61_c002, 0x4e61_c003, 0x4ea3_bc40, 0x3d80_0040];
        PackedMulAddBytesU8I8SatToI16x8 ["x0", "x1", "x2"] => [
            0x3dc0_0000, 0x3dc0_0021, 0x2f08_a402, 0x0f08_a423, 0x4e63_9c42, 0x6f08_a403,
            0x4f08_a420, 0x4e60_9c63, 0x4e43_1840, 0x4e43_5841, 0x4e61_0c00, 0x3d80_0040,
        ];
        PackedCmpEqU64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x6ee1_8c00, 0x3d80_0040];
        PackedCmpGtI64x2 ["x0", "x1", "x2"] => [0x3dc0_0000, 0x3dc0_0021, 0x4ee1_3400, 0x3d80_0040];
        PackedAvgU8x16Reg ["q1", "q2", "q0"] => [0x6e22_1420];
        PackedAvgU16x8Reg ["q1", "q2", "q0"] => [0x6e62_1420];
        PackedMulHighU16x8Reg ["q1", "q2", "q0"] => [0x2e62_c03c, 0x6e62_c03d, 0x4e5d_5b80];
        PackedMulAddWordsToI32x4Reg ["q1", "q2", "q0"] => [0x0e62_c03c, 0x4e62_c03d, 0x4ebd_bf80];
        PackedMulAddBytesU8I8SatToI16x8Reg ["q1", "q2", "q0"] => [
            0x2f08_a43c, 0x0f08_a45d, 0x4e7d_9f9c, 0x6f08_a43d, 0x4f08_a45e, 0x4e7e_9fbd,
            0x4e5d_1b9e, 0x4e5d_5b9d, 0x4e7d_0fc0,
        ];
        PackedCmpEqU64x2Reg ["q1", "q2", "q0"] => [0x6ee2_8c20];
        PackedCmpGtI64x2Reg ["q1", "q2", "q0"] => [0x4ee2_3420];
        PackedSqrtF32x4 ["x0", "x1"] => [0x3dc0_0000, 0x6ea1_f800, 0x3d80_0020];
        PackedSqrtF64x2 ["x0", "x1"] => [0x3dc0_0000, 0x6ee1_f800, 0x3d80_0020];
        PackedSqrtF32x4Reg ["q1", "q0"] => [0x6ea1_f820];
        PackedNegF32x4 ["x0", "x1"] => [0x3dc0_0000, 0x6ea0_f800, 0x3d80_0020];
        PackedNegF32x4Reg ["q1", "q0"] => [0x6ea0_f820];
        PackedBitSelectF32x4 ["x0", "x1", "x2", "x3"] =>
            [0x3dc0_0000, 0x3dc0_0021, 0x3dc0_0042, 0x6e62_1c20, 0x3d80_0060];
        PackedBitSelectF32x4Reg ["q0", "q1", "q2", "q0"] => [0x6e62_1c20];
        PackedBitSelectF32x4Reg ["q2", "q1", "q0", "q0"] => [0x6ea2_1c20];
        PackedBitSelectF32x4Reg ["q2", "q0", "q1", "q0"] => [0x6ee2_1c20];
        PackedBitSelectF32x4Reg ["q3", "q1", "q2", "q0"] => [0x4ea3_1c60, 0x6e62_1c20];
        PackedLoad32ZeroExtendIndexed ["x1", "x2", "q0"] => [0xbc62_7820];
        PackedStore32Indexed ["x1", "x2", "q0"] => [0xbc22_7820];
        PackedNarrowI32x4ToI16x4WrappingReg ["q1", "q0"] => [0x0e61_2820];
        PackedNarrowI32x4ToI16x4SaturatingReg ["q1", "q0"] => [0x0e61_4820];
        PackedNarrowI16x8ToU8x8SaturatingReg ["q1", "q0"] => [0x2e21_2820];
        PackedLoad64ZeroExtendIndexed { byte_offset: 0, scale: 1 } ["x1", "x2", "q0"] =>
            [0xfc62_6820];
        PackedLoad64ZeroExtendIndexed { byte_offset: 0, scale: 8 } ["x1", "x2", "q0"] =>
            [0xfc62_7820];
        PackedWidenHighU8x16ToI16x8Reg ["q1", "q0"] => [0x6f08_a420];
        PackedWidenMulHighU8x16ToU16x8Reg ["q1", "q2", "q0"] => [0x6e22_c020];
        PackedWidenMulAddHighU8x16ToU16x8Reg ["q1", "q2", "q0", "q0"] => [0x6e22_8020];
        PackedWidenMulHighI16x8ToI32x4Reg ["q1", "q2", "q0"] => [0x4e62_c020];
        PackedWidenMulAddHighI16x8ToI32x4Reg ["q1", "q2", "q0", "q0"] => [0x4e62_8020];
        PackedWidenMulI16x4ToI32x4Reg ["q1", "q2", "q0"] => [0x0e62_c020];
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
        PackedSqrtF64x2Reg ["q1", "q0"] => [0x6ee1_f820];
        PackedConvertI32x4ToF32x4 ["x0", "x1"] => [0x3dc0_0000, 0x4e21_d800, 0x3d80_0020];
        PackedConvertF32x4ToI32x4Saturating ["x0", "x1"] => [0x3dc0_0000, 0x4ea1_b800, 0x3d80_0020];
        PackedConvertI32x4ToF32x4Reg ["q1", "q0"] => [0x4e21_d820];
        PackedConvertF32x4ToI32x4SaturatingReg ["q1", "q0"] => [0x4ea1_b820];
        PackedShiftLeftI16x8 { count: 7 } ["x0", "x1"] => [0x3dc0_0000, 0x4f17_5400, 0x3d80_0020];
        PackedShiftRightLogicalI16x8 { count: 15 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f11_0400, 0x3d80_0020];
        PackedShiftLeftU64x2 { count: 40 } ["x0", "x1"] => [0x3dc0_0000, 0x4f68_5400, 0x3d80_0020];
        PackedShiftRightLogicalU64x2 { count: 63 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f41_0400, 0x3d80_0020];
        PackedShiftLeftI16x8Reg { count: 7 } ["q1", "q0"] => [0x4f17_5420];
        PackedShiftRightLogicalI16x8Reg { count: 15 } ["q1", "q0"] => [0x6f11_0420];
        PackedShiftLeftU64x2Reg { count: 40 } ["q1", "q0"] => [0x4f68_5420];
        PackedShiftRightLogicalU64x2Reg { count: 63 } ["q1", "q0"] => [0x6f41_0420];
        PackedShiftLeftBytesU8x16 { count: 4 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f00_e401, 0x6e00_6020, 0x3d80_0020];
        PackedShiftRightBytesU8x16 { count: 15 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x6f00_e401, 0x6e01_7800, 0x3d80_0020];
        PackedShiftLeftBytesU8x16Reg { count: 4 } ["q1", "q0"] => [0x6f00_e41f, 0x6e01_63e0];
        PackedShiftLeftBytesU8x16Reg { count: 0 } ["q1", "q0"] => [0x6f00_e41f, 0x6e1f_0020];
        PackedShiftRightBytesU8x16Reg { count: 15 } ["q1", "q0"] => [0x6f00_e41f, 0x6e1f_7820];
        PackedShuffleU32x4 { control: 0x00 } ["x0", "x1"] =>
            [0x3dc0_0000, 0x4e04_0401, 0x3d80_0021];
        PackedShuffleU32x4Reg { control: 0x55 } ["q1", "q0"] => [0x4e0c_0420];
        PackedShuffleU32x4Reg { control: 0xe4 } ["q1", "q0"] => [0x4ea1_1c20];
        PackedShuffleU32x4Reg { control: 0xb1 } ["q1", "q0"] => [0x4ea0_0820];
        PackedShuffleU32x4Reg { control: 0x4e } ["q1", "q0"] => [0x6e01_4020];
        PackedShuffleU32x4Reg { control: 0x1b } ["q1", "q0"] => [0x4ea0_0820, 0x6e00_4000];
        PackedShuffleU32x4Reg { control: 0x72 } ["q1", "q0"] =>
            [0x6e04_4420, 0x6e0c_0420, 0x6e14_6420, 0x6e1c_2420];
    };
    for &(kind, family, register_names, expected_words) in cases {
        let operands = register_view_ids(register_model, register_names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
    }
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedShuffleU32x4Reg { control: 0x72 },
            machine_alternative_key(MachineAlternativeFamily::PackedShuffleU32x4Reg),
            &register_view_ids(register_model, &["q0", "q0"]),
        )
        .is_err()
    );
}

#[test]
fn u32x4_shift_and_bitwise_neon_words_match_golden() {
    let register_model = physical_register_model();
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
    for &(kind, family, register_names, expected_words) in cases {
        let operands = register_view_ids(register_model, register_names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
    }
    for (kind, family, register_names) in [
        (
            SelectedInstructionKind::PackedShiftLeftU32x4 { count: 32 },
            MachineAlternativeFamily::PackedShiftLeftU32x4,
            &["x0", "x1"][..],
        ),
        (
            SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count: 32 },
            MachineAlternativeFamily::PackedShiftRightLogicalU32x4,
            &["x0", "x1"][..],
        ),
        (
            SelectedInstructionKind::PackedShiftLeftU32x4Reg { count: 32 },
            MachineAlternativeFamily::PackedShiftLeftU32x4Reg,
            &["q1", "q0"][..],
        ),
        (
            SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count: 32 },
            MachineAlternativeFamily::PackedShiftRightLogicalU32x4Reg,
            &["q1", "q0"][..],
        ),
    ] {
        let operands = register_view_ids(register_model, register_names);
        assert!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands
            )
            .is_err(),
            "{kind:?}"
        );
    }
}

#[test]
fn packed_memory_offsets_match_aarch64_scaled_and_unscaled_boundaries() {
    let register_model = physical_register_model();
    let operands = register_view_ids(register_model, &["x3", "q1"]);
    // LLVM's AArch64 assembler supplies the words for these five displacements.
    for (kind, family, word) in [
        (
            SelectedInstructionKind::PackedLoad128 { byte_offset: 255 },
            MachineAlternativeFamily::PackedLoad128,
            0x3ccf_f061u32,
        ),
        (
            SelectedInstructionKind::PackedStore128 { byte_offset: 256 },
            MachineAlternativeFamily::PackedStore128,
            0x3d80_4061,
        ),
        (
            SelectedInstructionKind::PackedLoad128 { byte_offset: 65520 },
            MachineAlternativeFamily::PackedLoad128,
            0x3dff_fc61,
        ),
        (
            SelectedInstructionKind::PackedStore64 { byte_offset: 32760 },
            MachineAlternativeFamily::PackedStore64,
            0xfd3f_fc61,
        ),
        (
            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 16380 },
            MachineAlternativeFamily::PackedLoad32ZeroExtend,
            0xbd7f_fc61,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), word.to_le_bytes(), "{kind:?}");
    }

    for (byte_offset, scale) in [(8, 1), (0, 2), (0, 4), (0, 16)] {
        for (kind, family) in [
            (
                SelectedInstructionKind::PackedStore64Indexed { byte_offset, scale },
                MachineAlternativeFamily::PackedStore64Indexed,
            ),
            (
                SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { byte_offset, scale },
                MachineAlternativeFamily::PackedLoad64ZeroExtendIndexed,
            ),
        ] {
            assert_eq!(
                encode_aarch64_selected_form(
                    register_model,
                    kind,
                    machine_alternative_key(family),
                    &register_view_ids(register_model, &["x1", "x2", "q0"])
                ),
                Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            );
        }
    }

    for offset in [257, 65536] {
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: offset
                },
                machine_alternative_key(MachineAlternativeFamily::PackedLoad128),
                &operands
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
        );
    }
}

/// Replay the `orr vD.16b, vN.16b, vN.16b` moves of an encoded structure
/// transpose on symbolic register contents and return the final register file
/// plus the trailing structure load/store word.
fn replay_vector_moves(bytes: &[u8]) -> ([u32; 32], u32) {
    let mut contents: [u32; 32] = std::array::from_fn(|register| register as u32);
    let words: Vec<u32> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|chunk| u32::from_le_bytes(*chunk))
        .collect();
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
    let register_model = physical_register_model();
    // Consecutive registers: one `ld3`/`ld4`/`st3`/`st4` word, no moves.
    for (kind, family, register_names, word) in [
        (
            SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
            MachineAlternativeFamily::PackedDeinterleave3U8x16MemToRegs,
            &["x1", "q0", "q1", "q2"][..],
            0x4c40_4020_u32,
        ),
        (
            SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
            MachineAlternativeFamily::PackedDeinterleave4U8x16MemToRegs,
            &["x2", "q4", "q5", "q6", "q7"],
            0x4c40_0044,
        ),
        (
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
            MachineAlternativeFamily::PackedInterleave3U8x16RegsToMem,
            &["x3", "q5", "q6", "q7"],
            0x4c00_4065,
        ),
        (
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            MachineAlternativeFamily::PackedInterleave4U8x16RegsToMem,
            &["x0", "q0", "q1", "q2", "q3"],
            0x4c00_0000,
        ),
        (
            SelectedInstructionKind::PackedInterleave4U8x8RegsToMem,
            MachineAlternativeFamily::PackedInterleave4U8x8RegsToMem,
            &["x0", "q0", "q1", "q2", "q3"],
            0x0c00_0000,
        ),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(&[word]), "{kind:?}");
        validate_aarch64_selected_form_encoding(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            encoded.bytes(),
        )
        .unwrap();
        rejects_every_bit_flip(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            encoded.bytes(),
        );
    }

    // `st4` from registers that form a cycle inside the staging window
    // `v28..v31` must break the cycle through the `v27` scratch, never
    // overwrite a plane before it is moved.
    for register_names in [
        &["x0", "q29", "q30", "q31", "q28"][..],
        &["x0", "q31", "q28", "q29", "q30"],
        &["x0", "q30", "q31", "q28", "q29"],
        &["x0", "q1", "q0", "q3", "q2"],
        &["x0", "q28", "q0", "q31", "q29"],
    ] {
        let operands = register_view_ids(register_model, register_names);
        let encoded = encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            machine_alternative_key(MachineAlternativeFamily::PackedInterleave4U8x16RegsToMem),
            &operands,
        )
        .unwrap();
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
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
                machine_alternative_key(
                    MachineAlternativeFamily::PackedDeinterleave3U8x16MemToRegs
                ),
                &register_view_ids(register_model, register_names),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "{register_names:?}"
        );
    }
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            machine_alternative_key(MachineAlternativeFamily::PackedInterleave4U8x16RegsToMem),
            &register_view_ids(register_model, &["x0", "q0", "q1", "q2"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
            machine_alternative_key(MachineAlternativeFamily::PackedInterleave3U8x16RegsToMem),
            &register_view_ids(register_model, &["x0", "q0", "q1", "q2", "q3"]),
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_to_gpr64_encodes_fmov_x_from_d_and_rejects_bad_operands() {
    let register_model = physical_register_model();
    for (register_names, word) in [
        (&["q1", "x0"][..], 0x9e66_0020_u32),
        (&["q3", "x5"], 0x9e66_0065),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                SelectedInstructionKind::PackedToGpr64,
                machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
                &operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        for bit in 0..32 {
            let mut mutated = expected;
            mutated[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    SelectedInstructionKind::PackedToGpr64,
                    machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
                    &operands,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
            &register_view_ids(register_model, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
            &register_view_ids(register_model, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_f32_preserves_source_order_and_reads_fpcr() {
    let register_model = physical_register_model();
    let registers = register_view_ids(register_model, &["q3", "q17", "q5"]);
    // Apple Clang integrated assembler, op.4s v5, v3, v17.
    for (kind, family, word) in [
        (
            SelectedInstructionKind::PackedAddF32x4Reg,
            MachineAlternativeFamily::PackedAddF32x4Reg,
            0x4e31_d465u32,
        ),
        (
            SelectedInstructionKind::PackedSubF32x4Reg,
            MachineAlternativeFamily::PackedSubF32x4Reg,
            0x4eb1_d465,
        ),
        (
            SelectedInstructionKind::PackedMulF32x4Reg,
            MachineAlternativeFamily::PackedMulF32x4Reg,
            0x6e31_dc65,
        ),
    ] {
        let expected = word.to_le_bytes();
        let alternative = machine_alternative_key(family);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &registers).unwrap();
        assert_eq!(encoded.bytes(), expected);
        assert_eq!(
            encoded.footprint().encoded.implicit_unit_uses,
            register_model.model().view_named("fpcr").unwrap().units
        );
        let validate = |bytes: &[u8]| {
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &registers,
                bytes,
            )
        };
        assert_eq!(validate(&expected).unwrap(), encoded);
        reject_every_bit_flip(&expected, "packed f32", |changed| {
            validate(changed).is_err()
        });
    }
}

#[test]
fn packed_broadcast_gpr_encodes_dup_for_all_lane_widths_and_rejects_bad_inputs() {
    let register_model = physical_register_model();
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
        let kind = SelectedInstructionKind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        };
        let operands = register_view_ids(register_model, register_names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
                &operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        for bit in 0..32 {
            let mut mutated = expected;
            mutated[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    kind,
                    machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
                    &operands,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    for (bad_width, half_width) in [(0u8, false), (3, false), (16, false), (8, true)] {
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedBroadcastGpr {
                    lane_bytes: bad_width,
                    half_width,
                },
                machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
                &register_view_ids(register_model, &["x0", "q0"]),
            ),
            Err(Aarch64SelectedFormEncodingError::MalformedEncoding)
        );
    }
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            },
            machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
            &register_view_ids(register_model, &["q0", "x0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::UnknownOrNonGpr64View(
            register_view_ids(register_model, &["q0"])[0]
        ))
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            },
            machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr),
            &register_view_ids(register_model, &["x0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_high_to_gpr64_encodes_umov_x_from_vd1_and_rejects_bad_operands() {
    let register_model = physical_register_model();
    for (register_names, word) in [
        (&["q0", "x1"][..], 0x4e18_3c01_u32),
        (&["q15", "x19"], 0x4e18_3df3),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedHighToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedHighToGpr64),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                SelectedInstructionKind::PackedHighToGpr64,
                machine_alternative_key(MachineAlternativeFamily::PackedHighToGpr64),
                &operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        for bit in 0..32 {
            let mut mutated = expected;
            mutated[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    SelectedInstructionKind::PackedHighToGpr64,
                    machine_alternative_key(MachineAlternativeFamily::PackedHighToGpr64),
                    &operands,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedHighToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedHighToGpr64),
            &register_view_ids(register_model, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedHighToGpr64,
            machine_alternative_key(MachineAlternativeFamily::PackedHighToGpr64),
            &register_view_ids(register_model, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_movemask_u8x16_reg_encodes_neon_words_and_rejects_bad_operands() {
    let register_model = physical_register_model();
    let operands = register_view_ids(register_model, &["q0", "x0"]);
    let words: [u32; 11] = [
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
    ];
    let expected: Vec<u8> = words
        .iter()
        .flat_map(|instruction_word| instruction_word.to_le_bytes())
        .collect();
    let encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMovemaskU8x16Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU8x16Reg),
        &operands,
    )
    .unwrap();
    assert_eq!(encoded.bytes(), expected.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedMovemaskU8x16Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU8x16Reg),
            &operands,
            &expected,
        )
        .unwrap(),
        encoded
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedMovemaskU8x16Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU8x16Reg),
            &register_view_ids(register_model, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedMovemaskU8x16Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU8x16Reg),
            &register_view_ids(register_model, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_movemask_u32x4_and_u64x2_reg_encode_neon_words_and_reject_bad_operands() {
    let register_model = physical_register_model();
    let operands = register_view_ids(register_model, &["q0", "x0"]);
    let words_u32x4: [u32; 10] = [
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
    ];
    let expected_u32x4: Vec<u8> = words_u32x4
        .iter()
        .flat_map(|instruction_word| instruction_word.to_le_bytes())
        .collect();
    let encoded_u32x4 = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMovemaskU32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU32x4Reg),
        &operands,
    )
    .unwrap();
    assert_eq!(encoded_u32x4.bytes(), expected_u32x4.as_slice());

    let words_u64x2: [u32; 8] = [
        0x4f41_041f, // sshr v31.2d, v0.2d, #63
        0xd280_0020, // movz x0, #1
        0x4e08_1c1e, // ins v30.d[0], x0
        0xd280_0040, // movz x0, #2
        0x4e18_1c1e, // ins v30.d[1], x0
        0x4e3e_1fff, // and v31.16b, v31.16b, v30.16b
        0x4eff_bfff, // addp v31.2d, v31.2d, v31.2d
        0x0e04_3fe0, // umov w0, v31.s[0]
    ];
    let expected_u64x2: Vec<u8> = words_u64x2
        .iter()
        .flat_map(|instruction_word| instruction_word.to_le_bytes())
        .collect();
    let encoded_u64x2 = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMovemaskU64x2Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU64x2Reg),
        &operands,
    )
    .unwrap();
    assert_eq!(encoded_u64x2.bytes(), expected_u64x2.as_slice());

    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedMovemaskU32x4Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU32x4Reg),
            &register_view_ids(register_model, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedMovemaskU64x2Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMovemaskU64x2Reg),
            &register_view_ids(register_model, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn float64_vector128_bridges_elide_same_index_and_encode_fmov_d() {
    let register_model = physical_register_model();
    // Same-register-number bridges elide to 0 bytes.
    for (kind, family, register_names) in [
        (
            SelectedInstructionKind::Float64ToVector128,
            MachineAlternativeFamily::Float64ToVector128,
            &["d0", "q0"][..],
        ),
        (
            SelectedInstructionKind::Vector128ToFloat64,
            MachineAlternativeFamily::Vector128ToFloat64,
            &["q0", "d0"][..],
        ),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert!(encoded.bytes().is_empty());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &[]
            )
            .unwrap(),
            encoded
        );
    }
    // Distinct register indices emit `fmov d(dst), d(src)`.
    for (kind, family, register_names, word) in [
        (
            SelectedInstructionKind::Float64ToVector128,
            MachineAlternativeFamily::Float64ToVector128,
            &["d2", "q0"][..],
            0x1e60_4040_u32,
        ),
        (
            SelectedInstructionKind::Vector128ToFloat64,
            MachineAlternativeFamily::Vector128ToFloat64,
            &["q2", "d0"][..],
            0x1e60_4040_u32,
        ),
    ] {
        let operands = register_view_ids(register_model, register_names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
    }
    // Swapped operand classes must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Float64ToVector128,
            machine_alternative_key(MachineAlternativeFamily::Float64ToVector128),
            &register_view_ids(register_model, &["q0", "d0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Vector128ToFloat64,
            machine_alternative_key(MachineAlternativeFamily::Vector128ToFloat64),
            &register_view_ids(register_model, &["d0", "q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn conditional_branch_zero_encodes_beq_canonical_and_widened_forms() {
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(MachineAlternativeFamily::ConditionalBranchZero);

    // Canonical: `b.eq +8` (cond=EQ=0x0, imm19=2 -> 0x5400_0040).
    let canonical = encode_aarch64_selected_conditional_branch_form(
        register_model,
        alternative,
        MachineAlternativeFamily::ConditionalBranchZero,
        Aarch64ConditionalBranchForm::CanonicalWordV1,
        8,
    )
    .unwrap();
    assert_eq!(canonical.bytes(), little_endian_bytes(&[0x5400_0040]));
    assert_eq!(
        validate_aarch64_selected_conditional_branch_form(
            register_model,
            alternative,
            MachineAlternativeFamily::ConditionalBranchZero,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            8,
            canonical.bytes(),
        )
        .unwrap(),
        canonical
    );
    // Negative: `b.ne +8` bytes must not validate as `ConditionalBranchZero`.
    assert!(
        validate_aarch64_selected_conditional_branch_form(
            register_model,
            alternative,
            MachineAlternativeFamily::ConditionalBranchZero,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            8,
            &little_endian_bytes(&[0x5400_0041]),
        )
        .is_err()
    );

    // Widened: `b.ne +8; b +12` (offset from word 1 at +4 to +16 is +12 -> imm26=3).
    let widened = encode_aarch64_selected_conditional_branch_form(
        register_model,
        alternative,
        MachineAlternativeFamily::ConditionalBranchZero,
        Aarch64ConditionalBranchForm::WidenedPairV1,
        16,
    )
    .unwrap();
    assert_eq!(
        widened.bytes(),
        little_endian_bytes(&[0x5400_0041, 0x1400_0003])
    );
    assert_eq!(
        validate_aarch64_selected_conditional_branch_form(
            register_model,
            alternative,
            MachineAlternativeFamily::ConditionalBranchZero,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            16,
            widened.bytes(),
        )
        .unwrap(),
        widened
    );
}

#[test]
fn materialize_scalar_float_immediate_encodes_movi_zero_and_fmov_imm8() {
    use semantic_vocabulary::IeeeFloatFormat;
    let register_model = physical_register_model();
    let alternative =
        machine_alternative_key(MachineAlternativeFamily::MaterializeScalarFloatImmediate);

    for (format, bits, register_name, expected_word) in [
        (IeeeFloatFormat::Binary64, 0u64, "d0", 0x2f00_e400_u32), // movi d0, #0
        (IeeeFloatFormat::Binary32, 0u64, "d31", 0x2f00_e41f_u32), // movi d31, #0
        (
            IeeeFloatFormat::Binary64,
            1.0_f64.to_bits(),
            "d0",
            0x1e6e_1000_u32, // fmov d0, #1.0
        ),
        (
            IeeeFloatFormat::Binary64,
            1.5_f64.to_bits(),
            "d1",
            0x1e6f_1001_u32, // fmov d1, #1.5
        ),
        (
            IeeeFloatFormat::Binary64,
            (-1.5_f64).to_bits(),
            "d1",
            0x1e7f_1001_u32, // fmov d1, #-1.5
        ),
        (
            IeeeFloatFormat::Binary64,
            0.125_f64.to_bits(),
            "d1",
            0x1e68_1001_u32, // fmov d1, #0.125
        ),
        (
            IeeeFloatFormat::Binary32,
            u64::from(1.5_f32.to_bits()),
            "d1",
            0x1e2f_1001_u32, // fmov s1, #1.5
        ),
    ] {
        let kind = SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits };
        let operands = register_view_ids(register_model, &[register_name]);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(&[expected_word]));
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    // Negative: non-imm8 constant (-0.0625, exponent 2^-4) and -0.0 must fail closed.
    for (format, bits) in [
        (IeeeFloatFormat::Binary64, (-0.0625_f64).to_bits()),
        (IeeeFloatFormat::Binary64, (-0.0_f64).to_bits()),
        (IeeeFloatFormat::Binary32, u64::from((-0.0_f32).to_bits())),
    ] {
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits },
                alternative,
                &register_view_ids(register_model, &["d0"]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
    // Negative: GPR or VECTOR128 operand instead of FLOAT64 must fail closed.
    for invalid_register in ["x0", "q0"] {
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::MaterializeScalarFloatImmediate {
                    format: IeeeFloatFormat::Binary64,
                    bits: 1.5_f64.to_bits(),
                },
                alternative,
                &register_view_ids(register_model, &[invalid_register]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn scalar_float_compare_flags_encodes_single_fcmp_word_defining_nzcv() {
    use semantic_vocabulary::IeeeFloatFormat;
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(MachineAlternativeFamily::ScalarFloatCompareFlags);
    let operands = register_view_ids(register_model, &["d0", "d1"]);

    // fcmp d0, d1: 0x1e60_2000 | (1 << 16) | (0 << 5) = 0x1e61_2000
    let f64_kind = SelectedInstructionKind::ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary64,
    };
    let encoded_f64 =
        encode_aarch64_selected_form(register_model, f64_kind, alternative, &operands).unwrap();
    assert_eq!(encoded_f64.bytes(), little_endian_bytes(&[0x1e61_2000]));
    assert!(encoded_f64.footprint().writes_nzcv);
    assert!(encoded_f64.footprint().register_writes.is_empty());
    assert_eq!(encoded_f64.footprint().register_reads, operands);
    assert_eq!(
        encoded_f64.footprint().encoded.implicit_unit_defs,
        register_model.model().view_named("nzcv").unwrap().units
    );
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            f64_kind,
            alternative,
            &operands,
            encoded_f64.bytes()
        )
        .unwrap(),
        encoded_f64
    );

    // fcmp s0, s1: 0x1e20_2000 | (1 << 16) | (0 << 5) = 0x1e21_2000
    let f32_kind = SelectedInstructionKind::ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary32,
    };
    let encoded_f32 =
        encode_aarch64_selected_form(register_model, f32_kind, alternative, &operands).unwrap();
    assert_eq!(encoded_f32.bytes(), little_endian_bytes(&[0x1e21_2000]));

    // Negative: wrong operand count or non-FLOAT64 operand must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            f64_kind,
            alternative,
            &register_view_ids(register_model, &["d0"])
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            f64_kind,
            alternative,
            &register_view_ids(register_model, &["x0", "d1"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            f64_kind,
            alternative,
            &register_view_ids(register_model, &["q0", "d1"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn branch_if_zero_and_nonzero_encode_canonical_cbz_cbnz_and_widened_pairs() {
    let register_model = physical_register_model();
    let source_register = register_view_id(register_model, "x5");
    for (family, canonical_word, skip_word) in [
        // cbz x5, +16 (+4 words): 0xb400_0000 | (4 << 5) | 5 = 0xb400_0085
        // widened: cbnz x5, +8 (+2 words) = 0xb500_0045; b +20 (+5 words) = 0x1400_0005
        (
            MachineAlternativeFamily::BranchIfZeroI64,
            0xb400_0085u32,
            0xb500_0045u32,
        ),
        // cbnz x5, +16 (+4 words): 0xb500_0000 | (4 << 5) | 5 = 0xb500_0085
        // widened: cbz x5, +8 (+2 words) = 0xb400_0045; b +20 (+5 words) = 0x1400_0005
        (
            MachineAlternativeFamily::BranchIfNonZeroI64,
            0xb500_0085u32,
            0xb400_0045u32,
        ),
    ] {
        let alternative = machine_alternative_key(family);
        let canonical = encode_aarch64_selected_branch_if_zero_form(
            register_model,
            alternative,
            family,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            source_register,
            16,
        )
        .unwrap();
        assert_eq!(canonical.bytes(), little_endian_bytes(&[canonical_word]));
        assert_eq!(canonical.footprint().register_reads, vec![source_register]);
        assert_eq!(
            canonical.footprint().encoded.external_operand_reads,
            vec![0]
        );
        assert!(!canonical.footprint().writes_nzcv);
        assert_eq!(
            validate_aarch64_selected_branch_if_zero_form(
                register_model,
                alternative,
                family,
                Aarch64ConditionalBranchForm::CanonicalWordV1,
                source_register,
                16,
                canonical.bytes(),
            )
            .unwrap(),
            canonical
        );
        // Negative: swapped opcode (cbz vs cbnz) must fail closed.
        let mut swapped = canonical.bytes().to_vec();
        swapped[3] ^= 1;
        assert!(
            validate_aarch64_selected_branch_if_zero_form(
                register_model,
                alternative,
                family,
                Aarch64ConditionalBranchForm::CanonicalWordV1,
                source_register,
                16,
                &swapped,
            )
            .is_err()
        );

        // Widened pair for disp = +24 from instruction (second word at +4 jumps +20 = +5 words).
        let widened = encode_aarch64_selected_branch_if_zero_form(
            register_model,
            alternative,
            family,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            source_register,
            24,
        )
        .unwrap();
        assert_eq!(
            widened.bytes(),
            little_endian_bytes(&[skip_word, 0x1400_0005])
        );
        assert_eq!(
            validate_aarch64_selected_branch_if_zero_form(
                register_model,
                alternative,
                family,
                Aarch64ConditionalBranchForm::WidenedPairV1,
                source_register,
                24,
                widened.bytes(),
            )
            .unwrap(),
            widened
        );
    }
}

#[test]
fn select_i64_encodes_single_csel_word_reading_nzcv_for_all_conditions() {
    use selected_instructions::SelectI64Condition;
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(MachineAlternativeFamily::SelectI64);
    let operands = register_view_ids(register_model, &["x1", "x2", "x0"]);

    // csel x0, x1, x2, <cond>: 0x9a80_0000 | (2 << 16) | (cond << 12) | (1 << 5) | 0
    // = 0x9a82_0020 | (cond << 12)
    let cases = [
        (SelectI64Condition::Equal, 0x9a82_0020u32), // eq = 0x0
        (SelectI64Condition::NotEqual, 0x9a82_1020u32), // ne = 0x1
        (SelectI64Condition::U64LessThan, 0x9a82_3020u32), // lo = 0x3
        (SelectI64Condition::I64LessThan, 0x9a82_b020u32), // lt = 0xb
        (SelectI64Condition::U64GreaterOrEqual, 0x9a82_2020u32), // hs = 0x2
        (SelectI64Condition::I64GreaterOrEqual, 0x9a82_a020u32), // ge = 0xa
        (SelectI64Condition::U64LessOrEqual, 0x9a82_9020u32), // ls = 0x9
        (SelectI64Condition::I64LessOrEqual, 0x9a82_d020u32), // le = 0xd
        (SelectI64Condition::U64GreaterThan, 0x9a82_8020u32), // hi = 0x8
        (SelectI64Condition::I64GreaterThan, 0x9a82_c020u32), // gt = 0xc
    ];
    for (condition, expected_word) in cases {
        use selected_instructions::SelectArmTransform;
        for (transform, bits) in [
            (SelectArmTransform::Increment, 0x400),
            (SelectArmTransform::Invert, 0x4000_0000),
            (SelectArmTransform::Negate, 0x4000_0400),
        ] {
            let kind = SelectedInstructionKind::SelectTransformedI64 {
                condition,
                transform,
            };
            let form =
                encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
            assert_eq!(form.bytes(), little_endian_bytes(&[expected_word | bits]));
            assert_eq!(
                form.footprint().register_reads,
                register_view_ids(register_model, &["x1", "x2"])
            );
            assert_eq!(
                form.footprint().register_writes,
                register_view_ids(register_model, &["x0"])
            );
            assert_eq!(
                form.footprint().encoded.implicit_unit_uses,
                register_model.model().view_named("nzcv").unwrap().units
            );
            assert!(!form.footprint().writes_nzcv);
            assert!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    kind,
                    alternative,
                    &operands,
                    &little_endian_bytes(&[expected_word])
                )
                .is_err()
            );
        }
        let kind = SelectedInstructionKind::SelectI64 { condition };
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        assert_eq!(encoded.bytes(), little_endian_bytes(&[expected_word]));
        assert!(!encoded.footprint().writes_nzcv);
        assert_eq!(
            encoded.footprint().encoded.implicit_unit_uses,
            register_model.model().view_named("nzcv").unwrap().units
        );
        assert_eq!(
            encoded.footprint().register_reads,
            register_view_ids(register_model, &["x1", "x2"])
        );
        assert_eq!(
            encoded.footprint().register_writes,
            register_view_ids(register_model, &["x0"])
        );
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
        let mut flipped = encoded.bytes().to_vec();
        flipped[0] ^= 1;
        assert!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                &flipped
            )
            .is_err()
        );
    }
}

#[test]
fn copy_float64_elides_same_register_and_encodes_fmov_between_d_registers() {
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(MachineAlternativeFamily::CopyFloat64);

    // Same register (`d8 -> d8`) elides to 0 bytes.
    let same_register_operands = register_view_ids(register_model, &["d8", "d8"]);
    let same = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CopyFloat64,
        alternative,
        &same_register_operands,
    )
    .unwrap();
    assert!(same.bytes().is_empty());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::CopyFloat64,
            alternative,
            &same_register_operands,
            same.bytes()
        )
        .unwrap(),
        same
    );

    // Distinct registers (`d8 -> d9`) encode `fmov d9, d8`: 0x1e60_4000 | (8 << 5) | 9 = 0x1e60_4109.
    let move_operands = register_view_ids(register_model, &["d8", "d9"]);
    let moved = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CopyFloat64,
        alternative,
        &move_operands,
    )
    .unwrap();
    assert_eq!(moved.bytes(), little_endian_bytes(&[0x1e60_4109]));
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::CopyFloat64,
            alternative,
            &move_operands,
            moved.bytes()
        )
        .unwrap(),
        moved
    );

    // Negative: non-FLOAT64 operand must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::CopyFloat64,
            alternative,
            &register_view_ids(register_model, &["q8", "d9"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn materialize_i64_uses_minimal_movz_and_movn_sequences() {
    let register_model = physical_register_model();
    let alternative = machine_alternative_key(MachineAlternativeFamily::MaterializeI64);
    let operands = register_view_ids(register_model, &["x5"]);

    let evaluate_materialization = |bytes: &[u8]| -> u64 {
        assert!(!bytes.is_empty() && bytes.len().is_multiple_of(4));
        let mut value = 0_u64;
        for &chunk in bytes.as_chunks::<4>().0 {
            let word = u32::from_le_bytes(chunk);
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
        let kind = SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(u128::from(expected)),
        };
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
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
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    // Exact bit checks for shifted movz (`-0.0625`) and movn (`-1`).
    let negative_one_sixteenth = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(0xbfb0_0000_0000_0000),
        },
        alternative,
        &operands,
    )
    .unwrap();
    assert_eq!(
        negative_one_sixteenth.bytes(),
        little_endian_bytes(&[0xd2f7_f605])
    ); // movz x5, #0xbfb0, lsl #48
    let negative_one = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Signed(-1),
        },
        alternative,
        &operands,
    )
    .unwrap();
    assert_eq!(negative_one.bytes(), little_endian_bytes(&[0x9280_0005])); // movn x5, #0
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
    if let Some(path) = std::env::var_os("OMEGA_AARCH64_GNU_MATERIALIZATION") {
        let reference = std::fs::read(path).unwrap();
        assert_eq!(reference.len(), generated.len());
        for (index, (actual, expected)) in generated
            .as_chunks::<4>()
            .0
            .iter()
            .zip(reference.as_chunks::<4>().0)
            .enumerate()
        {
            assert_eq!(actual, expected, "GNU as word {index}");
        }
    }
    let checksum = generated
        .iter()
        .fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
            (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
        });
    assert_eq!(checksum, 0x19c9_5da4_74c4_0c98);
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
    let register_model = physical_register_model();
    let cases: &[(
        SelectedInstructionKind,
        MachineAlternativeFamily,
        &[&str],
        &[u32],
    )] = &[
        (
            SelectedInstructionKind::PackedFmaF64x2,
            MachineAlternativeFamily::PackedFmaF64x2,
            &["x0", "x1", "x2", "x3"],
            &[
                0x3dc0_0040, // ldr q0, [x2]
                0x3dc0_0001, // ldr q1, [x0]
                0x3dc0_0022, // ldr q2, [x1]
                0x4e62_cc20, // fmla v0.2d, v1.2d, v2.2d
                0x3d80_0060, // str q0, [x3]
            ],
        ),
        (
            SelectedInstructionKind::PackedFmaF64x2Reg,
            MachineAlternativeFamily::PackedFmaF64x2Reg,
            &["q1", "q2", "q3", "q0"],
            &[
                0x4ea3_1c60, // mov v0.16b, v3.16b
                0x4e62_cc20, // fmla v0.2d, v1.2d, v2.2d
            ],
        ),
        (
            SelectedInstructionKind::PackedAbsI8x16,
            MachineAlternativeFamily::PackedAbsI8x16,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4e20_b800, 0x3d80_0020],
        ),
        (
            SelectedInstructionKind::PackedAbsI8x16Reg,
            MachineAlternativeFamily::PackedAbsI8x16Reg,
            &["q1", "q0"],
            &[0x4e20_b820],
        ),
        (
            SelectedInstructionKind::PackedAbsI32x4,
            MachineAlternativeFamily::PackedAbsI32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4ea0_b800, 0x3d80_0020],
        ),
        (
            SelectedInstructionKind::PackedAbsI32x4Reg,
            MachineAlternativeFamily::PackedAbsI32x4Reg,
            &["q1", "q0"],
            &[0x4ea0_b820],
        ),
        (
            SelectedInstructionKind::PackedAlignRightBytesU8x16 { count: 4 },
            MachineAlternativeFamily::PackedAlignRightBytesU8x16,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000, // ldr q0, [x0] (high)
                0x3dc0_0021, // ldr q1, [x1] (low)
                0x6e00_2020, // ext v0.16b, v1.16b, v0.16b, #4
                0x3d80_0040, // str q0, [x2]
            ],
        ),
        (
            SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { count: 4 },
            MachineAlternativeFamily::PackedAlignRightBytesU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e01_2040], // ext v0.16b, v2.16b, v1.16b, #4
        ),
    ];
    for &(kind, family, register_names, expected_words) in cases {
        let operands = register_view_ids(register_model, register_names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
    }
    // In-place accumulator (`d == c`) elides the leading copy to a single 4-byte word,
    // and aliasing a multiplicative input (`d == a` or `d == b`, `d != c`) stages through q31.
    let in_place = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedFmaF64x2Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedFmaF64x2Reg),
        &register_view_ids(register_model, &["q1", "q2", "q0", "q0"]),
    )
    .unwrap();
    assert_eq!(in_place.bytes(), enc::to_bytes(&[0x4e62_cc20]).as_slice());

    let aliased = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedFmaF64x2Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedFmaF64x2Reg),
        &register_view_ids(register_model, &["q0", "q2", "q3", "q0"]),
    )
    .unwrap();
    assert_eq!(
        aliased.bytes(),
        enc::to_bytes(&[
            0x4ea3_1c7f, // mov v31.16b, v3.16b
            0x4e62_cc1f, // fmla v31.2d, v0.2d, v2.2d
            0x4ebf_1fe0, // mov v0.16b, v31.16b
        ])
        .as_slice()
    );
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedFmaF64x2Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedFmaF64x2Reg),
            &register_view_ids(register_model, &["q0", "q2", "q3", "q0"]),
            aliased.bytes(),
        )
        .unwrap(),
        aliased
    );
}

#[test]
fn store64_uses_direct_sp_offset_through_32760_and_page_steps_above() {
    let register_model = physical_register_model();
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let kind = SelectedInstructionKind::Store64 {
        slot,
        byte_offset: 0,
    };

    // Direct 4-byte `str xReg, [sp, #disp]` at 0, 0x90, and max scaled offset 32760 (4095 * 8).
    for (operands, byte_displacement, expected) in [
        (&["x0", "x1"][..], 0_u32, 0xf900_03e0_u32),
        (&["x0", "x1"][..], 0x90_u32, 0xf900_4be0_u32),
        (&["x9", "x10"][..], 32760_u32, 0xf93f_ffe9_u32),
    ] {
        let encoded = encode_aarch64_selected_frame_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::Store64),
            &register_view_ids(register_model, operands),
            byte_displacement,
            1,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes(),
            &expected.to_le_bytes(),
            "disp={byte_displacement}"
        );
        reject_every_bit_flip(encoded.bytes(), "direct store64", |mutated_bytes| {
            validate_aarch64_selected_frame_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::Store64),
                &register_view_ids(register_model, operands),
                byte_displacement,
                1,
                mutated_bytes,
            )
            .is_err()
        });
    }

    // Above 32760 bytes (32768 = 8 * 4096), falls back to page-step add + str (8 bytes).
    let large = encode_aarch64_selected_frame_form(
        register_model,
        kind,
        machine_alternative_key(MachineAlternativeFamily::Store64),
        &register_view_ids(register_model, &["x9", "x10"]),
        32768,
        1,
    )
    .unwrap();
    assert_eq!(
        large.bytes(),
        enc::to_bytes(&[0x9140_23ea, 0xf900_0149]).as_slice()
    );
    reject_every_bit_flip(large.bytes(), "paged store64", |mutated_bytes| {
        validate_aarch64_selected_frame_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::Store64),
            &register_view_ids(register_model, &["x9", "x10"]),
            32768,
            1,
            mutated_bytes,
        )
        .is_err()
    });
}

#[test]
fn encodes_sqshrun_pair_and_unary_and_rejects_out_of_range_counts() {
    let register_model = physical_register_model();
    let cases: &[(SelectedInstructionKind, MachineAlternativeFamily, &[&str], &[u32])] = &[
        (
            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 },
            MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q0"],
            &[
                0x2f0b_8420, // sqshrun.8b v0, v1, #5
                0x6f0b_8440, // sqshrun2.16b v0, v2, #5
            ],
        ),
        (
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 },
            MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q0"],
            &[
                0x2f0b_8c20, // sqrshrun.8b v0, v1, #5
                0x6f0b_8c40, // sqrshrun2.16b v0, v2, #5
            ],
        ),
        (
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 1 },
            MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f0f_8c83, // sqrshrun.8b v3, v4, #1
                0x6f0f_8ca3, // sqrshrun2.16b v3, v5, #1
            ],
        ),
        (
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 8 },
            MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f08_8c83, // sqrshrun.8b v3, v4, #8
                0x6f08_8ca3, // sqrshrun2.16b v3, v5, #8
            ],
        ),
        (
            // Destination aliases right operand: must save rhs into v31 first.
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 },
            MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q2"],
            &[
                0x4ea2_1c5f, // mov.16b v31, v2
                0x2f0b_8c22, // sqrshrun.8b v2, v1, #5
                0x6f0b_8fe2, // sqrshrun2.16b v2, v31, #5
            ],
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 1 },
            MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f0f_8483, // sqshrun.8b v3, v4, #1
                0x6f0f_84a3, // sqshrun2.16b v3, v5, #1
            ],
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 8 },
            MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f08_8483, // sqshrun.8b v3, v4, #8
                0x6f08_84a3, // sqshrun2.16b v3, v5, #8
            ],
        ),
        (
            // Destination aliases right operand: must save rhs into v31 first.
            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 },
            MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q2"],
            &[
                0x4ea2_1c5f, // mov.16b v31, v2
                0x2f0b_8422, // sqshrun.8b v2, v1, #5
                0x6f0b_87e2, // sqshrun2.16b v2, v31, #5
            ],
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 5 },
            MachineAlternativeFamily::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q1", "q0"],
            &[0x2f0b_8420], // sqshrun.8b v0, v1, #5
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 1 },
            MachineAlternativeFamily::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q4", "q3"],
            &[0x2f0f_8483], // sqshrun.8b v3, v4, #1
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 8 },
            MachineAlternativeFamily::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q4", "q3"],
            &[0x2f08_8483], // sqshrun.8b v3, v4, #8
        ),
    ];
    for &(kind, family, register_names, expected_words) in cases {
        let operands = register_view_ids(register_model, register_names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
    }

    // Negative: shift counts outside 1..=8 must be rejected.
    for bad_count in [0_u8, 9_u8, 16_u8] {
        assert!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                    count: bad_count,
                },
                machine_alternative_key(MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg),
                &register_view_ids(register_model, &["q1", "q2", "q0"]),
            )
            .is_err()
        );
        assert!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                    count: bad_count,
                },
                machine_alternative_key(MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg),
                &register_view_ids(register_model, &["q1", "q2", "q0"]),
            )
            .is_err()
        );
        assert!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: bad_count },
                machine_alternative_key(MachineAlternativeFamily::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg),
                &register_view_ids(register_model, &["q1", "q0"]),
            )
            .is_err()
        );
    }
    let rounding_operands = register_view_ids(register_model, &["q1", "q2", "q0"]);
    let rounding_kind =
        SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 };
    let rounding_family = MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg;
    let rounding_encoding = encode_aarch64_selected_form(
        register_model,
        rounding_kind,
        machine_alternative_key(rounding_family),
        &rounding_operands,
    )
    .unwrap();
    rejects_every_bit_flip(
        register_model,
        rounding_kind,
        machine_alternative_key(rounding_family),
        &rounding_operands,
        rounding_encoding.bytes(),
    );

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
    let register_model = physical_register_model();
    let x0_view = register_model.model().view_named("x0").expect("x0").id;
    let x1_view = register_model.model().view_named("x1").expect("x1").id;
    let d0_view = register_model.model().view_named("d0").expect("d0").id;
    let q0_view = register_model.model().view_named("q0").expect("q0").id;
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });

    // Aligned in-range offsets: single 4-byte [sp, #imm] word with Rn = 31 (sp).
    let cases = [
        (
            SelectedInstructionKind::Load8Frame {
                slot,
                byte_offset: 13,
            },
            MachineAlternativeFamily::Load8Frame,
            vec![x0_view],
            13_u32,
            0x3940_0000_u32 | (13 << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Load16Frame {
                slot,
                byte_offset: 14,
            },
            MachineAlternativeFamily::Load16Frame,
            vec![x0_view],
            14,
            0x7940_0000_u32 | ((14 / 2) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Load32Frame {
                slot,
                byte_offset: 28,
            },
            MachineAlternativeFamily::Load32Frame,
            vec![x0_view],
            28,
            0xb940_0000_u32 | ((28 / 4) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Load64Frame {
                slot,
                byte_offset: 64,
            },
            MachineAlternativeFamily::Load64Frame,
            vec![x0_view],
            64,
            0xf940_0000_u32 | ((64 / 8) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Store8Frame {
                slot,
                byte_offset: 9,
            },
            MachineAlternativeFamily::Store8Frame,
            vec![x0_view, x1_view],
            9,
            0x3900_0000_u32 | (9 << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Store16Frame {
                slot,
                byte_offset: 18,
            },
            MachineAlternativeFamily::Store16Frame,
            vec![x0_view, x1_view],
            18,
            0x7900_0000_u32 | ((18 / 2) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::Store32Frame {
                slot,
                byte_offset: 36,
            },
            MachineAlternativeFamily::Store32Frame,
            vec![x0_view, x1_view],
            36,
            0xb900_0000_u32 | ((36 / 4) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::LoadFloat64Frame {
                slot,
                byte_offset: 40,
            },
            MachineAlternativeFamily::LoadFloat64Frame,
            vec![d0_view, x1_view],
            40,
            0xfd40_0000_u32 | ((40 / 8) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::StoreFloat64Frame {
                slot,
                byte_offset: 48,
            },
            MachineAlternativeFamily::StoreFloat64Frame,
            vec![d0_view, x1_view],
            48,
            0xfd00_0000_u32 | ((48 / 8) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::PackedLoad128Frame {
                slot,
                byte_offset: 48,
            },
            MachineAlternativeFamily::PackedLoad128Frame,
            vec![q0_view, x1_view],
            48,
            0x3dc0_0000_u32 | ((48 / 16) << 10) | (31 << 5),
        ),
        (
            SelectedInstructionKind::PackedStore128Frame {
                slot,
                byte_offset: 64,
            },
            MachineAlternativeFamily::PackedStore128Frame,
            vec![q0_view, x1_view],
            64,
            0x3d80_0000_u32 | ((64 / 16) << 10) | (31 << 5),
        ),
    ];

    for (kind, family, operands, byte_displacement, expected_word) in cases {
        let alternative = MachineAlternativeKey { family, variant: 0 };
        let encoded = crate::encode_aarch64_selected_frame_form(
            register_model,
            kind,
            alternative,
            &operands,
            byte_displacement,
            1,
        )
        .expect("encode frame load/store");
        assert_eq!(
            encoded.bytes,
            expected_word.to_le_bytes().to_vec(),
            "single [sp, #{byte_displacement}] word expected for {kind:?}"
        );
        crate::validate_aarch64_selected_frame_form(
            register_model,
            kind,
            alternative,
            &operands,
            byte_displacement,
            1,
            &encoded.bytes,
        )
        .expect("validate frame load/store");
    }

    // Unaligned within 0..=255 uses single 4-byte unscaled ldur/stur [sp, #imm].
    let unaligned = crate::encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::Load64Frame {
            slot,
            byte_offset: 5,
        },
        MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64Frame,
            variant: 0,
        },
        &[x0_view],
        5,
        1,
    )
    .expect("unaligned ldur");
    assert_eq!(
        unaligned.bytes,
        (0xf840_0000_u32 | (5 << 12) | (31 << 5))
            .to_le_bytes()
            .to_vec()
    );

    // Out-of-range aligned (> 4095 * 8) uses 2-word page-step + scaled ldr [x0, #rem].
    let large_byte_offset = 4096 * 8;
    let large = crate::encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::Load64Frame {
            slot,
            byte_offset: large_byte_offset,
        },
        MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64Frame,
            variant: 0,
        },
        &[x0_view],
        large_byte_offset,
        1,
    )
    .expect("large disp load64_frame");
    assert_eq!(large.bytes.len(), 8);
}

#[test]
fn packed_table_lookup_2_u8x16_encodes_tbl_and_alias_safe_fallback() {
    let register_model = physical_register_model();
    let words = |bytes: &[u8]| -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word_bytes| u32::from_le_bytes(*word_bytes))
            .collect()
    };

    // Memory form: ldr q0,[x0]; ldr q1,[x1]; ldr q2,[x2]; tbl v0.16b,{v0.16b,v1.16b},v2.16b; str q0,[x3]
    let memory_form = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTableLookup2U8x16,
        MachineAlternativeKey {
            family: MachineAlternativeFamily::PackedTableLookup2U8x16,
            variant: 0,
        },
        &[
            register_view_id(register_model, "x0"),
            register_view_id(register_model, "x1"),
            register_view_id(register_model, "x2"),
            register_view_id(register_model, "x3"),
        ],
    )
    .expect("mem vtbl2");
    assert_eq!(
        words(&memory_form.bytes),
        vec![
            0x3dc0_0000, // ldr q0, [x0]
            0x3dc0_0021, // ldr q1, [x1]
            0x3dc0_0042, // ldr q2, [x2]
            0x4e02_2000, // tbl v0.16b, {v0.16b, v1.16b}, v2.16b
            0x3d80_0060, // str q0, [x3]
        ]
    );

    // Consecutive register form: single 4-byte `tbl v7.16b, {v4.16b, v5.16b}, v6.16b`
    let consecutive_registers = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: MachineAlternativeFamily::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[
            register_view_id(register_model, "q4"),
            register_view_id(register_model, "q5"),
            register_view_id(register_model, "q6"),
            register_view_id(register_model, "q7"),
        ],
    )
    .expect("consecutive vtbl2");
    assert_eq!(words(&consecutive_registers.bytes), vec![0x4e06_2087]);

    // Wrap-around consecutive (v31, v0): single 4-byte `tbl v3.16b, {v31.16b, v0.16b}, v2.16b`
    let wrapped_registers = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: MachineAlternativeFamily::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[
            register_view_id(register_model, "q31"),
            register_view_id(register_model, "q0"),
            register_view_id(register_model, "q2"),
            register_view_id(register_model, "q3"),
        ],
    )
    .expect("wrap-around consecutive vtbl2");
    assert_eq!(words(&wrapped_registers.bytes), vec![0x4e02_23e3]);

    // Non-consecutive fallback: (q2, q7, idx=q6 -> q5) moves q2->q29, q7->q30, then tbl v5,{v29,v30},v6
    let nonconsecutive_registers = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: MachineAlternativeFamily::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[
            register_view_id(register_model, "q2"),
            register_view_id(register_model, "q7"),
            register_view_id(register_model, "q6"),
            register_view_id(register_model, "q5"),
        ],
    )
    .expect("non-consecutive vtbl2");
    let nonconsecutive_words = words(&nonconsecutive_registers.bytes);
    assert_eq!(nonconsecutive_words.len(), 3);
    assert_eq!(nonconsecutive_words[2], 0x4e06_23a5); // tbl v5.16b, {v29.16b, v30.16b}, v6.16b

    // Worst-case alias & cycle: t0=q30, t1=q29, idx=q29 -> dst=q1 (must save idx->q28 and swap q30<->q29 via q31)
    let aliased = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: MachineAlternativeFamily::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[
            register_view_id(register_model, "q30"),
            register_view_id(register_model, "q29"),
            register_view_id(register_model, "q29"),
            register_view_id(register_model, "q1"),
        ],
    )
    .expect("aliased cycle vtbl2");
    let aliased_words = words(&aliased.bytes);
    assert!(
        aliased_words.len() <= 5,
        "must fit in 20-byte max size: {aliased_words:08x?}"
    );
    // Simulate register moves on 32-slot register file to prove exact alias safety!
    let mut register_contents: [u8; 32] =
        std::array::from_fn(|register_index| register_index as u8);
    let original_first_table = register_contents[30];
    let original_second_table = register_contents[29];
    let original_indices = register_contents[29];
    for &instruction_word in &aliased_words[..aliased_words.len() - 1] {
        // Must be `orr Vd.16b, Vn.16b, Vn.16b` (`0x4ea0_1c00`)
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
    let lookup_destination = (lookup_word & 31) as usize;
    let first_table_register = ((lookup_word >> 5) & 31) as usize;
    let indices_register = ((lookup_word >> 16) & 31) as usize;
    assert_eq!(lookup_destination, 1);
    assert_eq!(first_table_register, 29);
    assert_eq!(register_contents[29], original_first_table);
    assert_eq!(register_contents[30], original_second_table);
    assert_eq!(register_contents[indices_register], original_indices);
}

#[test]
fn rotate_right_i64_immediate_encodes_extr_and_rejects_out_of_range_shift() {
    let register_model = physical_register_model();
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::RotateRightI64Immediate,
        variant: 0,
    };

    // ror x0, x0, #17 == extr x0, x0, x0, #17 == 0x93c0_4400
    let same = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::RotateRightI64Immediate { shift: 17 },
        alternative,
        &[
            register_view_id(register_model, "x0"),
            register_view_id(register_model, "x0"),
        ],
    )
    .expect("ror x0, x0, #17");
    assert_eq!(same.bytes, 0x93c0_4400u32.to_le_bytes());

    // ror x3, x5, #51 == extr x3, x5, x5, #51 == 0x93c5_cca3
    let distinct = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::RotateRightI64Immediate { shift: 51 },
        alternative,
        &[
            register_view_id(register_model, "x5"),
            register_view_id(register_model, "x3"),
        ],
    )
    .expect("ror x3, x5, #51");
    assert_eq!(distinct.bytes, 0x93c5_cca3u32.to_le_bytes());

    assert!(
        crate::encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::RotateRightI64Immediate { shift: 0 },
            alternative,
            &[
                register_view_id(register_model, "x0"),
                register_view_id(register_model, "x0")
            ],
        )
        .is_err()
    );
    assert!(
        crate::encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::RotateRightI64Immediate { shift: 64 },
            alternative,
            &[
                register_view_id(register_model, "x0"),
                register_view_id(register_model, "x0")
            ],
        )
        .is_err()
    );
}

#[test]
fn rotate_right_i32_immediate_encodes_extr_w_and_rejects_out_of_range_shift() {
    let register_model = physical_register_model();
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::RotateRightI32Immediate,
        variant: 0,
    };

    // ror w0, w0, #25 == extr w0, w0, w0, #25 == 0x1380_6400
    let same = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::RotateRightI32Immediate { shift: 25 },
        alternative,
        &[
            register_view_id(register_model, "x0"),
            register_view_id(register_model, "x0"),
        ],
    )
    .expect("ror w0, w0, #25");
    assert_eq!(same.bytes, 0x1380_6400u32.to_le_bytes());

    // ror w3, w5, #17 == extr w3, w5, w5, #17 == 0x1385_44a3
    let distinct = crate::encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::RotateRightI32Immediate { shift: 17 },
        alternative,
        &[
            register_view_id(register_model, "x5"),
            register_view_id(register_model, "x3"),
        ],
    )
    .expect("ror w3, w5, #17");
    assert_eq!(distinct.bytes, 0x1385_44a3u32.to_le_bytes());

    assert!(
        crate::encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::RotateRightI32Immediate { shift: 0 },
            alternative,
            &[
                register_view_id(register_model, "x0"),
                register_view_id(register_model, "x0")
            ],
        )
        .is_err()
    );
    assert!(
        crate::encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::RotateRightI32Immediate { shift: 32 },
            alternative,
            &[
                register_view_id(register_model, "x0"),
                register_view_id(register_model, "x0")
            ],
        )
        .is_err()
    );
}

#[test]
fn shifted_alu_i64_encodes_all_fifteen_forms_and_rejects_out_of_range_shift() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    let register_model = physical_register_model();
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ShiftedAluI64,
        variant: 0,
    };
    let operands = [
        register_view_id(register_model, "x1"),
        register_view_id(register_model, "x2"),
        register_view_id(register_model, "x3"),
    ];

    for (operation, base_opcode) in [
        (ShiftedAluOp::Add, 0x8b00_0000u32),
        (ShiftedAluOp::Subtract, 0xcb00_0000),
        (ShiftedAluOp::BitwiseAnd, 0x8a00_0000),
        (ShiftedAluOp::BitwiseOr, 0xaa00_0000),
        (ShiftedAluOp::BitwiseXor, 0xca00_0000),
    ] {
        for (shift_direction, direction_bits) in [
            (ShiftDirection::Left, 0u32),
            (ShiftDirection::RightUnsigned, 1u32),
            (ShiftDirection::RightSigned, 2u32),
        ] {
            for shift in [0, 1, 31, 32, 63, 64] {
                let result = crate::encode_aarch64_selected_form(
                    register_model,
                    SelectedInstructionKind::ShiftedAluI32 {
                        op: operation,
                        shift_kind: shift_direction,
                        shift,
                    },
                    MachineAlternativeKey {
                        family: MachineAlternativeFamily::ShiftedAluI32,
                        variant: 0,
                    },
                    &operands,
                );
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
                let encoded = crate::encode_aarch64_selected_form(
                    register_model,
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: operation,
                        shift_kind: shift_direction,
                        shift,
                    },
                    alternative,
                    &operands,
                )
                .expect("encode shifted ALU");
                let expected = base_opcode
                    | (direction_bits << 22)
                    | (2 << 16)
                    | (u32::from(shift) << 10)
                    | (1 << 5)
                    | 3;
                assert_eq!(encoded.bytes, expected.to_le_bytes());
            }
        }
    }

    for bad_shift in [64u8, 255] {
        assert!(
            crate::encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::BitwiseXor,
                    shift_kind: ShiftDirection::RightUnsigned,
                    shift: bad_shift,
                },
                alternative,
                &operands,
            )
            .is_err()
        );
    }
}

#[test]
fn shifted_compare_and_test_encode_both_widths_and_preserve_operand_order() {
    use selected_instructions::ShiftDirection;
    let register_model = physical_register_model();
    let inputs = register_view_ids(register_model, &["x1", "x2"]);
    for (family, base_opcode, width) in [
        (
            MachineAlternativeFamily::CompareShiftedI32,
            0x6b02_003fu32,
            32,
        ),
        (MachineAlternativeFamily::TestShiftedI32, 0x6a02_003f, 32),
        (MachineAlternativeFamily::CompareShiftedI64, 0xeb02_003f, 64),
        (MachineAlternativeFamily::TestShiftedI64, 0xea02_003f, 64),
    ] {
        for (shift_direction, direction_bits) in [
            (ShiftDirection::Left, 0),
            (ShiftDirection::RightUnsigned, 1),
            (ShiftDirection::RightSigned, 2),
        ] {
            for shift in [0u8, 1, 31, 32, 63, 64, 255] {
                let kind = if family == MachineAlternativeFamily::CompareShiftedI32 {
                    SelectedInstructionKind::CompareShiftedI32 {
                        shift_kind: shift_direction,
                        shift,
                    }
                } else if family == MachineAlternativeFamily::TestShiftedI32 {
                    SelectedInstructionKind::TestShiftedI32 {
                        shift_kind: shift_direction,
                        shift,
                    }
                } else if family == MachineAlternativeFamily::CompareShiftedI64 {
                    SelectedInstructionKind::CompareShiftedI64 {
                        shift_kind: shift_direction,
                        shift,
                    }
                } else {
                    SelectedInstructionKind::TestShiftedI64 {
                        shift_kind: shift_direction,
                        shift,
                    }
                };
                let result = crate::encode_aarch64_selected_form(
                    register_model,
                    kind,
                    MachineAlternativeKey { family, variant: 0 },
                    &inputs,
                );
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
    let register_model = physical_register_model();
    let operands = register_view_ids(register_model, &["x0", "x1", "x2"]);

    let load_cases = [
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
    ];
    for (byte_size, scale, family, expected) in load_cases {
        let kind = SelectedInstructionKind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale,
            signed: false,
        };
        let encoded = encode_aarch64_selected_memory_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            0,
        )
        .expect("encode AArch64 LoadIndexed");
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 load indexed", |mutated_bytes| {
            validate_aarch64_selected_memory_form(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                0,
                mutated_bytes,
            )
            .is_err()
        });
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
        let kind = SelectedInstructionKind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale,
            signed: true,
        };
        let encoded = encode_aarch64_selected_memory_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
            0,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 signed indexed load", |bytes| {
            validate_aarch64_selected_memory_form(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                0,
                bytes,
            )
            .is_err()
        });
    }
    for (byte_size, scale, byte_offset, family) in [
        (8, 8, 0, MachineAlternativeFamily::LoadIndexed64),
        (4, 2, 0, MachineAlternativeFamily::LoadIndexed32),
        (2, 1, 2, MachineAlternativeFamily::LoadIndexed16),
        (1, 1, 0, MachineAlternativeFamily::LoadIndexed32),
    ] {
        let kind = SelectedInstructionKind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            signed: true,
        };
        assert!(
            encode_aarch64_selected_memory_form(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                i64::from(byte_offset)
            )
            .is_err()
        );
    }

    let store_cases = [
        (1u8, 1u8, 0x3821_6802_u32),
        (2, 1, 0x7821_6802),
        (2, 2, 0x7821_7802),
        (4, 1, 0xb821_6802),
        (4, 4, 0xb821_7802),
        (8, 1, 0xf821_6802),
        (8, 8, 0xf821_7802),
    ];
    for (byte_size, scale, expected) in store_cases {
        let kind = SelectedInstructionKind::StoreIndexed {
            byte_offset: 0,
            byte_size,
            scale,
        };
        let encoded = encode_aarch64_selected_memory_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::StoreIndexed),
            &operands,
            0,
        )
        .expect("encode AArch64 StoreIndexed");
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 store indexed", |mutated_bytes| {
            validate_aarch64_selected_memory_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::StoreIndexed),
                &operands,
                0,
                mutated_bytes,
            )
            .is_err()
        });
    }

    // Reject nonzero byte_offset / disp and unsupported scale/width combinations.
    assert!(
        encode_aarch64_selected_memory_form(
            register_model,
            SelectedInstructionKind::StoreIndexed {
                byte_offset: 8,
                byte_size: 8,
                scale: 8,
            },
            machine_alternative_key(MachineAlternativeFamily::StoreIndexed),
            &operands,
            8,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_memory_form(
            register_model,
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 4,
                signed: false,
            },
            machine_alternative_key(MachineAlternativeFamily::LoadIndexed64),
            &operands,
            0,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_memory_form(
            register_model,
            SelectedInstructionKind::StoreIndexed {
                byte_offset: 0,
                byte_size: 1,
                scale: 2,
            },
            machine_alternative_key(MachineAlternativeFamily::StoreIndexed),
            &operands,
            0,
        )
        .is_err()
    );
}

#[test]
fn packed_f16x8_widening_preserves_the_source_and_restores_fpcr_once() {
    let register_model = physical_register_model();
    let kind = SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg;
    let alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedConvertF16x8ToF32x8Reg);
    for (registers, first, second) in [
        (["q3", "q1", "q2"], 0x0e21_7861, 0x4e21_7862),
        (["q3", "q3", "q2"], 0x4e21_7862, 0x0e21_7863),
        (["q31", "q1", "q31"], 0x0e21_7be1, 0x4e21_7bff),
    ] {
        let operands = register_view_ids(register_model, &registers);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        let expected = little_endian_bytes(&[
            0xd53b_4409, // Save the caller's FPCR in x9.
            0xb400_00c9, // Zero FPCR jumps directly to the final pair.
            0xd51b_441f,
            first,
            second,
            0xd51b_4409,
            0x1400_0003, // The restored path skips the final pair.
            first,
            second,
        ]);
        assert_eq!(encoded.bytes(), expected);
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
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
        rejects_every_bit_flip(register_model, kind, alternative, &operands, &expected);
    }
}

#[test]
fn packed_f16x8_widening_rejects_invalid_operands_and_alternatives() {
    let register_model = physical_register_model();
    let kind = SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg;
    let alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedConvertF16x8ToF32x8Reg);
    for registers in [
        &["q0", "q1"][..],
        &["q0", "q1", "q1"],
        &["x0", "q1", "q2"],
        &["q0", "x1", "q2"],
        &["q0", "q1", "x2"],
    ] {
        let operands = register_view_ids(register_model, registers);
        assert!(
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).is_err()
        );
    }
    let operands = register_view_ids(register_model, &["q0", "q1", "q2"]);
    for invalid in [
        machine_alternative_key(MachineAlternativeFamily::PackedConvertF16x4ToF32x4Reg),
        MachineAlternativeKey {
            variant: 1,
            ..alternative
        },
    ] {
        assert!(encode_aarch64_selected_form(register_model, kind, invalid, &operands).is_err());
    }
}

#[test]
fn absolute_difference_and_pair_accumulation_preserve_signedness_and_register_aliases() {
    use selected_instructions::{PackedDifferenceOp, PackedIntReduceOp};
    let register_model = physical_register_model();
    // Golden words from clang -arch arm64 -x assembler and otool -tVj.
    let check = |kind, family, registers: &[&str], words: &[u32]| {
        let operands = register_view_ids(register_model, registers);
        let alternative = machine_alternative_key(family);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        assert_eq!(
            encoded.bytes(),
            little_endian_bytes(words),
            "{kind:?} {registers:?}"
        );
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
        rejects_every_bit_flip(
            register_model,
            kind,
            alternative,
            &operands,
            encoded.bytes(),
        );
    };
    for (operation, word) in [
        (PackedDifferenceOp::AbsDiffU8x16, 0x6e22_7420),
        (PackedDifferenceOp::AbsDiffU16x8, 0x6e62_7420),
        (PackedDifferenceOp::AbsDiffI32x4, 0x4ea2_7420),
        (PackedDifferenceOp::AbsDiffU32x4, 0x6ea2_7420),
    ] {
        check(
            SelectedInstructionKind::PackedDifferenceReg { op: operation },
            MachineAlternativeFamily::PackedDifferenceReg,
            &["q1", "q2", "q0"],
            &[word],
        );
    }
    check(
        SelectedInstructionKind::PackedAbsDiffI16x8Reg,
        MachineAlternativeFamily::PackedAbsDiffI16x8Reg,
        &["q1", "q2", "q0"],
        &[0x4e62_7420],
    );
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
        let kind = SelectedInstructionKind::PackedDifferenceReg { op: operation };
        check(
            kind,
            MachineAlternativeFamily::PackedDifferenceReg,
            &["q1", "q2", "q2"],
            &[tied],
        );
        check(
            kind,
            MachineAlternativeFamily::PackedDifferenceReg,
            &["q1", "q2", "q0"],
            &separate,
        );
        check(
            kind,
            MachineAlternativeFamily::PackedDifferenceReg,
            &["q1", "q2", "q1"],
            &overwrite_source,
        );
    }
    check(
        SelectedInstructionKind::PackedReduceIntReg {
            op: PackedIntReduceOp::WidenAddU16x8,
        },
        MachineAlternativeFamily::PackedReduceIntReg,
        &["q1", "x0"],
        &[0x6e70_383f, 0x1e26_03e0],
    );
}

#[test]
fn packed_i16x8_mla_mls_and_uaddl_encode_exact_neon_words() {
    let register_model = physical_register_model();

    // mla.8h v2, v0, v1 (d == c: single 4-byte instruction 0x4e61_9402)
    let tied_multiply_add_operands = register_view_ids(register_model, &["q0", "q1", "q2", "q2"]);
    let tied_multiply_add = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulAddI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulAddI16x8Reg),
        &tied_multiply_add_operands,
    )
    .unwrap();
    assert_eq!(tied_multiply_add.bytes(), 0x4e61_9402_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedMulAddI16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMulAddI16x8Reg),
            &tied_multiply_add_operands,
            tied_multiply_add.bytes(),
        )
        .unwrap(),
        tied_multiply_add
    );

    // mls.8h v2, v0, v1 (d == c: single 4-byte instruction 0x6e61_9402)
    let tied_multiply_subtract = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulSubI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulSubI16x8Reg),
        &tied_multiply_add_operands,
    )
    .unwrap();
    assert_eq!(
        tied_multiply_subtract.bytes(),
        0x6e61_9402_u32.to_le_bytes()
    );
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedMulSubI16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMulSubI16x8Reg),
            &tied_multiply_add_operands,
            tied_multiply_subtract.bytes(),
        )
        .unwrap(),
        tied_multiply_subtract
    );

    // mla.8h with d != c and d != a,b (mov + mla.8h = 8 bytes)
    let untied_multiply_add_operands = register_view_ids(register_model, &["q0", "q1", "q2", "q3"]);
    let untied_multiply_add = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulAddI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulAddI16x8Reg),
        &untied_multiply_add_operands,
    )
    .unwrap();
    let expected_untied: Vec<u8> = [0x4ea2_1c43_u32, 0x4e61_9403_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(untied_multiply_add.bytes(), expected_untied.as_slice());

    // mls.8h with d == a (mov v31, vc; mls v31, va, vb; mov vd, v31 = 12 bytes)
    let aliased_multiply_subtract_operands =
        register_view_ids(register_model, &["q0", "q1", "q2", "q0"]);
    let aliased_multiply_subtract = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulSubI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulSubI16x8Reg),
        &aliased_multiply_subtract_operands,
    )
    .unwrap();
    let expected_alias: Vec<u8> = [0x4ea2_1c5f_u32, 0x6e61_941f_u32, 0x4ebf_1fe0_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(aliased_multiply_subtract.bytes(), expected_alias.as_slice());

    // uaddl.8h v3, v1.8b, v2.8b (0x2e22_0023)
    let widening_add_operands = register_view_ids(register_model, &["q1", "q2", "q3"]);
    let lower_widening_add = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenAddU8x8ToI16x8Reg),
        &widening_add_operands,
    )
    .unwrap();
    assert_eq!(lower_widening_add.bytes(), 0x2e22_0023_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedWidenAddU8x8ToI16x8Reg),
            &widening_add_operands,
            lower_widening_add.bytes(),
        )
        .unwrap(),
        lower_widening_add
    );

    // uaddl2.8h v3, v1.16b, v2.16b (0x6e22_0023)
    let upper_widening_add = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenAddHighU8x16ToI16x8Reg),
        &widening_add_operands,
    )
    .unwrap();
    assert_eq!(upper_widening_add.bytes(), 0x6e22_0023_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedWidenAddHighU8x16ToI16x8Reg),
            &widening_add_operands,
            upper_widening_add.bytes(),
        )
        .unwrap(),
        upper_widening_add
    );

    // Memory forms: 16 bytes each (ldr + ldr + uaddl/uaddl2 + str)
    let memory_operands = register_view_ids(register_model, &["x0", "x1", "x2"]);
    for (kind, family) in [
        (
            SelectedInstructionKind::PackedWidenAddU8x8ToI16x8,
            MachineAlternativeFamily::PackedWidenAddU8x8ToI16x8,
        ),
        (
            SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8,
            MachineAlternativeFamily::PackedWidenAddLowU8x16ToI16x8,
        ),
        (
            SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8,
            MachineAlternativeFamily::PackedWidenAddHighU8x16ToI16x8,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &memory_operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes().len(), 16);
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &memory_operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }
}

#[test]
fn every_legal_ubfx_field_matches_the_arm64_assembler() {
    let register_model = physical_register_model();
    let extraction_alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ExtractBitsU64,
        variant: 0,
    };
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
            let kind = SelectedInstructionKind::ExtractBitsU64 { shift, width };
            assert!(
                encode_aarch64_selected_form(
                    register_model,
                    kind,
                    extraction_alternative,
                    &registers[0]
                )
                .is_err()
            );
        }
    }
    // Apple clang -cc1as -triple arm64-apple-macos -show-encoding.
    // Emit "ubfx destination, source, #shift, #width" in the order above.
    assert_eq!(bytes.len(), 24_192);
    if let Some(path) = std::env::var_os("OMEGA_ARM64_UBFX_REFERENCE") {
        let reference = std::fs::read(path).unwrap();
        assert_eq!(reference.len(), bytes.len());
        for (offset, (encoded, assembled)) in bytes.iter().zip(reference).enumerate() {
            assert_eq!(*encoded, assembled, "assembler byte {offset}");
        }
    }
    let digest = bytes.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3)
    });
    assert_eq!(digest, 0x3235_97d9_8040_1c25);
}

#[test]
fn logical_immediates_and_extract_bits_encode_validate_and_reject_invalid() {
    let register_model = physical_register_model();
    let operands = register_view_ids(register_model, &["x1", "x2"]);

    // and x2, x1, #0x3c (N=1, immr=62, imms=3 -> imm13=0x1f83 -> 0x927e_0c22)
    // orr x2, x1, #1 (N=1, immr=0, imms=0 -> imm13=0x1000 -> 0xb240_0022)
    // eor x2, x1, #0x8000_0000_0000_0000 (N=1, immr=1, imms=0 -> imm13=0x1040 -> 0xd241_0022)
    // ubfx x2, x1, #10, #10 (immr=10, imms=19 -> 0xd34a_4c22)
    for (kind, family, expected) in [
        (
            SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0x3c },
            MachineAlternativeFamily::BitwiseAndI64Immediate,
            0x927e_0c22_u32,
        ),
        (
            SelectedInstructionKind::BitwiseOrI64Immediate { mask: 1 },
            MachineAlternativeFamily::BitwiseOrI64Immediate,
            0xb240_0022_u32,
        ),
        (
            SelectedInstructionKind::BitwiseXorI64Immediate {
                mask: 0x8000_0000_0000_0000,
            },
            MachineAlternativeFamily::BitwiseXorI64Immediate,
            0xd241_0022_u32,
        ),
        (
            SelectedInstructionKind::ExtractBitsU64 {
                shift: 10,
                width: 10,
            },
            MachineAlternativeFamily::ExtractBitsU64,
            0xd34a_4c22_u32,
        ),
        (
            SelectedInstructionKind::ExtractBitsU64 { shift: 2, width: 2 },
            MachineAlternativeFamily::ExtractBitsU64,
            0xd342_0c22_u32,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    // Reject unencodable logical immediates and out-of-range bitfield extracts.
    for (kind, family) in [
        (
            SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0 },
            MachineAlternativeFamily::BitwiseAndI64Immediate,
        ),
        (
            SelectedInstructionKind::BitwiseOrI64Immediate { mask: 0xa5 },
            MachineAlternativeFamily::BitwiseOrI64Immediate,
        ),
        (
            SelectedInstructionKind::BitwiseXorI64Immediate { mask: u64::MAX },
            MachineAlternativeFamily::BitwiseXorI64Immediate,
        ),
        (
            SelectedInstructionKind::ExtractBitsU64 { shift: 0, width: 8 },
            MachineAlternativeFamily::ExtractBitsU64,
        ),
        (
            SelectedInstructionKind::ExtractBitsU64 {
                shift: 60,
                width: 8,
            },
            MachineAlternativeFamily::ExtractBitsU64,
        ),
    ] {
        assert!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands
            )
            .is_err()
        );
    }
}

#[test]
fn packed_u8x8_umull_umlal_and_uqrshrn_encode_exact_neon_words() {
    let register_model = physical_register_model();

    // umull.8h v0, v1, v2 -> 0x2e22_c020
    let widening_multiply_operands = register_view_ids(register_model, &["q1", "q2", "q0"]);
    let widening_multiply = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulU8x8ToU16x8Reg),
        &widening_multiply_operands,
    )
    .unwrap();
    assert_eq!(widening_multiply.bytes(), &0x2e22_c020_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedWidenMulU8x8ToU16x8Reg),
            &widening_multiply_operands,
            widening_multiply.bytes(),
        )
        .unwrap(),
        widening_multiply
    );

    // umlal.8h v0, v1, v2 (d == c: single 4-byte instruction 0x2e22_8020)
    let tied_multiply_accumulate_operands =
        register_view_ids(register_model, &["q1", "q2", "q0", "q0"]);
    let tied_multiply_accumulate = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddU8x8ToU16x8Reg),
        &tied_multiply_accumulate_operands,
    )
    .unwrap();
    assert_eq!(
        tied_multiply_accumulate.bytes(),
        &0x2e22_8020_u32.to_le_bytes()
    );
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddU8x8ToU16x8Reg),
            &tied_multiply_accumulate_operands,
            tied_multiply_accumulate.bytes(),
        )
        .unwrap(),
        tied_multiply_accumulate
    );

    // umlal.8h untied (d != c, d != a, b -> mov + umlal = 8 bytes)
    let untied_multiply_accumulate_operands =
        register_view_ids(register_model, &["q1", "q2", "q3", "q0"]);
    let untied_multiply_accumulate = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddU8x8ToU16x8Reg),
        &untied_multiply_accumulate_operands,
    )
    .unwrap();
    assert_eq!(untied_multiply_accumulate.bytes().len(), 8);

    // umlal.8h aliased (d == a -> mov v31, vc; umlal v31, va, vb; mov vd, v31 = 12 bytes)
    let aliased_multiply_accumulate_operands =
        register_view_ids(register_model, &["q1", "q2", "q3", "q1"]);
    let aliased_multiply_accumulate = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddU8x8ToU16x8Reg),
        &aliased_multiply_accumulate_operands,
    )
    .unwrap();
    assert_eq!(aliased_multiply_accumulate.bytes().len(), 12);

    // uqrshrn.8b v0, v1, #6 -> 0x2f0a_9c20
    let narrowing_operands = register_view_ids(register_model, &["q1", "q0"]);
    let rounding_shift_narrow = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 6 },
        machine_alternative_key(MachineAlternativeFamily::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
        &narrowing_operands,
    )
    .unwrap();
    assert_eq!(
        rounding_shift_narrow.bytes(),
        &0x2f0a_9c20_u32.to_le_bytes()
    );

    // uqxtn.8b v0, v1 (count == 0) -> 0x2e21_4820
    let saturating_narrow = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 0 },
        machine_alternative_key(MachineAlternativeFamily::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
        &narrowing_operands,
    )
    .unwrap();
    assert_eq!(saturating_narrow.bytes(), &0x2e21_4820_u32.to_le_bytes());

    // Out-of-range count > 8 must fail cleanly.
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 9 },
            machine_alternative_key(MachineAlternativeFamily::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
            &narrowing_operands,
        )
        .is_err()
    );
}

#[test]
fn load_and_store_pair_forms_encode_and_reject_invalid_operands() {
    let register_model = physical_register_model();

    // ldp x1, x2, [x0, #16] -> 0xa941_0801
    let integer_pair_operands = register_view_ids(register_model, &["x0", "x1", "x2"]);
    let load_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::Load64Pair { byte_offset: 16 },
        machine_alternative_key(MachineAlternativeFamily::Load64Pair),
        &integer_pair_operands,
    )
    .unwrap();
    assert_eq!(load_pair.bytes(), &0xa941_0801_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::Load64Pair { byte_offset: 16 },
            machine_alternative_key(MachineAlternativeFamily::Load64Pair),
            &integer_pair_operands,
            load_pair.bytes(),
        )
        .unwrap(),
        load_pair
    );

    // stp x1, x2, [x0, #504] -> 0xa91f_8801
    let store_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::Store64Pair { byte_offset: 504 },
        machine_alternative_key(MachineAlternativeFamily::Store64Pair),
        &integer_pair_operands,
    )
    .unwrap();
    assert_eq!(store_pair.bytes(), &0xa91f_8801_u32.to_le_bytes());

    // stp x3, x3, [x4, #0] -> 0xa900_0c83 (duplicate source is valid on STP)
    let duplicate_integer_registers = register_view_ids(register_model, &["x4", "x3", "x3"]);
    let duplicate_register_store_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::Store64Pair { byte_offset: 0 },
        machine_alternative_key(MachineAlternativeFamily::Store64Pair),
        &duplicate_integer_registers,
    )
    .unwrap();
    assert_eq!(
        duplicate_register_store_pair.bytes(),
        &0xa900_0c83_u32.to_le_bytes()
    );

    // ldp x3, x3, [x4, #0] must be rejected (ARMv8-A UNPREDICTABLE when rt1 == rt2)
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Load64Pair { byte_offset: 0 },
            machine_alternative_key(MachineAlternativeFamily::Load64Pair),
            &duplicate_integer_registers,
        )
        .is_err()
    );
    // Misaligned or out-of-range offsets must be rejected
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Load64Pair { byte_offset: 4 },
            machine_alternative_key(MachineAlternativeFamily::Load64Pair),
            &integer_pair_operands,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::Store64Pair { byte_offset: 512 },
            machine_alternative_key(MachineAlternativeFamily::Store64Pair),
            &integer_pair_operands,
        )
        .is_err()
    );

    // ldp q1, q2, [x3, #32] -> 0xad41_0861
    let vector_load_operands = register_view_ids(register_model, &["x3", "q1", "q2"]);
    let vector_load_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedLoad128Pair { byte_offset: 32 },
        machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
        &vector_load_operands,
    )
    .unwrap();
    assert_eq!(vector_load_pair.bytes(), &0xad41_0861_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedLoad128Pair { byte_offset: 32 },
            machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
            &vector_load_operands,
            vector_load_pair.bytes(),
        )
        .unwrap(),
        vector_load_pair
    );

    // stp q4, q5, [x6, #1008] -> 0xad1f_94c4
    let vector_store_operands = register_view_ids(register_model, &["x6", "q4", "q5"]);
    let vector_store_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedStore128Pair {
            byte_offset: 1008,
            streaming: false,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
        &vector_store_operands,
    )
    .unwrap();
    assert_eq!(vector_store_pair.bytes(), &0xad1f_94c4_u32.to_le_bytes());
    let streaming_single = SelectedInstructionKind::PackedStore128Streaming { byte_offset: 504 };
    let streaming_store_operands = register_view_ids(register_model, &["x6", "q4"]);
    let streaming_store = encode_aarch64_selected_form(
        register_model,
        streaming_single,
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Streaming),
        &streaming_store_operands,
    )
    .unwrap();
    // mov d31, v4.d[1] = 0x5e18_049f; stnp d4, d31, [x6, #504] = 0x6c1f_fcc4
    let mut expected_stream_single = Vec::new();
    expected_stream_single.extend_from_slice(&0x5e18_049f_u32.to_le_bytes());
    expected_stream_single.extend_from_slice(&0x6c1f_fcc4_u32.to_le_bytes());
    assert_eq!(streaming_store.bytes(), expected_stream_single.as_slice());
    rejects_every_bit_flip(
        register_model,
        streaming_single,
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Streaming),
        &streaming_store_operands,
        streaming_store.bytes(),
    );
    // When source occupies v31, scratch switches to v30 so lane 0 is preserved.
    let v31_operands = register_view_ids(register_model, &["x1", "q31"]);
    let v31_streaming_store = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 },
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Streaming),
        &v31_operands,
    )
    .unwrap();
    let mut expected_v31 = Vec::new();
    expected_v31.extend_from_slice(&0x5e18_07fe_u32.to_le_bytes());
    expected_v31.extend_from_slice(&0x6c00_783f_u32.to_le_bytes());
    assert_eq!(v31_streaming_store.bytes(), expected_v31.as_slice());
    // Reject misaligned and out-of-range offsets.
    for bad_offset in [4_u32, 512_u32] {
        assert!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedStore128Streaming {
                    byte_offset: bad_offset,
                },
                machine_alternative_key(MachineAlternativeFamily::PackedStore128Streaming),
                &streaming_store_operands,
            )
            .is_err()
        );
    }
    let streaming_pair = SelectedInstructionKind::PackedStore128Pair {
        byte_offset: 1008,
        streaming: true,
    };
    let non_temporal = encode_aarch64_selected_form(
        register_model,
        streaming_pair,
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
        &vector_store_operands,
    )
    .unwrap();
    assert_eq!(non_temporal.bytes(), &0xac1f_94c4_u32.to_le_bytes());
    rejects_every_bit_flip(
        register_model,
        streaming_pair,
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
        &vector_store_operands,
        non_temporal.bytes(),
    );

    // ldp q1, q1, [x3, #0], misaligned offset, and >1008 must be rejected
    let duplicate_vector_registers = register_view_ids(register_model, &["x3", "q1", "q1"]);
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedLoad128Pair { byte_offset: 0 },
            machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
            &duplicate_vector_registers,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedLoad128Pair { byte_offset: 8 },
            machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
            &vector_load_operands,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedStore128Pair {
                byte_offset: 1024,
                streaming: false
            },
            machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
            &vector_store_operands,
        )
        .is_err()
    );
}

#[test]
fn aarch64_paired_128_loads_stores_and_dot_add_encode_validate_and_reject_invalid() {
    let register_model = physical_register_model();

    // ldp q0, q1, [x2, #32] -> 0xad41_0440
    let load_pair_operands = register_view_ids(register_model, &["x2", "q0", "q1"]);
    let load_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedLoad128Pair { byte_offset: 32 },
        machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
        &load_pair_operands,
    )
    .unwrap();
    assert_eq!(load_pair.bytes(), &0xad41_0440_u32.to_le_bytes());
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::PackedLoad128Pair { byte_offset: 32 },
        machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
        &load_pair_operands,
        load_pair.bytes(),
    );

    // ldp q0, q0 (duplicate destinations) is CONSTRAINED UNPREDICTABLE -> must fail.
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedLoad128Pair { byte_offset: 0 },
            machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
            &register_view_ids(register_model, &["x2", "q0", "q0"]),
        )
        .is_err()
    );
    // Out-of-range or unaligned offsets -> must fail.
    for invalid_byte_offset in [8u32, 1024] {
        assert!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedLoad128Pair {
                    byte_offset: invalid_byte_offset
                },
                machine_alternative_key(MachineAlternativeFamily::PackedLoad128Pair),
                &load_pair_operands,
            )
            .is_err()
        );
    }

    // stp q0, q0, [x2, #32] (duplicate source is legal for bulk zero-init!) -> 0xad01_0040
    let same_register_operands = register_view_ids(register_model, &["x2", "q0", "q0"]);
    let same_register_store_pair = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedStore128Pair {
            byte_offset: 32,
            streaming: false,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
        &same_register_operands,
    )
    .unwrap();
    assert_eq!(
        same_register_store_pair.bytes(),
        &0xad01_0040_u32.to_le_bytes()
    );
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::PackedStore128Pair {
            byte_offset: 32,
            streaming: false,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedStore128Pair),
        &same_register_operands,
        same_register_store_pair.bytes(),
    );

    // Frame-relative ldp/stp q against sp: fast imm7 path (off=64) and out-of-range fallback (off=2048).
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let frame_load_operands = register_view_ids(register_model, &["q0", "q1", "x9"]);
    let frame_load_pair = encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::PackedLoad128FramePair {
            slot,
            byte_offset: 0,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedLoad128FramePair),
        &frame_load_operands,
        64,
        1,
    )
    .unwrap();
    assert_eq!(frame_load_pair.bytes().len(), 4);
    assert_eq!(frame_load_pair.bytes(), &0xad42_07e0_u32.to_le_bytes());

    let distant_frame_load_pair = encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::PackedLoad128FramePair {
            slot,
            byte_offset: 0,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedLoad128FramePair),
        &frame_load_operands,
        2048,
        1,
    )
    .unwrap();
    assert!(distant_frame_load_pair.bytes().len() > 4);

    let frame_store_operands = register_view_ids(register_model, &["q0", "q0", "x9"]);
    let frame_store_pair = encode_aarch64_selected_frame_form(
        register_model,
        SelectedInstructionKind::PackedStore128FramePair {
            slot,
            byte_offset: 0,
        },
        machine_alternative_key(MachineAlternativeFamily::PackedStore128FramePair),
        &frame_store_operands,
        32,
        1,
    )
    .unwrap();
    assert_eq!(frame_store_pair.bytes(), &0xad01_03e0_u32.to_le_bytes());

    // udot.4s v0, v1, v2 (variant 0 DotProd, tied dst == acc: single 4-byte instruction 0x6e82_9420)
    let tied_dot_product_operands = register_view_ids(register_model, &["q1", "q2", "q0", "q0"]);
    let unsigned_dot_product = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4Reg),
        &tied_dot_product_operands,
    )
    .unwrap();
    assert_eq!(unsigned_dot_product.bytes(), &0x6e82_9420_u32.to_le_bytes());
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4Reg),
        &tied_dot_product_operands,
        unsigned_dot_product.bytes(),
    );

    // sdot.4s v0, v1, v2 (variant 0 DotProd, tied dst == acc: single 4-byte instruction 0x4e82_9420)
    let signed_dot_product = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4Reg),
        &tied_dot_product_operands,
    )
    .unwrap();
    assert_eq!(signed_dot_product.bytes(), &0x4e82_9420_u32.to_le_bytes());
    rejects_every_bit_flip(
        register_model,
        SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4Reg),
        &tied_dot_product_operands,
        signed_dot_product.bytes(),
    );

    // Variant 1 (baseline ARMv8.0-A NEON fallback): 6 instructions (24 bytes), aliased dst == a safe.
    for (kind, family) in [
        (
            SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
            MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4Reg,
        ),
        (
            SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
            MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4Reg,
        ),
    ] {
        let neon_key = MachineAlternativeKey { family, variant: 1 };
        for register_names in [
            &["q1", "q2", "q0", "q0"][..],
            &["q1", "q2", "q3", "q1"][..],
            &["q0", "q0", "q0", "q0"][..],
        ] {
            let operands = register_view_ids(register_model, register_names);
            let encoded =
                encode_aarch64_selected_form(register_model, kind, neon_key, &operands).unwrap();
            assert_eq!(encoded.bytes().len(), 24);
            assert_eq!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    kind,
                    neon_key,
                    &operands,
                    encoded.bytes()
                )
                .unwrap(),
                encoded
            );
        }
    }

    // Memory-form dot-add across both DotProd (variant 0) and baseline NEON (variant 1).
    let memory_operands = register_view_ids(register_model, &["x0", "x1", "x2", "x3"]);
    for (kind, family) in [
        (
            SelectedInstructionKind::PackedUdotAddU8x16ToU32x4,
            MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4,
        ),
        (
            SelectedInstructionKind::PackedSdotAddI8x16ToI32x4,
            MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4,
        ),
    ] {
        for variant in [0u32, 1u32] {
            let alternative = MachineAlternativeKey { family, variant };
            let encoded =
                encode_aarch64_selected_form(register_model, kind, alternative, &memory_operands)
                    .unwrap();
            assert_eq!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    kind,
                    alternative,
                    &memory_operands,
                    encoded.bytes()
                )
                .unwrap(),
                encoded
            );
        }
    }
}

#[test]
fn wave_z2_simd_reg_ops_and_half_width_broadcast_encode_exact_neon_words() {
    use selected_instructions::{PackedFloatReduceOp, PackedIntReduceOp};
    let register_model = physical_register_model();

    // 1. Half-width dup.{8b,4h,2s} for PackedBroadcastGpr { half_width: true }.
    let broadcast_alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedBroadcastGpr);
    let broadcast_operands = register_view_ids(register_model, &["x1", "q2"]);
    for (lane_bytes, expected_word) in [
        (1u8, 0x0e01_0c22_u32), // dup v2.8b, w1
        (2u8, 0x0e02_0c22_u32), // dup v2.4h, w1
        (4u8, 0x0e04_0c22_u32), // dup v2.2s, w1
    ] {
        let kind = SelectedInstructionKind::PackedBroadcastGpr {
            lane_bytes,
            half_width: true,
        };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            broadcast_alternative,
            &broadcast_operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), &expected_word.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                broadcast_alternative,
                &broadcast_operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    // 2. 1-insn dup.2d for shuffle_u32x4 0x44 (lane 0) and 0xee (lane 1).
    let shuffle_alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedShuffleU32x4Reg);
    let shuffle_operands = register_view_ids(register_model, &["q1", "q2"]);
    for (control, expected_word) in [
        (0x44u8, 0x4e08_0422_u32), // dup v2.2d, v1.d[0]
        (0xeeu8, 0x4e18_0422_u32), // dup v2.2d, v1.d[1]
    ] {
        let kind = SelectedInstructionKind::PackedShuffleU32x4Reg { control };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            shuffle_alternative,
            &shuffle_operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), &expected_word.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                shuffle_alternative,
                &shuffle_operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    // 3. Binary & unary AV1/FP NEON ops (1-insn exact words).
    let binary_operands = register_view_ids(register_model, &["q1", "q2", "q0"]);
    for (kind, family, expected_word) in [
        (
            SelectedInstructionKind::PackedCmpGeU16x8Reg,
            MachineAlternativeFamily::PackedCmpGeU16x8Reg,
            0x6e62_3c20_u32, // cmhs v0.8h, v1.8h, v2.8h
        ),
        (
            SelectedInstructionKind::PackedCmpGtU16x8Reg,
            MachineAlternativeFamily::PackedCmpGtU16x8Reg,
            0x6e62_3420_u32, // cmhi v0.8h, v1.8h, v2.8h
        ),
        (
            SelectedInstructionKind::PackedSubHalvingU16x8Reg,
            MachineAlternativeFamily::PackedSubHalvingU16x8Reg,
            0x6e62_2420_u32, // uhsub v0.8h, v1.8h, v2.8h
        ),
        (
            SelectedInstructionKind::PackedShiftLanesI16x8Reg,
            MachineAlternativeFamily::PackedShiftLanesI16x8Reg,
            0x4e62_4420_u32, // sshl v0.8h, v1.8h, v2.8h
        ),
        (
            SelectedInstructionKind::PackedShiftLanesU16x8Reg,
            MachineAlternativeFamily::PackedShiftLanesU16x8Reg,
            0x6e62_4420_u32, // ushl v0.8h, v1.8h, v2.8h
        ),
    ] {
        let alternative = machine_alternative_key(family);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &binary_operands)
                .unwrap();
        assert_eq!(encoded.bytes(), &expected_word.to_le_bytes(), "{kind:?}");
        rejects_every_bit_flip(
            register_model,
            kind,
            alternative,
            &binary_operands,
            encoded.bytes(),
        );
    }

    let unary_operands = register_view_ids(register_model, &["q1", "q0"]);
    for (kind, family, expected_word) in [
        (
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 4 },
            MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            0x2f0c_8c20_u32, // sqrshrun v0.8b, v1.8h, #4 (immh=1, immm=4 -> imm=12)
        ),
        (
            SelectedInstructionKind::PackedAbsF32x4Reg,
            MachineAlternativeFamily::PackedAbsF32x4Reg,
            0x4ea0_f820_u32, // fabs v0.4s, v1.4s
        ),
        (
            SelectedInstructionKind::PackedAbsF64x2Reg,
            MachineAlternativeFamily::PackedAbsF64x2Reg,
            0x4ee0_f820_u32, // fabs v0.2d, v1.2d
        ),
        (
            SelectedInstructionKind::PackedNegF64x2Reg,
            MachineAlternativeFamily::PackedNegF64x2Reg,
            0x6ee0_f820_u32, // fneg v0.2d, v1.2d
        ),
    ] {
        let alternative = machine_alternative_key(family);
        let encoded = encode_aarch64_selected_form(register_model, kind, alternative, &unary_operands).unwrap();
        assert_eq!(encoded.bytes(), &expected_word.to_le_bytes(), "{kind:?}");
        rejects_every_bit_flip(register_model, kind, alternative, &unary_operands, encoded.bytes());
    }

    // 4. Same-width integer reductions (q1 -> x0) and float reductions (q1 -> q0).
    let integer_reduction_operands = register_view_ids(register_model, &["q1", "x0"]);
    let integer_reduction_alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedReduceIntReg);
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
        let kind = SelectedInstructionKind::PackedReduceIntReg { op: operation };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            integer_reduction_alternative,
            &integer_reduction_operands,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes().len(),
            8,
            "{operation:?}: 2 NEON words (across + umov)"
        );
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                integer_reduction_alternative,
                &integer_reduction_operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }

    let float_reduction_operands = register_view_ids(register_model, &["q1", "q0"]);
    let float_reduction_alternative =
        machine_alternative_key(MachineAlternativeFamily::PackedReduceFloatReg);
    for (operation, expected_word_count) in [
        (PackedFloatReduceOp::SumF32x4, 2usize),
        (PackedFloatReduceOp::MinF32x4, 1),
        (PackedFloatReduceOp::MaxF32x4, 1),
        (PackedFloatReduceOp::SumF64x2, 1),
        (PackedFloatReduceOp::MinF64x2, 1),
        (PackedFloatReduceOp::MaxF64x2, 1),
    ] {
        let kind = SelectedInstructionKind::PackedReduceFloatReg { op: operation };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            float_reduction_alternative,
            &float_reduction_operands,
        )
        .unwrap();
        assert_eq!(
            encoded.bytes().len(),
            expected_word_count * 4,
            "{operation:?}"
        );
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                float_reduction_alternative,
                &float_reduction_operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
    }
}

#[test]
fn streaming_copy_encodes_non_temporal_pairs() {
    let register_model = physical_register_model();
    let kind = SelectedInstructionKind::StreamingCopy;
    let alternative = machine_alternative_key(MachineAlternativeFamily::StreamingCopy);
    let operands = register_view_ids(register_model, &["x0", "x1", "x2", "x3", "x4"]);
    let encoded =
        encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
    assert_eq!(encoded.bytes().len(), 104);
    let pairs: Vec<_> = encoded.bytes()[16..32]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    assert_eq!(pairs, [0xa941_0c04, 0xa801_0c24, 0xa940_0c04, 0xa800_0c24]);
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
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
fn packed_neon_scratch_regs_never_clobber_live_v31_inputs() {
    let register_model = physical_register_model();

    // Pair-narrowing ops when `dst == right` and `left` or `right` occupies `q31`/`q30`.
    let pair_cases = [
        (
            SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 12 },
            machine_alternative_key(MachineAlternativeFamily::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg),
            0x0f14_9c00_u32,
            0x4f14_9c00_u32,
        ),
        (
            SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 4 },
            machine_alternative_key(MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg),
            0x2f0c_8400_u32,
            0x6f0c_8400_u32,
        ),
        (
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
            machine_alternative_key(MachineAlternativeFamily::PackedPackI32x4PairToI16x8SaturatingReg),
            0x0e61_4800_u32,
            0x4e61_4800_u32,
        ),
        (
            SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            machine_alternative_key(MachineAlternativeFamily::PackedNarrowPairI16x8ToU8x16SaturatingReg),
            0x2e21_2800_u32,
            0x6e21_2800_u32,
        ),
    ];
    for (kind, alternative, lower_opcode, upper_opcode) in pair_cases {
        // l=q31, r=q14, d=q14 -> assemble in v31 (read l first, then r), then mov v14, v31.
        let operands = register_view_ids(register_model, &["q31", "q14", "q14"]);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        let words: Vec<u32> = encoded
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word_bytes| u32::from_le_bytes(*word_bytes))
            .collect();
        assert_eq!(
            words,
            vec![
                lower_opcode | (31 << 5) | 31,
                upper_opcode | (14 << 5) | 31,
                0x4ea0_1c00 | (31 << 16) | (31 << 5) | 14,
            ]
        );

        // l=q30, r=q31, d=q31 -> assemble in v30, then mov v31, v30.
        let operands = register_view_ids(register_model, &["q30", "q31", "q31"]);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        let words: Vec<u32> = encoded
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word_bytes| u32::from_le_bytes(*word_bytes))
            .collect();
        assert_eq!(
            words,
            vec![
                lower_opcode | (30 << 5) | 30,
                upper_opcode | (31 << 5) | 30,
                0x4ea0_1c00 | (30 << 16) | (30 << 5) | 31,
            ]
        );

        // l=q31, r=q31, d=q31 -> narrow once + dup.2d v31, v31[0].
        let operands = register_view_ids(register_model, &["q31", "q31", "q31"]);
        let encoded =
            encode_aarch64_selected_form(register_model, kind, alternative, &operands).unwrap();
        let words: Vec<u32> = encoded
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word_bytes| u32::from_le_bytes(*word_bytes))
            .collect();
        assert_eq!(
            words,
            vec![lower_opcode | (31 << 5) | 31, 0x4e08_0400 | (31 << 5) | 31]
        );
    }

    // Byte shift with source in q31 must zero q30 instead of clobbering q31.
    let encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { count: 4 },
        machine_alternative_key(MachineAlternativeFamily::PackedShiftLeftBytesU8x16Reg),
        &register_view_ids(register_model, &["q31", "q0"]),
    )
    .unwrap();
    let first_word = u32::from_le_bytes(encoded.bytes()[0..4].try_into().unwrap());
    assert_eq!(first_word, 0x6f00_e400 | 30);

    // Table lookup with inputs in q31/q30 must use q29 as scratch.
    let encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedTblU8x16RawReg,
        machine_alternative_key(MachineAlternativeFamily::PackedTblU8x16RawReg),
        &register_view_ids(register_model, &["q31", "q30", "q0"]),
    )
    .unwrap();
    let first_word = u32::from_le_bytes(encoded.bytes()[0..4].try_into().unwrap());
    assert_eq!(first_word, 0x4f04_e5e0 | 29);

    // FMA with a=q31, b=q30, c=q29, d=q31 must use q28 as scratch.
    let encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedFmaF32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedFmaF32x4Reg),
        &register_view_ids(register_model, &["q31", "q30", "q29", "q31"]),
    )
    .unwrap();
    let first_word = u32::from_le_bytes(encoded.bytes()[0..4].try_into().unwrap());
    assert_eq!(first_word, 0x4ea0_1c00 | (29 << 16) | (29 << 5) | 28);
}

#[test]
fn zero_branches_validate_signed_word_limits_and_every_encoded_bit() {
    let register_model = physical_register_model();
    let source = register_view_id(register_model, "x5");
    let form = Aarch64ConditionalBranchForm::CanonicalWordV1;
    for (family, opcode) in [
        (MachineAlternativeFamily::BranchIfZeroI64, 0xb400_0005),
        (MachineAlternativeFamily::BranchIfNonZeroI64, 0xb500_0005),
    ] {
        let alternative = machine_alternative_key(family);
        let encode = |distance| {
            encode_aarch64_selected_branch_if_zero_form(
                register_model,
                alternative,
                family,
                form,
                source,
                distance,
            )
        };
        for (distance, bits) in [(-1_048_576, 0x0080_0000), (1_048_572, 0x007f_ffe0)] {
            let branch = encode(distance).unwrap();
            assert_eq!(branch.bytes(), little_endian_bytes(&[opcode | bits]));
            reject_every_bit_flip(branch.bytes(), "zero branch", |bytes| {
                validate_aarch64_selected_branch_if_zero_form(
                    register_model,
                    alternative,
                    family,
                    form,
                    source,
                    distance,
                    bytes,
                )
                .is_err()
            });
        }
        for distance in [-1_048_580, -2, 1_048_576] {
            assert!(encode(distance).is_err());
        }
    }
}

#[test]
fn aarch64_atomic_ordering_instructions_emit_acquire_release_and_full_barriers() {
    let register_model = physical_register_model();
    let words_of = |bytes: &[u8]| -> Vec<u32> {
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
    };

    const DMB_SY: u32 = 0xd503_3fbf;
    const DMB_LD: u32 = 0xd503_3dbf;
    const DMB_ST: u32 = 0xd503_3ebf;

    for form in AtomicForm::ALL {
        let kind = SelectedInstructionKind::AtomicAccess { form };
        let operands = match form.operation {
            AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
                register_view_ids(register_model, &["x1", "x2", "x3", "x4", "x5", "x6", "x7"])
            }
            AtomicOperation::Load | AtomicOperation::Store => {
                register_view_ids(register_model, &["x1", "x2"])
            }
            AtomicOperation::CompareExchange => {
                register_view_ids(register_model, &["x9", "x10", "x11", "x12"])
            }
            AtomicOperation::CompareExchangeOnce => {
                register_view_ids(register_model, &["x1", "x2", "x3", "x4", "x5"])
            }
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap => register_view_ids(register_model, &["x9", "x10", "x11"]),
        };
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::AtomicAccess(form)),
            &operands,
        )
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

    let atomic_fence = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::AtomicFence,
        machine_alternative_key(MachineAlternativeFamily::AtomicFence),
        &[],
    )
    .expect("AtomicFence must encode");
    assert_eq!(words_of(atomic_fence.bytes()), vec![DMB_SY]);

    for (fence_kind, expected_word) in [
        (MemoryFenceKind::Aarch64Load, DMB_LD),
        (MemoryFenceKind::Aarch64Store, DMB_ST),
        (MemoryFenceKind::Aarch64Full, DMB_SY),
    ] {
        let memory_fence = encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::RegisterAccess {
                operation: RegisterOperation::MemoryFence(fence_kind),
            },
            machine_alternative_key(MachineAlternativeFamily::MemoryFence),
            &[],
        )
        .expect("MemoryFence must encode");
        assert_eq!(words_of(memory_fence.bytes()), vec![expected_word]);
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
        assert_eq!(bytes.len() % 4, 0);
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word_bytes| u32::from_le_bytes(*word_bytes))
            .collect();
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
                // fmov dRd, xRn
                vector_registers[destination_register] = integer_registers[first_source_register];
            } else if (instruction_word & 0xffff_fc00) == 0x1e27_0000 {
                // fmov sRd, wRn
                vector_registers[destination_register] =
                    u64::from(integer_registers[first_source_register] as u32);
            } else if (instruction_word & 0xffff_fc00) == 0x9e66_0000 {
                // fmov xRd, dRn
                integer_registers[destination_register] = vector_registers[first_source_register];
            } else if (instruction_word & 0xffff_fc00) == 0x1e26_0000 {
                // fmov wRd, sRn
                integer_registers[destination_register] =
                    u64::from(vector_registers[first_source_register] as u32);
            } else if matches!(
                instruction_word & 0xffa0_fc00,
                0x5e20_e400 | 0x7e20_e400 | 0x7ea0_e400
            ) {
                let is_double_precision = ((instruction_word >> 22) & 1) != 0;
                let opcode = instruction_word & 0xffa0_fc00;
                let comparison_holds = if is_double_precision {
                    let left_value = f64::from_bits(vector_registers[first_source_register]);
                    let right_value = f64::from_bits(vector_registers[second_source_register]);
                    match opcode {
                        0x5e20_e400 => left_value == right_value,
                        0x7e20_e400 => left_value >= right_value,
                        0x7ea0_e400 => left_value > right_value,
                        _ => unreachable!(),
                    }
                } else {
                    let left_value = f32::from_bits(vector_registers[first_source_register] as u32);
                    let right_value =
                        f32::from_bits(vector_registers[second_source_register] as u32);
                    match opcode {
                        0x5e20_e400 => left_value == right_value,
                        0x7e20_e400 => left_value >= right_value,
                        0x7ea0_e400 => left_value > right_value,
                        _ => unreachable!(),
                    }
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
                // extr (ror when rn == rm)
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
                // add / sub imm12 (unshifted)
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
                // cbz xRt, off
                let encoded_offset = ((instruction_word >> 5) & 0x7ffff) as i32;
                let word_offset = ((encoded_offset << 13) >> 13) as isize;
                if integer_registers[destination_register] == 0 {
                    program_counter += word_offset;
                    continue;
                }
            } else if (instruction_word & 0xfc00_0000) == 0x1400_0000 {
                // b off
                let encoded_offset = (instruction_word & 0x03ff_ffff) as i32;
                let word_offset = ((encoded_offset << 6) >> 6) as isize;
                program_counter += word_offset;
                continue;
            } else if (instruction_word & 0xff80_0000) == 0xd280_0000 {
                // movz xRd, imm16, lsl #hw*16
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

    let register_model = physical_register_model();
    let f64_samples: &[f64] = &[
        0.0,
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
    ];
    let f32_samples: &[f32] = &[
        0.0,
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
    ];

    for (predicate_operation, expected_bytes) in [
        (IeeeFloatArithmeticOperation::IsNan, 16usize),
        (IeeeFloatArithmeticOperation::IsFinite, 16),
        (IeeeFloatArithmeticOperation::IsNormal, 20),
        (IeeeFloatArithmeticOperation::IsInfinite, 28),
        (IeeeFloatArithmeticOperation::IsSubnormal, 28),
    ] {
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let form = IeeeFloatArithmeticForm {
                operation: predicate_operation,
                format,
            };
            for register_pair in [&["x1", "x2"][..], &["x0", "x0"][..]] {
                let operands = register_view_ids(register_model, register_pair);
                let encoded = encode_aarch64_selected_form(
                    register_model,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                    machine_alternative_key(MachineAlternativeFamily::NearestIeeeFloatArithmetic(
                        form,
                    )),
                    &operands,
                )
                .unwrap();
                assert_eq!(encoded.bytes().len(), expected_bytes, "{form:?}");
                let (source_register, destination_register) = if register_pair[0] == "x0" {
                    (0, 0)
                } else {
                    (1, 2)
                };
                if format == IeeeFloatFormat::Binary64 {
                    for &sample in f64_samples {
                        let expected = match predicate_operation {
                            IeeeFloatArithmeticOperation::IsNan => sample.is_nan(),
                            IeeeFloatArithmeticOperation::IsFinite => sample.is_finite(),
                            IeeeFloatArithmeticOperation::IsNormal => sample.is_normal(),
                            IeeeFloatArithmeticOperation::IsInfinite => sample.is_infinite(),
                            IeeeFloatArithmeticOperation::IsSubnormal => sample.is_subnormal(),
                            IeeeFloatArithmeticOperation::DirectedBinary { .. }
                            | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                            | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
                            | IeeeFloatArithmeticOperation::Add
                            | IeeeFloatArithmeticOperation::Subtract
                            | IeeeFloatArithmeticOperation::Multiply
                            | IeeeFloatArithmeticOperation::Divide
                            | IeeeFloatArithmeticOperation::Minimum
                            | IeeeFloatArithmeticOperation::Maximum
                            | IeeeFloatArithmeticOperation::Negate
                            | IeeeFloatArithmeticOperation::SquareRoot
                            | IeeeFloatArithmeticOperation::ConvertFormat
                            | IeeeFloatArithmeticOperation::FromInteger(_)
                            | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                            | IeeeFloatArithmeticOperation::MultiplyThenAdd
                            | IeeeFloatArithmeticOperation::FusedMultiplyAdd
                            | IeeeFloatArithmeticOperation::Classify
                            | IeeeFloatArithmeticOperation::Compare(_) => unreachable!(),
                        };
                        let actual = execute_float_instructions(
                            encoded.bytes(),
                            &[(source_register, sample.to_bits())],
                            destination_register,
                        );
                        assert_eq!(
                            actual,
                            u64::from(expected),
                            "{form:?} on {sample:?} ({register_pair:?})"
                        );
                    }
                } else {
                    for &sample in f32_samples {
                        let expected = match predicate_operation {
                            IeeeFloatArithmeticOperation::IsNan => sample.is_nan(),
                            IeeeFloatArithmeticOperation::IsFinite => sample.is_finite(),
                            IeeeFloatArithmeticOperation::IsNormal => sample.is_normal(),
                            IeeeFloatArithmeticOperation::IsInfinite => sample.is_infinite(),
                            IeeeFloatArithmeticOperation::IsSubnormal => sample.is_subnormal(),
                            IeeeFloatArithmeticOperation::DirectedBinary { .. }
                            | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                            | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
                            | IeeeFloatArithmeticOperation::Add
                            | IeeeFloatArithmeticOperation::Subtract
                            | IeeeFloatArithmeticOperation::Multiply
                            | IeeeFloatArithmeticOperation::Divide
                            | IeeeFloatArithmeticOperation::Minimum
                            | IeeeFloatArithmeticOperation::Maximum
                            | IeeeFloatArithmeticOperation::Negate
                            | IeeeFloatArithmeticOperation::SquareRoot
                            | IeeeFloatArithmeticOperation::ConvertFormat
                            | IeeeFloatArithmeticOperation::FromInteger(_)
                            | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                            | IeeeFloatArithmeticOperation::MultiplyThenAdd
                            | IeeeFloatArithmeticOperation::FusedMultiplyAdd
                            | IeeeFloatArithmeticOperation::Classify
                            | IeeeFloatArithmeticOperation::Compare(_) => unreachable!(),
                        };
                        // Populate dirty upper 32 bits to verify f32 ignores bits [63:32].
                        let sample_with_nonzero_upper_bits =
                            0xdead_beef_0000_0000u64 | u64::from(sample.to_bits());
                        let actual = execute_float_instructions(
                            encoded.bytes(),
                            &[(source_register, sample_with_nonzero_upper_bits)],
                            destination_register,
                        );
                        assert_eq!(
                            actual,
                            u64::from(expected),
                            "{form:?} on {sample:?} ({register_pair:?})"
                        );
                    }
                }
            }
        }
    }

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
            let operands = register_view_ids(register_model, &["x1", "x2", "x0"]);
            let encoded = encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                machine_alternative_key(MachineAlternativeFamily::NearestIeeeFloatArithmetic(form)),
                &operands,
            )
            .unwrap();
            assert_eq!(encoded.bytes().len(), 20, "{form:?}");
            if format == IeeeFloatFormat::Binary64 {
                for &left_value in &[0.0, -0.0, -1.0, 1.0, f64::INFINITY, f64::NAN] {
                    for &right_value in &[0.0, -0.0, -1.0, 1.0, f64::INFINITY, f64::NAN] {
                        let expected = match comparison {
                            IeeeFloatComparisonOperation::Equal => left_value == right_value,
                            IeeeFloatComparisonOperation::NotEqual => left_value != right_value,
                            IeeeFloatComparisonOperation::Less => left_value < right_value,
                            IeeeFloatComparisonOperation::LessOrEqual => left_value <= right_value,
                            IeeeFloatComparisonOperation::Greater => left_value > right_value,
                            IeeeFloatComparisonOperation::GreaterOrEqual => {
                                left_value >= right_value
                            }
                        };
                        let actual = execute_float_instructions(
                            encoded.bytes(),
                            &[(1, left_value.to_bits()), (2, right_value.to_bits())],
                            0,
                        );
                        assert_eq!(
                            actual,
                            u64::from(expected),
                            "{form:?} on ({left_value:?}, {right_value:?})"
                        );
                    }
                }
            } else {
                for &left_value in &[0.0f32, -0.0, -1.0, 1.0, f32::INFINITY, f32::NAN] {
                    for &right_value in &[0.0f32, -0.0, -1.0, 1.0, f32::INFINITY, f32::NAN] {
                        let expected = match comparison {
                            IeeeFloatComparisonOperation::Equal => left_value == right_value,
                            IeeeFloatComparisonOperation::NotEqual => left_value != right_value,
                            IeeeFloatComparisonOperation::Less => left_value < right_value,
                            IeeeFloatComparisonOperation::LessOrEqual => left_value <= right_value,
                            IeeeFloatComparisonOperation::Greater => left_value > right_value,
                            IeeeFloatComparisonOperation::GreaterOrEqual => {
                                left_value >= right_value
                            }
                        };
                        let actual = execute_float_instructions(
                            encoded.bytes(),
                            &[
                                (1, 0xaaaa_0000_0000_0000 | u64::from(left_value.to_bits())),
                                (2, 0x5555_0000_0000_0000 | u64::from(right_value.to_bits())),
                            ],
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
}

#[test]
fn count_ones_u64_and_u32_encode_exact_neon_words_and_reject_bad_operands() {
    let register_model = physical_register_model();

    // CountOnesU64 x1 -> x2:
    //   fmov d31, x1 (0x9e67_003f)
    //   cnt v31.8b, v31.8b (0x0e20_5bff)
    //   addv b31, v31.8b (0x0e31_bbff)
    //   umov w2, v31.b[0] (0x0e01_3fe2)
    let operands = register_view_ids(register_model, &["x1", "x2"]);
    let encoded_64_bits = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CountOnesU64,
        machine_alternative_key(MachineAlternativeFamily::CountOnesU64),
        &operands,
    )
    .unwrap();
    let expected_64_bits: Vec<u8> = [0x9e67_003f_u32, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_64_bits.bytes(), expected_64_bits.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::CountOnesU64,
            machine_alternative_key(MachineAlternativeFamily::CountOnesU64),
            &operands,
            encoded_64_bits.bytes()
        )
        .unwrap(),
        encoded_64_bits
    );

    // CountOnesU32 x1 -> x2: fmov s31, w1 (0x1e27_003f) + cnt + addv + umov
    let encoded_32_bits = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::CountOnesU32,
        machine_alternative_key(MachineAlternativeFamily::CountOnesU32),
        &operands,
    )
    .unwrap();
    let expected_32_bits: Vec<u8> = [0x1e27_003f_u32, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_32_bits.bytes(), expected_32_bits.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::CountOnesU32,
            machine_alternative_key(MachineAlternativeFamily::CountOnesU32),
            &operands,
            encoded_32_bits.bytes()
        )
        .unwrap(),
        encoded_32_bits
    );

    // Reject wrong register bank (vector operand instead of GPR)
    let invalid_operands = register_view_ids(register_model, &["q0", "x2"]);
    assert!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::CountOnesU64,
            machine_alternative_key(MachineAlternativeFamily::CountOnesU64),
            &invalid_operands
        )
        .is_err()
    );
}

#[test]
fn packed_clmul_step_and_xor_avoid_clobbering_live_operands() {
    let register_model = physical_register_model();
    let step_key = machine_alternative_key(MachineAlternativeFamily::PackedClmulStepU64x2Reg);
    let xor_key = machine_alternative_key(MachineAlternativeFamily::PackedClmulXorU64x2Reg);

    // Step with left == q16 (which previously collided with scratch 16 + (16 & 7) == 16):
    // pmull must write a scratch distinct from q16, q0, q1 so pmull2 reads intact q16.
    let step_operands = register_view_ids(register_model, &["q16", "q0", "q1"]);
    let step_encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedClmulStepU64x2Reg,
        step_key,
        &step_operands,
    )
    .unwrap();
    assert_eq!(step_encoded.bytes().len(), 12);
    let first_step_word = u32::from_le_bytes(step_encoded.bytes()[0..4].try_into().unwrap());
    let second_step_word = u32::from_le_bytes(step_encoded.bytes()[4..8].try_into().unwrap());
    let third_step_word = u32::from_le_bytes(step_encoded.bytes()[8..12].try_into().unwrap());
    let scratch = (first_step_word & 31) as u8;
    assert!((16..24).contains(&scratch));
    assert_ne!(scratch, 16);
    assert_ne!(scratch, 0);
    assert_ne!(scratch, 1);
    assert_eq!(second_step_word & 31, 1);
    assert_eq!((third_step_word >> 16) & 31, u32::from(scratch));
    validate_aarch64_selected_form_encoding(
        register_model,
        SelectedInstructionKind::PackedClmulStepU64x2Reg,
        step_key,
        &step_operands,
        step_encoded.bytes(),
    )
    .unwrap();

    // Xor with left == q16 and dst == xor == q17:
    // pmull and pmull2 must both write distinct scratches outside {q16, q0, q17},
    // leaving q17 intact for eor3.
    let xor_operands = register_view_ids(register_model, &["q16", "q0", "q17", "q17"]);
    let xor_encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedClmulXorU64x2Reg,
        xor_key,
        &xor_operands,
    )
    .unwrap();
    assert_eq!(xor_encoded.bytes().len(), 12);
    let first_xor_word = u32::from_le_bytes(xor_encoded.bytes()[0..4].try_into().unwrap());
    let second_xor_word = u32::from_le_bytes(xor_encoded.bytes()[4..8].try_into().unwrap());
    let third_xor_word = u32::from_le_bytes(xor_encoded.bytes()[8..12].try_into().unwrap());
    let low_scratch = (first_xor_word & 31) as u8;
    let high_scratch = (second_xor_word & 31) as u8;
    assert!((16..24).contains(&low_scratch));
    assert!((16..24).contains(&high_scratch));
    assert_ne!(low_scratch, high_scratch);
    for operand in [16_u8, 0, 17] {
        assert_ne!(low_scratch, operand);
        assert_ne!(high_scratch, operand);
    }
    // eor3 Vd.16B, Vn.16B, Vm.16B, Va.16B -> Rd=17, Rn=high_scratch, Rm=low_scratch, Ra=17
    assert_eq!(third_xor_word & 31, 17);
    assert_eq!((third_xor_word >> 5) & 31, u32::from(high_scratch));
    assert_eq!((third_xor_word >> 10) & 31, 17);
    assert_eq!((third_xor_word >> 16) & 31, u32::from(low_scratch));
    validate_aarch64_selected_form_encoding(
        register_model,
        SelectedInstructionKind::PackedClmulXorU64x2Reg,
        xor_key,
        &xor_operands,
        xor_encoded.bytes(),
    )
    .unwrap();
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
        // `ext.16b vd, vn, vm, #imm`
        if (word & 0xffe0_8400) == 0x6e00_0000 {
            return (
                vec![first_source_register, second_source_register],
                destination_register,
                false,
            );
        }
        // Default 2-source NEON RRR (`pmull`, `pmull2`, `eor`, `and`, `add`, `mul`, `smull`, `umull`, `uzp`, `addp`, `sqadd`)
        (
            vec![first_source_register, second_source_register],
            destination_register,
            false,
        )
    }

    fn verify_no_input_clobber(
        register_model: &ValidatedPhysicalRegisterModel,
        kind: SelectedInstructionKind,
        alternative: MachineAlternativeKey,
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
        let operand_views = register_view_ids(register_model, &operand_name_refs);
        let encoded = encode_aarch64_selected_form(register_model, kind, alternative, &operand_views)
            .unwrap_or_else(|error| {
                panic!(
                    "failed to encode {kind:?} (variant {}) with inputs={input_registers:?} dst={destination_register}: {error:?}",
                    alternative.variant
                )
            });
        validate_aarch64_selected_form_encoding(
            register_model,
            kind,
            alternative,
            &operand_views,
            encoded.bytes(),
        )
        .unwrap();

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

        for (word_index, chunk) in encoded.bytes().as_chunks::<4>().0.iter().enumerate() {
            let word = u32::from_le_bytes(*chunk);
            let (reads, written_register, is_move) = decode_neon_word_reads_and_write(word);
            let mut moved_value = RegisterProvenance::Computed;
            for read_register in reads {
                match provenance[usize::from(read_register)] {
                    RegisterProvenance::Unassigned => {
                        panic!(
                            "{kind:?} (inputs={input_registers:?} dst={destination_register}) word {word_index} (0x{word:08x}) reads unassigned v{read_register}"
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
                "{kind:?} (inputs={input_registers:?} dst={destination_register}) word {word_index} (0x{word:08x}) writes undeclared v{written_register}"
            );
            provenance[usize::from(written_register)] = if is_move {
                moved_value
            } else {
                RegisterProvenance::Computed
            };
        }
        assert_eq!(
            inputs_seen_mask, expected_inputs_mask,
            "{kind:?} (inputs={input_registers:?} dst={destination_register}) clobbered an input before reading it (seen=0b{inputs_seen_mask:b}, expected=0b{expected_inputs_mask:b})"
        );
    }

    let register_model = physical_register_model();
    let carryless_multiply_registers = [0_u8, 16, 17, 18, 23];
    for &left in &carryless_multiply_registers {
        for &right in &carryless_multiply_registers {
            for &destination_register in &carryless_multiply_registers {
                verify_no_input_clobber(
                    register_model,
                    SelectedInstructionKind::PackedClmulStepU64x2Reg,
                    machine_alternative_key(MachineAlternativeFamily::PackedClmulStepU64x2Reg),
                    &[left, right],
                    destination_register,
                    16,
                    8,
                );
            }
        }
    }
    let carryless_multiply_xor_registers = [0_u8, 16, 17, 23];
    for &left in &carryless_multiply_xor_registers {
        for &right in &carryless_multiply_xor_registers {
            for &xor in &carryless_multiply_xor_registers {
                for &destination_register in &carryless_multiply_xor_registers {
                    verify_no_input_clobber(
                        register_model,
                        SelectedInstructionKind::PackedClmulXorU64x2Reg,
                        machine_alternative_key(MachineAlternativeFamily::PackedClmulXorU64x2Reg),
                        &[left, right, xor],
                        destination_register,
                        16,
                        8,
                    );
                }
            }
        }
    }
    let high_scratch_pool = [0_u8, 28, 29, 30, 31];
    for &left in &high_scratch_pool {
        for &right in &high_scratch_pool {
            for &destination_register in &high_scratch_pool {
                for (kind, family, scratch_start, scratch_count) in [
                    (
                        SelectedInstructionKind::PackedTblU8x16RawReg,
                        MachineAlternativeFamily::PackedTblU8x16RawReg,
                        29_u8,
                        3_u8,
                    ),
                    (
                        SelectedInstructionKind::PackedMulHighI16x8Reg,
                        MachineAlternativeFamily::PackedMulHighI16x8Reg,
                        28,
                        4,
                    ),
                    (
                        SelectedInstructionKind::PackedMulAddWordsToI32x4Reg,
                        MachineAlternativeFamily::PackedMulAddWordsToI32x4Reg,
                        28,
                        4,
                    ),
                    (
                        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg,
                        MachineAlternativeFamily::PackedMulAddBytesU8I8SatToI16x8Reg,
                        28,
                        4,
                    ),
                    (
                        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                        MachineAlternativeFamily::PackedPackI32x4PairToI16x8SaturatingReg,
                        30,
                        2,
                    ),
                    (
                        SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 16 },
                        MachineAlternativeFamily::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                        30,
                        2,
                    ),
                ] {
                    verify_no_input_clobber(
                        register_model,
                        kind,
                        machine_alternative_key(family),
                        &[left, right],
                        destination_register,
                        scratch_start,
                        scratch_count,
                    );
                }
            }
        }
    }
    let ternary_pool = [0_u8, 27, 28, 30, 31];
    for &first in &ternary_pool {
        for &second in &ternary_pool {
            for &third in &ternary_pool {
                for &destination_register in &ternary_pool {
                    verify_no_input_clobber(
                        register_model,
                        SelectedInstructionKind::PackedMulAddI32x4Reg,
                        machine_alternative_key(MachineAlternativeFamily::PackedMulAddI32x4Reg),
                        &[first, second, third],
                        destination_register,
                        28,
                        4,
                    );
                    verify_no_input_clobber(
                        register_model,
                        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
                        MachineAlternativeKey {
                            family: MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4Reg,
                            variant: 1,
                        },
                        &[first, second, third],
                        destination_register,
                        27,
                        5,
                    );
                    verify_no_input_clobber(
                        register_model,
                        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
                        machine_alternative_key(
                            MachineAlternativeFamily::PackedTableLookup2U8x16Reg,
                        ),
                        &[first, second, third],
                        destination_register,
                        28,
                        4,
                    );
                }
            }
        }
    }
}

#[test]
fn packed_lane_to_gpr_encodes_umov_and_smov_and_refuses_impossible_lanes() {
    let register_model = physical_register_model();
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
        let kind = SelectedInstructionKind::PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend,
        };
        let operands = register_view_ids(register_model, register_names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
        for bit in 0..32 {
            let mut mutated = expected;
            mutated[bit / 8] ^= 1 << (bit % 8);
            assert!(
                validate_aarch64_selected_form_encoding(
                    register_model,
                    kind,
                    machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
                    &operands,
                    &mutated,
                )
                .is_err(),
                "{kind:?} accepted a flipped bit {bit}"
            );
        }
    }
    // Lanes outside the 16-byte register, unsupported widths, and a 64-bit
    // sign extension (no `smov x, v.d[k]` exists) all refuse.
    for (lane_bytes, lane_index, sign_extend) in [
        (1_u8, 16_u8, false),
        (2, 8, false),
        (4, 4, true),
        (8, 2, false),
        (8, 0, true),
        (3, 0, false),
        (16, 0, false),
    ] {
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                SelectedInstructionKind::PackedLaneToGpr {
                    lane_bytes,
                    lane_index,
                    sign_extend,
                },
                machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
                &register_view_ids(register_model, &["q0", "x1"]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "lane_bytes={lane_bytes} lane_index={lane_index} sign_extend={sign_extend}"
        );
    }
    let valid = SelectedInstructionKind::PackedLaneToGpr {
        lane_bytes: 2,
        lane_index: 1,
        sign_extend: false,
    };
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            valid,
            machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
            &register_view_ids(register_model, &["x0", "q1"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            valid,
            machine_alternative_key(MachineAlternativeFamily::PackedLaneToGpr),
            &register_view_ids(register_model, &["q0"])
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            valid,
            machine_alternative_key(MachineAlternativeFamily::PackedToGpr64),
            &register_view_ids(register_model, &["q0", "x1"])
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_mul_sub_i32x4_encodes_mls_4s() {
    let register_model = physical_register_model();
    // mls.4s v2, v0, v1 (d == c: single 4-byte instruction, assembler word 0x6ea1_9402)
    let tied = register_view_ids(register_model, &["q0", "q1", "q2", "q2"]);
    let encoded = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulSubI32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulSubI32x4Reg),
        &tied,
    )
    .unwrap();
    assert_eq!(encoded.bytes(), 0x6ea1_9402_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            register_model,
            SelectedInstructionKind::PackedMulSubI32x4Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMulSubI32x4Reg),
            &tied,
            encoded.bytes(),
        )
        .unwrap(),
        encoded
    );
    // The multiply-add family key must not validate the multiply-subtract form.
    assert_eq!(
        encode_aarch64_selected_form(
            register_model,
            SelectedInstructionKind::PackedMulSubI32x4Reg,
            machine_alternative_key(MachineAlternativeFamily::PackedMulAddI32x4Reg),
            &tied,
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
    // d == a: mov v31, vc; mls v31, va, vb; mov vd, v31 (12 bytes).
    let aliased = register_view_ids(register_model, &["q0", "q1", "q2", "q0"]);
    let encoded_alias = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedMulSubI32x4Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedMulSubI32x4Reg),
        &aliased,
    )
    .unwrap();
    let expected_alias: Vec<u8> = [0x4ea2_1c5f_u32, 0x6ea1_941f_u32, 0x4ebf_1fe0_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_alias.bytes(), expected_alias.as_slice());
}

#[test]
fn packed_widen_mul_32_to_64_encodes_smull_umull_smlal_umlal_2d() {
    let register_model = physical_register_model();
    // Reference words assembled with `clang -arch arm64` for `(v1, v2) -> v3`
    // and `(v1, v2, v3) -> v3`.
    for (kind, family, word) in [
        (
            SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg,
            MachineAlternativeFamily::PackedWidenMulI32x2ToI64x2Reg,
            0x0ea2_c023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg,
            MachineAlternativeFamily::PackedWidenMulHighI32x4ToI64x2Reg,
            0x4ea2_c023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg,
            MachineAlternativeFamily::PackedWidenMulU32x2ToU64x2Reg,
            0x2ea2_c023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg,
            MachineAlternativeFamily::PackedWidenMulHighU32x4ToU64x2Reg,
            0x6ea2_c023_u32,
        ),
    ] {
        let operands = register_view_ids(register_model, &["q1", "q2", "q3"]);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        reject_every_bit_flip(&expected, "widen_mul_2d", |mutated| {
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &operands,
                mutated,
            )
            .is_err()
        });
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::PackedWidenMulI16x4ToI32x4Reg),
                &operands,
            ),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }

    for (kind, family, word) in [
        (
            SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg,
            MachineAlternativeFamily::PackedWidenMulAddI32x2ToI64x2Reg,
            0x0ea2_8023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg,
            MachineAlternativeFamily::PackedWidenMulAddHighI32x4ToI64x2Reg,
            0x4ea2_8023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg,
            MachineAlternativeFamily::PackedWidenMulAddU32x2ToU64x2Reg,
            0x2ea2_8023_u32,
        ),
        (
            SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg,
            MachineAlternativeFamily::PackedWidenMulAddHighU32x4ToU64x2Reg,
            0x6ea2_8023_u32,
        ),
    ] {
        let tied_operands = register_view_ids(register_model, &["q1", "q2", "q3", "q3"]);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            register_model,
            kind,
            machine_alternative_key(family),
            &tied_operands,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &tied_operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        reject_every_bit_flip(&expected, "widen_mul_add_2d", |mutated| {
            validate_aarch64_selected_form_encoding(
                register_model,
                kind,
                machine_alternative_key(family),
                &tied_operands,
                mutated,
            )
            .is_err()
        });
        assert_eq!(
            encode_aarch64_selected_form(
                register_model,
                kind,
                machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddI16x4ToI32x4Reg),
                &tied_operands,
            ),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }

    // Untied `smlal.2d`: mov v4, v3; smlal.2d v4, v1, v2 (8 bytes).
    let untied = register_view_ids(register_model, &["q1", "q2", "q3", "q4"]);
    let encoded_untied = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddI32x2ToI64x2Reg),
        &untied,
    )
    .unwrap();
    let expected_untied: Vec<u8> = [0x4ea3_1c64_u32, 0x0ea2_8024_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_untied.bytes(), expected_untied.as_slice());

    // Aliased `smlal.2d` (`d == a`): mov v31, v3; smlal.2d v31, v1, v2; mov v1, v31 (12 bytes).
    let aliased = register_view_ids(register_model, &["q1", "q2", "q3", "q1"]);
    let encoded_alias = encode_aarch64_selected_form(
        register_model,
        SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg,
        machine_alternative_key(MachineAlternativeFamily::PackedWidenMulAddI32x2ToI64x2Reg),
        &aliased,
    )
    .unwrap();
    let expected_alias: Vec<u8> = [0x4ea3_1c7f_u32, 0x0ea2_803f_u32, 0x4ebf_1fe1_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_alias.bytes(), expected_alias.as_slice());
}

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
    IeeeFloatToIntegerDomain, LocalStorageSlotId, MachineAlternativeFamily as Fam,
    MachineAlternativeKey, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineSizeKnowledge, MemoryFenceKind, PackedByteWidth, RegisterOperation,
    SaturatingCarrier as C, SaturatingOperation as SatOp, SelectedCallTarget,
    SelectedImageAddressReference, SelectedInstructionKind as Kind, SystemRegister, TrappingForm,
    TrappingOperation as TrapOp,
};
use semantic_vocabulary::{
    IntegerSign, IntegerValue, MachineId, ObligationId, OperationId, PlaceId,
};
use target::NativeTarget;

fn phys() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_aarch64_physical_register_model()
}

fn v(p: &ValidatedPhysicalRegisterModel, name: &str) -> RegisterViewId {
    p.model().view_named(name).unwrap().id
}

fn vs(p: &ValidatedPhysicalRegisterModel, names: &[&str]) -> Vec<RegisterViewId> {
    names.iter().map(|n| v(p, n)).collect()
}

fn key(family: Fam) -> MachineAlternativeKey {
    MachineAlternativeKey { family, variant: 0 }
}

fn le(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn ob() -> ObligationId {
    ObligationId::new(1).unwrap()
}

fn fact() -> AcceptedObligationFactIdentity {
    AcceptedObligationFactIdentity::from_bytes([3; 32])
}

// GNU as 2.42, little endian. Assemble ADD x2,x1,#value, SUB x2,x1,#value
// and CMP x0,#value in order for each unshifted value, then each nonzero
// shifted value. The optional .text section enables a byte-for-byte replay.
#[test]
fn add_sub_compare_match_gnu_as_for_both_immediate_ranges() {
    let physical = phys();
    let arithmetic = vs(physical, &["x1", "x2"]);
    let comparison = vs(physical, &["x0"]);
    let mut actual = Vec::with_capacity(8191 * 12);
    for value in (0..=4095_u128).chain((1..=4095_u128).map(|field| field << 12)) {
        let immediate = IntegerValue::Unsigned(value);
        let add = Kind::ExactAddI64Immediate {
            immediate,
            obligation: ob(),
            accepted_fact: fact(),
        };
        let subtract = Kind::WrappingSubtractI64Immediate { immediate };
        let compare = Kind::CompareI64Immediate { immediate };
        for (kind, family, registers) in [
            (add, Fam::ExactAddI64Immediate, &arithmetic),
            (subtract, Fam::WrappingSubtractI64Immediate, &arithmetic),
            (compare, Fam::CompareI64Immediate, &comparison),
        ] {
            let encoded =
                encode_aarch64_selected_form(physical, kind, key(family), registers).unwrap();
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
        let kind = Kind::WrappingSubtractI64Immediate {
            immediate: IntegerValue::Unsigned(value),
        };
        assert!(
            encode_aarch64_selected_form(
                physical,
                kind,
                key(Fam::WrappingSubtractI64Immediate),
                &arithmetic
            )
            .is_err()
        );
    }
    for offset in [4097, -4097, i32::MIN] {
        let kind = Kind::WrappingAddI64Immediate { offset };
        assert!(
            encode_aarch64_selected_form(
                physical,
                kind,
                key(Fam::WrappingAddI64Immediate),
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
        Kind::ExtendIntegerWord(
            selected_instructions::IntegerWordExtension::for_integer(integer).unwrap(),
        )
    };
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

    let p = phys();
    #[rustfmt::skip]
    let cases: Vec<(Kind, Fam, &[&str], &[u32], bool)> = vec![
        (Kind::AtomicFence, Fam::AtomicFence, &[], &[0xd503_3fbf], false),
        (Kind::RegisterAccess { operation: RegisterOperation::CpuPause }, Fam::CpuPause, &[], &[0xd503_203f], false),
        (Kind::RegisterAccess { operation: RegisterOperation::PrefetchRead { streaming: false } }, Fam::PrefetchRead, &["x3"], &[0xf980_0060], false),
        (Kind::RegisterAccess { operation: RegisterOperation::PrefetchRead { streaming: true } }, Fam::PrefetchRead, &["x4"], &[0xf980_0081], false),
        (Kind::Crash, Fam::Crash, &[], &[0xd420_0000], false),
        (Kind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Load) }, Fam::MemoryFence, &[], &[0xd503_3dbf], false),
        (Kind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Store) }, Fam::MemoryFence, &[], &[0xd503_3ebf], false),
        (Kind::RegisterAccess { operation: RegisterOperation::MemoryFence(MemoryFenceKind::Aarch64Full) }, Fam::MemoryFence, &[], &[0xd503_3fbf], false),
        (Kind::RegisterAccess { operation: RegisterOperation::SystemRead(SystemRegister::SctlrEl1) }, Fam::SystemRegisterRead, &["x3"], &[0xd538_1003], false),
        (Kind::RegisterAccess { operation: RegisterOperation::SystemWrite(SystemRegister::TpidrEl1) }, Fam::SystemRegisterWrite, &["x4"], &[0xd518_d084], false),
        (Kind::ReturnUnit, Fam::ReturnUnit, &[], &[0xd65f_03c0], false),
        (Kind::ReturnScalar, Fam::ReturnScalar, &["x0"], &[0xd65f_03c0], false),
        (Kind::ReturnScalar, Fam::ReturnScalar, &["d0"], &[0xd65f_03c0], false),
        (Kind::ReturnAggregate { fragment_count: 2 }, Fam::ReturnAggregate, &["x0", "x1"], &[0xd65f_03c0], false),
        (Kind::MaterializeBooleanEqual, Fam::MaterializeBooleanEqual, &["x2"], &[0x9a9f_17e2], false),
        (Kind::MaterializeBooleanNotEqual, Fam::MaterializeBooleanNotEqual, &["x2"], &[0x9a9f_07e2], false),
        (Kind::MaterializeBooleanU64LessThan, Fam::MaterializeBooleanU64LessThan, &["x2"], &[0x9a9f_27e2], false),
        (Kind::MaterializeBooleanI64LessThan, Fam::MaterializeBooleanI64LessThan, &["x2"], &[0x9a9f_a7e2], false),
        (Kind::MaterializeBooleanU64LessOrEqual, Fam::MaterializeBooleanU64LessOrEqual, &["x2"], &[0x9a9f_87e2], false),
        (Kind::MaterializeBooleanI64LessOrEqual, Fam::MaterializeBooleanI64LessOrEqual, &["x2"], &[0x9a9f_c7e2], false),
        (Kind::MaterializeI64 { value: IntegerValue::Unsigned(0x1234_0000_5678_9abc) }, Fam::MaterializeI64, &["x5"], &[0xd293_5785, 0xf2aa_cf05, 0xf2e2_4685], false),
        (Kind::ImageAddress { reference: SelectedImageAddressReference::RetainedEntryStorageStart }, Fam::ImageAddress, &["x3"], &[0x9000_0003, 0x9100_0063], false),
        (Kind::CopyI64, Fam::CopyI64, &["x1", "x2"], &[0xaa01_03e2], false),
        (Kind::BitwiseNotI64, Fam::BitwiseNotI64, &["x1", "x2"], &[0xaa21_03e2], false),
        (Kind::TrailingZerosU64, Fam::TrailingZerosU64, &["x1", "x2"], &[0xdac0_0022, 0xdac0_1042], false),
        (Kind::TrailingZerosU32, Fam::TrailingZerosU32, &["x1", "x2"], &[0x5ac0_0022, 0x5ac0_1042], false),
        (Kind::LeadingZerosU64, Fam::LeadingZerosU64, &["x1", "x2"], &[0xdac0_1022], false),
        (Kind::LeadingZerosU32, Fam::LeadingZerosU32, &["x1", "x2"], &[0x5ac0_1022], false),
        (Kind::SwapBytesU64, Fam::SwapBytesU64, &["x1", "x2"], &[0xdac0_0c22], false),
        (Kind::SwapBytesU32, Fam::SwapBytesU32, &["x1", "x2"], &[0x5ac0_0822], false),
        (Kind::ZeroExtendU8, Fam::ZeroExtendU8, &["x1", "x2"], &[0xd340_1c22], false),
        (Kind::ZeroExtendU16, Fam::ZeroExtendU16, &["x1", "x2"], &[0xd340_3c22], false),
        (Kind::ZeroExtendU32, Fam::ZeroExtendU32, &["x1", "x2"], &[0xd340_7c22], false),
        (extend_thirteen(Unsigned), Fam::ExtendIntegerWord, &["x1", "x2"], &[0xd340_3022], false),
        (extend_thirteen(Signed), Fam::ExtendIntegerWord, &["x1", "x1"], &[0x9340_3021], false),
        (Kind::SignExtendI8, Fam::SignExtendI8, &["x1", "x2"], &[0x9340_1c22], false),
        (Kind::SignExtendI16, Fam::SignExtendI16, &["x1", "x2"], &[0x9340_3c22], false),
        (Kind::SignExtendI32, Fam::SignExtendI32, &["x1", "x2"], &[0x9340_7c22], false),
        (Kind::CompareI64Zero, Fam::CompareI64Zero, &["x3"], &[0xf100_007f], true),
        (Kind::CompareI64Immediate { immediate: IntegerValue::Unsigned(42) }, Fam::CompareI64Immediate, &["x3"], &[0xf100_a87f], true),
        (Kind::CompareI64, Fam::CompareI64, &["x1", "x2"], &[0xeb02_003f], true),
        (
            Kind::ConditionalCompareI64Immediate {
                immediate: 10,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            Fam::ConditionalCompareI64Immediate,
            &["x0"],
            &[0xfa4a_1804],
            true,
        ),
        (
            Kind::ConditionalCompareI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
                nzcv: 0,
            },
            Fam::ConditionalCompareI64,
            &["x3", "x5"],
            &[0xfa45_0060],
            true,
        ),
        (Kind::ByteViewAddress, Fam::ByteViewAddress, &["x1", "x2", "x3"], &[0x8b02_0023], false),
        (Kind::AddShiftedLeftI64 { shift: 1 }, Fam::AddShiftedLeftI64, &["x1", "x2", "x3"], &[0x8b02_0423], false),
        (Kind::AddShiftedLeftI64 { shift: 4 }, Fam::AddShiftedLeftI64, &["x1", "x2", "x3"], &[0x8b02_1023], false),
        (Kind::WrappingAddI64, Fam::WrappingAddI64, &["x1", "x2", "x3"], &[0x8b02_0023], false),
        (Kind::WrappingSubtractI64, Fam::WrappingSubtractI64, &["x1", "x2", "x3"], &[0xcb02_0023], false),
        (Kind::WrappingMultiplyI64, Fam::WrappingMultiplyI64, &["x1", "x2", "x3"], &[0x9b02_7c23], false),
        (Kind::MultiplyAddI64, Fam::MultiplyAddI64, &["x1", "x2", "x4", "x3"], &[0x9b02_1023], false),
        (Kind::BitwiseAndI64, Fam::BitwiseAndI64, &["x1", "x2", "x3"], &[0x8a02_0023], false),
        (Kind::BitwiseOrI64, Fam::BitwiseOrI64, &["x1", "x2", "x3"], &[0xaa02_0023], false),
        (Kind::BitwiseXorI64, Fam::BitwiseXorI64, &["x1", "x2", "x3"], &[0xca02_0023], false),
        (Kind::ExactAddI64Immediate { immediate: IntegerValue::Unsigned(16), obligation: ob(), accepted_fact: fact() }, Fam::ExactAddI64Immediate, &["x1", "x2"], &[0x9100_4022], false),
        (Kind::ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(16), obligation: ob(), accepted_fact: fact() }, Fam::ExactSubtractI64Immediate, &["x1", "x2"], &[0xd100_4022], false),
        (Kind::WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(55) }, Fam::WrappingSubtractI64Immediate, &["x1", "x2"], &[0xd100_dc22], false),
        (Kind::ExactAddI64Immediate { immediate: IntegerValue::Unsigned(4096), obligation: ob(), accepted_fact: fact() }, Fam::ExactAddI64Immediate, &["x1", "x2"], &[0x9140_0422], false),
        (Kind::ExactSubtractI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12), obligation: ob(), accepted_fact: fact() }, Fam::ExactSubtractI64Immediate, &["x1", "x2"], &[0xd17f_fc22], false),
        (Kind::WrappingAddI64Immediate { offset: 42 << 12 }, Fam::WrappingAddI64Immediate, &["x30", "x30"], &[0x9140_abde], false),
        (Kind::WrappingAddI64Immediate { offset: -(42 << 12) }, Fam::WrappingAddI64Immediate, &["x1", "x2"], &[0xd140_a822], false),
        (Kind::WrappingSubtractI64Immediate { immediate: IntegerValue::Unsigned(4096) }, Fam::WrappingSubtractI64Immediate, &["x1", "x2"], &[0xd140_0422], false),
        (Kind::CompareI64Immediate { immediate: IntegerValue::Unsigned(4095 << 12) }, Fam::CompareI64Immediate, &["x0"], &[0xf17f_fc1f], true),
        (Kind::ExactDivideU64 { obligation: ob(), accepted_fact: fact() }, Fam::ExactDivideU64, &["x9", "x10", "x11"], &[0x9aca_092b], false),
        (Kind::MultiplyHighU64, Fam::MultiplyHighU64, &["x9", "x10", "x11"], &[0x9bca_7d2b], false),
        (Kind::MultiplyHighI64, Fam::MultiplyHighI64, &["x9", "x10", "x11"], &[0x9b4a_7d2b], false),
        (Kind::ExactDivideI64 { obligation: ob(), accepted_fact: fact() }, Fam::ExactDivideI64, &["x9", "x10", "x11"], &[0x9aca_0d2b], false),
        (Kind::ExactRemainderU64 { obligation: ob(), accepted_fact: fact() }, Fam::ExactRemainderU64, &["x9", "x10", "x11"], &[0x9aca_092b, 0x9b0a_a56b], false),
        (Kind::WrappingRemainderI64 { obligation: ob(), accepted_fact: fact() }, Fam::WrappingRemainderI64, &["x9", "x10", "x11"], &[0x9aca_0d2b, 0x9b0a_a56b], false),
        (Kind::WrappingShiftLeftI64, Fam::WrappingShiftLeftI64, &["x1", "x2", "x3"], &[0x9ac2_2023], false),
        (Kind::WrappingShiftRightU64, Fam::WrappingShiftRightU64, &["x1", "x2", "x3"], &[0x9ac2_2423], false),
        (Kind::WrappingShiftRightI64, Fam::WrappingShiftRightI64, &["x1", "x2", "x3"], &[0x9ac2_2823], false),
    ];
    for (kind, family, names, expected, nzcv) in cases {
        let ops = vs(p, names);
        let k = key(family);
        let encoded = encode_aarch64_selected_form(p, kind, k, &ops).unwrap();
        assert_eq!(encoded.bytes(), le(expected), "{kind:?}");
        assert_eq!(encoded.footprint().writes_nzcv, nzcv, "{kind:?}");
        validate_aarch64_selected_form_encoding(p, kind, k, &ops, encoded.bytes()).unwrap();
        rejects_every_bit_flip(p, kind, k, &ops, encoded.bytes());
    }
    let same_copy_ops = vs(p, &["x1", "x1"]);
    let same_copy =
        encode_aarch64_selected_form(p, Kind::CopyI64, key(Fam::CopyI64), &same_copy_ops).unwrap();
    assert!(same_copy.bytes().is_empty());
    validate_aarch64_selected_form_encoding(
        p,
        Kind::CopyI64,
        key(Fam::CopyI64),
        &same_copy_ops,
        &[],
    )
    .unwrap();
    assert!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::CopyI64,
            key(Fam::CopyI64),
            &same_copy_ops,
            &le(&[0xaa01_03e1]),
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::ReturnScalar,
            key(Fam::ReturnScalar),
            &vs(p, &["x1"])
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::ExactRemainderU64 {
                obligation: ob(),
                accepted_fact: fact()
            },
            key(Fam::ExactRemainderU64),
            &vs(p, &["x1", "x2", "x1"])
        )
        .is_err()
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(4097)
            },
            key(Fam::CompareI64Immediate),
            &vs(p, &["x0"])
        ),
        Err(Aarch64SelectedFormEncodingError::ImmediateOutsideU12)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::ConditionalCompareI64Immediate {
                immediate: 32,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            key(Fam::ConditionalCompareI64Immediate),
            &vs(p, &["x0"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::ConditionalCompareI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
                nzcv: 16,
            },
            key(Fam::ConditionalCompareI64),
            &vs(p, &["x0", "x1"])
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, Kind::PackedAddI16x8, key(Fam::CopyI64), &[]),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, Kind::Jump, key(Fam::Jump), &[]),
        Err(Aarch64SelectedFormEncodingError::LayoutDependentForm)
    );
}

#[test]
fn saturating_forms_match_all_forty_clang_golden_vectors() {
    let p = phys();
    #[rustfmt::skip]
    const ROWS: [(SatOp, C, &[u32]); 40] = [
        (SatOp::Add, C::I8, &[0x8b02_0023, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Add, C::I16, &[0x8b02_0023, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Add, C::I32, &[0x8b02_0023, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Add, C::I64, &[0x937f_fc24, 0xd240_f884, 0xab02_0023, 0x9a83_6083]),
        (SatOp::Add, C::U8, &[0x8b02_0023, 0xb240_1fe4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Add, C::U16, &[0x8b02_0023, 0xb240_3fe4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Add, C::U32, &[0x8b02_0023, 0xb240_7fe4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Add, C::U64, &[0xab02_0023, 0xda9f_3063]),
        (SatOp::Subtract, C::I8, &[0xcb02_0023, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Subtract, C::I16, &[0xcb02_0023, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Subtract, C::I32, &[0xcb02_0023, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Subtract, C::I64, &[0x937f_fc24, 0xd240_f884, 0xeb02_0023, 0x9a83_6083]),
        (SatOp::Subtract, C::U8, &[0xeb02_0023, 0x9a9f_2063]),
        (SatOp::Subtract, C::U16, &[0xeb02_0023, 0x9a9f_2063]),
        (SatOp::Subtract, C::U32, &[0xeb02_0023, 0x9a9f_2063]),
        (SatOp::Subtract, C::U64, &[0xeb02_0023, 0x9a9f_2063]),
        (SatOp::Divide, C::I8, &[0x9ac2_0c23, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Divide, C::I16, &[0x9ac2_0c23, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Divide, C::I32, &[0x9ac2_0c23, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083]),
        (SatOp::Divide, C::I64, &[0x9ac2_0c23, 0xb241_03e4, 0xeb04_007f, 0xba41_0840, 0xb240_fbe4, 0x9a83_0083]),
        (SatOp::Divide, C::U8, &[0x9ac2_0823]),
        (SatOp::Divide, C::U16, &[0x9ac2_0823]),
        (SatOp::Divide, C::U32, &[0x9ac2_0823]),
        (SatOp::Divide, C::U64, &[0x9ac2_0823]),
        (SatOp::Remainder, C::I8, &[0x9ac2_0c23, 0x9b02_8463]),
        (SatOp::Remainder, C::I16, &[0x9ac2_0c23, 0x9b02_8463]),
        (SatOp::Remainder, C::I32, &[0x9ac2_0c23, 0x9b02_8463]),
        (SatOp::Remainder, C::I64, &[0x9ac2_0c23, 0x9b02_8463]),
        (SatOp::Remainder, C::U8, &[0x9ac2_0823, 0x9b02_8463]),
        (SatOp::Remainder, C::U16, &[0x9ac2_0823, 0x9b02_8463]),
        (SatOp::Remainder, C::U32, &[0x9ac2_0823, 0x9b02_8463]),
        (SatOp::Remainder, C::U64, &[0x9ac2_0823, 0x9b02_8463]),
        (SatOp::Multiply, C::I8, &[0x9b02_7c23, 0xb240_1be4, 0xeb04_007f, 0x9a83_c083, 0xb279_e3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Multiply, C::I16, &[0x9b02_7c23, 0xb240_3be4, 0xeb04_007f, 0x9a83_c083, 0xb271_c3e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Multiply, C::I32, &[0x9b02_7c23, 0xb240_7be4, 0xeb04_007f, 0x9a83_c083, 0xb261_83e4, 0xeb04_007f, 0x9a83_b083]),
        (SatOp::Multiply, C::I64, &[0x9b42_7c24, 0x9b02_7c23, 0xeb83_fc9f, 0x937f_fc84, 0xd240_f884, 0x9a83_1083]),
        (SatOp::Multiply, C::U8, &[0x9b02_7c23, 0xb240_1fe4, 0xeb04_007f, 0x9a83_8083]),
        (SatOp::Multiply, C::U16, &[0x9b02_7c23, 0xb240_3fe4, 0xeb04_007f, 0x9a83_8083]),
        (SatOp::Multiply, C::U32, &[0x9b02_7c23, 0xb240_7fe4, 0xeb04_007f, 0x9a83_8083]),
        (SatOp::Multiply, C::U64, &[0x9bc2_7c24, 0x9b02_7c23, 0xf100_009f, 0xda9f_0063]),
    ];
    for (op, carrier, expected) in ROWS {
        let (kind, family) = match op {
            SatOp::Add => (Kind::SaturatingAdd { carrier }, Fam::SaturatingAdd(carrier)),
            SatOp::Subtract => (
                Kind::SaturatingSubtract { carrier },
                Fam::SaturatingSubtract(carrier),
            ),
            SatOp::Divide => (
                Kind::SaturatingDivide {
                    carrier,
                    obligation: ob(),
                    accepted_fact: fact(),
                },
                Fam::SaturatingDivide(carrier),
            ),
            SatOp::Remainder => (
                Kind::SaturatingRemainder {
                    carrier,
                    obligation: ob(),
                    accepted_fact: fact(),
                },
                Fam::SaturatingRemainder(carrier),
            ),
            SatOp::Multiply => (
                Kind::SaturatingMultiply { carrier },
                Fam::SaturatingMultiply(carrier),
            ),
        };
        let n = SaturatingRealization::of(op, carrier).operand_count();
        let ops = vs(p, &["x1", "x2", "x3", "x4"][..n]);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), le(expected), "{op:?} {carrier:?}");
        rejects_every_bit_flip(p, kind, key(family), &ops, encoded.bytes());
        if n == 4 {
            assert!(
                encode_aarch64_selected_form(
                    p,
                    kind,
                    key(family),
                    &vs(p, &["x1", "x2", "x3", "x3"])
                )
                .is_err()
            );
        }
    }
}

#[test]
fn trapping_forms_match_all_seventy_two_clang_golden_vectors() {
    let p = phys();
    const fn conv(source: IntegerSign, c: C, w: &'static [u32]) -> (TrapOp, C, &'static [u32]) {
        (TrapOp::Convert { source }, c, w)
    }
    #[rustfmt::skip]
    const ROWS: [(TrapOp, C, &[u32]); 72] = [
        (TrapOp::Add, C::I8, &[0x8b02_0023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::I16, &[0x8b02_0023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::I32, &[0x8b02_0023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::I64, &[0xab02_0023, 0x5400_0047, 0xd420_0000]),
        (TrapOp::Add, C::U8, &[0x8b02_0023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::U16, &[0x8b02_0023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::U32, &[0x8b02_0023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Add, C::U64, &[0xab02_0023, 0x5400_0043, 0xd420_0000]),
        (TrapOp::Subtract, C::I8, &[0xcb02_0023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::I16, &[0xcb02_0023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::I32, &[0xcb02_0023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::I64, &[0xeb02_0023, 0x5400_0047, 0xd420_0000]),
        (TrapOp::Subtract, C::U8, &[0xcb02_0023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::U16, &[0xcb02_0023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::U32, &[0xcb02_0023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Subtract, C::U64, &[0xeb02_0023, 0x5400_0042, 0xd420_0000]),
        (TrapOp::Multiply, C::I8, &[0x9b02_7c23, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::I16, &[0x9b02_7c23, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::I32, &[0x9b02_7c23, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::I64, &[0x9b42_7c24, 0x9b02_7c23, 0xeb83_fc9f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::U8, &[0x9b02_7c23, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::U16, &[0x9b02_7c23, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::U32, &[0x9b02_7c23, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Multiply, C::U64, &[0x9bc2_7c24, 0x9b02_7c23, 0xb400_0044, 0xd420_0000]),
        (TrapOp::Divide, C::I8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Divide, C::I16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Divide, C::I32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c23, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::Divide, C::I64, &[0xb500_0042, 0xd420_0000, 0xb100_045f, 0xfa41_0820, 0x5400_0047, 0xd420_0000, 0x9ac2_0c23]),
        (TrapOp::Divide, C::U8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrapOp::Divide, C::U16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrapOp::Divide, C::U32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrapOp::Divide, C::U64, &[0xb500_0042, 0xd420_0000, 0x9ac2_0823]),
        (TrapOp::Remainder, C::I8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_809f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrapOp::Remainder, C::I16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_a09f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrapOp::Remainder, C::I32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0c24, 0xeb24_c09f, 0x5400_0040, 0xd420_0000, 0x9b02_8483]),
        (TrapOp::Remainder, C::I64, &[0xb500_0042, 0xd420_0000, 0xb100_045f, 0xfa41_0820, 0x5400_0047, 0xd420_0000, 0x9ac2_0c24, 0x9b02_8483]),
        (TrapOp::Remainder, C::U8, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrapOp::Remainder, C::U16, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrapOp::Remainder, C::U32, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrapOp::Remainder, C::U64, &[0xb500_0042, 0xd420_0000, 0x9ac2_0824, 0x9b02_8483]),
        (TrapOp::ShiftLeft, C::I8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_807f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::I16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_a07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::I32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_c07f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::I64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0x9ac2_2864, 0xeb01_009f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::U8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_007f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::U16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_207f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::U32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0xeb23_407f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftLeft, C::U64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2023, 0x9ac2_2464, 0xeb01_009f, 0x5400_0040, 0xd420_0000]),
        (TrapOp::ShiftRight, C::I8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrapOp::ShiftRight, C::I16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrapOp::ShiftRight, C::I32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrapOp::ShiftRight, C::I64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2823]),
        (TrapOp::ShiftRight, C::U8, &[0xf100_205f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrapOp::ShiftRight, C::U16, &[0xf100_405f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrapOp::ShiftRight, C::U32, &[0xf100_805f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        (TrapOp::ShiftRight, C::U64, &[0xf101_005f, 0x5400_0043, 0xd420_0000, 0x9ac2_2423]),
        conv(IntegerSign::Signed, C::I8, &[0xeb21_803f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::I16, &[0xeb21_a03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::I32, &[0xeb21_c03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::I64, &[0xaa01_03e3]),
        conv(IntegerSign::Signed, C::U8, &[0xf278_dc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::U16, &[0xf270_bc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::U32, &[0xf260_7c3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Signed, C::U64, &[0xb6f8_0041, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::I8, &[0xf279_e03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::I16, &[0xf271_c03f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::I32, &[0xf261_803f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::I64, &[0xb6f8_0041, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::U8, &[0xf278_dc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::U16, &[0xf270_bc3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::U32, &[0xf260_7c3f, 0x5400_0040, 0xd420_0000, 0xaa01_03e3]),
        conv(IntegerSign::Unsigned, C::U64, &[0xaa01_03e3]),
    ];
    assert_eq!(TrappingForm::ALL.len(), ROWS.len());
    for (operation, carrier, expected) in ROWS {
        let form = TrappingForm { operation, carrier };
        let kind = Kind::TrappingInteger { form };
        let ops = vs(
            p,
            if form.source_count() == 1 {
                &["x1", "x3", "x4"]
            } else {
                &["x1", "x2", "x3", "x4"]
            },
        );
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::TrappingInteger(form)), &ops).unwrap();
        assert_eq!(encoded.bytes(), le(expected), "{form:?}");
        assert_eq!(
            usize::from(target_aarch64::form_effects::trapping_forms::byte_size(
                form
            )),
            encoded.bytes().len()
        );
        rejects_every_bit_flip(
            p,
            kind,
            key(Fam::TrappingInteger(form)),
            &ops,
            encoded.bytes(),
        );
    }
}

#[test]
fn atomic_forms_match_golden_vectors_and_reject_bit_flips() {
    let p = phys();
    for (width, load, store) in [
        (AtomicWidth::Bits8, 0x085f_fd2b_u32, 0x0811_fd30_u32),
        (AtomicWidth::Bits16, 0x485f_fd2b, 0x4811_fd30),
        (AtomicWidth::Bits32, 0x885f_fd2b, 0x8811_fd30),
        (AtomicWidth::Bits64, 0xc85f_fd2b, 0xc811_fd30),
    ] {
        for (op, narrow, wide) in [
            (AtomicOperation::FetchAdd, 0x0b0a_0170_u32, 0x8b0a_0170_u32),
            (AtomicOperation::FetchSub, 0x4b0a_0170, 0xcb0a_0170),
            (AtomicOperation::Swap, 0x2a0a_03f0, 0xaa0a_03f0),
            (AtomicOperation::FetchAnd, 0x0a0a_0170, 0x8a0a_0170),
            (AtomicOperation::FetchOr, 0x2a0a_0170, 0xaa0a_0170),
            (AtomicOperation::FetchXor, 0x4a0a_0170, 0xca0a_0170),
        ] {
            let form = AtomicForm {
                operation: op,
                width,
            };
            let kind = Kind::AtomicAccess { form };
            let ops = vs(p, &["x9", "x10", "x11"]);
            let encoded =
                encode_aarch64_selected_form(p, kind, key(Fam::AtomicAccess(form)), &ops).unwrap();
            let alu = if width == AtomicWidth::Bits64 {
                wide
            } else {
                narrow
            };
            assert_eq!(
                encoded.bytes(),
                le(&[0xd503_3fbf, load, alu, store, 0x35ff_ffb1, 0xd503_3fbf])
            );
            rejects_every_bit_flip(p, kind, key(Fam::AtomicAccess(form)), &ops, encoded.bytes());
        }
    }
    for form in AtomicForm::ALL {
        let kind = Kind::AtomicAccess { form };
        let ops = match form.operation {
            AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
                vs(p, &["x1", "x2", "x3", "x4", "x5", "x6", "x7"])
            }
            AtomicOperation::Load | AtomicOperation::Store => vs(p, &["x1", "x2"]),
            AtomicOperation::CompareExchange => vs(p, &["x9", "x10", "x11", "x12"]),
            AtomicOperation::CompareExchangeOnce => vs(p, &["x1", "x2", "x3", "x4", "x5"]),
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap => vs(p, &["x9", "x10", "x11"]),
        };
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::AtomicAccess(form)), &ops).unwrap();
        validate_aarch64_selected_form_encoding(
            p,
            kind,
            key(Fam::AtomicAccess(form)),
            &ops,
            encoded.bytes(),
        )
        .unwrap();
        rejects_every_bit_flip(p, kind, key(Fam::AtomicAccess(form)), &ops, encoded.bytes());
    }
}

#[test]
fn float_arithmetic_policy_and_bit_transfers_match_golden_words_and_declared_lengths() {
    let p = phys();
    use IeeeFloatArithmeticOperation as FOp;
    use IeeeFloatFormat::{Binary32, Binary64};
    #[rustfmt::skip]
    const GOLDEN: &[(IeeeFloatArithmeticForm, &[&str], &[u32])] = &[
        (IeeeFloatArithmeticForm { operation: FOp::Add, format: Binary64 }, &["x1", "x2", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x1e71_2a10, 0x9e66_0200]),
        (IeeeFloatArithmeticForm { operation: FOp::Divide, format: Binary32 }, &["x3", "x4", "x5"], &[0x1e27_0070, 0x1e27_0091, 0x1e31_1a10, 0x1e26_0205]),
        (IeeeFloatArithmeticForm { operation: FOp::Minimum, format: Binary64 }, &["x1", "x2", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x7ef0_e632, 0x2e71_1e12, 0x9e66_0240]),
        (IeeeFloatArithmeticForm { operation: FOp::MultiplyThenAdd, format: Binary64 }, &["x1", "x2", "x3", "x0"], &[0x9e67_0030, 0x9e67_0051, 0x1e71_0a10, 0x9e67_0071, 0x1e71_2a10, 0x9e66_0200]),
        (IeeeFloatArithmeticForm { operation: FOp::ConvertFormat, format: Binary64 }, &["x3", "x4"], &[0x1e27_0070, 0x1e22_c210, 0x9e66_0204]),
        (IeeeFloatArithmeticForm { operation: FOp::FromInteger(IeeeFloatIntegerCarrier::I8), format: Binary64 }, &["x3", "x4"], &[0x1300_1c64, 0x1e62_0090, 0x9e66_0204]),
        (IeeeFloatArithmeticForm { operation: FOp::TruncateToInteger { target: IeeeFloatIntegerCarrier::I32, domain: IeeeFloatToIntegerDomain::Trapping }, format: Binary64 }, &["x3", "x4"], &[0x9e67_0070, 0xd2f8_3c04, 0xf2a0_0404, 0x9e67_0091, 0x7ef1_e612, 0x9e66_0244, 0xb500_0044, 0xd420_0000, 0xd2e8_3c04, 0x9e67_0091, 0x7ef0_e632, 0x9e66_0244, 0xb500_0044, 0xd420_0000, 0x1e78_0204, 0x9340_7c84]),
        (IeeeFloatArithmeticForm { operation: FOp::TruncateToInteger { target: IeeeFloatIntegerCarrier::I8, domain: IeeeFloatToIntegerDomain::Saturating }, format: Binary64 }, &["x3", "x4"], &[0x9e67_0070, 0xd2f8_0c04, 0x9e67_0091, 0x1e71_4a10, 0xd2e8_0be4, 0xf2d8_0004, 0x9e67_0091, 0x1e71_5a10, 0x1e78_0204, 0x9340_7c84]),
        (IeeeFloatArithmeticForm { operation: FOp::Classify, format: Binary64 }, &["x0", "x0"], &[0x9e67_0010, 0xd374_f800, 0xb400_00a0, 0xd11f_fc00, 0xb400_0140, 0xd280_0040, 0x1400_000e, 0x9e66_0200, 0xd340_f800, 0xb400_0060, 0xd280_0060, 0x1400_0009, 0xd280_0080, 0x1400_0007, 0x9e66_0200, 0xd340_cc00, 0xb400_0060, 0xd280_0000, 0x1400_0002, 0xd280_0020, 0xb400_0100, 0x9e67_0011, 0x9e66_0200, 0xd37f_fc00, 0xd360_7c00, 0x9e67_0010, 0x0eb1_1e10, 0x9e66_0200]),
    ];
    for &(form, names, expected) in GOLDEN {
        let ops = vs(p, names);
        let encoded = encode_aarch64_selected_form(
            p,
            Kind::NearestIeeeFloatArithmetic { form },
            key(Fam::NearestIeeeFloatArithmetic(form)),
            &ops,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), le(expected), "{form:?}");
    }
    for form in IeeeFloatArithmeticForm::ALL {
        let ops = vs(
            p,
            &["x6", "x7", "x30", "x12"][4 - form.operand_count() - 1..],
        );
        let kind = Kind::NearestIeeeFloatArithmetic { form };
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::NearestIeeeFloatArithmetic(form)), &ops)
                .unwrap();
        if let MachineSizeKnowledge::ExactBytes(n) =
            target_aarch64::float_sizes::ieee_float_arithmetic_size(form)
        {
            assert_eq!(encoded.bytes().len(), usize::from(n), "{form:?}");
        }
        rejects_every_bit_flip(
            p,
            kind,
            key(Fam::NearestIeeeFloatArithmetic(form)),
            &ops,
            encoded.bytes(),
        );
    }
    for form in FloatResultPolicyForm::ALL {
        let ops = vs(
            p,
            if form.can_trap() {
                &["x3", "x4"]
            } else {
                &["x1", "x3", "x4"]
            },
        );
        let kind = Kind::FloatResultPolicy { form };
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::FloatResultPolicy(form)), &ops).unwrap();
        if form
            == (FloatResultPolicyForm {
                format: Binary64,
                policy: FloatResultPolicyKind::Trapping,
            })
        {
            assert_eq!(
                encoded.bytes(),
                le(&[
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
        if let MachineSizeKnowledge::ExactBytes(n) =
            target_aarch64::float_sizes::float_result_policy_size(form)
        {
            assert_eq!(encoded.bytes().len(), usize::from(n), "{form:?}");
        }
        rejects_every_bit_flip(
            p,
            kind,
            key(Fam::FloatResultPolicy(form)),
            &ops,
            encoded.bytes(),
        );
    }
    for (kind, family, names, expected) in [
        (
            Kind::Float32ToBits,
            Fam::Float32ToBits,
            &["d3", "x4"],
            0x1e26_0064_u32,
        ),
        (
            Kind::Float64ToBits,
            Fam::Float64ToBits,
            &["d3", "x4"],
            0x9e66_0064,
        ),
        (
            Kind::BitsToFloat32,
            Fam::BitsToFloat32,
            &["x3", "d4"],
            0x1e27_0064,
        ),
        (
            Kind::BitsToFloat64,
            Fam::BitsToFloat64,
            &["x3", "d4"],
            0x9e67_0064,
        ),
    ] {
        let ops = vs(p, names);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        rejects_every_bit_flip(p, kind, key(family), &ops, encoded.bytes());
    }
}

#[test]
fn byte_sequences_and_encoded_scalar_match_golden_bytes_and_reject_mutations() {
    let p = phys();
    let zero_ops = vs(p, &["x0", "x1", "x2"]);
    let zero =
        encode_aarch64_selected_form(p, Kind::ZeroBytes, key(Fam::ZeroBytes), &zero_ops).unwrap();
    assert_eq!(
        zero.bytes(),
        le(&[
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
        p,
        Kind::ZeroBytes,
        key(Fam::ZeroBytes),
        &zero_ops,
        zero.bytes(),
    );

    let copy_ops = vs(p, &["x0", "x1", "x2", "x3", "x4"]);
    let copy =
        encode_aarch64_selected_form(p, Kind::CopyBytes, key(Fam::CopyBytes), &copy_ops).unwrap();
    rejects_every_bit_flip(
        p,
        Kind::CopyBytes,
        key(Fam::CopyBytes),
        &copy_ops,
        copy.bytes(),
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::CopyBytes,
            key(Fam::CopyBytes),
            &vs(p, &["x0", "x1", "x2", "x0", "x4"])
        )
        .is_err()
    );

    let vec_copy = encode_aarch64_selected_form(
        p,
        Kind::VectorCopyBytes,
        key(Fam::VectorCopyBytes),
        &copy_ops,
    )
    .unwrap();
    assert_eq!(vec_copy.bytes().len(), 176);
    rejects_every_bit_flip(
        p,
        Kind::VectorCopyBytes,
        key(Fam::VectorCopyBytes),
        &copy_ops,
        vec_copy.bytes(),
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::VectorCopyBytes,
            key(Fam::VectorCopyBytes),
            &vs(p, &["x0", "x1", "x2", "x0", "x4"])
        )
        .is_err()
    );

    let cmp_ops = vs(p, &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]);
    let cmp = encode_aarch64_selected_form(
        p,
        Kind::CompareByteSequences,
        key(Fam::CompareByteSequences),
        &cmp_ops,
    )
    .unwrap();
    rejects_every_bit_flip(
        p,
        Kind::CompareByteSequences,
        key(Fam::CompareByteSequences),
        &cmp_ops,
        cmp.bytes(),
    );

    for pred in ByteSequencePredicate::ALL {
        let kind = Kind::ScanByteSequence { predicate: pred };
        let scan =
            encode_aarch64_selected_form(p, kind, key(Fam::ScanByteSequence), &copy_ops).unwrap();
        rejects_every_bit_flip(p, kind, key(Fam::ScanByteSequence), &copy_ops, scan.bytes());
    }

    let codec_ops: [RegisterViewId; 6] = vs(p, &["x0", "x1", "x2", "x3", "x4", "x5"])
        .try_into()
        .unwrap();
    encoded_scalar_plan::harness::rejects_every_single_bit_mutation(
        codec_ops,
        |k, alt, ops| encode_aarch64_selected_form(p, k, alt, ops).map(|e| e.bytes),
        |k, alt, ops, bytes| {
            validate_aarch64_selected_form_encoding(p, k, alt, ops, bytes).is_err()
        },
    );
}

#[test]
fn control_memory_frame_and_hosted_forms_match_golden_bytes_and_reject_mutations() {
    let p = phys();
    let jmp = encode_aarch64_selected_jump_form(p, key(Fam::Jump), -16).unwrap();
    assert_eq!(jmp.bytes(), 0x17ff_fffc_u32.to_le_bytes());
    reject_every_bit_flip(jmp.bytes(), "jump", |b| {
        validate_aarch64_selected_jump_form(p, key(Fam::Jump), -16, b).is_err()
    });
    assert_eq!(
        encode_aarch64_selected_jump_form(p, key(Fam::Jump), 2),
        Err(Aarch64SelectedFormEncodingError::BranchDisplacementMisaligned)
    );

    for (fam, disp, form, expected) in [
        (
            Fam::ConditionalBranchNonZero,
            16,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_0081_u32][..],
        ),
        (
            Fam::ConditionalBranchU64LessThan,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc3][..],
        ),
        (
            Fam::ConditionalBranchI64LessThan,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_006b][..],
        ),
        (
            Fam::ConditionalBranchU64GreaterOrEqual,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc2][..],
        ),
        (
            Fam::ConditionalBranchI64GreaterOrEqual,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_006a][..],
        ),
        (
            Fam::ConditionalBranchU64GreaterOrEqual,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0043, 0x1403_ffff][..],
        ),
        (
            Fam::ConditionalBranchU64LessOrEqual,
            -8,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x54ff_ffc9][..],
        ),
        (
            Fam::ConditionalBranchU64GreaterThan,
            12,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            &[0x5400_0068][..],
        ),
        (
            Fam::ConditionalBranchU64LessOrEqual,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0048, 0x1403_ffff][..],
        ),
        (
            Fam::ConditionalBranchU64GreaterThan,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0049, 0x1403_ffff][..],
        ),
        (
            Fam::ConditionalBranchNonZero,
            1 << 20,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            &[0x5400_0040, 0x1403_ffff][..],
        ),
    ] {
        let br =
            encode_aarch64_selected_conditional_branch_form(p, key(fam), fam, form, disp).unwrap();
        assert_eq!(br.bytes(), le(expected));
        reject_every_bit_flip(br.bytes(), "branch", |b| {
            validate_aarch64_selected_conditional_branch_form(p, key(fam), fam, form, disp, b)
                .is_err()
        });
    }
    let cbnz = encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(p, v(p, "x5"), 20)
        .unwrap();
    assert_eq!(cbnz.bytes(), 0xb500_00a5_u32.to_le_bytes());
    reject_every_bit_flip(cbnz.bytes(), "cbnz", |b| {
        validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(p, v(p, "x5"), 20, b)
            .is_err()
    });

    let to_fp = |e: ValidatedAarch64SelectedFormEncoding| isa_conformance::narrow_load::Footprint {
        bytes: e.bytes().to_vec(),
        register_reads: e.footprint().register_reads.clone(),
        register_writes: e.footprint().register_writes.clone(),
        memory: e.footprint().encoded.memory,
        stack: e.footprint().encoded.stack,
        trap: e.footprint().encoded.trap,
        flags_untouched: !e.footprint().writes_nzcv,
    };
    isa_conformance::narrow_load::conformance(
        p,
        &isa_conformance::narrow_load::Roster {
            bases: &["x0", "x1", "x15", "x28"],
            destination: "x2",
            offsets: |w| vec![0, u32::from(w), 4095 * u32::from(w)],
        },
        &isa_conformance::narrow_load::Exact {
            operands: ["x1", "x2"],
            expected: [(1, &[0x22, 0, 0x40, 0x39]), (2, &[0x22, 0, 0x40, 0x79])],
            signed_opcode: (2, [0x80, 0x80]),
            invalid_views: &["sp", "w1", "d0"],
            invalid_offsets: &[(2, 1), (2, 8192), (1, 4096)],
        },
        |k, alt, ops, d| encode_aarch64_selected_memory_form(p, k, alt, ops, d).map(to_fp),
        |k, alt, ops, d, b| validate_aarch64_selected_memory_form(p, k, alt, ops, d, b).map(to_fp),
    );
    let l32 = encode_aarch64_selected_memory_form(
        p,
        Kind::Load32 { byte_offset: 4 },
        key(Fam::Load32),
        &vs(p, &["x1", "x2"]),
        4,
    )
    .unwrap();
    assert_eq!(l32.bytes(), &[0x22, 0x04, 0x40, 0xb9]);
    let idx = encode_aarch64_selected_memory_form(
        p,
        Kind::Load8Indexed,
        key(Fam::Load8Indexed),
        &vs(p, &["x1", "x2", "x3"]),
        0,
    )
    .unwrap();
    assert_eq!(idx.bytes(), 0x3862_6823_u32.to_le_bytes());
    let pk_kind = Kind::LoadPacked {
        byte_offset: 2,
        width: PackedByteWidth::Three,
    };
    let pk_ops = vs(p, &["x1", "x2", "x3"]);
    let pk =
        encode_aarch64_selected_memory_form(p, pk_kind, key(Fam::LoadPacked3), &pk_ops, 2).unwrap();
    reject_every_bit_flip(pk.bytes(), "packed", |b| {
        validate_aarch64_selected_memory_form(p, pk_kind, key(Fam::LoadPacked3), &pk_ops, 2, b)
            .is_err()
    });
    let st = encode_aarch64_selected_memory_form(
        p,
        Kind::Store {
            byte_offset: 16,
            byte_size: 8,
        },
        key(Fam::Store),
        &vs(p, &["x1", "x2"]),
        16,
    )
    .unwrap();
    assert_eq!(st.bytes(), 0xf900_0822_u32.to_le_bytes());
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let fr = encode_aarch64_selected_frame_form(
        p,
        Kind::Store64 {
            slot,
            byte_offset: 8,
        },
        key(Fam::Store64),
        &vs(p, &["x9", "x10"]),
        64,
        32,
    )
    .unwrap();
    reject_every_bit_flip(fr.bytes(), "aligned frame", |b| {
        validate_aarch64_selected_frame_form(
            p,
            Kind::Store64 {
                slot,
                byte_offset: 8,
            },
            key(Fam::Store64),
            &vs(p, &["x9", "x10"]),
            64,
            32,
            b,
        )
        .is_err()
    });

    let bslot = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let fp = encode_aarch64_selected_floating_control_form(
        p,
        Kind::SaveFloatingControl { slot: bslot },
        key(Fam::SaveFloatingControl),
        &[],
        16,
    )
    .unwrap();
    reject_every_bit_flip(fp.bytes(), "fpcr", |b| {
        validate_aarch64_selected_memory_form(
            p,
            Kind::SaveFloatingControl { slot: bslot },
            key(Fam::SaveFloatingControl),
            &[],
            16,
            b,
        )
        .is_err()
    });

    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let ex = hosted_exit_process::encode_aarch64_selected_hosted_exit_process_form(
            target,
            p,
            Kind::HostedExitProcessI32,
            key(Fam::HostedExitProcessI32),
            &vs(p, &["x1"]),
        )
        .unwrap();
        reject_every_bit_flip(ex.bytes(), "hosted_exit", |b| {
            hosted_exit_process::validate_aarch64_selected_hosted_exit_process_form(
                target,
                p,
                Kind::HostedExitProcessI32,
                key(Fam::HostedExitProcessI32),
                &vs(p, &["x1"]),
                b,
            )
            .is_err()
        });
        let wr = encode_aarch64_selected_hosted_write_byte_form(
            target,
            p,
            Kind::HostedWriteByteI32 { slot: bslot },
            key(Fam::HostedWriteByteI32),
            &vs(p, &["x1"]),
            16,
        )
        .unwrap();
        reject_every_bit_flip(wr.bytes(), "hosted_write", |b| {
            validate_aarch64_selected_hosted_write_byte_form(
                target,
                p,
                Kind::HostedWriteByteI32 { slot: bslot },
                key(Fam::HostedWriteByteI32),
                &vs(p, &["x1"]),
                16,
                b,
            )
            .is_err()
        });
    }
}

#[test]
fn call_templates_and_callback_fields_cover_linux_macos_and_windows_arm64() {
    let p = phys();
    let constraints = crate::validate_aarch64_register_constraint_catalog(
        crate::aarch64_register_constraint_catalog(p),
        p,
    )
    .unwrap();
    let kind = Kind::CallScalar {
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
        let ops = vs(p, &["x0", "x1", "x0"]);
        let eff = &catalog
            .declarations
            .iter()
            .find(|d| {
                d.semantic == selected_instructions::MachineSemanticKind::CallScalar
                    && d.alternatives[0].encoded.external_operand_reads.len() == 2
            })
            .unwrap()
            .alternatives[0]
            .encoded;
        let tmpl = encode_aarch64_selected_scalar_call_template(
            target,
            p,
            kind,
            key(Fam::CallScalar),
            &ops,
            eff,
        )
        .unwrap();
        assert_eq!(tmpl.bytes(), &crate::ORDINARY_DIRECT_CALL_BYTES);
        assert_eq!(
            tmpl.fixup(),
            scalar_call::canonical_fixup(MachineId::new(7).unwrap())
        );
        assert!(
            validate_aarch64_selected_scalar_call_template(
                target,
                p,
                kind,
                key(Fam::CallScalar),
                &ops,
                eff,
                &[0, 0, 0, 0],
                tmpl.fixup()
            )
            .is_err()
        );
        assert_eq!(
            tmpl.effects().control,
            MachineEncodedControlEffect::DirectRelativeCallV1
        );
        assert_eq!(tmpl.effects().memory, MachineEncodedMemoryEffect::NoneV1);

        for arguments in [
            [
                "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x0",
            ],
            [
                "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "q0", "q1", "x0",
            ],
        ] {
            let views = vs(p, &arguments);
            let effect = catalog
                .declarations
                .iter()
                .filter(|d| d.semantic == selected_instructions::MachineSemanticKind::CallScalar)
                .flat_map(|d| d.alternatives.iter())
                .map(|alternative| &alternative.encoded)
                .find(|effect| {
                    effect.external_operand_reads.len() == arguments.len() - 1
                        && encode_aarch64_selected_scalar_call_template(
                            target,
                            p,
                            kind,
                            key(Fam::CallScalar),
                            &views,
                            effect,
                        )
                        .is_ok()
                })
                .expect("register arguments have a matching direct call effect");
            let template = encode_aarch64_selected_scalar_call_template(
                target,
                p,
                kind,
                key(Fam::CallScalar),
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

    use calling_conventions::{MachineRegister as R, PrivateCallbackPlacements};
    use layout_plans::LayoutPlacementReport::{At, Bits};
    let field = Aarch64CallbackMaterializationDestination::RecordField {
        root_register: R::Aarch64X(0),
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
    for root in [R::Aarch64X(0), R::Aarch64X(15), R::Aarch64X(30), R::X86Rdi] {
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
            let dest = Aarch64CallbackMaterializationDestination::RecordField {
                root_register: root,
                placements: PrivateCallbackPlacements::new(&placements),
            };
            let actual = normalized_foreign_call::callback_group_bytes(&dest)
                .map(|b| u16::try_from(b.len()).unwrap());
            assert_eq!(
                target_aarch64::callback_geometry::callback_field_bytes(root, &placements),
                actual
            );
        }
    }
}

#[test]
fn u8x16_byte_compare_bit_and_movemask_neon_words_match_golden() {
    let p = phys();
    let cases: &[(Kind, Fam, &[&str], &[u32])] = &[
        (
            Kind::PackedCmpEqU8x16,
            Fam::PackedCmpEqU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_8c00, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpGtI8x16,
            Fam::PackedCmpGtI8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_3400, 0x3d80_0040],
        ),
        (
            Kind::PackedBitAndU8x16,
            Fam::PackedBitAndU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_1c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMovemaskU8x16,
            Fam::PackedMovemaskU8x16,
            &["x0", "x1", "x9"],
            &[
                0x3dc0_0000,
                0x4f09_0400,
                0xd280_4029,
                0xf2a1_0089,
                0xf2c4_0209,
                0xf2f0_0809,
                0x4e08_0d21,
                0x4e21_1c00,
                0x4f00_0401,
                0x4e21_bc00,
                0x4e21_bc00,
                0x4e21_bc00,
                0xbd00_0020,
            ],
        ),
        (
            Kind::PackedCmpEqU8x16Reg,
            Fam::PackedCmpEqU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_8c20],
        ),
        (
            Kind::PackedCmpGtI8x16Reg,
            Fam::PackedCmpGtI8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_3420],
        ),
        (
            Kind::PackedAddI16x8Reg,
            Fam::PackedAddI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_8420],
        ),
        (
            Kind::PackedSubI16x8Reg,
            Fam::PackedSubI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_8420],
        ),
        (
            Kind::PackedMulI16x8Reg,
            Fam::PackedMulI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_9c20],
        ),
        (
            Kind::PackedAddU8x16Reg,
            Fam::PackedAddU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_8420],
        ),
        (
            Kind::PackedBitXorU64x2Reg,
            Fam::PackedBitXorU64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_1c20],
        ),
        (
            Kind::PackedBitOrU8x16Reg,
            Fam::PackedBitOrU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_1c20],
        ),
        (
            Kind::PackedBitAndU8x16Reg,
            Fam::PackedBitAndU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_1c20],
        ),
        (
            Kind::PackedSubU8x16,
            Fam::PackedSubU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_8400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinU8x16,
            Fam::PackedMinU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_6c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxU8x16,
            Fam::PackedMaxU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpEqU32x4,
            Fam::PackedCmpEqU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ea1_8c00, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpGtI32x4,
            Fam::PackedCmpGtI32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ea1_3400, 0x3d80_0040],
        ),
        (
            Kind::PackedSubU8x16Reg,
            Fam::PackedSubU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_8420],
        ),
        (
            Kind::PackedMinU8x16Reg,
            Fam::PackedMinU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_6c20],
        ),
        (
            Kind::PackedTblU8x16RawReg,
            Fam::PackedTblU8x16RawReg,
            &["q1", "q2", "q0"],
            &[0x4f04_e5ff, 0x4e3f_1c5f, 0x4e1f_0020],
        ),
        (
            Kind::PackedMaxU8x16Reg,
            Fam::PackedMaxU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_6420],
        ),
        (
            Kind::PackedCmpEqU32x4Reg,
            Fam::PackedCmpEqU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6ea2_8c20],
        ),
        (
            Kind::PackedCmpGtI32x4Reg,
            Fam::PackedCmpGtI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_3420],
        ),
        (
            Kind::PackedDivF32x4,
            Fam::PackedDivF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_fc00, 0x3d80_0040],
        ),
        (
            Kind::PackedAddF64x2,
            Fam::PackedAddF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_d400, 0x3d80_0040],
        ),
        (
            Kind::PackedSubF64x2,
            Fam::PackedSubF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ee1_d400, 0x3d80_0040],
        ),
        (
            Kind::PackedMulF64x2,
            Fam::PackedMulF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_dc00, 0x3d80_0040],
        ),
        (
            Kind::PackedDivF64x2,
            Fam::PackedDivF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_fc00, 0x3d80_0040],
        ),
        (
            Kind::PackedMinF32x4,
            Fam::PackedMinF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ea1_c400, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxF32x4,
            Fam::PackedMaxF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_c400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinF64x2,
            Fam::PackedMinF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ee1_c400, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxF64x2,
            Fam::PackedMaxF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_c400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinF32x4Reg,
            Fam::PackedMinF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_c420],
        ),
        (
            Kind::PackedMaxF32x4Reg,
            Fam::PackedMaxF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_c420],
        ),
        (
            Kind::PackedMinF64x2Reg,
            Fam::PackedMinF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4ee2_c420],
        ),
        (
            Kind::PackedMaxF64x2Reg,
            Fam::PackedMaxF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_c420],
        ),
        (
            Kind::PackedDivF32x4Reg,
            Fam::PackedDivF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_fc20],
        ),
        (
            Kind::PackedAddF64x2Reg,
            Fam::PackedAddF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_d420],
        ),
        (
            Kind::PackedSubF64x2Reg,
            Fam::PackedSubF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4ee2_d420],
        ),
        (
            Kind::PackedMulF64x2Reg,
            Fam::PackedMulF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_dc20],
        ),
        (
            Kind::PackedDivF64x2Reg,
            Fam::PackedDivF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_fc20],
        ),
        (
            Kind::PackedCmpEqF32x4,
            Fam::PackedCmpEqF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_e400, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpLtF32x4,
            Fam::PackedCmpLtF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ea0_e420, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpLeF32x4,
            Fam::PackedCmpLeF32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e20_e420, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpEqF64x2,
            Fam::PackedCmpEqF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_e400, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpLtF64x2,
            Fam::PackedCmpLtF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ee0_e420, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpLeF64x2,
            Fam::PackedCmpLeF64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e60_e420, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpEqF32x4Reg,
            Fam::PackedCmpEqF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_e420],
        ),
        (
            Kind::PackedCmpLtF32x4Reg,
            Fam::PackedCmpLtF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6ea1_e440],
        ),
        (
            Kind::PackedCmpLeF32x4Reg,
            Fam::PackedCmpLeF32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6e21_e440],
        ),
        (
            Kind::PackedCmpEqF64x2Reg,
            Fam::PackedCmpEqF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_e420],
        ),
        (
            Kind::PackedCmpLtF64x2Reg,
            Fam::PackedCmpLtF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6ee1_e440],
        ),
        (
            Kind::PackedCmpLeF64x2Reg,
            Fam::PackedCmpLeF64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6e61_e440],
        ),
        (
            Kind::PackedMulHighI16x8,
            Fam::PackedMulHighI16x8,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000,
                0x3dc0_0021,
                0x0e61_c002,
                0x4e61_c003,
                0x4e43_5840,
                0x3d80_0040,
            ],
        ),
        (
            Kind::PackedMulHighI16x8Reg,
            Fam::PackedMulHighI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x0e62_c03c, 0x4e62_c03d, 0x4e5d_5b80],
        ),
        (
            Kind::PackedMulHighRoundScaleI16x8,
            Fam::PackedMulHighRoundScaleI16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_b400, 0x3d80_0040],
        ),
        (
            Kind::PackedMulHighRoundScaleI16x8Reg,
            Fam::PackedMulHighRoundScaleI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_b420],
        ),
        (
            Kind::PackedAddU64x2,
            Fam::PackedAddU64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ee1_8400, 0x3d80_0040],
        ),
        (
            Kind::PackedSubU64x2,
            Fam::PackedSubU64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ee1_8400, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxI16x8,
            Fam::PackedMaxI16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpEqI16x8,
            Fam::PackedCmpEqI16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_8c00, 0x3d80_0040],
        ),
        (
            Kind::PackedAddU64x2Reg,
            Fam::PackedAddU64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4ee2_8420],
        ),
        (
            Kind::PackedSubU64x2Reg,
            Fam::PackedSubU64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6ee2_8420],
        ),
        (
            Kind::PackedMaxI16x8Reg,
            Fam::PackedMaxI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_6420],
        ),
        (
            Kind::PackedCmpEqI16x8Reg,
            Fam::PackedCmpEqI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_8c20],
        ),
        (
            Kind::PackedSaturatingAddU8x16,
            Fam::PackedSaturatingAddU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_0c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingSubU8x16,
            Fam::PackedSaturatingSubU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_2c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingAddI8x16,
            Fam::PackedSaturatingAddI8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_0c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingSubI8x16,
            Fam::PackedSaturatingSubI8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_2c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingAddI16x8,
            Fam::PackedSaturatingAddI16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_0c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingSubI16x8,
            Fam::PackedSaturatingSubI16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e61_2c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingAddU16x8,
            Fam::PackedSaturatingAddU16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_0c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingSubU16x8,
            Fam::PackedSaturatingSubU16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_2c00, 0x3d80_0040],
        ),
        (
            Kind::PackedSaturatingAddU8x16Reg,
            Fam::PackedSaturatingAddU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_0c20],
        ),
        (
            Kind::PackedSaturatingSubU8x16Reg,
            Fam::PackedSaturatingSubU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_2c20],
        ),
        (
            Kind::PackedSaturatingAddI8x16Reg,
            Fam::PackedSaturatingAddI8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_0c20],
        ),
        (
            Kind::PackedSaturatingSubI8x16Reg,
            Fam::PackedSaturatingSubI8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_2c20],
        ),
        (
            Kind::PackedSaturatingAddI16x8Reg,
            Fam::PackedSaturatingAddI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_0c20],
        ),
        (
            Kind::PackedSaturatingSubI16x8Reg,
            Fam::PackedSaturatingSubI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_2c20],
        ),
        (
            Kind::PackedSaturatingAddU16x8Reg,
            Fam::PackedSaturatingAddU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_0c20],
        ),
        (
            Kind::PackedSaturatingSubU16x8Reg,
            Fam::PackedSaturatingSubU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_2c20],
        ),
        (
            Kind::PackedMinI8x16,
            Fam::PackedMinI8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_6c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxI8x16,
            Fam::PackedMaxI8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinU16x8,
            Fam::PackedMinU16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_6c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxU16x8,
            Fam::PackedMaxU16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinI32x4,
            Fam::PackedMinI32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ea1_6c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxI32x4,
            Fam::PackedMaxI32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ea1_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinU32x4,
            Fam::PackedMinU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ea1_6c00, 0x3d80_0040],
        ),
        (
            Kind::PackedMaxU32x4,
            Fam::PackedMaxU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ea1_6400, 0x3d80_0040],
        ),
        (
            Kind::PackedMinI8x16Reg,
            Fam::PackedMinI8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_6c20],
        ),
        (
            Kind::PackedMaxI8x16Reg,
            Fam::PackedMaxI8x16Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_6420],
        ),
        (
            Kind::PackedMinU16x8Reg,
            Fam::PackedMinU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_6c20],
        ),
        (
            Kind::PackedMaxU16x8Reg,
            Fam::PackedMaxU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_6420],
        ),
        (
            Kind::PackedMinI32x4Reg,
            Fam::PackedMinI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_6c20],
        ),
        (
            Kind::PackedMaxI32x4Reg,
            Fam::PackedMaxI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_6420],
        ),
        (
            Kind::PackedMinU32x4Reg,
            Fam::PackedMinU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6ea2_6c20],
        ),
        (
            Kind::PackedMaxU32x4Reg,
            Fam::PackedMaxU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6ea2_6420],
        ),
        (
            Kind::PackedAvgU8x16,
            Fam::PackedAvgU8x16,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_1400, 0x3d80_0040],
        ),
        (
            Kind::PackedAvgU16x8,
            Fam::PackedAvgU16x8,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e61_1400, 0x3d80_0040],
        ),
        (
            Kind::PackedMulHighU16x8,
            Fam::PackedMulHighU16x8,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000,
                0x3dc0_0021,
                0x2e61_c002,
                0x6e61_c003,
                0x4e43_5840,
                0x3d80_0040,
            ],
        ),
        (
            Kind::PackedMulAddWordsToI32x4,
            Fam::PackedMulAddWordsToI32x4,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000,
                0x3dc0_0021,
                0x0e61_c002,
                0x4e61_c003,
                0x4ea3_bc40,
                0x3d80_0040,
            ],
        ),
        (
            Kind::PackedMulAddBytesU8I8SatToI16x8,
            Fam::PackedMulAddBytesU8I8SatToI16x8,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000,
                0x3dc0_0021,
                0x2f08_a402,
                0x0f08_a423,
                0x4e63_9c42,
                0x6f08_a403,
                0x4f08_a420,
                0x4e60_9c63,
                0x4e43_1840,
                0x4e43_5841,
                0x4e61_0c00,
                0x3d80_0040,
            ],
        ),
        (
            Kind::PackedCmpEqU64x2,
            Fam::PackedCmpEqU64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6ee1_8c00, 0x3d80_0040],
        ),
        (
            Kind::PackedCmpGtI64x2,
            Fam::PackedCmpGtI64x2,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ee1_3400, 0x3d80_0040],
        ),
        (
            Kind::PackedAvgU8x16Reg,
            Fam::PackedAvgU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_1420],
        ),
        (
            Kind::PackedAvgU16x8Reg,
            Fam::PackedAvgU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e62_1420],
        ),
        (
            Kind::PackedMulHighU16x8Reg,
            Fam::PackedMulHighU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x2e62_c03c, 0x6e62_c03d, 0x4e5d_5b80],
        ),
        (
            Kind::PackedMulAddWordsToI32x4Reg,
            Fam::PackedMulAddWordsToI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x0e62_c03c, 0x4e62_c03d, 0x4ebd_bf80],
        ),
        (
            Kind::PackedMulAddBytesU8I8SatToI16x8Reg,
            Fam::PackedMulAddBytesU8I8SatToI16x8Reg,
            &["q1", "q2", "q0"],
            &[
                0x2f08_a43c,
                0x0f08_a45d,
                0x4e7d_9f9c,
                0x6f08_a43d,
                0x4f08_a45e,
                0x4e7e_9fbd,
                0x4e5d_1b9e,
                0x4e5d_5b9d,
                0x4e7d_0fc0,
            ],
        ),
        (
            Kind::PackedCmpEqU64x2Reg,
            Fam::PackedCmpEqU64x2Reg,
            &["q1", "q2", "q0"],
            &[0x6ee2_8c20],
        ),
        (
            Kind::PackedCmpGtI64x2Reg,
            Fam::PackedCmpGtI64x2Reg,
            &["q1", "q2", "q0"],
            &[0x4ee2_3420],
        ),
        (
            Kind::PackedSqrtF32x4,
            Fam::PackedSqrtF32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6ea1_f800, 0x3d80_0020],
        ),
        (
            Kind::PackedSqrtF64x2,
            Fam::PackedSqrtF64x2,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6ee1_f800, 0x3d80_0020],
        ),
        (
            Kind::PackedSqrtF32x4Reg,
            Fam::PackedSqrtF32x4Reg,
            &["q1", "q0"],
            &[0x6ea1_f820],
        ),
        (
            Kind::PackedNegF32x4,
            Fam::PackedNegF32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6ea0_f800, 0x3d80_0020],
        ),
        (
            Kind::PackedNegF32x4Reg,
            Fam::PackedNegF32x4Reg,
            &["q1", "q0"],
            &[0x6ea0_f820],
        ),
        (
            Kind::PackedBitSelectF32x4,
            Fam::PackedBitSelectF32x4,
            &["x0", "x1", "x2", "x3"],
            &[
                0x3dc0_0000,
                0x3dc0_0021,
                0x3dc0_0042,
                0x6e62_1c20,
                0x3d80_0060,
            ],
        ),
        (
            Kind::PackedBitSelectF32x4Reg,
            Fam::PackedBitSelectF32x4Reg,
            &["q0", "q1", "q2", "q0"],
            &[0x6e62_1c20],
        ),
        (
            Kind::PackedBitSelectF32x4Reg,
            Fam::PackedBitSelectF32x4Reg,
            &["q2", "q1", "q0", "q0"],
            &[0x6ea2_1c20],
        ),
        (
            Kind::PackedBitSelectF32x4Reg,
            Fam::PackedBitSelectF32x4Reg,
            &["q2", "q0", "q1", "q0"],
            &[0x6ee2_1c20],
        ),
        (
            Kind::PackedBitSelectF32x4Reg,
            Fam::PackedBitSelectF32x4Reg,
            &["q3", "q1", "q2", "q0"],
            &[0x4ea3_1c60, 0x6e62_1c20],
        ),
        (
            Kind::PackedLoad32ZeroExtendIndexed,
            Fam::PackedLoad32ZeroExtendIndexed,
            &["x1", "x2", "q0"],
            &[0xbc62_7820],
        ),
        (
            Kind::PackedStore32Indexed,
            Fam::PackedStore32Indexed,
            &["x1", "x2", "q0"],
            &[0xbc22_7820],
        ),
        (
            Kind::PackedNarrowI32x4ToI16x4WrappingReg,
            Fam::PackedNarrowI32x4ToI16x4WrappingReg,
            &["q1", "q0"],
            &[0x0e61_2820],
        ),
        (
            Kind::PackedNarrowI32x4ToI16x4SaturatingReg,
            Fam::PackedNarrowI32x4ToI16x4SaturatingReg,
            &["q1", "q0"],
            &[0x0e61_4820],
        ),
        (
            Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
            Fam::PackedNarrowI16x8ToU8x8SaturatingReg,
            &["q1", "q0"],
            &[0x2e21_2820],
        ),
        (
            Kind::PackedLoad64ZeroExtendIndexed {
                byte_offset: 0,
                scale: 1,
            },
            Fam::PackedLoad64ZeroExtendIndexed,
            &["x1", "x2", "q0"],
            &[0xfc62_6820],
        ),
        (
            Kind::PackedLoad64ZeroExtendIndexed {
                byte_offset: 0,
                scale: 8,
            },
            Fam::PackedLoad64ZeroExtendIndexed,
            &["x1", "x2", "q0"],
            &[0xfc62_7820],
        ),
        (
            Kind::PackedWidenHighU8x16ToI16x8Reg,
            Fam::PackedWidenHighU8x16ToI16x8Reg,
            &["q1", "q0"],
            &[0x6f08_a420],
        ),
        (
            Kind::PackedWidenMulHighU8x16ToU16x8Reg,
            Fam::PackedWidenMulHighU8x16ToU16x8Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_c020],
        ),
        (
            Kind::PackedWidenMulAddHighU8x16ToU16x8Reg,
            Fam::PackedWidenMulAddHighU8x16ToU16x8Reg,
            &["q1", "q2", "q0", "q0"],
            &[0x6e22_8020],
        ),
        (
            Kind::PackedWidenMulHighI16x8ToI32x4Reg,
            Fam::PackedWidenMulHighI16x8ToI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4e62_c020],
        ),
        (
            Kind::PackedWidenMulAddHighI16x8ToI32x4Reg,
            Fam::PackedWidenMulAddHighI16x8ToI32x4Reg,
            &["q1", "q2", "q0", "q0"],
            &[0x4e62_8020],
        ),
        (
            Kind::PackedWidenMulI16x4ToI32x4Reg,
            Fam::PackedWidenMulI16x4ToI32x4Reg,
            &["q1", "q2", "q0"],
            &[0x0e62_c020],
        ),
        (
            Kind::PackedWidenMulAddI16x4ToI32x4Reg,
            Fam::PackedWidenMulAddI16x4ToI32x4Reg,
            &["q1", "q2", "q0", "q0"],
            &[0x0e62_8020],
        ),
        (
            Kind::PackedWidenMulAddI16x4ToI32x4Reg,
            Fam::PackedWidenMulAddI16x4ToI32x4Reg,
            &["q1", "q2", "q3", "q0"],
            &[0x4ea3_1c60, 0x0e62_8020],
        ),
        (
            Kind::PackedWidenMulAddI16x4ToI32x4Reg,
            Fam::PackedWidenMulAddI16x4ToI32x4Reg,
            &["q1", "q2", "q3", "q1"],
            &[0x4ea3_1c7f, 0x0e62_803f, 0x4ebf_1fe1],
        ),
        (
            Kind::PackedStore64Indexed {
                byte_offset: 0,
                scale: 1,
            },
            Fam::PackedStore64Indexed,
            &["x1", "x2", "q0"],
            &[0xfc22_6820],
        ),
        (
            Kind::PackedStore64Indexed {
                byte_offset: 0,
                scale: 8,
            },
            Fam::PackedStore64Indexed,
            &["x1", "x2", "q0"],
            &[0xfc22_7820],
        ),
        (
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: 1,
            },
            Fam::PackedLoad128Indexed,
            &["x1", "x2", "q0"],
            &[0x3ce2_6820],
        ),
        (
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: 16,
            },
            Fam::PackedLoad128Indexed,
            &["x1", "x2", "q0"],
            &[0x3ce2_7820],
        ),
        (
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 1,
            },
            Fam::PackedStore128Indexed,
            &["x1", "x2", "q0"],
            &[0x3ca2_6820],
        ),
        (
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 16,
            },
            Fam::PackedStore128Indexed,
            &["x1", "x2", "q0"],
            &[0x3ca2_7820],
        ),
        (
            Kind::PackedSqrtF64x2Reg,
            Fam::PackedSqrtF64x2Reg,
            &["q1", "q0"],
            &[0x6ee1_f820],
        ),
        (
            Kind::PackedConvertI32x4ToF32x4,
            Fam::PackedConvertI32x4ToF32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4e21_d800, 0x3d80_0020],
        ),
        (
            Kind::PackedConvertF32x4ToI32x4Saturating,
            Fam::PackedConvertF32x4ToI32x4Saturating,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4ea1_b800, 0x3d80_0020],
        ),
        (
            Kind::PackedConvertI32x4ToF32x4Reg,
            Fam::PackedConvertI32x4ToF32x4Reg,
            &["q1", "q0"],
            &[0x4e21_d820],
        ),
        (
            Kind::PackedConvertF32x4ToI32x4SaturatingReg,
            Fam::PackedConvertF32x4ToI32x4SaturatingReg,
            &["q1", "q0"],
            &[0x4ea1_b820],
        ),
        (
            Kind::PackedShiftLeftI16x8 { count: 7 },
            Fam::PackedShiftLeftI16x8,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4f17_5400, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftRightLogicalI16x8 { count: 15 },
            Fam::PackedShiftRightLogicalI16x8,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6f11_0400, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftLeftU64x2 { count: 40 },
            Fam::PackedShiftLeftU64x2,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4f68_5400, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftRightLogicalU64x2 { count: 63 },
            Fam::PackedShiftRightLogicalU64x2,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6f41_0400, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftLeftI16x8Reg { count: 7 },
            Fam::PackedShiftLeftI16x8Reg,
            &["q1", "q0"],
            &[0x4f17_5420],
        ),
        (
            Kind::PackedShiftRightLogicalI16x8Reg { count: 15 },
            Fam::PackedShiftRightLogicalI16x8Reg,
            &["q1", "q0"],
            &[0x6f11_0420],
        ),
        (
            Kind::PackedShiftLeftU64x2Reg { count: 40 },
            Fam::PackedShiftLeftU64x2Reg,
            &["q1", "q0"],
            &[0x4f68_5420],
        ),
        (
            Kind::PackedShiftRightLogicalU64x2Reg { count: 63 },
            Fam::PackedShiftRightLogicalU64x2Reg,
            &["q1", "q0"],
            &[0x6f41_0420],
        ),
        (
            Kind::PackedShiftLeftBytesU8x16 { count: 4 },
            Fam::PackedShiftLeftBytesU8x16,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6f00_e401, 0x6e00_6020, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftRightBytesU8x16 { count: 15 },
            Fam::PackedShiftRightBytesU8x16,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6f00_e401, 0x6e01_7800, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftLeftBytesU8x16Reg { count: 4 },
            Fam::PackedShiftLeftBytesU8x16Reg,
            &["q1", "q0"],
            &[0x6f00_e41f, 0x6e01_63e0],
        ),
        (
            Kind::PackedShiftLeftBytesU8x16Reg { count: 0 },
            Fam::PackedShiftLeftBytesU8x16Reg,
            &["q1", "q0"],
            &[0x6f00_e41f, 0x6e1f_0020],
        ),
        (
            Kind::PackedShiftRightBytesU8x16Reg { count: 15 },
            Fam::PackedShiftRightBytesU8x16Reg,
            &["q1", "q0"],
            &[0x6f00_e41f, 0x6e1f_7820],
        ),
        (
            Kind::PackedShuffleU32x4 { control: 0x00 },
            Fam::PackedShuffleU32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4e04_0401, 0x3d80_0021],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0x55 },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x4e0c_0420],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0xe4 },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x4ea1_1c20],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0xb1 },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x4ea0_0820],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0x4e },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x6e01_4020],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0x1b },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x4ea0_0820, 0x6e00_4000],
        ),
        (
            Kind::PackedShuffleU32x4Reg { control: 0x72 },
            Fam::PackedShuffleU32x4Reg,
            &["q1", "q0"],
            &[0x6e04_4420, 0x6e0c_0420, 0x6e14_6420, 0x6e1c_2420],
        ),
    ];
    for &(kind, family, names, expected_words) in cases {
        let ops = vs(p, names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(family), &ops, &expected).unwrap(),
            encoded
        );
    }
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedShuffleU32x4Reg { control: 0x72 },
            key(Fam::PackedShuffleU32x4Reg),
            &vs(p, &["q0", "q0"]),
        )
        .is_err()
    );
}

#[test]
fn u32x4_shift_and_bitwise_neon_words_match_golden() {
    let p = phys();
    let cases: &[(Kind, Fam, &[&str], &[u32])] = &[
        (
            Kind::PackedShiftLeftU32x4 { count: 0 },
            Fam::PackedShiftLeftU32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0xd503_201f, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftLeftU32x4 { count: 31 },
            Fam::PackedShiftLeftU32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4f3f_5400, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4 { count: 0 },
            Fam::PackedShiftRightLogicalU32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0xd503_201f, 0x3d80_0020],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4 { count: 31 },
            Fam::PackedShiftRightLogicalU32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x6f21_0400, 0x3d80_0020],
        ),
        (
            Kind::PackedBitAndU32x4,
            Fam::PackedBitAndU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e21_1c00, 0x3d80_0040],
        ),
        // vpandn_u32x4(mask, value) = !mask & value = bic v0.16b, v1.16b, v0.16b (Rn=1, Rm=0)
        (
            Kind::PackedBitAndNotU32x4,
            Fam::PackedBitAndNotU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4e60_1c20, 0x3d80_0040],
        ),
        (
            Kind::PackedBitXorU32x4,
            Fam::PackedBitXorU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x6e21_1c00, 0x3d80_0040],
        ),
        (
            Kind::PackedBitOrU32x4,
            Fam::PackedBitOrU32x4,
            &["x0", "x1", "x2"],
            &[0x3dc0_0000, 0x3dc0_0021, 0x4ea1_1c00, 0x3d80_0040],
        ),
        (
            Kind::PackedShiftLeftU32x4Reg { count: 0 },
            Fam::PackedShiftLeftU32x4Reg,
            &["q1", "q0"],
            &[0x4ea1_1c20],
        ),
        (
            Kind::PackedShiftLeftU32x4Reg { count: 31 },
            Fam::PackedShiftLeftU32x4Reg,
            &["q1", "q0"],
            &[0x4f3f_5420],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4Reg { count: 0 },
            Fam::PackedShiftRightLogicalU32x4Reg,
            &["q1", "q0"],
            &[0x4ea1_1c20],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4Reg { count: 31 },
            Fam::PackedShiftRightLogicalU32x4Reg,
            &["q1", "q0"],
            &[0x6f21_0420],
        ),
        (
            Kind::PackedBitAndU32x4Reg,
            Fam::PackedBitAndU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4e22_1c20],
        ),
        // XOR blend before and after, with the mask assigned to the destination.
        (
            Kind::PackedBitXorU32x4Reg,
            Fam::PackedBitXorU32x4Reg,
            &["q1", "q2", "q3"],
            &[0x6e22_1c23],
        ),
        (
            Kind::PackedBitAndU32x4Reg,
            Fam::PackedBitAndU32x4Reg,
            &["q3", "q0", "q3"],
            &[0x4e20_1c63],
        ),
        (
            Kind::PackedBitXorU32x4Reg,
            Fam::PackedBitXorU32x4Reg,
            &["q2", "q3", "q0"],
            &[0x6e23_1c40],
        ),
        (
            Kind::PackedBitSelectI16x8Reg,
            Fam::PackedBitSelectI16x8Reg,
            &["q0", "q1", "q2", "q0"],
            &[0x6e62_1c20],
        ),
        // XOR with an all-ones vector, followed by AND.
        (
            Kind::PackedBitXorU32x4Reg,
            Fam::PackedBitXorU32x4Reg,
            &["q1", "q4", "q3"],
            &[0x6e24_1c23],
        ),
        (
            Kind::PackedBitAndU32x4Reg,
            Fam::PackedBitAndU32x4Reg,
            &["q2", "q3", "q0"],
            &[0x4e23_1c40],
        ),
        (
            Kind::PackedBitAndNotI16x8Reg,
            Fam::PackedBitAndNotI16x8Reg,
            &["q1", "q2", "q0"],
            &[0x4e61_1c40],
        ),
        // bic v0.16b, v2.16b, v1.16b (Rn=q2=value, Rm=q1=mask)
        (
            Kind::PackedBitAndNotU32x4Reg,
            Fam::PackedBitAndNotU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4e61_1c40],
        ),
        (
            Kind::PackedBitXorU32x4Reg,
            Fam::PackedBitXorU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x6e22_1c20],
        ),
        (
            Kind::PackedBitOrU32x4Reg,
            Fam::PackedBitOrU32x4Reg,
            &["q1", "q2", "q0"],
            &[0x4ea2_1c20],
        ),
    ];
    for &(kind, family, names, expected_words) in cases {
        let ops = vs(p, names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(family), &ops, &expected).unwrap(),
            encoded
        );
    }
    for (kind, family, names) in [
        (
            Kind::PackedShiftLeftU32x4 { count: 32 },
            Fam::PackedShiftLeftU32x4,
            &["x0", "x1"][..],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4 { count: 32 },
            Fam::PackedShiftRightLogicalU32x4,
            &["x0", "x1"][..],
        ),
        (
            Kind::PackedShiftLeftU32x4Reg { count: 32 },
            Fam::PackedShiftLeftU32x4Reg,
            &["q1", "q0"][..],
        ),
        (
            Kind::PackedShiftRightLogicalU32x4Reg { count: 32 },
            Fam::PackedShiftRightLogicalU32x4Reg,
            &["q1", "q0"][..],
        ),
    ] {
        let ops = vs(p, names);
        assert!(
            encode_aarch64_selected_form(p, kind, key(family), &ops).is_err(),
            "{kind:?}"
        );
    }
}

#[test]
fn packed_memory_offsets_match_aarch64_scaled_and_unscaled_boundaries() {
    let p = phys();
    let operands = vs(p, &["x3", "q1"]);
    // LLVM's AArch64 assembler supplies the words for these five displacements.
    for (kind, family, word) in [
        (
            Kind::PackedLoad128 { byte_offset: 255 },
            Fam::PackedLoad128,
            0x3ccf_f061u32,
        ),
        (
            Kind::PackedStore128 { byte_offset: 256 },
            Fam::PackedStore128,
            0x3d80_4061,
        ),
        (
            Kind::PackedLoad128 { byte_offset: 65520 },
            Fam::PackedLoad128,
            0x3dff_fc61,
        ),
        (
            Kind::PackedStore64 { byte_offset: 32760 },
            Fam::PackedStore64,
            0xfd3f_fc61,
        ),
        (
            Kind::PackedLoad32ZeroExtend { byte_offset: 16380 },
            Fam::PackedLoad32ZeroExtend,
            0xbd7f_fc61,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &operands).unwrap();
        assert_eq!(encoded.bytes(), word.to_le_bytes(), "{kind:?}");
    }

    for (byte_offset, scale) in [(8, 1), (0, 2), (0, 4), (0, 16)] {
        for (kind, family) in [
            (
                Kind::PackedStore64Indexed { byte_offset, scale },
                Fam::PackedStore64Indexed,
            ),
            (
                Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale },
                Fam::PackedLoad64ZeroExtendIndexed,
            ),
        ] {
            assert_eq!(
                encode_aarch64_selected_form(p, kind, key(family), &vs(p, &["x1", "x2", "q0"])),
                Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            );
        }
    }

    for offset in [257, 65536] {
        assert_eq!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedLoad128 {
                    byte_offset: offset
                },
                key(Fam::PackedLoad128),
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
    let p = phys();
    // Consecutive registers: one `ld3`/`ld4`/`st3`/`st4` word, no moves.
    for (kind, family, names, word) in [
        (
            Kind::PackedDeinterleave3U8x16MemToRegs,
            Fam::PackedDeinterleave3U8x16MemToRegs,
            &["x1", "q0", "q1", "q2"][..],
            0x4c40_4020_u32,
        ),
        (
            Kind::PackedDeinterleave4U8x16MemToRegs,
            Fam::PackedDeinterleave4U8x16MemToRegs,
            &["x2", "q4", "q5", "q6", "q7"],
            0x4c40_0044,
        ),
        (
            Kind::PackedInterleave3U8x16RegsToMem,
            Fam::PackedInterleave3U8x16RegsToMem,
            &["x3", "q5", "q6", "q7"],
            0x4c00_4065,
        ),
        (
            Kind::PackedInterleave4U8x16RegsToMem,
            Fam::PackedInterleave4U8x16RegsToMem,
            &["x0", "q0", "q1", "q2", "q3"],
            0x4c00_0000,
        ),
        (
            Kind::PackedInterleave4U8x8RegsToMem,
            Fam::PackedInterleave4U8x8RegsToMem,
            &["x0", "q0", "q1", "q2", "q3"],
            0x0c00_0000,
        ),
    ] {
        let operands = vs(p, names);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &operands).unwrap();
        assert_eq!(encoded.bytes(), le(&[word]), "{kind:?}");
        validate_aarch64_selected_form_encoding(p, kind, key(family), &operands, encoded.bytes())
            .unwrap();
        rejects_every_bit_flip(p, kind, key(family), &operands, encoded.bytes());
    }

    // `st4` from registers that form a cycle inside the staging window
    // `v28..v31` must break the cycle through the `v27` scratch, never
    // overwrite a plane before it is moved.
    for names in [
        &["x0", "q29", "q30", "q31", "q28"][..],
        &["x0", "q31", "q28", "q29", "q30"],
        &["x0", "q30", "q31", "q28", "q29"],
        &["x0", "q1", "q0", "q3", "q2"],
        &["x0", "q28", "q0", "q31", "q29"],
    ] {
        let operands = vs(p, names);
        let encoded = encode_aarch64_selected_form(
            p,
            Kind::PackedInterleave4U8x16RegsToMem,
            key(Fam::PackedInterleave4U8x16RegsToMem),
            &operands,
        )
        .unwrap();
        let (contents, structure_word) = replay_vector_moves(encoded.bytes());
        assert_eq!(structure_word, 0x4c00_001c, "st4 {{v28-v31}}, [x0]");
        for (plane, name) in names[1..].iter().enumerate() {
            let original: u32 = name[1..].parse().unwrap();
            assert_eq!(contents[28 + plane], original, "plane {plane} of {names:?}");
        }
    }

    // `ld3`/`ld4` outputs must be distinct and outside the `v28..v31` staging
    // window the non-consecutive form clobbers.
    for names in [
        &["x1", "q0", "q0", "q2"][..],
        &["x1", "q28", "q1", "q2"],
        &["x1", "q0", "q1", "q30"],
    ] {
        assert_eq!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedDeinterleave3U8x16MemToRegs,
                key(Fam::PackedDeinterleave3U8x16MemToRegs),
                &vs(p, names),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "{names:?}"
        );
    }
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedInterleave4U8x16RegsToMem,
            key(Fam::PackedInterleave4U8x16RegsToMem),
            &vs(p, &["x0", "q0", "q1", "q2"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedInterleave4U8x16RegsToMem,
            key(Fam::PackedInterleave3U8x16RegsToMem),
            &vs(p, &["x0", "q0", "q1", "q2", "q3"]),
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_to_gpr64_encodes_fmov_x_from_d_and_rejects_bad_operands() {
    let p = phys();
    for (names, word) in [
        (&["q1", "x0"][..], 0x9e66_0020_u32),
        (&["q3", "x5"], 0x9e66_0065),
    ] {
        let ops = vs(p, names);
        let expected = word.to_le_bytes();
        let encoded =
            encode_aarch64_selected_form(p, Kind::PackedToGpr64, key(Fam::PackedToGpr64), &ops)
                .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                Kind::PackedToGpr64,
                key(Fam::PackedToGpr64),
                &ops,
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
                    p,
                    Kind::PackedToGpr64,
                    key(Fam::PackedToGpr64),
                    &ops,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedToGpr64,
            key(Fam::PackedToGpr64),
            &vs(p, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedToGpr64,
            key(Fam::PackedToGpr64),
            &vs(p, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_f32_preserves_source_order_and_reads_fpcr() {
    let physical = phys();
    let registers = vs(physical, &["q3", "q17", "q5"]);
    // Apple Clang integrated assembler, op.4s v5, v3, v17.
    for (kind, family, word) in [
        (
            Kind::PackedAddF32x4Reg,
            Fam::PackedAddF32x4Reg,
            0x4e31_d465u32,
        ),
        (Kind::PackedSubF32x4Reg, Fam::PackedSubF32x4Reg, 0x4eb1_d465),
        (Kind::PackedMulF32x4Reg, Fam::PackedMulF32x4Reg, 0x6e31_dc65),
    ] {
        let expected = word.to_le_bytes();
        let alternative = key(family);
        let encoded =
            encode_aarch64_selected_form(physical, kind, alternative, &registers).unwrap();
        assert_eq!(encoded.bytes(), expected);
        assert_eq!(
            encoded.footprint().encoded.implicit_unit_uses,
            physical.model().view_named("fpcr").unwrap().units
        );
        let validate = |bytes: &[u8]| {
            validate_aarch64_selected_form_encoding(physical, kind, alternative, &registers, bytes)
        };
        assert_eq!(validate(&expected).unwrap(), encoded);
        reject_every_bit_flip(&expected, "packed f32", |changed| {
            validate(changed).is_err()
        });
    }
}

#[test]
fn packed_broadcast_gpr_encodes_dup_for_all_lane_widths_and_rejects_bad_inputs() {
    let p = phys();
    for (lane_bytes, half_width, names, word) in [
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
        let kind = Kind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        };
        let ops = vs(p, names);
        let expected = word.to_le_bytes();
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::PackedBroadcastGpr), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                kind,
                key(Fam::PackedBroadcastGpr),
                &ops,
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
                    p,
                    kind,
                    key(Fam::PackedBroadcastGpr),
                    &ops,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    for (bad_width, half_width) in [(0u8, false), (3, false), (16, false), (8, true)] {
        assert_eq!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedBroadcastGpr {
                    lane_bytes: bad_width,
                    half_width,
                },
                key(Fam::PackedBroadcastGpr),
                &vs(p, &["x0", "q0"]),
            ),
            Err(Aarch64SelectedFormEncodingError::MalformedEncoding)
        );
    }
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            },
            key(Fam::PackedBroadcastGpr),
            &vs(p, &["q0", "x0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::UnknownOrNonGpr64View(
            vs(p, &["q0"])[0]
        ))
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedBroadcastGpr {
                lane_bytes: 2,
                half_width: false,
            },
            key(Fam::PackedBroadcastGpr),
            &vs(p, &["x0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_high_to_gpr64_encodes_umov_x_from_vd1_and_rejects_bad_operands() {
    let p = phys();
    for (names, word) in [
        (&["q0", "x1"][..], 0x4e18_3c01_u32),
        (&["q15", "x19"], 0x4e18_3df3),
    ] {
        let ops = vs(p, names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(
            p,
            Kind::PackedHighToGpr64,
            key(Fam::PackedHighToGpr64),
            &ops,
        )
        .unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                Kind::PackedHighToGpr64,
                key(Fam::PackedHighToGpr64),
                &ops,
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
                    p,
                    Kind::PackedHighToGpr64,
                    key(Fam::PackedHighToGpr64),
                    &ops,
                    &mutated,
                )
                .is_err()
            );
        }
    }
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedHighToGpr64,
            key(Fam::PackedHighToGpr64),
            &vs(p, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedHighToGpr64,
            key(Fam::PackedHighToGpr64),
            &vs(p, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_movemask_u8x16_reg_encodes_neon_words_and_rejects_bad_operands() {
    let p = phys();
    let ops = vs(p, &["q0", "x0"]);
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
    let expected: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let encoded = encode_aarch64_selected_form(
        p,
        Kind::PackedMovemaskU8x16Reg,
        key(Fam::PackedMovemaskU8x16Reg),
        &ops,
    )
    .unwrap();
    assert_eq!(encoded.bytes(), expected.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedMovemaskU8x16Reg,
            key(Fam::PackedMovemaskU8x16Reg),
            &ops,
            &expected,
        )
        .unwrap(),
        encoded
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedMovemaskU8x16Reg,
            key(Fam::PackedMovemaskU8x16Reg),
            &vs(p, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedMovemaskU8x16Reg,
            key(Fam::PackedMovemaskU8x16Reg),
            &vs(p, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn packed_movemask_u32x4_and_u64x2_reg_encode_neon_words_and_reject_bad_operands() {
    let p = phys();
    let ops = vs(p, &["q0", "x0"]);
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
    let expected_u32x4: Vec<u8> = words_u32x4.iter().flat_map(|w| w.to_le_bytes()).collect();
    let enc_u32x4 = encode_aarch64_selected_form(
        p,
        Kind::PackedMovemaskU32x4Reg,
        key(Fam::PackedMovemaskU32x4Reg),
        &ops,
    )
    .unwrap();
    assert_eq!(enc_u32x4.bytes(), expected_u32x4.as_slice());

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
    let expected_u64x2: Vec<u8> = words_u64x2.iter().flat_map(|w| w.to_le_bytes()).collect();
    let enc_u64x2 = encode_aarch64_selected_form(
        p,
        Kind::PackedMovemaskU64x2Reg,
        key(Fam::PackedMovemaskU64x2Reg),
        &ops,
    )
    .unwrap();
    assert_eq!(enc_u64x2.bytes(), expected_u64x2.as_slice());

    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedMovemaskU32x4Reg,
            key(Fam::PackedMovemaskU32x4Reg),
            &vs(p, &["x0", "q1"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedMovemaskU64x2Reg,
            key(Fam::PackedMovemaskU64x2Reg),
            &vs(p, &["q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
}

#[test]
fn float64_vector128_bridges_elide_same_index_and_encode_fmov_d() {
    let p = phys();
    // Same-register-number bridges elide to 0 bytes.
    for (kind, fam, names) in [
        (
            Kind::Float64ToVector128,
            Fam::Float64ToVector128,
            &["d0", "q0"][..],
        ),
        (
            Kind::Vector128ToFloat64,
            Fam::Vector128ToFloat64,
            &["q0", "d0"][..],
        ),
    ] {
        let ops = vs(p, names);
        let encoded = encode_aarch64_selected_form(p, kind, key(fam), &ops).unwrap();
        assert!(encoded.bytes().is_empty());
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(fam), &ops, &[]).unwrap(),
            encoded
        );
    }
    // Distinct register indices emit `fmov d(dst), d(src)`.
    for (kind, fam, names, word) in [
        (
            Kind::Float64ToVector128,
            Fam::Float64ToVector128,
            &["d2", "q0"][..],
            0x1e60_4040_u32,
        ),
        (
            Kind::Vector128ToFloat64,
            Fam::Vector128ToFloat64,
            &["q2", "d0"][..],
            0x1e60_4040_u32,
        ),
    ] {
        let ops = vs(p, names);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(p, kind, key(fam), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice());
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(fam), &ops, &expected).unwrap(),
            encoded
        );
    }
    // Swapped operand classes must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::Float64ToVector128,
            key(Fam::Float64ToVector128),
            &vs(p, &["q0", "d0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::Vector128ToFloat64,
            key(Fam::Vector128ToFloat64),
            &vs(p, &["d0", "q0"]),
        ),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn conditional_branch_zero_encodes_beq_canonical_and_widened_forms() {
    let p = phys();
    let k = key(Fam::ConditionalBranchZero);

    // Canonical: `b.eq +8` (cond=EQ=0x0, imm19=2 -> 0x5400_0040).
    let canonical = encode_aarch64_selected_conditional_branch_form(
        p,
        k,
        Fam::ConditionalBranchZero,
        Aarch64ConditionalBranchForm::CanonicalWordV1,
        8,
    )
    .unwrap();
    assert_eq!(canonical.bytes(), le(&[0x5400_0040]));
    assert_eq!(
        validate_aarch64_selected_conditional_branch_form(
            p,
            k,
            Fam::ConditionalBranchZero,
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
            p,
            k,
            Fam::ConditionalBranchZero,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            8,
            &le(&[0x5400_0041]),
        )
        .is_err()
    );

    // Widened: `b.ne +8; b +12` (offset from word 1 at +4 to +16 is +12 -> imm26=3).
    let widened = encode_aarch64_selected_conditional_branch_form(
        p,
        k,
        Fam::ConditionalBranchZero,
        Aarch64ConditionalBranchForm::WidenedPairV1,
        16,
    )
    .unwrap();
    assert_eq!(widened.bytes(), le(&[0x5400_0041, 0x1400_0003]));
    assert_eq!(
        validate_aarch64_selected_conditional_branch_form(
            p,
            k,
            Fam::ConditionalBranchZero,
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
    let p = phys();
    let k = key(Fam::MaterializeScalarFloatImmediate);

    for (format, bits, reg, expected_word) in [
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
        let kind = Kind::MaterializeScalarFloatImmediate { format, bits };
        let ops = vs(p, &[reg]);
        let encoded = encode_aarch64_selected_form(p, kind, k, &ops).unwrap();
        assert_eq!(encoded.bytes(), le(&[expected_word]));
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, k, &ops, encoded.bytes()).unwrap(),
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
                p,
                Kind::MaterializeScalarFloatImmediate { format, bits },
                k,
                &vs(p, &["d0"]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
    // Negative: GPR or VECTOR128 operand instead of FLOAT64 must fail closed.
    for bad in ["x0", "q0"] {
        assert_eq!(
            encode_aarch64_selected_form(
                p,
                Kind::MaterializeScalarFloatImmediate {
                    format: IeeeFloatFormat::Binary64,
                    bits: 1.5_f64.to_bits(),
                },
                k,
                &vs(p, &[bad]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
        );
    }
}

#[test]
fn scalar_float_compare_flags_encodes_single_fcmp_word_defining_nzcv() {
    use semantic_vocabulary::IeeeFloatFormat;
    let p = phys();
    let k = key(Fam::ScalarFloatCompareFlags);
    let ops = vs(p, &["d0", "d1"]);

    // fcmp d0, d1: 0x1e60_2000 | (1 << 16) | (0 << 5) = 0x1e61_2000
    let f64_kind = Kind::ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary64,
    };
    let encoded_f64 = encode_aarch64_selected_form(p, f64_kind, k, &ops).unwrap();
    assert_eq!(encoded_f64.bytes(), le(&[0x1e61_2000]));
    assert!(encoded_f64.footprint().writes_nzcv);
    assert!(encoded_f64.footprint().register_writes.is_empty());
    assert_eq!(encoded_f64.footprint().register_reads, ops);
    assert_eq!(
        encoded_f64.footprint().encoded.implicit_unit_defs,
        p.model().view_named("nzcv").unwrap().units
    );
    assert_eq!(
        validate_aarch64_selected_form_encoding(p, f64_kind, k, &ops, encoded_f64.bytes()).unwrap(),
        encoded_f64
    );

    // fcmp s0, s1: 0x1e20_2000 | (1 << 16) | (0 << 5) = 0x1e21_2000
    let f32_kind = Kind::ScalarFloatCompareFlags {
        format: IeeeFloatFormat::Binary32,
    };
    let encoded_f32 = encode_aarch64_selected_form(p, f32_kind, k, &ops).unwrap();
    assert_eq!(encoded_f32.bytes(), le(&[0x1e21_2000]));

    // Negative: wrong operand count or non-FLOAT64 operand must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(p, f64_kind, k, &vs(p, &["d0"])),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, f64_kind, k, &vs(p, &["x0", "d1"])),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, f64_kind, k, &vs(p, &["q0", "d1"])),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn branch_if_zero_and_nonzero_encode_canonical_cbz_cbnz_and_widened_pairs() {
    let p = phys();
    let src = v(p, "x5");
    for (fam, canonical_word, skip_word) in [
        // cbz x5, +16 (+4 words): 0xb400_0000 | (4 << 5) | 5 = 0xb400_0085
        // widened: cbnz x5, +8 (+2 words) = 0xb500_0045; b +20 (+5 words) = 0x1400_0005
        (Fam::BranchIfZeroI64, 0xb400_0085u32, 0xb500_0045u32),
        // cbnz x5, +16 (+4 words): 0xb500_0000 | (4 << 5) | 5 = 0xb500_0085
        // widened: cbz x5, +8 (+2 words) = 0xb400_0045; b +20 (+5 words) = 0x1400_0005
        (Fam::BranchIfNonZeroI64, 0xb500_0085u32, 0xb400_0045u32),
    ] {
        let k = key(fam);
        let canonical = encode_aarch64_selected_branch_if_zero_form(
            p,
            k,
            fam,
            Aarch64ConditionalBranchForm::CanonicalWordV1,
            src,
            16,
        )
        .unwrap();
        assert_eq!(canonical.bytes(), le(&[canonical_word]));
        assert_eq!(canonical.footprint().register_reads, vec![src]);
        assert_eq!(
            canonical.footprint().encoded.external_operand_reads,
            vec![0]
        );
        assert!(!canonical.footprint().writes_nzcv);
        assert_eq!(
            validate_aarch64_selected_branch_if_zero_form(
                p,
                k,
                fam,
                Aarch64ConditionalBranchForm::CanonicalWordV1,
                src,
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
                p,
                k,
                fam,
                Aarch64ConditionalBranchForm::CanonicalWordV1,
                src,
                16,
                &swapped,
            )
            .is_err()
        );

        // Widened pair for disp = +24 from instruction (second word at +4 jumps +20 = +5 words).
        let widened = encode_aarch64_selected_branch_if_zero_form(
            p,
            k,
            fam,
            Aarch64ConditionalBranchForm::WidenedPairV1,
            src,
            24,
        )
        .unwrap();
        assert_eq!(widened.bytes(), le(&[skip_word, 0x1400_0005]));
        assert_eq!(
            validate_aarch64_selected_branch_if_zero_form(
                p,
                k,
                fam,
                Aarch64ConditionalBranchForm::WidenedPairV1,
                src,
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
    use selected_instructions::SelectI64Condition as C;
    let p = phys();
    let k = key(Fam::SelectI64);
    let ops = vs(p, &["x1", "x2", "x0"]);

    // csel x0, x1, x2, <cond>: 0x9a80_0000 | (2 << 16) | (cond << 12) | (1 << 5) | 0
    // = 0x9a82_0020 | (cond << 12)
    let cases = [
        (C::Equal, 0x9a82_0020u32),             // eq = 0x0
        (C::NotEqual, 0x9a82_1020u32),          // ne = 0x1
        (C::U64LessThan, 0x9a82_3020u32),       // lo = 0x3
        (C::I64LessThan, 0x9a82_b020u32),       // lt = 0xb
        (C::U64GreaterOrEqual, 0x9a82_2020u32), // hs = 0x2
        (C::I64GreaterOrEqual, 0x9a82_a020u32), // ge = 0xa
        (C::U64LessOrEqual, 0x9a82_9020u32),    // ls = 0x9
        (C::I64LessOrEqual, 0x9a82_d020u32),    // le = 0xd
        (C::U64GreaterThan, 0x9a82_8020u32),    // hi = 0x8
        (C::I64GreaterThan, 0x9a82_c020u32),    // gt = 0xc
    ];
    for (condition, expected_word) in cases {
        use selected_instructions::SelectArmTransform as T;
        for (transform, bits) in [
            (T::Increment, 0x400),
            (T::Invert, 0x4000_0000),
            (T::Negate, 0x4000_0400),
        ] {
            let kind = Kind::SelectTransformedI64 {
                condition,
                transform,
            };
            let form = encode_aarch64_selected_form(p, kind, k, &ops).unwrap();
            assert_eq!(form.bytes(), le(&[expected_word | bits]));
            assert_eq!(form.footprint().register_reads, vs(p, &["x1", "x2"]));
            assert_eq!(form.footprint().register_writes, vs(p, &["x0"]));
            assert_eq!(
                form.footprint().encoded.implicit_unit_uses,
                p.model().view_named("nzcv").unwrap().units
            );
            assert!(!form.footprint().writes_nzcv);
            assert!(
                validate_aarch64_selected_form_encoding(p, kind, k, &ops, &le(&[expected_word]))
                    .is_err()
            );
        }
        let kind = Kind::SelectI64 { condition };
        let encoded = encode_aarch64_selected_form(p, kind, k, &ops).unwrap();
        assert_eq!(encoded.bytes(), le(&[expected_word]));
        assert!(!encoded.footprint().writes_nzcv);
        assert_eq!(
            encoded.footprint().encoded.implicit_unit_uses,
            p.model().view_named("nzcv").unwrap().units
        );
        assert_eq!(encoded.footprint().register_reads, vs(p, &["x1", "x2"]));
        assert_eq!(encoded.footprint().register_writes, vs(p, &["x0"]));
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, k, &ops, encoded.bytes()).unwrap(),
            encoded
        );
        let mut flipped = encoded.bytes().to_vec();
        flipped[0] ^= 1;
        assert!(validate_aarch64_selected_form_encoding(p, kind, k, &ops, &flipped).is_err());
    }
}

#[test]
fn copy_float64_elides_same_register_and_encodes_fmov_between_d_registers() {
    let p = phys();
    let k = key(Fam::CopyFloat64);

    // Same register (`d8 -> d8`) elides to 0 bytes.
    let same_ops = vs(p, &["d8", "d8"]);
    let same = encode_aarch64_selected_form(p, Kind::CopyFloat64, k, &same_ops).unwrap();
    assert!(same.bytes().is_empty());
    assert_eq!(
        validate_aarch64_selected_form_encoding(p, Kind::CopyFloat64, k, &same_ops, same.bytes())
            .unwrap(),
        same
    );

    // Distinct registers (`d8 -> d9`) encode `fmov d9, d8`: 0x1e60_4000 | (8 << 5) | 9 = 0x1e60_4109.
    let move_ops = vs(p, &["d8", "d9"]);
    let moved = encode_aarch64_selected_form(p, Kind::CopyFloat64, k, &move_ops).unwrap();
    assert_eq!(moved.bytes(), le(&[0x1e60_4109]));
    assert_eq!(
        validate_aarch64_selected_form_encoding(p, Kind::CopyFloat64, k, &move_ops, moved.bytes())
            .unwrap(),
        moved
    );

    // Negative: non-FLOAT64 operand must fail closed.
    assert_eq!(
        encode_aarch64_selected_form(p, Kind::CopyFloat64, k, &vs(p, &["q8", "d9"])),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
}

#[test]
fn materialize_i64_uses_minimal_movz_and_movn_sequences() {
    let p = phys();
    let k = key(Fam::MaterializeI64);
    let ops = vs(p, &["x5"]);

    let eval = |bytes: &[u8]| -> u64 {
        assert!(!bytes.is_empty() && bytes.len().is_multiple_of(4));
        let mut value = 0_u64;
        for &chunk in bytes.as_chunks::<4>().0 {
            let word = u32::from_le_bytes(chunk);
            assert_eq!(word & 0x1f, 5, "unexpected destination register");
            let op = word & 0xff80_0000;
            let shift = ((word >> 21) & 3) * 16;
            let imm = u64::from((word >> 5) & 0xffff);
            match op {
                0xd280_0000 => value = imm << shift,
                0x9280_0000 => value = !(imm << shift),
                0xf280_0000 => {
                    value = (value & !(0xffff_u64 << shift)) | (imm << shift);
                }
                _ => panic!("unexpected opcode {word:#010x}"),
            }
        }
        value
    };

    for (expected, expected_words) in [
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
        let kind = Kind::MaterializeI64 {
            value: IntegerValue::Unsigned(u128::from(expected)),
        };
        let encoded = encode_aarch64_selected_form(p, kind, k, &ops).unwrap();
        assert_eq!(
            encoded.bytes().len(),
            expected_words * 4,
            "value {expected:#018x}"
        );
        assert_eq!(eval(encoded.bytes()), expected, "value {expected:#018x}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, k, &ops, encoded.bytes()).unwrap(),
            encoded
        );
    }

    // Exact bit checks for shifted movz (`-0.0625`) and movn (`-1`).
    let neg_sixteenth = encode_aarch64_selected_form(
        p,
        Kind::MaterializeI64 {
            value: IntegerValue::Unsigned(0xbfb0_0000_0000_0000),
        },
        k,
        &ops,
    )
    .unwrap();
    assert_eq!(neg_sixteenth.bytes(), le(&[0xd2f7_f605])); // movz x5, #0xbfb0, lsl #48
    let neg_one = encode_aarch64_selected_form(
        p,
        Kind::MaterializeI64 {
            value: IntegerValue::Signed(-1),
        },
        k,
        &ops,
    )
    .unwrap();
    assert_eq!(neg_one.bytes(), le(&[0x9280_0005])); // movn x5, #0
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
    let p = phys();
    let cases: &[(Kind, Fam, &[&str], &[u32])] = &[
        (
            Kind::PackedFmaF64x2,
            Fam::PackedFmaF64x2,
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
            Kind::PackedFmaF64x2Reg,
            Fam::PackedFmaF64x2Reg,
            &["q1", "q2", "q3", "q0"],
            &[
                0x4ea3_1c60, // mov v0.16b, v3.16b
                0x4e62_cc20, // fmla v0.2d, v1.2d, v2.2d
            ],
        ),
        (
            Kind::PackedAbsI8x16,
            Fam::PackedAbsI8x16,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4e20_b800, 0x3d80_0020],
        ),
        (
            Kind::PackedAbsI8x16Reg,
            Fam::PackedAbsI8x16Reg,
            &["q1", "q0"],
            &[0x4e20_b820],
        ),
        (
            Kind::PackedAbsI32x4,
            Fam::PackedAbsI32x4,
            &["x0", "x1"],
            &[0x3dc0_0000, 0x4ea0_b800, 0x3d80_0020],
        ),
        (
            Kind::PackedAbsI32x4Reg,
            Fam::PackedAbsI32x4Reg,
            &["q1", "q0"],
            &[0x4ea0_b820],
        ),
        (
            Kind::PackedAlignRightBytesU8x16 { count: 4 },
            Fam::PackedAlignRightBytesU8x16,
            &["x0", "x1", "x2"],
            &[
                0x3dc0_0000, // ldr q0, [x0] (high)
                0x3dc0_0021, // ldr q1, [x1] (low)
                0x6e00_2020, // ext v0.16b, v1.16b, v0.16b, #4
                0x3d80_0040, // str q0, [x2]
            ],
        ),
        (
            Kind::PackedAlignRightBytesU8x16Reg { count: 4 },
            Fam::PackedAlignRightBytesU8x16Reg,
            &["q1", "q2", "q0"],
            &[0x6e01_2040], // ext v0.16b, v2.16b, v1.16b, #4
        ),
    ];
    for &(kind, family, names, expected_words) in cases {
        let ops = vs(p, names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(family), &ops, &expected).unwrap(),
            encoded
        );
    }
    // In-place accumulator (`d == c`) elides the leading copy to a single 4-byte word,
    // and aliasing a multiplicative input (`d == a` or `d == b`, `d != c`) stages through q31.
    let inplace = encode_aarch64_selected_form(
        p,
        Kind::PackedFmaF64x2Reg,
        key(Fam::PackedFmaF64x2Reg),
        &vs(p, &["q1", "q2", "q0", "q0"]),
    )
    .unwrap();
    assert_eq!(inplace.bytes(), enc::to_bytes(&[0x4e62_cc20]).as_slice());

    let aliased = encode_aarch64_selected_form(
        p,
        Kind::PackedFmaF64x2Reg,
        key(Fam::PackedFmaF64x2Reg),
        &vs(p, &["q0", "q2", "q3", "q0"]),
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
            p,
            Kind::PackedFmaF64x2Reg,
            key(Fam::PackedFmaF64x2Reg),
            &vs(p, &["q0", "q2", "q3", "q0"]),
            aliased.bytes(),
        )
        .unwrap(),
        aliased
    );
}

#[test]
fn store64_uses_direct_sp_offset_through_32760_and_page_steps_above() {
    let p = crate::validated_aarch64_physical_register_model();
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let kind = Kind::Store64 {
        slot,
        byte_offset: 0,
    };

    // Direct 4-byte `str xReg, [sp, #disp]` at 0, 0x90, and max scaled offset 32760 (4095 * 8).
    for (ops, disp, expected) in [
        (&["x0", "x1"][..], 0_u32, 0xf900_03e0_u32),
        (&["x0", "x1"][..], 0x90_u32, 0xf900_4be0_u32),
        (&["x9", "x10"][..], 32760_u32, 0xf93f_ffe9_u32),
    ] {
        let encoded =
            encode_aarch64_selected_frame_form(p, kind, key(Fam::Store64), &vs(p, ops), disp, 1)
                .unwrap();
        assert_eq!(encoded.bytes(), &expected.to_le_bytes(), "disp={disp}");
        reject_every_bit_flip(encoded.bytes(), "direct store64", |b| {
            validate_aarch64_selected_frame_form(
                p,
                kind,
                key(Fam::Store64),
                &vs(p, ops),
                disp,
                1,
                b,
            )
            .is_err()
        });
    }

    // Above 32760 bytes (32768 = 8 * 4096), falls back to page-step add + str (8 bytes).
    let large = encode_aarch64_selected_frame_form(
        p,
        kind,
        key(Fam::Store64),
        &vs(p, &["x9", "x10"]),
        32768,
        1,
    )
    .unwrap();
    assert_eq!(
        large.bytes(),
        enc::to_bytes(&[0x9140_23ea, 0xf900_0149]).as_slice()
    );
    reject_every_bit_flip(large.bytes(), "paged store64", |b| {
        validate_aarch64_selected_frame_form(
            p,
            kind,
            key(Fam::Store64),
            &vs(p, &["x9", "x10"]),
            32768,
            1,
            b,
        )
        .is_err()
    });
}

#[test]
fn encodes_sqshrun_pair_and_unary_and_rejects_out_of_range_counts() {
    let p = phys();
    let cases: &[(Kind, Fam, &[&str], &[u32])] = &[
        (
            Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 },
            Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q0"],
            &[
                0x2f0b_8420, // sqshrun.8b v0, v1, #5
                0x6f0b_8440, // sqshrun2.16b v0, v2, #5
            ],
        ),
        (
            Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 },
            Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q0"],
            &[
                0x2f0b_8c20, // sqrshrun.8b v0, v1, #5
                0x6f0b_8c40, // sqrshrun2.16b v0, v2, #5
            ],
        ),
        (
            Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 1 },
            Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f0f_8c83, // sqrshrun.8b v3, v4, #1
                0x6f0f_8ca3, // sqrshrun2.16b v3, v5, #1
            ],
        ),
        (
            Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 8 },
            Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f08_8c83, // sqrshrun.8b v3, v4, #8
                0x6f08_8ca3, // sqrshrun2.16b v3, v5, #8
            ],
        ),
        (
            // Destination aliases right operand: must save rhs into v31 first.
            Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 },
            Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q2"],
            &[
                0x4ea2_1c5f, // mov.16b v31, v2
                0x2f0b_8c22, // sqrshrun.8b v2, v1, #5
                0x6f0b_8fe2, // sqrshrun2.16b v2, v31, #5
            ],
        ),
        (
            Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 1 },
            Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f0f_8483, // sqshrun.8b v3, v4, #1
                0x6f0f_84a3, // sqshrun2.16b v3, v5, #1
            ],
        ),
        (
            Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 8 },
            Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q4", "q5", "q3"],
            &[
                0x2f08_8483, // sqshrun.8b v3, v4, #8
                0x6f08_84a3, // sqshrun2.16b v3, v5, #8
            ],
        ),
        (
            // Destination aliases right operand: must save rhs into v31 first.
            Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 },
            Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
            &["q1", "q2", "q2"],
            &[
                0x4ea2_1c5f, // mov.16b v31, v2
                0x2f0b_8422, // sqshrun.8b v2, v1, #5
                0x6f0b_87e2, // sqshrun2.16b v2, v31, #5
            ],
        ),
        (
            Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 5 },
            Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q1", "q0"],
            &[0x2f0b_8420], // sqshrun.8b v0, v1, #5
        ),
        (
            Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 1 },
            Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q4", "q3"],
            &[0x2f0f_8483], // sqshrun.8b v3, v4, #1
        ),
        (
            Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 8 },
            Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            &["q4", "q3"],
            &[0x2f08_8483], // sqshrun.8b v3, v4, #8
        ),
    ];
    for &(kind, family, names, expected_words) in cases {
        let ops = vs(p, names);
        let expected = enc::to_bytes(expected_words);
        let encoded = encode_aarch64_selected_form(p, kind, key(family), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(family), &ops, &expected).unwrap(),
            encoded
        );
    }

    // Negative: shift counts outside 1..=8 must be rejected.
    for bad_count in [0_u8, 9_u8, 16_u8] {
        assert!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
                    count: bad_count,
                },
                key(Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg),
                &vs(p, &["q1", "q2", "q0"]),
            )
            .is_err()
        );
        assert!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                    count: bad_count,
                },
                key(Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg),
                &vs(p, &["q1", "q2", "q0"]),
            )
            .is_err()
        );
        assert!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: bad_count },
                key(Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg),
                &vs(p, &["q1", "q0"]),
            )
            .is_err()
        );
    }
    let round_ops = vs(p, &["q1", "q2", "q0"]);
    let round_kind =
        Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 };
    let round_fam = Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg;
    let round_enc =
        encode_aarch64_selected_form(p, round_kind, key(round_fam), &round_ops).unwrap();
    rejects_every_bit_flip(p, round_kind, key(round_fam), &round_ops, round_enc.bytes());

    // Verify bit-exactness of `sshr.8h #k + sqxtun.8b` vs `sqshrun.8b #k` on edge cases
    // (including i16::MIN, -1, 0, 255<<5, i16::MAX) and on hardware NEON on AArch64 hosts.
    let edge_lo: [i16; 8] = [i16::MIN, -33, -32, -1, 0, 31, 32, 255 << 5];
    let edge_hi: [i16; 8] = [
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
        lanes.map(|v| (v >> shift).clamp(0, 255) as u8)
    };
    assert_eq!(expected_scalar(edge_lo, 5), [0, 0, 0, 0, 0, 0, 1, 255]);
    assert_eq!(
        expected_scalar(edge_hi, 5),
        [255, 255, 255, 255, 0, 31, 255, 255]
    );
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::{
            vcombine_u8, vld1q_s16, vqmovun_s16, vqshrun_n_s16, vshrq_n_s16, vst1q_u8,
        };
        let mut fused_out = [0_u8; 16];
        let mut unfused_out = [0_u8; 16];
        // SAFETY: NEON is mandatory on AArch64 and all buffers are valid stack arrays.
        unsafe {
            let vlo = vld1q_s16(edge_lo.as_ptr());
            let vhi = vld1q_s16(edge_hi.as_ptr());
            let fused = vcombine_u8(vqshrun_n_s16::<5>(vlo), vqshrun_n_s16::<5>(vhi));
            let unfused = vcombine_u8(
                vqmovun_s16(vshrq_n_s16::<5>(vlo)),
                vqmovun_s16(vshrq_n_s16::<5>(vhi)),
            );
            vst1q_u8(fused_out.as_mut_ptr(), fused);
            vst1q_u8(unfused_out.as_mut_ptr(), unfused);
        }
        assert_eq!(fused_out, unfused_out);
        assert_eq!(&fused_out[..8], &expected_scalar(edge_lo, 5));
        assert_eq!(&fused_out[8..], &expected_scalar(edge_hi, 5));
    }
}

#[test]
fn frame_loads_and_stores_encode_single_sp_offset_word_for_8_16_32_64_128_bits() {
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, MachineAlternativeFamily as Fam,
        MachineAlternativeKey, SelectedInstructionKind as Kind,
    };

    let physical = crate::validated_aarch64_physical_register_model();
    let x0 = physical.model().view_named("x0").expect("x0").id;
    let x1 = physical.model().view_named("x1").expect("x1").id;
    let d0 = physical.model().view_named("d0").expect("d0").id;
    let q0 = physical.model().view_named("q0").expect("q0").id;
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });

    // Aligned in-range offsets: single 4-byte [sp, #imm] word with Rn = 31 (sp).
    let cases = [
        (
            Kind::Load8Frame {
                slot,
                byte_offset: 13,
            },
            Fam::Load8Frame,
            vec![x0],
            13_u32,
            0x3940_0000_u32 | (13 << 10) | (31 << 5),
        ),
        (
            Kind::Load16Frame {
                slot,
                byte_offset: 14,
            },
            Fam::Load16Frame,
            vec![x0],
            14,
            0x7940_0000_u32 | ((14 / 2) << 10) | (31 << 5),
        ),
        (
            Kind::Load32Frame {
                slot,
                byte_offset: 28,
            },
            Fam::Load32Frame,
            vec![x0],
            28,
            0xb940_0000_u32 | ((28 / 4) << 10) | (31 << 5),
        ),
        (
            Kind::Load64Frame {
                slot,
                byte_offset: 64,
            },
            Fam::Load64Frame,
            vec![x0],
            64,
            0xf940_0000_u32 | ((64 / 8) << 10) | (31 << 5),
        ),
        (
            Kind::Store8Frame {
                slot,
                byte_offset: 9,
            },
            Fam::Store8Frame,
            vec![x0, x1],
            9,
            0x3900_0000_u32 | (9 << 10) | (31 << 5),
        ),
        (
            Kind::Store16Frame {
                slot,
                byte_offset: 18,
            },
            Fam::Store16Frame,
            vec![x0, x1],
            18,
            0x7900_0000_u32 | ((18 / 2) << 10) | (31 << 5),
        ),
        (
            Kind::Store32Frame {
                slot,
                byte_offset: 36,
            },
            Fam::Store32Frame,
            vec![x0, x1],
            36,
            0xb900_0000_u32 | ((36 / 4) << 10) | (31 << 5),
        ),
        (
            Kind::LoadFloat64Frame {
                slot,
                byte_offset: 40,
            },
            Fam::LoadFloat64Frame,
            vec![d0, x1],
            40,
            0xfd40_0000_u32 | ((40 / 8) << 10) | (31 << 5),
        ),
        (
            Kind::StoreFloat64Frame {
                slot,
                byte_offset: 48,
            },
            Fam::StoreFloat64Frame,
            vec![d0, x1],
            48,
            0xfd00_0000_u32 | ((48 / 8) << 10) | (31 << 5),
        ),
        (
            Kind::PackedLoad128Frame {
                slot,
                byte_offset: 48,
            },
            Fam::PackedLoad128Frame,
            vec![q0, x1],
            48,
            0x3dc0_0000_u32 | ((48 / 16) << 10) | (31 << 5),
        ),
        (
            Kind::PackedStore128Frame {
                slot,
                byte_offset: 64,
            },
            Fam::PackedStore128Frame,
            vec![q0, x1],
            64,
            0x3d80_0000_u32 | ((64 / 16) << 10) | (31 << 5),
        ),
    ];

    for (kind, family, ops, disp, expected_word) in cases {
        let alt = MachineAlternativeKey { family, variant: 0 };
        let encoded = crate::encode_aarch64_selected_frame_form(physical, kind, alt, &ops, disp, 1)
            .expect("encode frame load/store");
        assert_eq!(
            encoded.bytes,
            expected_word.to_le_bytes().to_vec(),
            "single [sp, #{disp}] word expected for {kind:?}"
        );
        crate::validate_aarch64_selected_frame_form(
            physical,
            kind,
            alt,
            &ops,
            disp,
            1,
            &encoded.bytes,
        )
        .expect("validate frame load/store");
    }

    // Unaligned within 0..=255 uses single 4-byte unscaled ldur/stur [sp, #imm].
    let unaligned = crate::encode_aarch64_selected_frame_form(
        physical,
        Kind::Load64Frame {
            slot,
            byte_offset: 5,
        },
        MachineAlternativeKey {
            family: Fam::Load64Frame,
            variant: 0,
        },
        &[x0],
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
    let large_disp = 4096 * 8;
    let large = crate::encode_aarch64_selected_frame_form(
        physical,
        Kind::Load64Frame {
            slot,
            byte_offset: large_disp,
        },
        MachineAlternativeKey {
            family: Fam::Load64Frame,
            variant: 0,
        },
        &[x0],
        large_disp,
        1,
    )
    .expect("large disp load64_frame");
    assert_eq!(large.bytes.len(), 8);
}

#[test]
fn packed_table_lookup_2_u8x16_encodes_tbl_and_alias_safe_fallback() {
    use selected_instructions::{
        MachineAlternativeFamily as Fam, MachineAlternativeKey, SelectedInstructionKind as Kind,
    };

    let physical = crate::validated_aarch64_physical_register_model();
    let reg = |name: &str| physical.model().view_named(name).unwrap().id;
    let words = |bytes: &[u8]| -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect()
    };

    // Memory form: ldr q0,[x0]; ldr q1,[x1]; ldr q2,[x2]; tbl v0.16b,{v0.16b,v1.16b},v2.16b; str q0,[x3]
    let mem = crate::encode_aarch64_selected_form(
        physical,
        Kind::PackedTableLookup2U8x16,
        MachineAlternativeKey {
            family: Fam::PackedTableLookup2U8x16,
            variant: 0,
        },
        &[reg("x0"), reg("x1"), reg("x2"), reg("x3")],
    )
    .expect("mem vtbl2");
    assert_eq!(
        words(&mem.bytes),
        vec![
            0x3dc0_0000, // ldr q0, [x0]
            0x3dc0_0021, // ldr q1, [x1]
            0x3dc0_0042, // ldr q2, [x2]
            0x4e02_2000, // tbl v0.16b, {v0.16b, v1.16b}, v2.16b
            0x3d80_0060, // str q0, [x3]
        ]
    );

    // Consecutive register form: single 4-byte `tbl v7.16b, {v4.16b, v5.16b}, v6.16b`
    let consec = crate::encode_aarch64_selected_form(
        physical,
        Kind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: Fam::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[reg("q4"), reg("q5"), reg("q6"), reg("q7")],
    )
    .expect("consecutive vtbl2");
    assert_eq!(words(&consec.bytes), vec![0x4e06_2087]);

    // Wrap-around consecutive (v31, v0): single 4-byte `tbl v3.16b, {v31.16b, v0.16b}, v2.16b`
    let wrap = crate::encode_aarch64_selected_form(
        physical,
        Kind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: Fam::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[reg("q31"), reg("q0"), reg("q2"), reg("q3")],
    )
    .expect("wrap-around consecutive vtbl2");
    assert_eq!(words(&wrap.bytes), vec![0x4e02_23e3]);

    // Non-consecutive fallback: (q2, q7, idx=q6 -> q5) moves q2->q29, q7->q30, then tbl v5,{v29,v30},v6
    let nonconsec = crate::encode_aarch64_selected_form(
        physical,
        Kind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: Fam::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[reg("q2"), reg("q7"), reg("q6"), reg("q5")],
    )
    .expect("non-consecutive vtbl2");
    let nc_words = words(&nonconsec.bytes);
    assert_eq!(nc_words.len(), 3);
    assert_eq!(nc_words[2], 0x4e06_23a5); // tbl v5.16b, {v29.16b, v30.16b}, v6.16b

    // Worst-case alias & cycle: t0=q30, t1=q29, idx=q29 -> dst=q1 (must save idx->q28 and swap q30<->q29 via q31)
    let aliased = crate::encode_aarch64_selected_form(
        physical,
        Kind::PackedTableLookup2U8x16Reg,
        MachineAlternativeKey {
            family: Fam::PackedTableLookup2U8x16Reg,
            variant: 0,
        },
        &[reg("q30"), reg("q29"), reg("q29"), reg("q1")],
    )
    .expect("aliased cycle vtbl2");
    let a_words = words(&aliased.bytes);
    assert!(
        a_words.len() <= 5,
        "must fit in 20-byte max size: {a_words:08x?}"
    );
    // Simulate register moves on 32-slot register file to prove exact alias safety!
    let mut rf: [u8; 32] = std::array::from_fn(|i| i as u8);
    let init_t0 = rf[30];
    let init_t1 = rf[29];
    let init_idx = rf[29];
    for &w in &a_words[..a_words.len() - 1] {
        // Must be `orr Vd.16b, Vn.16b, Vn.16b` (`0x4ea0_1c00`)
        assert_eq!(w & 0xffe0_fc00, 0x4ea0_1c00, "expected orr move: {w:08x}");
        let rd = (w & 31) as usize;
        let rn = ((w >> 5) & 31) as usize;
        let rm = ((w >> 16) & 31) as usize;
        assert_eq!(rn, rm);
        assert!(
            (28..=31).contains(&rd),
            "move must stay in q28..=q31: rd={rd}"
        );
        rf[rd] = rf[rn];
    }
    let tbl = *a_words.last().unwrap();
    assert_eq!(tbl & 0xffe0_fc00, 0x4e00_2000, "expected tbl2: {tbl:08x}");
    let tbl_rd = (tbl & 31) as usize;
    let tbl_rn = ((tbl >> 5) & 31) as usize;
    let tbl_rm = ((tbl >> 16) & 31) as usize;
    assert_eq!(tbl_rd, 1);
    assert_eq!(tbl_rn, 29);
    assert_eq!(rf[29], init_t0);
    assert_eq!(rf[30], init_t1);
    assert_eq!(rf[tbl_rm], init_idx);
}

#[test]
fn rotate_right_i64_immediate_encodes_extr_and_rejects_out_of_range_shift() {
    use selected_instructions::{
        MachineAlternativeFamily as Fam, MachineAlternativeKey, SelectedInstructionKind as Kind,
    };

    let physical = crate::validated_aarch64_physical_register_model();
    let reg = |name: &str| physical.model().view_named(name).unwrap().id;
    let alt = MachineAlternativeKey {
        family: Fam::RotateRightI64Immediate,
        variant: 0,
    };

    // ror x0, x0, #17 == extr x0, x0, x0, #17 == 0x93c0_4400
    let same = crate::encode_aarch64_selected_form(
        physical,
        Kind::RotateRightI64Immediate { shift: 17 },
        alt,
        &[reg("x0"), reg("x0")],
    )
    .expect("ror x0, x0, #17");
    assert_eq!(same.bytes, 0x93c0_4400u32.to_le_bytes());

    // ror x3, x5, #51 == extr x3, x5, x5, #51 == 0x93c5_cca3
    let distinct = crate::encode_aarch64_selected_form(
        physical,
        Kind::RotateRightI64Immediate { shift: 51 },
        alt,
        &[reg("x5"), reg("x3")],
    )
    .expect("ror x3, x5, #51");
    assert_eq!(distinct.bytes, 0x93c5_cca3u32.to_le_bytes());

    assert!(
        crate::encode_aarch64_selected_form(
            physical,
            Kind::RotateRightI64Immediate { shift: 0 },
            alt,
            &[reg("x0"), reg("x0")],
        )
        .is_err()
    );
    assert!(
        crate::encode_aarch64_selected_form(
            physical,
            Kind::RotateRightI64Immediate { shift: 64 },
            alt,
            &[reg("x0"), reg("x0")],
        )
        .is_err()
    );
}

#[test]
fn rotate_right_i32_immediate_encodes_extr_w_and_rejects_out_of_range_shift() {
    use selected_instructions::{
        MachineAlternativeFamily as Fam, MachineAlternativeKey, SelectedInstructionKind as Kind,
    };

    let physical = crate::validated_aarch64_physical_register_model();
    let reg = |name: &str| physical.model().view_named(name).unwrap().id;
    let alt = MachineAlternativeKey {
        family: Fam::RotateRightI32Immediate,
        variant: 0,
    };

    // ror w0, w0, #25 == extr w0, w0, w0, #25 == 0x1380_6400
    let same = crate::encode_aarch64_selected_form(
        physical,
        Kind::RotateRightI32Immediate { shift: 25 },
        alt,
        &[reg("x0"), reg("x0")],
    )
    .expect("ror w0, w0, #25");
    assert_eq!(same.bytes, 0x1380_6400u32.to_le_bytes());

    // ror w3, w5, #17 == extr w3, w5, w5, #17 == 0x1385_44a3
    let distinct = crate::encode_aarch64_selected_form(
        physical,
        Kind::RotateRightI32Immediate { shift: 17 },
        alt,
        &[reg("x5"), reg("x3")],
    )
    .expect("ror w3, w5, #17");
    assert_eq!(distinct.bytes, 0x1385_44a3u32.to_le_bytes());

    assert!(
        crate::encode_aarch64_selected_form(
            physical,
            Kind::RotateRightI32Immediate { shift: 0 },
            alt,
            &[reg("x0"), reg("x0")],
        )
        .is_err()
    );
    assert!(
        crate::encode_aarch64_selected_form(
            physical,
            Kind::RotateRightI32Immediate { shift: 32 },
            alt,
            &[reg("x0"), reg("x0")],
        )
        .is_err()
    );
}

#[test]
fn shifted_alu_i64_encodes_all_fifteen_forms_and_rejects_out_of_range_shift() {
    use selected_instructions::{
        MachineAlternativeFamily as Fam, MachineAlternativeKey, SelectedInstructionKind as Kind,
        ShiftDirection as Dir, ShiftedAluOp as Op,
    };

    let physical = crate::validated_aarch64_physical_register_model();
    let reg = |name: &str| physical.model().view_named(name).unwrap().id;
    let alt = MachineAlternativeKey {
        family: Fam::ShiftedAluI64,
        variant: 0,
    };
    let ops = [reg("x1"), reg("x2"), reg("x3")];

    for (op, base) in [
        (Op::Add, 0x8b00_0000u32),
        (Op::Subtract, 0xcb00_0000),
        (Op::BitwiseAnd, 0x8a00_0000),
        (Op::BitwiseOr, 0xaa00_0000),
        (Op::BitwiseXor, 0xca00_0000),
    ] {
        for (dir, bits) in [
            (Dir::Left, 0u32),
            (Dir::RightUnsigned, 1u32),
            (Dir::RightSigned, 2u32),
        ] {
            for shift in [0, 1, 31, 32, 63, 64] {
                let result = crate::encode_aarch64_selected_form(
                    physical,
                    Kind::ShiftedAluI32 {
                        op,
                        shift_kind: dir,
                        shift,
                    },
                    MachineAlternativeKey {
                        family: Fam::ShiftedAluI32,
                        variant: 0,
                    },
                    &ops,
                );
                if shift < 32 {
                    let expected = (base & 0x7fff_ffff)
                        | (bits << 22)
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
                    physical,
                    Kind::ShiftedAluI64 {
                        op,
                        shift_kind: dir,
                        shift,
                    },
                    alt,
                    &ops,
                )
                .expect("encode shifted ALU");
                let expected =
                    base | (bits << 22) | (2 << 16) | (u32::from(shift) << 10) | (1 << 5) | 3;
                assert_eq!(encoded.bytes, expected.to_le_bytes());
            }
        }
    }

    for bad_shift in [64u8, 255] {
        assert!(
            crate::encode_aarch64_selected_form(
                physical,
                Kind::ShiftedAluI64 {
                    op: Op::BitwiseXor,
                    shift_kind: Dir::RightUnsigned,
                    shift: bad_shift,
                },
                alt,
                &ops,
            )
            .is_err()
        );
    }
}

#[test]
fn shifted_compare_and_test_encode_both_widths_and_preserve_operand_order() {
    use selected_instructions::ShiftDirection as Dir;
    let physical = phys();
    let inputs = vs(physical, &["x1", "x2"]);
    for (family, base, width) in [
        (Fam::CompareShiftedI32, 0x6b02_003fu32, 32),
        (Fam::TestShiftedI32, 0x6a02_003f, 32),
        (Fam::CompareShiftedI64, 0xeb02_003f, 64),
        (Fam::TestShiftedI64, 0xea02_003f, 64),
    ] {
        for (dir, bits) in [
            (Dir::Left, 0),
            (Dir::RightUnsigned, 1),
            (Dir::RightSigned, 2),
        ] {
            for shift in [0u8, 1, 31, 32, 63, 64, 255] {
                let kind = if family == Fam::CompareShiftedI32 {
                    Kind::CompareShiftedI32 {
                        shift_kind: dir,
                        shift,
                    }
                } else if family == Fam::TestShiftedI32 {
                    Kind::TestShiftedI32 {
                        shift_kind: dir,
                        shift,
                    }
                } else if family == Fam::CompareShiftedI64 {
                    Kind::CompareShiftedI64 {
                        shift_kind: dir,
                        shift,
                    }
                } else {
                    Kind::TestShiftedI64 {
                        shift_kind: dir,
                        shift,
                    }
                };
                let result = crate::encode_aarch64_selected_form(
                    physical,
                    kind,
                    MachineAlternativeKey { family, variant: 0 },
                    &inputs,
                );
                if shift < width {
                    assert_eq!(
                        result.unwrap().bytes,
                        (base | (bits << 22) | (u32::from(shift) << 10)).to_le_bytes()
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
    let p = crate::validated_aarch64_physical_register_model();
    let ops = vs(p, &["x0", "x1", "x2"]);

    let load_cases = [
        (1u8, 1u8, Fam::LoadIndexed8, 0x3861_6802_u32),
        (2, 1, Fam::LoadIndexed16, 0x7861_6802),
        (2, 2, Fam::LoadIndexed16, 0x7861_7802),
        (4, 1, Fam::LoadIndexed32, 0xb861_6802),
        (4, 4, Fam::LoadIndexed32, 0xb861_7802),
        (8, 1, Fam::LoadIndexed64, 0xf861_6802),
        (8, 8, Fam::LoadIndexed64, 0xf861_7802),
    ];
    for (byte_size, scale, family, expected) in load_cases {
        let kind = Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale,
            signed: false,
        };
        let encoded = encode_aarch64_selected_memory_form(p, kind, key(family), &ops, 0)
            .expect("encode AArch64 LoadIndexed");
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 load indexed", |b| {
            validate_aarch64_selected_memory_form(p, kind, key(family), &ops, 0, b).is_err()
        });
    }

    // LDRSB, LDRSH and LDRSW X2, [X0, X1{, LSL #shift}].
    for (byte_size, scale, family, expected) in [
        (1, 1, Fam::LoadIndexed8, 0x38a1_6802_u32),
        (2, 1, Fam::LoadIndexed16, 0x78a1_6802),
        (2, 2, Fam::LoadIndexed16, 0x78a1_7802),
        (4, 1, Fam::LoadIndexed32, 0xb8a1_6802),
        (4, 4, Fam::LoadIndexed32, 0xb8a1_7802),
    ] {
        let kind = Kind::LoadIndexed {
            byte_offset: 0,
            byte_size,
            scale,
            signed: true,
        };
        let encoded = encode_aarch64_selected_memory_form(p, kind, key(family), &ops, 0).unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 signed indexed load", |bytes| {
            validate_aarch64_selected_memory_form(p, kind, key(family), &ops, 0, bytes).is_err()
        });
    }
    for (byte_size, scale, byte_offset, family) in [
        (8, 8, 0, Fam::LoadIndexed64),
        (4, 2, 0, Fam::LoadIndexed32),
        (2, 1, 2, Fam::LoadIndexed16),
        (1, 1, 0, Fam::LoadIndexed32),
    ] {
        let kind = Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            signed: true,
        };
        assert!(
            encode_aarch64_selected_memory_form(p, kind, key(family), &ops, i64::from(byte_offset))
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
        let kind = Kind::StoreIndexed {
            byte_offset: 0,
            byte_size,
            scale,
        };
        let encoded = encode_aarch64_selected_memory_form(p, kind, key(Fam::StoreIndexed), &ops, 0)
            .expect("encode AArch64 StoreIndexed");
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        reject_every_bit_flip(encoded.bytes(), "aarch64 store indexed", |b| {
            validate_aarch64_selected_memory_form(p, kind, key(Fam::StoreIndexed), &ops, 0, b)
                .is_err()
        });
    }

    // Reject nonzero byte_offset / disp and unsupported scale/width combinations.
    assert!(
        encode_aarch64_selected_memory_form(
            p,
            Kind::StoreIndexed {
                byte_offset: 8,
                byte_size: 8,
                scale: 8,
            },
            key(Fam::StoreIndexed),
            &ops,
            8,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_memory_form(
            p,
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 4,
                signed: false,
            },
            key(Fam::LoadIndexed64),
            &ops,
            0,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_memory_form(
            p,
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size: 1,
                scale: 2,
            },
            key(Fam::StoreIndexed),
            &ops,
            0,
        )
        .is_err()
    );
}

#[test]
fn packed_f16x8_widening_preserves_the_source_and_restores_fpcr_once() {
    let physical = phys();
    let kind = Kind::PackedConvertF16x8ToF32x8Reg;
    let alternative = key(Fam::PackedConvertF16x8ToF32x8Reg);
    for (registers, first, second) in [
        (["q3", "q1", "q2"], 0x0e21_7861, 0x4e21_7862),
        (["q3", "q3", "q2"], 0x4e21_7862, 0x0e21_7863),
        (["q31", "q1", "q31"], 0x0e21_7be1, 0x4e21_7bff),
    ] {
        let operands = vs(physical, &registers);
        let encoded = encode_aarch64_selected_form(physical, kind, alternative, &operands).unwrap();
        let expected = le(&[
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
            physical.model().view_named("x9").unwrap().units
        );
        assert_eq!(footprint.encoded.memory, MachineEncodedMemoryEffect::NoneV1);
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                physical,
                kind,
                alternative,
                &operands,
                &expected
            )
            .unwrap(),
            encoded
        );
        rejects_every_bit_flip(physical, kind, alternative, &operands, &expected);
    }
}

#[test]
fn packed_f16x8_widening_rejects_invalid_operands_and_alternatives() {
    let physical = phys();
    let kind = Kind::PackedConvertF16x8ToF32x8Reg;
    let alternative = key(Fam::PackedConvertF16x8ToF32x8Reg);
    for registers in [
        &["q0", "q1"][..],
        &["q0", "q1", "q1"],
        &["x0", "q1", "q2"],
        &["q0", "x1", "q2"],
        &["q0", "q1", "x2"],
    ] {
        let operands = vs(physical, registers);
        assert!(encode_aarch64_selected_form(physical, kind, alternative, &operands).is_err());
    }
    let operands = vs(physical, &["q0", "q1", "q2"]);
    for invalid in [
        key(Fam::PackedConvertF16x4ToF32x4Reg),
        MachineAlternativeKey {
            variant: 1,
            ..alternative
        },
    ] {
        assert!(encode_aarch64_selected_form(physical, kind, invalid, &operands).is_err());
    }
}

#[test]
fn absolute_difference_and_pair_accumulation_preserve_signedness_and_register_aliases() {
    use selected_instructions::{PackedDifferenceOp, PackedIntReduceOp};
    let physical = phys();
    // Golden words from clang -arch arm64 -x assembler and otool -tVj.
    let check = |kind, family, registers: &[&str], words: &[u32]| {
        let operands = vs(physical, registers);
        let alternative = key(family);
        let encoded = encode_aarch64_selected_form(physical, kind, alternative, &operands).unwrap();
        assert_eq!(encoded.bytes(), le(words), "{kind:?} {registers:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                physical,
                kind,
                alternative,
                &operands,
                encoded.bytes()
            )
            .unwrap(),
            encoded
        );
        rejects_every_bit_flip(physical, kind, alternative, &operands, encoded.bytes());
    };
    for (op, word) in [
        (PackedDifferenceOp::AbsDiffU8x16, 0x6e22_7420),
        (PackedDifferenceOp::AbsDiffU16x8, 0x6e62_7420),
        (PackedDifferenceOp::AbsDiffI32x4, 0x4ea2_7420),
        (PackedDifferenceOp::AbsDiffU32x4, 0x6ea2_7420),
    ] {
        check(
            Kind::PackedDifferenceReg { op },
            Fam::PackedDifferenceReg,
            &["q1", "q2", "q0"],
            &[word],
        );
    }
    check(
        Kind::PackedAbsDiffI16x8Reg,
        Fam::PackedAbsDiffI16x8Reg,
        &["q1", "q2", "q0"],
        &[0x4e62_7420],
    );
    for (op, tied, separate, overwrite_source) in [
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
        let kind = Kind::PackedDifferenceReg { op };
        check(kind, Fam::PackedDifferenceReg, &["q1", "q2", "q2"], &[tied]);
        check(
            kind,
            Fam::PackedDifferenceReg,
            &["q1", "q2", "q0"],
            &separate,
        );
        check(
            kind,
            Fam::PackedDifferenceReg,
            &["q1", "q2", "q1"],
            &overwrite_source,
        );
    }
    check(
        Kind::PackedReduceIntReg {
            op: PackedIntReduceOp::WidenAddU16x8,
        },
        Fam::PackedReduceIntReg,
        &["q1", "x0"],
        &[0x6e70_383f, 0x1e26_03e0],
    );
}

#[test]
fn packed_i16x8_mla_mls_and_uaddl_encode_exact_neon_words() {
    let p = phys();

    // mla.8h v2, v0, v1 (d == c: single 4-byte instruction 0x4e61_9402)
    let ops_mla_tied = vs(p, &["q0", "q1", "q2", "q2"]);
    let enc_mla_tied = encode_aarch64_selected_form(
        p,
        Kind::PackedMulAddI16x8Reg,
        key(Fam::PackedMulAddI16x8Reg),
        &ops_mla_tied,
    )
    .unwrap();
    assert_eq!(enc_mla_tied.bytes(), 0x4e61_9402_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedMulAddI16x8Reg,
            key(Fam::PackedMulAddI16x8Reg),
            &ops_mla_tied,
            enc_mla_tied.bytes(),
        )
        .unwrap(),
        enc_mla_tied
    );

    // mls.8h v2, v0, v1 (d == c: single 4-byte instruction 0x6e61_9402)
    let enc_mls_tied = encode_aarch64_selected_form(
        p,
        Kind::PackedMulSubI16x8Reg,
        key(Fam::PackedMulSubI16x8Reg),
        &ops_mla_tied,
    )
    .unwrap();
    assert_eq!(enc_mls_tied.bytes(), 0x6e61_9402_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedMulSubI16x8Reg,
            key(Fam::PackedMulSubI16x8Reg),
            &ops_mla_tied,
            enc_mls_tied.bytes(),
        )
        .unwrap(),
        enc_mls_tied
    );

    // mla.8h with d != c and d != a,b (mov + mla.8h = 8 bytes)
    let ops_mla_untied = vs(p, &["q0", "q1", "q2", "q3"]);
    let enc_mla_untied = encode_aarch64_selected_form(
        p,
        Kind::PackedMulAddI16x8Reg,
        key(Fam::PackedMulAddI16x8Reg),
        &ops_mla_untied,
    )
    .unwrap();
    let expected_untied: Vec<u8> = [0x4ea2_1c43_u32, 0x4e61_9403_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(enc_mla_untied.bytes(), expected_untied.as_slice());

    // mls.8h with d == a (mov v31, vc; mls v31, va, vb; mov vd, v31 = 12 bytes)
    let ops_mls_alias = vs(p, &["q0", "q1", "q2", "q0"]);
    let enc_mls_alias = encode_aarch64_selected_form(
        p,
        Kind::PackedMulSubI16x8Reg,
        key(Fam::PackedMulSubI16x8Reg),
        &ops_mls_alias,
    )
    .unwrap();
    let expected_alias: Vec<u8> = [0x4ea2_1c5f_u32, 0x6e61_941f_u32, 0x4ebf_1fe0_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(enc_mls_alias.bytes(), expected_alias.as_slice());

    // uaddl.8h v3, v1.8b, v2.8b (0x2e22_0023)
    let ops_uaddl = vs(p, &["q1", "q2", "q3"]);
    let enc_uaddl = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenAddU8x8ToI16x8Reg,
        key(Fam::PackedWidenAddU8x8ToI16x8Reg),
        &ops_uaddl,
    )
    .unwrap();
    assert_eq!(enc_uaddl.bytes(), 0x2e22_0023_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedWidenAddU8x8ToI16x8Reg,
            key(Fam::PackedWidenAddU8x8ToI16x8Reg),
            &ops_uaddl,
            enc_uaddl.bytes(),
        )
        .unwrap(),
        enc_uaddl
    );

    // uaddl2.8h v3, v1.16b, v2.16b (0x6e22_0023)
    let enc_uaddl2 = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenAddHighU8x16ToI16x8Reg,
        key(Fam::PackedWidenAddHighU8x16ToI16x8Reg),
        &ops_uaddl,
    )
    .unwrap();
    assert_eq!(enc_uaddl2.bytes(), 0x6e22_0023_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedWidenAddHighU8x16ToI16x8Reg,
            key(Fam::PackedWidenAddHighU8x16ToI16x8Reg),
            &ops_uaddl,
            enc_uaddl2.bytes(),
        )
        .unwrap(),
        enc_uaddl2
    );

    // Memory forms: 16 bytes each (ldr + ldr + uaddl/uaddl2 + str)
    let ops_mem = vs(p, &["x0", "x1", "x2"]);
    for (kind, fam) in [
        (
            Kind::PackedWidenAddU8x8ToI16x8,
            Fam::PackedWidenAddU8x8ToI16x8,
        ),
        (
            Kind::PackedWidenAddLowU8x16ToI16x8,
            Fam::PackedWidenAddLowU8x16ToI16x8,
        ),
        (
            Kind::PackedWidenAddHighU8x16ToI16x8,
            Fam::PackedWidenAddHighU8x16ToI16x8,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(p, kind, key(fam), &ops_mem).unwrap();
        assert_eq!(encoded.bytes().len(), 16);
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(fam), &ops_mem, encoded.bytes())
                .unwrap(),
            encoded
        );
    }
}

#[test]
fn every_legal_ubfx_field_matches_the_arm64_assembler() {
    let physical = phys();
    let key = MachineAlternativeKey {
        family: Fam::ExtractBitsU64,
        variant: 0,
    };
    let registers = [["x1", "x2"], ["x12", "x12"], ["x9", "x14"]].map(|pair| vs(physical, &pair));
    let mut bytes = Vec::new();
    for shift in 1..=63 {
        for width in 1..=64 - shift {
            let kind = Kind::ExtractBitsU64 { shift, width };
            for operands in &registers {
                let encoded = encode_aarch64_selected_form(physical, kind, key, operands).unwrap();
                assert_eq!(encoded.bytes().len(), 4);
                bytes.extend_from_slice(encoded.bytes());
                assert_eq!(
                    validate_aarch64_selected_form_encoding(
                        physical,
                        kind,
                        key,
                        operands,
                        encoded.bytes()
                    )
                    .unwrap(),
                    encoded
                );
            }
        }
        for width in [0, 65 - shift] {
            let kind = Kind::ExtractBitsU64 { shift, width };
            assert!(encode_aarch64_selected_form(physical, kind, key, &registers[0]).is_err());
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
    let p = crate::validated_aarch64_physical_register_model();
    let ops = vs(p, &["x1", "x2"]);
    let key = |family| MachineAlternativeKey { family, variant: 0 };

    // and x2, x1, #0x3c (N=1, immr=62, imms=3 -> imm13=0x1f83 -> 0x927e_0c22)
    // orr x2, x1, #1 (N=1, immr=0, imms=0 -> imm13=0x1000 -> 0xb240_0022)
    // eor x2, x1, #0x8000_0000_0000_0000 (N=1, immr=1, imms=0 -> imm13=0x1040 -> 0xd241_0022)
    // ubfx x2, x1, #10, #10 (immr=10, imms=19 -> 0xd34a_4c22)
    for (kind, fam, expected) in [
        (
            Kind::BitwiseAndI64Immediate { mask: 0x3c },
            Fam::BitwiseAndI64Immediate,
            0x927e_0c22_u32,
        ),
        (
            Kind::BitwiseOrI64Immediate { mask: 1 },
            Fam::BitwiseOrI64Immediate,
            0xb240_0022_u32,
        ),
        (
            Kind::BitwiseXorI64Immediate {
                mask: 0x8000_0000_0000_0000,
            },
            Fam::BitwiseXorI64Immediate,
            0xd241_0022_u32,
        ),
        (
            Kind::ExtractBitsU64 {
                shift: 10,
                width: 10,
            },
            Fam::ExtractBitsU64,
            0xd34a_4c22_u32,
        ),
        (
            Kind::ExtractBitsU64 { shift: 2, width: 2 },
            Fam::ExtractBitsU64,
            0xd342_0c22_u32,
        ),
    ] {
        let encoded = encode_aarch64_selected_form(p, kind, key(fam), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, key(fam), &ops, encoded.bytes())
                .unwrap(),
            encoded
        );
    }

    // Reject unencodable logical immediates and out-of-range bitfield extracts.
    for (kind, fam) in [
        (
            Kind::BitwiseAndI64Immediate { mask: 0 },
            Fam::BitwiseAndI64Immediate,
        ),
        (
            Kind::BitwiseOrI64Immediate { mask: 0xa5 },
            Fam::BitwiseOrI64Immediate,
        ),
        (
            Kind::BitwiseXorI64Immediate { mask: u64::MAX },
            Fam::BitwiseXorI64Immediate,
        ),
        (
            Kind::ExtractBitsU64 { shift: 0, width: 8 },
            Fam::ExtractBitsU64,
        ),
        (
            Kind::ExtractBitsU64 {
                shift: 60,
                width: 8,
            },
            Fam::ExtractBitsU64,
        ),
    ] {
        assert!(encode_aarch64_selected_form(p, kind, key(fam), &ops).is_err());
    }
}

#[test]
fn packed_u8x8_umull_umlal_and_uqrshrn_encode_exact_neon_words() {
    let p = phys();

    // umull.8h v0, v1, v2 -> 0x2e22_c020
    let ops_umull = vs(p, &["q1", "q2", "q0"]);
    let enc_umull = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenMulU8x8ToU16x8Reg,
        key(Fam::PackedWidenMulU8x8ToU16x8Reg),
        &ops_umull,
    )
    .unwrap();
    assert_eq!(enc_umull.bytes(), &0x2e22_c020_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedWidenMulU8x8ToU16x8Reg,
            key(Fam::PackedWidenMulU8x8ToU16x8Reg),
            &ops_umull,
            enc_umull.bytes(),
        )
        .unwrap(),
        enc_umull
    );

    // umlal.8h v0, v1, v2 (d == c: single 4-byte instruction 0x2e22_8020)
    let ops_umlal_tied = vs(p, &["q1", "q2", "q0", "q0"]);
    let enc_umlal_tied = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenMulAddU8x8ToU16x8Reg,
        key(Fam::PackedWidenMulAddU8x8ToU16x8Reg),
        &ops_umlal_tied,
    )
    .unwrap();
    assert_eq!(enc_umlal_tied.bytes(), &0x2e22_8020_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedWidenMulAddU8x8ToU16x8Reg,
            key(Fam::PackedWidenMulAddU8x8ToU16x8Reg),
            &ops_umlal_tied,
            enc_umlal_tied.bytes(),
        )
        .unwrap(),
        enc_umlal_tied
    );

    // umlal.8h untied (d != c, d != a, b -> mov + umlal = 8 bytes)
    let ops_umlal_untied = vs(p, &["q1", "q2", "q3", "q0"]);
    let enc_umlal_untied = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenMulAddU8x8ToU16x8Reg,
        key(Fam::PackedWidenMulAddU8x8ToU16x8Reg),
        &ops_umlal_untied,
    )
    .unwrap();
    assert_eq!(enc_umlal_untied.bytes().len(), 8);

    // umlal.8h aliased (d == a -> mov v31, vc; umlal v31, va, vb; mov vd, v31 = 12 bytes)
    let ops_umlal_alias = vs(p, &["q1", "q2", "q3", "q1"]);
    let enc_umlal_alias = encode_aarch64_selected_form(
        p,
        Kind::PackedWidenMulAddU8x8ToU16x8Reg,
        key(Fam::PackedWidenMulAddU8x8ToU16x8Reg),
        &ops_umlal_alias,
    )
    .unwrap();
    assert_eq!(enc_umlal_alias.bytes().len(), 12);

    // uqrshrn.8b v0, v1, #6 -> 0x2f0a_9c20
    let ops_narrow = vs(p, &["q1", "q0"]);
    let enc_uqrshrn6 = encode_aarch64_selected_form(
        p,
        Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 6 },
        key(Fam::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
        &ops_narrow,
    )
    .unwrap();
    assert_eq!(enc_uqrshrn6.bytes(), &0x2f0a_9c20_u32.to_le_bytes());

    // uqxtn.8b v0, v1 (count == 0) -> 0x2e21_4820
    let enc_uqxtn = encode_aarch64_selected_form(
        p,
        Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 0 },
        key(Fam::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
        &ops_narrow,
    )
    .unwrap();
    assert_eq!(enc_uqxtn.bytes(), &0x2e21_4820_u32.to_le_bytes());

    // Out-of-range count > 8 must fail cleanly.
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 9 },
            key(Fam::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg),
            &ops_narrow,
        )
        .is_err()
    );
}

#[test]
fn load_and_store_pair_forms_encode_and_reject_invalid_operands() {
    let p = &phys();

    // ldp x1, x2, [x0, #16] -> 0xa941_0801
    let gpr_ops = vs(p, &["x0", "x1", "x2"]);
    let enc_ldp = encode_aarch64_selected_form(
        p,
        Kind::Load64Pair { byte_offset: 16 },
        key(Fam::Load64Pair),
        &gpr_ops,
    )
    .unwrap();
    assert_eq!(enc_ldp.bytes(), &0xa941_0801_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::Load64Pair { byte_offset: 16 },
            key(Fam::Load64Pair),
            &gpr_ops,
            enc_ldp.bytes(),
        )
        .unwrap(),
        enc_ldp
    );

    // stp x1, x2, [x0, #504] -> 0xa91f_8801
    let enc_stp = encode_aarch64_selected_form(
        p,
        Kind::Store64Pair { byte_offset: 504 },
        key(Fam::Store64Pair),
        &gpr_ops,
    )
    .unwrap();
    assert_eq!(enc_stp.bytes(), &0xa91f_8801_u32.to_le_bytes());

    // stp x3, x3, [x4, #0] -> 0xa900_0c83 (duplicate source is valid on STP)
    let dup_gpr = vs(p, &["x4", "x3", "x3"]);
    let enc_stp_dup = encode_aarch64_selected_form(
        p,
        Kind::Store64Pair { byte_offset: 0 },
        key(Fam::Store64Pair),
        &dup_gpr,
    )
    .unwrap();
    assert_eq!(enc_stp_dup.bytes(), &0xa900_0c83_u32.to_le_bytes());

    // ldp x3, x3, [x4, #0] must be rejected (ARMv8-A UNPREDICTABLE when rt1 == rt2)
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::Load64Pair { byte_offset: 0 },
            key(Fam::Load64Pair),
            &dup_gpr,
        )
        .is_err()
    );
    // Misaligned or out-of-range offsets must be rejected
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::Load64Pair { byte_offset: 4 },
            key(Fam::Load64Pair),
            &gpr_ops,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::Store64Pair { byte_offset: 512 },
            key(Fam::Store64Pair),
            &gpr_ops,
        )
        .is_err()
    );

    // ldp q1, q2, [x3, #32] -> 0xad41_0861
    let vec_load_ops = vs(p, &["x3", "q1", "q2"]);
    let enc_vldp = encode_aarch64_selected_form(
        p,
        Kind::PackedLoad128Pair { byte_offset: 32 },
        key(Fam::PackedLoad128Pair),
        &vec_load_ops,
    )
    .unwrap();
    assert_eq!(enc_vldp.bytes(), &0xad41_0861_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedLoad128Pair { byte_offset: 32 },
            key(Fam::PackedLoad128Pair),
            &vec_load_ops,
            enc_vldp.bytes(),
        )
        .unwrap(),
        enc_vldp
    );

    // stp q4, q5, [x6, #1008] -> 0xad1f_94c4
    let vec_store_ops = vs(p, &["x6", "q4", "q5"]);
    let enc_vstp = encode_aarch64_selected_form(
        p,
        Kind::PackedStore128Pair {
            byte_offset: 1008,
            streaming: false,
        },
        key(Fam::PackedStore128Pair),
        &vec_store_ops,
    )
    .unwrap();
    assert_eq!(enc_vstp.bytes(), &0xad1f_94c4_u32.to_le_bytes());
    let streaming_single = Kind::PackedStore128Streaming { byte_offset: 504 };
    let streaming_ops = vs(p, &["x6", "q4"]);
    let enc_stream_single = encode_aarch64_selected_form(
        p,
        streaming_single,
        key(Fam::PackedStore128Streaming),
        &streaming_ops,
    )
    .unwrap();
    // mov d31, v4.d[1] = 0x5e18_049f; stnp d4, d31, [x6, #504] = 0x6c1f_fcc4
    let mut expected_stream_single = Vec::new();
    expected_stream_single.extend_from_slice(&0x5e18_049f_u32.to_le_bytes());
    expected_stream_single.extend_from_slice(&0x6c1f_fcc4_u32.to_le_bytes());
    assert_eq!(enc_stream_single.bytes(), expected_stream_single.as_slice());
    rejects_every_bit_flip(
        p,
        streaming_single,
        key(Fam::PackedStore128Streaming),
        &streaming_ops,
        enc_stream_single.bytes(),
    );
    // When source occupies v31, scratch switches to v30 so lane 0 is preserved.
    let v31_ops = vs(p, &["x1", "q31"]);
    let enc_stream_v31 = encode_aarch64_selected_form(
        p,
        Kind::PackedStore128Streaming { byte_offset: 0 },
        key(Fam::PackedStore128Streaming),
        &v31_ops,
    )
    .unwrap();
    let mut expected_v31 = Vec::new();
    expected_v31.extend_from_slice(&0x5e18_07fe_u32.to_le_bytes());
    expected_v31.extend_from_slice(&0x6c00_783f_u32.to_le_bytes());
    assert_eq!(enc_stream_v31.bytes(), expected_v31.as_slice());
    // Reject misaligned and out-of-range offsets.
    for bad_offset in [4_u32, 512_u32] {
        assert!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedStore128Streaming {
                    byte_offset: bad_offset,
                },
                key(Fam::PackedStore128Streaming),
                &streaming_ops,
            )
            .is_err()
        );
    }
    let streaming_pair = Kind::PackedStore128Pair {
        byte_offset: 1008,
        streaming: true,
    };
    let non_temporal = encode_aarch64_selected_form(
        p,
        streaming_pair,
        key(Fam::PackedStore128Pair),
        &vec_store_ops,
    )
    .unwrap();
    assert_eq!(non_temporal.bytes(), &0xac1f_94c4_u32.to_le_bytes());
    rejects_every_bit_flip(
        p,
        streaming_pair,
        key(Fam::PackedStore128Pair),
        &vec_store_ops,
        non_temporal.bytes(),
    );

    // ldp q1, q1, [x3, #0], misaligned offset, and >1008 must be rejected
    let dup_vec = vs(p, &["x3", "q1", "q1"]);
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedLoad128Pair { byte_offset: 0 },
            key(Fam::PackedLoad128Pair),
            &dup_vec,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedLoad128Pair { byte_offset: 8 },
            key(Fam::PackedLoad128Pair),
            &vec_load_ops,
        )
        .is_err()
    );
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedStore128Pair {
                byte_offset: 1024,
                streaming: false
            },
            key(Fam::PackedStore128Pair),
            &vec_store_ops,
        )
        .is_err()
    );
}

#[test]
fn aarch64_paired_128_loads_stores_and_dot_add_encode_validate_and_reject_invalid() {
    let p = phys();

    // ldp q0, q1, [x2, #32] -> 0xad41_0440
    let ops_ldp = vs(p, &["x2", "q0", "q1"]);
    let enc_ldp = encode_aarch64_selected_form(
        p,
        Kind::PackedLoad128Pair { byte_offset: 32 },
        key(Fam::PackedLoad128Pair),
        &ops_ldp,
    )
    .unwrap();
    assert_eq!(enc_ldp.bytes(), &0xad41_0440_u32.to_le_bytes());
    rejects_every_bit_flip(
        p,
        Kind::PackedLoad128Pair { byte_offset: 32 },
        key(Fam::PackedLoad128Pair),
        &ops_ldp,
        enc_ldp.bytes(),
    );

    // ldp q0, q0 (duplicate destinations) is CONSTRAINED UNPREDICTABLE -> must fail.
    assert!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedLoad128Pair { byte_offset: 0 },
            key(Fam::PackedLoad128Pair),
            &vs(p, &["x2", "q0", "q0"]),
        )
        .is_err()
    );
    // Out-of-range or unaligned offsets -> must fail.
    for bad in [8u32, 1024] {
        assert!(
            encode_aarch64_selected_form(
                p,
                Kind::PackedLoad128Pair { byte_offset: bad },
                key(Fam::PackedLoad128Pair),
                &ops_ldp,
            )
            .is_err()
        );
    }

    // stp q0, q0, [x2, #32] (duplicate source is legal for bulk zero-init!) -> 0xad01_0040
    let ops_stp_same = vs(p, &["x2", "q0", "q0"]);
    let enc_stp_same = encode_aarch64_selected_form(
        p,
        Kind::PackedStore128Pair {
            byte_offset: 32,
            streaming: false,
        },
        key(Fam::PackedStore128Pair),
        &ops_stp_same,
    )
    .unwrap();
    assert_eq!(enc_stp_same.bytes(), &0xad01_0040_u32.to_le_bytes());
    rejects_every_bit_flip(
        p,
        Kind::PackedStore128Pair {
            byte_offset: 32,
            streaming: false,
        },
        key(Fam::PackedStore128Pair),
        &ops_stp_same,
        enc_stp_same.bytes(),
    );

    // Frame-relative ldp/stp q against sp: fast imm7 path (off=64) and out-of-range fallback (off=2048).
    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(104).unwrap(),
        place: PlaceId::new(102).unwrap(),
    });
    let frame_load_ops = vs(p, &["q0", "q1", "x9"]);
    let enc_frame_ldp = encode_aarch64_selected_frame_form(
        p,
        Kind::PackedLoad128FramePair {
            slot,
            byte_offset: 0,
        },
        key(Fam::PackedLoad128FramePair),
        &frame_load_ops,
        64,
        1,
    )
    .unwrap();
    assert_eq!(enc_frame_ldp.bytes().len(), 4);
    assert_eq!(enc_frame_ldp.bytes(), &0xad42_07e0_u32.to_le_bytes());

    let enc_frame_ldp_far = encode_aarch64_selected_frame_form(
        p,
        Kind::PackedLoad128FramePair {
            slot,
            byte_offset: 0,
        },
        key(Fam::PackedLoad128FramePair),
        &frame_load_ops,
        2048,
        1,
    )
    .unwrap();
    assert!(enc_frame_ldp_far.bytes().len() > 4);

    let frame_store_ops = vs(p, &["q0", "q0", "x9"]);
    let enc_frame_stp = encode_aarch64_selected_frame_form(
        p,
        Kind::PackedStore128FramePair {
            slot,
            byte_offset: 0,
        },
        key(Fam::PackedStore128FramePair),
        &frame_store_ops,
        32,
        1,
    )
    .unwrap();
    assert_eq!(enc_frame_stp.bytes(), &0xad01_03e0_u32.to_le_bytes());

    // udot.4s v0, v1, v2 (variant 0 DotProd, tied dst == acc: single 4-byte instruction 0x6e82_9420)
    let ops_dot_tied = vs(p, &["q1", "q2", "q0", "q0"]);
    let enc_udot_tied = encode_aarch64_selected_form(
        p,
        Kind::PackedUdotAddU8x16ToU32x4Reg,
        key(Fam::PackedUdotAddU8x16ToU32x4Reg),
        &ops_dot_tied,
    )
    .unwrap();
    assert_eq!(enc_udot_tied.bytes(), &0x6e82_9420_u32.to_le_bytes());
    rejects_every_bit_flip(
        p,
        Kind::PackedUdotAddU8x16ToU32x4Reg,
        key(Fam::PackedUdotAddU8x16ToU32x4Reg),
        &ops_dot_tied,
        enc_udot_tied.bytes(),
    );

    // sdot.4s v0, v1, v2 (variant 0 DotProd, tied dst == acc: single 4-byte instruction 0x4e82_9420)
    let enc_sdot_tied = encode_aarch64_selected_form(
        p,
        Kind::PackedSdotAddI8x16ToI32x4Reg,
        key(Fam::PackedSdotAddI8x16ToI32x4Reg),
        &ops_dot_tied,
    )
    .unwrap();
    assert_eq!(enc_sdot_tied.bytes(), &0x4e82_9420_u32.to_le_bytes());
    rejects_every_bit_flip(
        p,
        Kind::PackedSdotAddI8x16ToI32x4Reg,
        key(Fam::PackedSdotAddI8x16ToI32x4Reg),
        &ops_dot_tied,
        enc_sdot_tied.bytes(),
    );

    // Variant 1 (baseline ARMv8.0-A NEON fallback): 6 instructions (24 bytes), aliased dst == a safe.
    for (kind, family) in [
        (
            Kind::PackedUdotAddU8x16ToU32x4Reg,
            Fam::PackedUdotAddU8x16ToU32x4Reg,
        ),
        (
            Kind::PackedSdotAddI8x16ToI32x4Reg,
            Fam::PackedSdotAddI8x16ToI32x4Reg,
        ),
    ] {
        let neon_key = MachineAlternativeKey { family, variant: 1 };
        for reg_names in [
            &["q1", "q2", "q0", "q0"][..],
            &["q1", "q2", "q3", "q1"][..],
            &["q0", "q0", "q0", "q0"][..],
        ] {
            let ops = vs(p, reg_names);
            let enc = encode_aarch64_selected_form(p, kind, neon_key, &ops).unwrap();
            assert_eq!(enc.bytes().len(), 24);
            assert_eq!(
                validate_aarch64_selected_form_encoding(p, kind, neon_key, &ops, enc.bytes())
                    .unwrap(),
                enc
            );
        }
    }

    // Memory-form dot-add across both DotProd (variant 0) and baseline NEON (variant 1).
    let mem_ops = vs(p, &["x0", "x1", "x2", "x3"]);
    for (kind, family) in [
        (
            Kind::PackedUdotAddU8x16ToU32x4,
            Fam::PackedUdotAddU8x16ToU32x4,
        ),
        (
            Kind::PackedSdotAddI8x16ToI32x4,
            Fam::PackedSdotAddI8x16ToI32x4,
        ),
    ] {
        for variant in [0u32, 1u32] {
            let k = MachineAlternativeKey { family, variant };
            let enc = encode_aarch64_selected_form(p, kind, k, &mem_ops).unwrap();
            assert_eq!(
                validate_aarch64_selected_form_encoding(p, kind, k, &mem_ops, enc.bytes()).unwrap(),
                enc
            );
        }
    }
}

#[test]
fn wave_z2_simd_reg_ops_and_half_width_broadcast_encode_exact_neon_words() {
    use selected_instructions::{PackedFloatReduceOp as FR, PackedIntReduceOp as IR};
    let p = phys();

    // 1. Half-width dup.{8b,4h,2s} for PackedBroadcastGpr { half_width: true }.
    let dup_key = key(Fam::PackedBroadcastGpr);
    let dup_ops = vs(p, &["x1", "q2"]);
    for (lane_bytes, expected_word) in [
        (1u8, 0x0e01_0c22_u32), // dup v2.8b, w1
        (2u8, 0x0e02_0c22_u32), // dup v2.4h, w1
        (4u8, 0x0e04_0c22_u32), // dup v2.2s, w1
    ] {
        let kind = Kind::PackedBroadcastGpr {
            lane_bytes,
            half_width: true,
        };
        let enc = encode_aarch64_selected_form(p, kind, dup_key, &dup_ops).unwrap();
        assert_eq!(enc.bytes(), &expected_word.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, dup_key, &dup_ops, enc.bytes())
                .unwrap(),
            enc
        );
    }

    // 2. 1-insn dup.2d for shuffle_u32x4 0x44 (lane 0) and 0xee (lane 1).
    let shuf_key = key(Fam::PackedShuffleU32x4Reg);
    let shuf_ops = vs(p, &["q1", "q2"]);
    for (control, expected_word) in [
        (0x44u8, 0x4e08_0422_u32), // dup v2.2d, v1.d[0]
        (0xeeu8, 0x4e18_0422_u32), // dup v2.2d, v1.d[1]
    ] {
        let kind = Kind::PackedShuffleU32x4Reg { control };
        let enc = encode_aarch64_selected_form(p, kind, shuf_key, &shuf_ops).unwrap();
        assert_eq!(enc.bytes(), &expected_word.to_le_bytes());
        assert_eq!(
            validate_aarch64_selected_form_encoding(p, kind, shuf_key, &shuf_ops, enc.bytes())
                .unwrap(),
            enc
        );
    }

    // 3. Binary & unary AV1/FP NEON ops (1-insn exact words).
    let bin_ops = vs(p, &["q1", "q2", "q0"]);
    for (kind, fam, expected_word) in [
        (
            Kind::PackedCmpGeU16x8Reg,
            Fam::PackedCmpGeU16x8Reg,
            0x6e62_3c20_u32, // cmhs v0.8h, v1.8h, v2.8h
        ),
        (
            Kind::PackedCmpGtU16x8Reg,
            Fam::PackedCmpGtU16x8Reg,
            0x6e62_3420_u32, // cmhi v0.8h, v1.8h, v2.8h
        ),
        (
            Kind::PackedSubHalvingU16x8Reg,
            Fam::PackedSubHalvingU16x8Reg,
            0x6e62_2420_u32, // uhsub v0.8h, v1.8h, v2.8h
        ),
        (
            Kind::PackedShiftLanesI16x8Reg,
            Fam::PackedShiftLanesI16x8Reg,
            0x4e62_4420_u32, // sshl v0.8h, v1.8h, v2.8h
        ),
        (
            Kind::PackedShiftLanesU16x8Reg,
            Fam::PackedShiftLanesU16x8Reg,
            0x6e62_4420_u32, // ushl v0.8h, v1.8h, v2.8h
        ),
    ] {
        let k = key(fam);
        let enc = encode_aarch64_selected_form(p, kind, k, &bin_ops).unwrap();
        assert_eq!(enc.bytes(), &expected_word.to_le_bytes(), "{kind:?}");
        rejects_every_bit_flip(p, kind, k, &bin_ops, enc.bytes());
    }

    let un_ops = vs(p, &["q1", "q0"]);
    for (kind, fam, expected_word) in [
        (
            Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 4 },
            Fam::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
            0x2f0c_8c20_u32, // sqrshrun v0.8b, v1.8h, #4 (immh=1, immm=4 -> imm=12)
        ),
        (
            Kind::PackedAbsF32x4Reg,
            Fam::PackedAbsF32x4Reg,
            0x4ea0_f820_u32, // fabs v0.4s, v1.4s
        ),
        (
            Kind::PackedAbsF64x2Reg,
            Fam::PackedAbsF64x2Reg,
            0x4ee0_f820_u32, // fabs v0.2d, v1.2d
        ),
        (
            Kind::PackedNegF64x2Reg,
            Fam::PackedNegF64x2Reg,
            0x6ee0_f820_u32, // fneg v0.2d, v1.2d
        ),
    ] {
        let k = key(fam);
        let enc = encode_aarch64_selected_form(p, kind, k, &un_ops).unwrap();
        assert_eq!(enc.bytes(), &expected_word.to_le_bytes(), "{kind:?}");
        rejects_every_bit_flip(p, kind, k, &un_ops, enc.bytes());
    }

    // 4. Same-width integer reductions (q1 -> x0) and float reductions (q1 -> q0).
    let int_red_ops = vs(p, &["q1", "x0"]);
    let int_red_key = key(Fam::PackedReduceIntReg);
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
        let kind = Kind::PackedReduceIntReg { op };
        let enc = encode_aarch64_selected_form(p, kind, int_red_key, &int_red_ops).unwrap();
        assert_eq!(enc.bytes().len(), 8, "{op:?}: 2 NEON words (across + umov)");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                kind,
                int_red_key,
                &int_red_ops,
                enc.bytes()
            )
            .unwrap(),
            enc
        );
    }

    let flt_red_ops = vs(p, &["q1", "q0"]);
    let flt_red_key = key(Fam::PackedReduceFloatReg);
    for (op, expected_words) in [
        (FR::SumF32x4, 2usize),
        (FR::MinF32x4, 1),
        (FR::MaxF32x4, 1),
        (FR::SumF64x2, 1),
        (FR::MinF64x2, 1),
        (FR::MaxF64x2, 1),
    ] {
        let kind = Kind::PackedReduceFloatReg { op };
        let enc = encode_aarch64_selected_form(p, kind, flt_red_key, &flt_red_ops).unwrap();
        assert_eq!(enc.bytes().len(), expected_words * 4, "{op:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                kind,
                flt_red_key,
                &flt_red_ops,
                enc.bytes()
            )
            .unwrap(),
            enc
        );
    }
}

#[test]
fn streaming_copy_encodes_non_temporal_pairs() {
    let physical = phys();
    let kind = Kind::StreamingCopy;
    let alternative = key(Fam::StreamingCopy);
    let operands = vs(physical, &["x0", "x1", "x2", "x3", "x4"]);
    let encoded = encode_aarch64_selected_form(physical, kind, alternative, &operands).unwrap();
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
fn packed_neon_scratch_regs_never_clobber_live_v31_inputs() {
    let p = phys();

    // Pair-narrowing ops when `dst == right` and `left` or `right` occupies `q31`/`q30`.
    let pair_cases = [
        (
            Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 12 },
            key(Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg),
            0x0f14_9c00_u32,
            0x4f14_9c00_u32,
        ),
        (
            Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 4 },
            key(Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg),
            0x2f0c_8400_u32,
            0x6f0c_8400_u32,
        ),
        (
            Kind::PackedPackI32x4PairToI16x8SaturatingReg,
            key(Fam::PackedPackI32x4PairToI16x8SaturatingReg),
            0x0e61_4800_u32,
            0x4e61_4800_u32,
        ),
        (
            Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            key(Fam::PackedNarrowPairI16x8ToU8x16SaturatingReg),
            0x2e21_2800_u32,
            0x6e21_2800_u32,
        ),
    ];
    for (kind, alt, lo_base, hi_base) in pair_cases {
        // l=q31, r=q14, d=q14 -> assemble in v31 (read l first, then r), then mov v14, v31.
        let ops = vs(p, &["q31", "q14", "q14"]);
        let enc = encode_aarch64_selected_form(p, kind, alt, &ops).unwrap();
        let words: Vec<u32> = enc
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        assert_eq!(
            words,
            vec![
                lo_base | (31 << 5) | 31,
                hi_base | (14 << 5) | 31,
                0x4ea0_1c00 | (31 << 16) | (31 << 5) | 14,
            ]
        );

        // l=q30, r=q31, d=q31 -> assemble in v30, then mov v31, v30.
        let ops = vs(p, &["q30", "q31", "q31"]);
        let enc = encode_aarch64_selected_form(p, kind, alt, &ops).unwrap();
        let words: Vec<u32> = enc
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        assert_eq!(
            words,
            vec![
                lo_base | (30 << 5) | 30,
                hi_base | (31 << 5) | 30,
                0x4ea0_1c00 | (30 << 16) | (30 << 5) | 31,
            ]
        );

        // l=q31, r=q31, d=q31 -> narrow once + dup.2d v31, v31[0].
        let ops = vs(p, &["q31", "q31", "q31"]);
        let enc = encode_aarch64_selected_form(p, kind, alt, &ops).unwrap();
        let words: Vec<u32> = enc
            .bytes()
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        assert_eq!(
            words,
            vec![lo_base | (31 << 5) | 31, 0x4e08_0400 | (31 << 5) | 31]
        );
    }

    // Byte shift with source in q31 must zero q30 instead of clobbering q31.
    let enc = encode_aarch64_selected_form(
        p,
        Kind::PackedShiftLeftBytesU8x16Reg { count: 4 },
        key(Fam::PackedShiftLeftBytesU8x16Reg),
        &vs(p, &["q31", "q0"]),
    )
    .unwrap();
    let w0 = u32::from_le_bytes(enc.bytes()[0..4].try_into().unwrap());
    assert_eq!(w0, 0x6f00_e400 | 30);

    // Table lookup with inputs in q31/q30 must use q29 as scratch.
    let enc = encode_aarch64_selected_form(
        p,
        Kind::PackedTblU8x16RawReg,
        key(Fam::PackedTblU8x16RawReg),
        &vs(p, &["q31", "q30", "q0"]),
    )
    .unwrap();
    let w0 = u32::from_le_bytes(enc.bytes()[0..4].try_into().unwrap());
    assert_eq!(w0, 0x4f04_e5e0 | 29);

    // FMA with a=q31, b=q30, c=q29, d=q31 must use q28 as scratch.
    let enc = encode_aarch64_selected_form(
        p,
        Kind::PackedFmaF32x4Reg,
        key(Fam::PackedFmaF32x4Reg),
        &vs(p, &["q31", "q30", "q29", "q31"]),
    )
    .unwrap();
    let w0 = u32::from_le_bytes(enc.bytes()[0..4].try_into().unwrap());
    assert_eq!(w0, 0x4ea0_1c00 | (29 << 16) | (29 << 5) | 28);
}

#[test]
fn zero_branches_validate_signed_word_limits_and_every_encoded_bit() {
    let physical = phys();
    let source = v(physical, "x5");
    let form = Aarch64ConditionalBranchForm::CanonicalWordV1;
    for (family, opcode) in [
        (Fam::BranchIfZeroI64, 0xb400_0005),
        (Fam::BranchIfNonZeroI64, 0xb500_0005),
    ] {
        let alternative = key(family);
        let encode = |distance| {
            encode_aarch64_selected_branch_if_zero_form(
                physical,
                alternative,
                family,
                form,
                source,
                distance,
            )
        };
        for (distance, bits) in [(-1_048_576, 0x0080_0000), (1_048_572, 0x007f_ffe0)] {
            let branch = encode(distance).unwrap();
            assert_eq!(branch.bytes(), le(&[opcode | bits]));
            reject_every_bit_flip(branch.bytes(), "zero branch", |bytes| {
                validate_aarch64_selected_branch_if_zero_form(
                    physical,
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
    let physical = phys();
    let key_for = key;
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
        let kind = Kind::AtomicAccess { form };
        let operands = match form.operation {
            AtomicOperation::CompareExchange if form.width == AtomicWidth::Bits128 => {
                vs(physical, &["x1", "x2", "x3", "x4", "x5", "x6", "x7"])
            }
            AtomicOperation::Load | AtomicOperation::Store => vs(physical, &["x1", "x2"]),
            AtomicOperation::CompareExchange => vs(physical, &["x9", "x10", "x11", "x12"]),
            AtomicOperation::CompareExchangeOnce => vs(physical, &["x1", "x2", "x3", "x4", "x5"]),
            AtomicOperation::FetchAdd
            | AtomicOperation::FetchSub
            | AtomicOperation::FetchAnd
            | AtomicOperation::FetchOr
            | AtomicOperation::FetchXor
            | AtomicOperation::Swap => vs(physical, &["x9", "x10", "x11"]),
        };
        let encoded = encode_aarch64_selected_form(
            physical,
            kind,
            key_for(Fam::AtomicAccess(form)),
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

    let atomic_fence =
        encode_aarch64_selected_form(physical, Kind::AtomicFence, key_for(Fam::AtomicFence), &[])
            .expect("AtomicFence must encode");
    assert_eq!(words_of(atomic_fence.bytes()), vec![DMB_SY]);

    for (fence_kind, expected_word) in [
        (MemoryFenceKind::Aarch64Load, DMB_LD),
        (MemoryFenceKind::Aarch64Store, DMB_ST),
        (MemoryFenceKind::Aarch64Full, DMB_SY),
    ] {
        let memory_fence = encode_aarch64_selected_form(
            physical,
            Kind::RegisterAccess {
                operation: RegisterOperation::MemoryFence(fence_kind),
            },
            key_for(Fam::MemoryFence),
            &[],
        )
        .expect("MemoryFence must encode");
        assert_eq!(words_of(memory_fence.bytes()), vec![expected_word]);
    }
}

#[test]
fn compact_ieee_float_predicates_and_compares_execute_exact_semantics() {
    use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

    // Minimal exact A64 instruction simulator for the emitted float predicate/compare subset.
    fn run_a64_float_seq(bytes: &[u8], init_x: &[(u8, u64)], out_reg: u8) -> u64 {
        assert_eq!(bytes.len() % 4, 0);
        let words: Vec<u32> = bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|c| u32::from_le_bytes(*c))
            .collect();
        let mut x = [0u64; 32];
        let mut v = [0u64; 32];
        for &(r, val) in init_x {
            x[r as usize] = val;
        }
        let mut pc: isize = 0;
        let mut steps = 0usize;
        while pc >= 0 && (pc as usize) < words.len() {
            steps += 1;
            assert!(steps <= 64, "loop did not terminate");
            let w = words[pc as usize];
            let rd = (w & 0x1f) as usize;
            let rn = ((w >> 5) & 0x1f) as usize;
            let rm = ((w >> 16) & 0x1f) as usize;
            if (w & 0xffff_fc00) == 0x9e67_0000 {
                // fmov dRd, xRn
                v[rd] = x[rn];
            } else if (w & 0xffff_fc00) == 0x1e27_0000 {
                // fmov sRd, wRn
                v[rd] = u64::from(x[rn] as u32);
            } else if (w & 0xffff_fc00) == 0x9e66_0000 {
                // fmov xRd, dRn
                x[rd] = v[rn];
            } else if (w & 0xffff_fc00) == 0x1e26_0000 {
                // fmov wRd, sRn
                x[rd] = u64::from(v[rn] as u32);
            } else if matches!(w & 0xffa0_fc00, 0x5e20_e400 | 0x7e20_e400 | 0x7ea0_e400) {
                let double = ((w >> 22) & 1) != 0;
                let op = w & 0xffa0_fc00;
                let pred = if double {
                    let a = f64::from_bits(v[rn]);
                    let b = f64::from_bits(v[rm]);
                    match op {
                        0x5e20_e400 => a == b,
                        0x7e20_e400 => a >= b,
                        0x7ea0_e400 => a > b,
                        _ => unreachable!(),
                    }
                } else {
                    let a = f32::from_bits(v[rn] as u32);
                    let b = f32::from_bits(v[rm] as u32);
                    match op {
                        0x5e20_e400 => a == b,
                        0x7e20_e400 => a >= b,
                        0x7ea0_e400 => a > b,
                        _ => unreachable!(),
                    }
                };
                v[rd] = if pred {
                    if double {
                        u64::MAX
                    } else {
                        u64::from(u32::MAX)
                    }
                } else {
                    0
                };
            } else if (w & 0xffc0_0000) == 0xd340_0000 || (w & 0xffc0_0000) == 0x5300_0000 {
                // ubfm (64-bit or 32-bit, immr <= imms bitfield extract)
                let wide = (w >> 31) != 0;
                let immr = (w >> 16) & 0x3f;
                let imms = (w >> 10) & 0x3f;
                assert!(imms >= immr, "unexpected ubfm shift form {w:#010x}");
                let width = imms - immr + 1;
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                let src = if wide { x[rn] } else { u64::from(x[rn] as u32) };
                x[rd] = (src >> immr) & mask;
            } else if (w & 0xffe0_0000) == 0x93c0_0000 || (w & 0xffe0_0000) == 0x1380_0000 {
                // extr (ror when rn == rm)
                let wide = (w >> 31) != 0;
                let shift = (w >> 10) & 0x3f;
                assert_eq!(rn, rm);
                x[rd] = if wide {
                    x[rn].rotate_right(shift)
                } else {
                    u64::from((x[rn] as u32).rotate_right(shift))
                };
            } else if (w & 0x7fc0_0000) == 0x1100_0000 || (w & 0x7fc0_0000) == 0x5100_0000 {
                // add / sub imm12 (unshifted)
                let wide = (w >> 31) != 0;
                let is_sub = ((w >> 30) & 1) != 0;
                let imm = u64::from((w >> 10) & 0xfff);
                x[rd] = if wide {
                    if is_sub {
                        x[rn].wrapping_sub(imm)
                    } else {
                        x[rn].wrapping_add(imm)
                    }
                } else {
                    let a = x[rn] as u32;
                    let b = imm as u32;
                    u64::from(if is_sub {
                        a.wrapping_sub(b)
                    } else {
                        a.wrapping_add(b)
                    })
                };
            } else if (w & 0xff00_0000) == 0xb400_0000 {
                // cbz xRt, off
                let raw = ((w >> 5) & 0x7ffff) as i32;
                let off = ((raw << 13) >> 13) as isize;
                if x[rd] == 0 {
                    pc += off;
                    continue;
                }
            } else if (w & 0xfc00_0000) == 0x1400_0000 {
                // b off
                let raw = (w & 0x03ff_ffff) as i32;
                let off = ((raw << 6) >> 6) as isize;
                pc += off;
                continue;
            } else if (w & 0xff80_0000) == 0xd280_0000 {
                // movz xRd, imm16, lsl #hw*16
                let hw = ((w >> 21) & 3) * 16;
                let imm = u64::from((w >> 5) & 0xffff);
                x[rd] = imm << hw;
            } else {
                panic!("unsupported A64 word in float test simulator: {w:#010x}");
            }
            pc += 1;
        }
        assert_eq!(pc as usize, words.len(), "branched past end of sequence");
        x[out_reg as usize]
    }

    let p = phys();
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

    for (op, expected_bytes) in [
        (IeeeFloatArithmeticOperation::IsNan, 16usize),
        (IeeeFloatArithmeticOperation::IsFinite, 16),
        (IeeeFloatArithmeticOperation::IsNormal, 20),
        (IeeeFloatArithmeticOperation::IsInfinite, 28),
        (IeeeFloatArithmeticOperation::IsSubnormal, 28),
    ] {
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let form = IeeeFloatArithmeticForm {
                operation: op,
                format,
            };
            for reg_pair in [&["x1", "x2"][..], &["x0", "x0"][..]] {
                let ops = vs(p, reg_pair);
                let encoded = encode_aarch64_selected_form(
                    p,
                    Kind::NearestIeeeFloatArithmetic { form },
                    key(Fam::NearestIeeeFloatArithmetic(form)),
                    &ops,
                )
                .unwrap();
                assert_eq!(encoded.bytes().len(), expected_bytes, "{form:?}");
                let (src_r, dst_r) = if reg_pair[0] == "x0" { (0, 0) } else { (1, 2) };
                if format == IeeeFloatFormat::Binary64 {
                    for &val in f64_samples {
                        let expected = match op {
                            IeeeFloatArithmeticOperation::IsNan => val.is_nan(),
                            IeeeFloatArithmeticOperation::IsFinite => val.is_finite(),
                            IeeeFloatArithmeticOperation::IsNormal => val.is_normal(),
                            IeeeFloatArithmeticOperation::IsInfinite => val.is_infinite(),
                            IeeeFloatArithmeticOperation::IsSubnormal => val.is_subnormal(),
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
                        let got =
                            run_a64_float_seq(encoded.bytes(), &[(src_r, val.to_bits())], dst_r);
                        assert_eq!(
                            got,
                            u64::from(expected),
                            "{form:?} on {val:?} ({reg_pair:?})"
                        );
                    }
                } else {
                    for &val in f32_samples {
                        let expected = match op {
                            IeeeFloatArithmeticOperation::IsNan => val.is_nan(),
                            IeeeFloatArithmeticOperation::IsFinite => val.is_finite(),
                            IeeeFloatArithmeticOperation::IsNormal => val.is_normal(),
                            IeeeFloatArithmeticOperation::IsInfinite => val.is_infinite(),
                            IeeeFloatArithmeticOperation::IsSubnormal => val.is_subnormal(),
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
                        let dirty = 0xdead_beef_0000_0000u64 | u64::from(val.to_bits());
                        let got = run_a64_float_seq(encoded.bytes(), &[(src_r, dirty)], dst_r);
                        assert_eq!(
                            got,
                            u64::from(expected),
                            "{form:?} on {val:?} ({reg_pair:?})"
                        );
                    }
                }
            }
        }
    }

    for rel in [
        Rel::Equal,
        Rel::NotEqual,
        Rel::Less,
        Rel::LessOrEqual,
        Rel::Greater,
        Rel::GreaterOrEqual,
    ] {
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let form = IeeeFloatArithmeticForm {
                operation: IeeeFloatArithmeticOperation::Compare(rel),
                format,
            };
            let ops = vs(p, &["x1", "x2", "x0"]);
            let encoded = encode_aarch64_selected_form(
                p,
                Kind::NearestIeeeFloatArithmetic { form },
                key(Fam::NearestIeeeFloatArithmetic(form)),
                &ops,
            )
            .unwrap();
            assert_eq!(encoded.bytes().len(), 20, "{form:?}");
            if format == IeeeFloatFormat::Binary64 {
                for &a in &[0.0, -0.0, -1.0, 1.0, f64::INFINITY, f64::NAN] {
                    for &b in &[0.0, -0.0, -1.0, 1.0, f64::INFINITY, f64::NAN] {
                        let expected = match rel {
                            Rel::Equal => a == b,
                            Rel::NotEqual => a != b,
                            Rel::Less => a < b,
                            Rel::LessOrEqual => a <= b,
                            Rel::Greater => a > b,
                            Rel::GreaterOrEqual => a >= b,
                        };
                        let got = run_a64_float_seq(
                            encoded.bytes(),
                            &[(1, a.to_bits()), (2, b.to_bits())],
                            0,
                        );
                        assert_eq!(got, u64::from(expected), "{form:?} on ({a:?}, {b:?})");
                    }
                }
            } else {
                for &a in &[0.0f32, -0.0, -1.0, 1.0, f32::INFINITY, f32::NAN] {
                    for &b in &[0.0f32, -0.0, -1.0, 1.0, f32::INFINITY, f32::NAN] {
                        let expected = match rel {
                            Rel::Equal => a == b,
                            Rel::NotEqual => a != b,
                            Rel::Less => a < b,
                            Rel::LessOrEqual => a <= b,
                            Rel::Greater => a > b,
                            Rel::GreaterOrEqual => a >= b,
                        };
                        let got = run_a64_float_seq(
                            encoded.bytes(),
                            &[
                                (1, 0xaaaa_0000_0000_0000 | u64::from(a.to_bits())),
                                (2, 0x5555_0000_0000_0000 | u64::from(b.to_bits())),
                            ],
                            0,
                        );
                        assert_eq!(got, u64::from(expected), "{form:?} on ({a:?}, {b:?})");
                    }
                }
            }
        }
    }
}

#[test]
fn count_ones_u64_and_u32_encode_exact_neon_words_and_reject_bad_operands() {
    let p = crate::validated_aarch64_physical_register_model();
    let key = |family| MachineAlternativeKey { family, variant: 0 };

    // CountOnesU64 x1 -> x2:
    //   fmov d31, x1 (0x9e67_003f)
    //   cnt v31.8b, v31.8b (0x0e20_5bff)
    //   addv b31, v31.8b (0x0e31_bbff)
    //   umov w2, v31.b[0] (0x0e01_3fe2)
    let ops = vs(p, &["x1", "x2"]);
    let enc64 =
        encode_aarch64_selected_form(p, Kind::CountOnesU64, key(Fam::CountOnesU64), &ops).unwrap();
    let expected64: Vec<u8> = [0x9e67_003f_u32, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(enc64.bytes(), expected64.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::CountOnesU64,
            key(Fam::CountOnesU64),
            &ops,
            enc64.bytes()
        )
        .unwrap(),
        enc64
    );

    // CountOnesU32 x1 -> x2: fmov s31, w1 (0x1e27_003f) + cnt + addv + umov
    let enc32 =
        encode_aarch64_selected_form(p, Kind::CountOnesU32, key(Fam::CountOnesU32), &ops).unwrap();
    let expected32: Vec<u8> = [0x1e27_003f_u32, 0x0e20_5bff, 0x0e31_bbff, 0x0e01_3fe2]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(enc32.bytes(), expected32.as_slice());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::CountOnesU32,
            key(Fam::CountOnesU32),
            &ops,
            enc32.bytes()
        )
        .unwrap(),
        enc32
    );

    // Reject wrong register bank (vector operand instead of GPR)
    let bad = vs(p, &["q0", "x2"]);
    assert!(
        encode_aarch64_selected_form(p, Kind::CountOnesU64, key(Fam::CountOnesU64), &bad).is_err()
    );
}

#[test]
fn packed_clmul_step_and_xor_avoid_clobbering_live_operands() {
    let physical = phys();
    let step_key = key(Fam::PackedClmulStepU64x2Reg);
    let xor_key = key(Fam::PackedClmulXorU64x2Reg);

    // Step with left == q16 (which previously collided with scratch 16 + (16 & 7) == 16):
    // pmull must write a scratch distinct from q16, q0, q1 so pmull2 reads intact q16.
    let step_ops = vs(physical, &["q16", "q0", "q1"]);
    let step_encoded =
        encode_aarch64_selected_form(physical, Kind::PackedClmulStepU64x2Reg, step_key, &step_ops)
            .unwrap();
    assert_eq!(step_encoded.bytes().len(), 12);
    let step_word0 = u32::from_le_bytes(step_encoded.bytes()[0..4].try_into().unwrap());
    let step_word1 = u32::from_le_bytes(step_encoded.bytes()[4..8].try_into().unwrap());
    let step_word2 = u32::from_le_bytes(step_encoded.bytes()[8..12].try_into().unwrap());
    let scratch = (step_word0 & 31) as u8;
    assert!((16..24).contains(&scratch));
    assert_ne!(scratch, 16);
    assert_ne!(scratch, 0);
    assert_ne!(scratch, 1);
    assert_eq!(step_word1 & 31, 1);
    assert_eq!((step_word2 >> 16) & 31, u32::from(scratch));
    validate_aarch64_selected_form_encoding(
        physical,
        Kind::PackedClmulStepU64x2Reg,
        step_key,
        &step_ops,
        step_encoded.bytes(),
    )
    .unwrap();

    // Xor with left == q16 and dst == xor == q17:
    // pmull and pmull2 must both write distinct scratches outside {q16, q0, q17},
    // leaving q17 intact for eor3.
    let xor_ops = vs(physical, &["q16", "q0", "q17", "q17"]);
    let xor_encoded =
        encode_aarch64_selected_form(physical, Kind::PackedClmulXorU64x2Reg, xor_key, &xor_ops)
            .unwrap();
    assert_eq!(xor_encoded.bytes().len(), 12);
    let xor_word0 = u32::from_le_bytes(xor_encoded.bytes()[0..4].try_into().unwrap());
    let xor_word1 = u32::from_le_bytes(xor_encoded.bytes()[4..8].try_into().unwrap());
    let xor_word2 = u32::from_le_bytes(xor_encoded.bytes()[8..12].try_into().unwrap());
    let low_scratch = (xor_word0 & 31) as u8;
    let high_scratch = (xor_word1 & 31) as u8;
    assert!((16..24).contains(&low_scratch));
    assert!((16..24).contains(&high_scratch));
    assert_ne!(low_scratch, high_scratch);
    for operand in [16_u8, 0, 17] {
        assert_ne!(low_scratch, operand);
        assert_ne!(high_scratch, operand);
    }
    // eor3 Vd.16B, Vn.16B, Vm.16B, Va.16B -> Rd=17, Rn=high_scratch, Rm=low_scratch, Ra=17
    assert_eq!(xor_word2 & 31, 17);
    assert_eq!((xor_word2 >> 5) & 31, u32::from(high_scratch));
    assert_eq!((xor_word2 >> 10) & 31, 17);
    assert_eq!((xor_word2 >> 16) & 31, u32::from(low_scratch));
    validate_aarch64_selected_form_encoding(
        physical,
        Kind::PackedClmulXorU64x2Reg,
        xor_key,
        &xor_ops,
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
        let rd = (word & 31) as u8;
        let rn = ((word >> 5) & 31) as u8;
        let rm = ((word >> 16) & 31) as u8;
        let ra = ((word >> 10) & 31) as u8;

        // `mov.16b vd, vn` encoded as `orr vd.16b, vn.16b, vn.16b`
        if (word & 0xffff_fc00) == 0x4ea0_1c00 && rn == rm {
            return (vec![rn], rd, true);
        }
        // `movi` immediate (no vector source registers)
        if (word & 0x9ff8_fc00) == 0x0f00_e400 || (word & 0xffff_ffe0) == 0x4f04_e5e0 {
            return (vec![], rd, false);
        }
        // `eor3.16b vd, vn, vm, va`
        if (word & 0xff00_8000) == 0xce00_0000 {
            return (vec![rn, rm, ra], rd, false);
        }
        // 2-register `tbl.16b vd, {vn, vn+1}, vm`
        if (word & 0xffe0_fc00) == 0x4e00_2000 {
            return (vec![rn, (rn + 1) & 31, rm], rd, false);
        }
        // 1-register `tbl.16b vd, {vn}, vm`
        if (word & 0xffe0_fc00) == 0x4e00_0000 {
            return (vec![rn, rm], rd, false);
        }
        // Accumulating ops that read `rd` in addition to `rn` and `rm`:
        // mla/mls/fmla/udot/sdot/smlal/smlal2/umlal/umlal2
        let base_rrr = word & 0xffe0_fc00;
        if matches!(
            base_rrr,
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
            return (vec![rn, rm, rd], rd, false);
        }
        // High-half narrowing instructions read the low 64 bits of `rd` + `rn`
        let base_rr = word & 0xffff_fc00;
        let base_shift = word & 0xff80_fc00;
        if matches!(base_rr, 0x4e61_4800 | 0x4e21_4800)
            || matches!(base_shift, 0x4f00_9c00 | 0x4f00_8400)
        {
            return (vec![rn, rd], rd, false);
        }
        // 1-source NEON ops (`uxtl`/`sxtl`/`uxtl2`/`sxtl2`/`addlp`/`dup`/low narrow)
        if matches!(
            base_rr,
            0x2f08_a400
                | 0x0f08_a400
                | 0x6f08_a400
                | 0x4f08_a400
                | 0x4e60_2800
                | 0x6e60_2800
                | 0x4e08_0400
                | 0x0e61_4800
                | 0x0e21_4800
        ) || matches!(base_shift, 0x0f00_9c00 | 0x0f00_8400)
        {
            return (vec![rn], rd, false);
        }
        // `ext.16b vd, vn, vm, #imm`
        if (word & 0xffe0_8400) == 0x6e00_0000 {
            return (vec![rn, rm], rd, false);
        }
        // Default 2-source NEON RRR (`pmull`, `pmull2`, `eor`, `and`, `add`, `mul`, `smull`, `umull`, `uzp`, `addp`, `sqadd`)
        (vec![rn, rm], rd, false)
    }

    fn verify_no_input_clobber(
        physical: &ValidatedPhysicalRegisterModel,
        kind: Kind,
        alternative: MachineAlternativeKey,
        input_regs: &[u8],
        destination_reg: u8,
        declared_scratch_start: u8,
        declared_scratch_count: u8,
    ) {
        let mut operand_names: Vec<String> = input_regs.iter().map(|r| format!("q{r}")).collect();
        operand_names.push(format!("q{destination_reg}"));
        let operand_refs: Vec<&str> = operand_names.iter().map(String::as_str).collect();
        let operand_views = vs(physical, &operand_refs);
        let encoded = encode_aarch64_selected_form(physical, kind, alternative, &operand_views)
            .unwrap_or_else(|error| {
                panic!(
                    "failed to encode {kind:?} (variant {}) with inputs={input_regs:?} dst={destination_reg}: {error:?}",
                    alternative.variant
                )
            });
        validate_aarch64_selected_form_encoding(
            physical,
            kind,
            alternative,
            &operand_views,
            encoded.bytes(),
        )
        .unwrap();

        let mut provenance = [RegisterProvenance::Unassigned; 32];
        for (input_index, &register) in input_regs.iter().enumerate() {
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
        let expected_inputs_mask = (1_u8 << input_regs.len()) - 1;
        let scratch_end = declared_scratch_start + declared_scratch_count;

        for (word_index, chunk) in encoded.bytes().as_chunks::<4>().0.iter().enumerate() {
            let word = u32::from_le_bytes(*chunk);
            let (reads, write_reg, is_move) = decode_neon_word_reads_and_write(word);
            let mut moved_value = RegisterProvenance::Computed;
            for read_reg in reads {
                match provenance[usize::from(read_reg)] {
                    RegisterProvenance::Unassigned => {
                        panic!(
                            "{kind:?} (inputs={input_regs:?} dst={destination_reg}) word {word_index} (0x{word:08x}) reads unassigned v{read_reg}"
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
            let in_scratch = write_reg >= declared_scratch_start && write_reg < scratch_end;
            assert!(
                write_reg == destination_reg || in_scratch,
                "{kind:?} (inputs={input_regs:?} dst={destination_reg}) word {word_index} (0x{word:08x}) writes undeclared v{write_reg}"
            );
            provenance[usize::from(write_reg)] = if is_move {
                moved_value
            } else {
                RegisterProvenance::Computed
            };
        }
        assert_eq!(
            inputs_seen_mask, expected_inputs_mask,
            "{kind:?} (inputs={input_regs:?} dst={destination_reg}) clobbered an input before reading it (seen=0b{inputs_seen_mask:b}, expected=0b{expected_inputs_mask:b})"
        );
    }

    let physical = phys();
    let clmul_pool = [0_u8, 16, 17, 18, 23];
    for &left in &clmul_pool {
        for &right in &clmul_pool {
            for &dst in &clmul_pool {
                verify_no_input_clobber(
                    physical,
                    Kind::PackedClmulStepU64x2Reg,
                    key(Fam::PackedClmulStepU64x2Reg),
                    &[left, right],
                    dst,
                    16,
                    8,
                );
            }
        }
    }
    let clmul_xor_pool = [0_u8, 16, 17, 23];
    for &left in &clmul_xor_pool {
        for &right in &clmul_xor_pool {
            for &xor in &clmul_xor_pool {
                for &dst in &clmul_xor_pool {
                    verify_no_input_clobber(
                        physical,
                        Kind::PackedClmulXorU64x2Reg,
                        key(Fam::PackedClmulXorU64x2Reg),
                        &[left, right, xor],
                        dst,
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
            for &dst in &high_scratch_pool {
                for (kind, family, scratch_start, scratch_count) in [
                    (
                        Kind::PackedTblU8x16RawReg,
                        Fam::PackedTblU8x16RawReg,
                        29_u8,
                        3_u8,
                    ),
                    (
                        Kind::PackedMulHighI16x8Reg,
                        Fam::PackedMulHighI16x8Reg,
                        28,
                        4,
                    ),
                    (
                        Kind::PackedMulAddWordsToI32x4Reg,
                        Fam::PackedMulAddWordsToI32x4Reg,
                        28,
                        4,
                    ),
                    (
                        Kind::PackedMulAddBytesU8I8SatToI16x8Reg,
                        Fam::PackedMulAddBytesU8I8SatToI16x8Reg,
                        28,
                        4,
                    ),
                    (
                        Kind::PackedPackI32x4PairToI16x8SaturatingReg,
                        Fam::PackedPackI32x4PairToI16x8SaturatingReg,
                        30,
                        2,
                    ),
                    (
                        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 16 },
                        Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                        30,
                        2,
                    ),
                ] {
                    verify_no_input_clobber(
                        physical,
                        kind,
                        key(family),
                        &[left, right],
                        dst,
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
                for &dst in &ternary_pool {
                    verify_no_input_clobber(
                        physical,
                        Kind::PackedMulAddI32x4Reg,
                        key(Fam::PackedMulAddI32x4Reg),
                        &[first, second, third],
                        dst,
                        28,
                        4,
                    );
                    verify_no_input_clobber(
                        physical,
                        Kind::PackedUdotAddU8x16ToU32x4Reg,
                        MachineAlternativeKey {
                            family: Fam::PackedUdotAddU8x16ToU32x4Reg,
                            variant: 1,
                        },
                        &[first, second, third],
                        dst,
                        27,
                        5,
                    );
                    verify_no_input_clobber(
                        physical,
                        Kind::PackedTableLookup2U8x16Reg,
                        key(Fam::PackedTableLookup2U8x16Reg),
                        &[first, second, third],
                        dst,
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
    let p = phys();
    // Words cross-checked against the system assembler (`clang -arch arm64`).
    for (lane_bytes, lane_index, sign_extend, names, word) in [
        (2_u8, 3_u8, false, &["q0", "x1"][..], 0x0e0e_3c01_u32), // umov w1, v0.h[3]
        (1, 15, true, &["q5", "x2"], 0x4e1f_2ca2),               // smov x2, v5.b[15]
        (8, 1, false, &["q7", "x3"], 0x4e18_3ce3),               // umov x3, v7.d[1]
        (4, 2, true, &["q1", "x4"], 0x4e14_2c24),                // smov x4, v1.s[2]
        (4, 3, false, &["q2", "x5"], 0x0e1c_3c45),               // umov w5, v2.s[3]
        (1, 0, false, &["q9", "x6"], 0x0e01_3d26),               // umov w6, v9.b[0]
        (2, 7, true, &["q3", "x7"], 0x4e1e_2c67),                // smov x7, v3.h[7]
    ] {
        let kind = Kind::PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend,
        };
        let ops = vs(p, names);
        let expected = word.to_le_bytes();
        let encoded =
            encode_aarch64_selected_form(p, kind, key(Fam::PackedLaneToGpr), &ops).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                p,
                kind,
                key(Fam::PackedLaneToGpr),
                &ops,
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
                    p,
                    kind,
                    key(Fam::PackedLaneToGpr),
                    &ops,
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
                p,
                Kind::PackedLaneToGpr {
                    lane_bytes,
                    lane_index,
                    sign_extend,
                },
                key(Fam::PackedLaneToGpr),
                &vs(p, &["q0", "x1"]),
            ),
            Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch),
            "lane_bytes={lane_bytes} lane_index={lane_index} sign_extend={sign_extend}"
        );
    }
    let valid = Kind::PackedLaneToGpr {
        lane_bytes: 2,
        lane_index: 1,
        sign_extend: false,
    };
    assert_eq!(
        encode_aarch64_selected_form(p, valid, key(Fam::PackedLaneToGpr), &vs(p, &["x0", "q1"])),
        Err(Aarch64SelectedFormEncodingError::EncodedFormMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, valid, key(Fam::PackedLaneToGpr), &vs(p, &["q0"])),
        Err(Aarch64SelectedFormEncodingError::OperandCountMismatch)
    );
    assert_eq!(
        encode_aarch64_selected_form(p, valid, key(Fam::PackedToGpr64), &vs(p, &["q0", "x1"])),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
}

#[test]
fn packed_mul_sub_i32x4_encodes_mls_4s() {
    let p = phys();
    // mls.4s v2, v0, v1 (d == c: single 4-byte instruction, assembler word 0x6ea1_9402)
    let tied = vs(p, &["q0", "q1", "q2", "q2"]);
    let encoded = encode_aarch64_selected_form(
        p,
        Kind::PackedMulSubI32x4Reg,
        key(Fam::PackedMulSubI32x4Reg),
        &tied,
    )
    .unwrap();
    assert_eq!(encoded.bytes(), 0x6ea1_9402_u32.to_le_bytes());
    assert_eq!(
        validate_aarch64_selected_form_encoding(
            p,
            Kind::PackedMulSubI32x4Reg,
            key(Fam::PackedMulSubI32x4Reg),
            &tied,
            encoded.bytes(),
        )
        .unwrap(),
        encoded
    );
    // The multiply-add family key must not validate the multiply-subtract form.
    assert_eq!(
        encode_aarch64_selected_form(
            p,
            Kind::PackedMulSubI32x4Reg,
            key(Fam::PackedMulAddI32x4Reg),
            &tied,
        ),
        Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
    );
    // d == a: mov v31, vc; mls v31, va, vb; mov vd, v31 (12 bytes).
    let aliased = vs(p, &["q0", "q1", "q2", "q0"]);
    let encoded_alias = encode_aarch64_selected_form(
        p,
        Kind::PackedMulSubI32x4Reg,
        key(Fam::PackedMulSubI32x4Reg),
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
    let physical = phys();
    // Reference words assembled with `clang -arch arm64` for `(v1, v2) -> v3`
    // and `(v1, v2, v3) -> v3`.
    for (kind, family, word) in [
        (
            Kind::PackedWidenMulI32x2ToI64x2Reg,
            Fam::PackedWidenMulI32x2ToI64x2Reg,
            0x0ea2_c023_u32,
        ),
        (
            Kind::PackedWidenMulHighI32x4ToI64x2Reg,
            Fam::PackedWidenMulHighI32x4ToI64x2Reg,
            0x4ea2_c023_u32,
        ),
        (
            Kind::PackedWidenMulU32x2ToU64x2Reg,
            Fam::PackedWidenMulU32x2ToU64x2Reg,
            0x2ea2_c023_u32,
        ),
        (
            Kind::PackedWidenMulHighU32x4ToU64x2Reg,
            Fam::PackedWidenMulHighU32x4ToU64x2Reg,
            0x6ea2_c023_u32,
        ),
    ] {
        let operands = vs(physical, &["q1", "q2", "q3"]);
        let expected = word.to_le_bytes();
        let encoded = encode_aarch64_selected_form(physical, kind, key(family), &operands).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                physical,
                kind,
                key(family),
                &operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        reject_every_bit_flip(&expected, "widen_mul_2d", |mutated| {
            validate_aarch64_selected_form_encoding(physical, kind, key(family), &operands, mutated)
                .is_err()
        });
        assert_eq!(
            encode_aarch64_selected_form(
                physical,
                kind,
                key(Fam::PackedWidenMulI16x4ToI32x4Reg),
                &operands,
            ),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }

    for (kind, family, word) in [
        (
            Kind::PackedWidenMulAddI32x2ToI64x2Reg,
            Fam::PackedWidenMulAddI32x2ToI64x2Reg,
            0x0ea2_8023_u32,
        ),
        (
            Kind::PackedWidenMulAddHighI32x4ToI64x2Reg,
            Fam::PackedWidenMulAddHighI32x4ToI64x2Reg,
            0x4ea2_8023_u32,
        ),
        (
            Kind::PackedWidenMulAddU32x2ToU64x2Reg,
            Fam::PackedWidenMulAddU32x2ToU64x2Reg,
            0x2ea2_8023_u32,
        ),
        (
            Kind::PackedWidenMulAddHighU32x4ToU64x2Reg,
            Fam::PackedWidenMulAddHighU32x4ToU64x2Reg,
            0x6ea2_8023_u32,
        ),
    ] {
        let tied_operands = vs(physical, &["q1", "q2", "q3", "q3"]);
        let expected = word.to_le_bytes();
        let encoded =
            encode_aarch64_selected_form(physical, kind, key(family), &tied_operands).unwrap();
        assert_eq!(encoded.bytes(), expected.as_slice(), "{kind:?}");
        assert_eq!(
            validate_aarch64_selected_form_encoding(
                physical,
                kind,
                key(family),
                &tied_operands,
                &expected,
            )
            .unwrap(),
            encoded
        );
        reject_every_bit_flip(&expected, "widen_mul_add_2d", |mutated| {
            validate_aarch64_selected_form_encoding(
                physical,
                kind,
                key(family),
                &tied_operands,
                mutated,
            )
            .is_err()
        });
        assert_eq!(
            encode_aarch64_selected_form(
                physical,
                kind,
                key(Fam::PackedWidenMulAddI16x4ToI32x4Reg),
                &tied_operands,
            ),
            Err(Aarch64SelectedFormEncodingError::AlternativeMismatch)
        );
    }

    // Untied `smlal.2d`: mov v4, v3; smlal.2d v4, v1, v2 (8 bytes).
    let untied = vs(physical, &["q1", "q2", "q3", "q4"]);
    let encoded_untied = encode_aarch64_selected_form(
        physical,
        Kind::PackedWidenMulAddI32x2ToI64x2Reg,
        key(Fam::PackedWidenMulAddI32x2ToI64x2Reg),
        &untied,
    )
    .unwrap();
    let expected_untied: Vec<u8> = [0x4ea3_1c64_u32, 0x0ea2_8024_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_untied.bytes(), expected_untied.as_slice());

    // Aliased `smlal.2d` (`d == a`): mov v31, v3; smlal.2d v31, v1, v2; mov v1, v31 (12 bytes).
    let aliased = vs(physical, &["q1", "q2", "q3", "q1"]);
    let encoded_alias = encode_aarch64_selected_form(
        physical,
        Kind::PackedWidenMulAddI32x2ToI64x2Reg,
        key(Fam::PackedWidenMulAddI32x2ToI64x2Reg),
        &aliased,
    )
    .unwrap();
    let expected_alias: Vec<u8> = [0x4ea3_1c7f_u32, 0x0ea2_803f_u32, 0x4ebf_1fe1_u32]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    assert_eq!(encoded_alias.bytes(), expected_alias.as_slice());
}

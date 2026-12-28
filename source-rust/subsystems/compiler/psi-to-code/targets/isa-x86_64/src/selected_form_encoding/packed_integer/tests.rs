// Verifies golden x86-64 machine-code bytes, exact validation, bit-flip and
// truncation fragility, clobber footprints, and alias/range rejections for
// packed SIMD selected forms.

use super::*;
use crate::selected_form_encoding::{
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError, assert_byte_fragility,
    assert_every_bit_flip_rejected, encode_x86_64_selected_form,
    validate_x86_64_selected_form_encoding,
};

fn physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    crate::validated_x86_64_physical_register_model()
}

fn register_view_ids(register_names: &[&str]) -> Vec<RegisterViewId> {
    let register_model = physical_register_model();
    register_names
        .iter()
        .map(|name| register_model.model().view_named(name).unwrap().id)
        .collect()
}

#[derive(Clone, Copy)]
struct PackedForm(Kind, Family);

macro_rules! packed_form {
    ($kind:ident $({ $($fields:tt)* })?) => {
        PackedForm(Kind::$kind $({ $($fields)* })?, Family::$kind)
    };
}

impl PackedForm {
    fn key(self) -> MachineAlternativeKey {
        MachineAlternativeKey {
            family: self.1,
            variant: 0,
        }
    }

    fn encode(
        self,
        register_names: &[&str],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        encode_x86_64_selected_form(
            physical_register_model(),
            self.0,
            self.key(),
            &register_view_ids(register_names),
        )
    }

    fn validate(
        self,
        register_names: &[&str],
        bytes: &[u8],
    ) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
        validate_x86_64_selected_form_encoding(
            physical_register_model(),
            self.0,
            self.key(),
            &register_view_ids(register_names),
            bytes,
        )
    }

    #[track_caller]
    fn check_roundtrip(self, register_names: &[&str]) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.encode(register_names).unwrap();
        assert_eq!(
            self.validate(register_names, encoded.bytes()).unwrap(),
            encoded
        );
        encoded
    }

    #[track_caller]
    fn check_bytes(
        self,
        register_names: &[&str],
        expected_bytes: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_roundtrip(register_names);
        assert_eq!(
            encoded.bytes(),
            expected_bytes,
            "{:?} {register_names:?}",
            self.0
        );
        encoded
    }

    #[track_caller]
    fn check_bits(
        self,
        register_names: &[&str],
        expected_bytes: &[u8],
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = self.check_bytes(register_names, expected_bytes);
        let register_model = physical_register_model();
        let operands = register_view_ids(register_names);
        let key = self.key();
        assert_every_bit_flip_rejected(expected_bytes, |mutated| {
            validate_x86_64_selected_form_encoding(register_model, self.0, key, &operands, mutated)
                .is_err()
        });
        encoded
    }

    #[track_caller]
    fn check_fragile(
        self,
        register_names: &[&str],
        expected_bytes: Option<&[u8]>,
    ) -> ValidatedX86_64SelectedFormEncoding {
        let encoded = match expected_bytes {
            Some(expected) => self.check_bytes(register_names, expected),
            None => self.check_roundtrip(register_names),
        };
        let register_model = physical_register_model();
        let operands = register_view_ids(register_names);
        let key = self.key();
        let is_rejected = |mutated: &[u8]| {
            validate_x86_64_selected_form_encoding(register_model, self.0, key, &operands, mutated)
                .is_err()
        };
        assert_every_bit_flip_rejected(encoded.bytes(), is_rejected);
        assert_byte_fragility(encoded.bytes(), is_rejected);
        encoded
    }
}

// Keep the expected bytes independent of the encoder. A VEX form can
// share the semantic family of its non-VEX counterpart.
macro_rules! golden_bytes {
    (@family $kind:ident) => { Family::$kind };
    (@family $kind:ident as $family:ident) => { Family::$family };
    ($( $kind:ident $({ $($fields:tt)* })? $(as $family:ident)?
        [$($register:literal),*] => $bytes:expr; )+) => {
        &[$((
            PackedForm(
                Kind::$kind $({ $($fields)* })?,
                golden_bytes!(@family $kind $(as $family)?),
            ),
            &[$($register),*][..],
            &($bytes)[..],
        ),)+]
    };
}

macro_rules! wrapped_bytes {
    ($( $kind:ident $({ $($fields:tt)* })? => $bytes:expr; )+) => {
        &[$((packed_form!($kind $({ $($fields)* })?), &($bytes)[..]),)+]
    };
}

macro_rules! packed_cases {
    ($( $kind:ident $({ $($fields:tt)* })? => [$($register:literal),*]; )+) => {
        &[$((packed_form!($kind $({ $($fields)* })?), &[$($register),*][..]),)+]
    };
}

macro_rules! effect_cases {
    ($( $kind:ident $({ $($fields:tt)* })? , $key:ident => [$($register:literal),*]; )+) => {
        &[$((packed_form!($kind $({ $($fields)* })?), $key, &[$($register),*][..]),)+]
    };
}

#[test]
fn zmm_half_views_and_extrema_select_single_instructions() {
    use selected_instructions::instructions::IntegerBinary512 as Binary;
    for &(form, register_names, expected) in golden_bytes! {
        PackedMaterializeZero512 ["zmm16"] => [0x62, 0xa1, 0x7d, 0x40, 0xef, 0xc0];
        Vpternlogd128 { imm8: 0xca } ["xmm2", "xmm3", "xmm1", "xmm1"] => [0x62, 0xf3, 0x6d, 8, 0x25, 0xcb, 0xca];
        Vpternlogd256 { imm8: 0x96 } ["ymm17", "ymm31", "ymm16", "ymm16"] => [0x62, 0x83, 0x75, 0x20, 0x25, 0xc7, 0x96];
        Vpternlogd512 { imm8: 0x78 } ["zmm20", "zmm9", "zmm31", "zmm31"] => [0x62, 0x43, 0x5d, 0x40, 0x25, 0xf9, 0x78];
        PackedInsertHigh256Of512Reg ["ymm2", "ymm3", "zmm16"] => [0x62, 0xe3, 0xed, 0x48, 0x3a, 0xc3, 1];
        PackedExtract256Of512Reg { high: false, linear_pack: false } ["zmm2", "ymm2"] => [];
        PackedExtract256Of512Reg { high: true, linear_pack: false } ["zmm16", "ymm1"] => [0x62, 0xe3, 0xfd, 0x48, 0x3b, 0xc1, 1];
        PackedIntegerBinary512 { operation: Binary::MinUnsignedByte } ["zmm16", "zmm17", "zmm16"] => [0x62, 0xa1, 0x7d, 0x40, 0xda, 0xc1];
        PackedIntegerBinary512 { operation: Binary::MaxUnsignedByte } ["zmm16", "zmm17", "zmm16"] => [0x62, 0xa1, 0x7d, 0x40, 0xde, 0xc1];
        PackedIntegerBinary512 { operation: Binary::CmpEqByte } ["zmm16", "zmm17", "zmm18"] => [0x62, 0xb1, 0x7d, 0x40, 0x74, 0xc9, 0x62, 0xe2, 0x7e, 0x48, 0x28, 0xd1];
        PackedIntegerBinary512 { operation: Binary::CmpGtSignedByte } ["zmm16", "zmm17", "zmm18"] => [0x62, 0xb1, 0x7d, 0x40, 0x64, 0xc9, 0x62, 0xe2, 0x7e, 0x48, 0x28, 0xd1];
        PackedIntegerBinary512 { operation: Binary::CmpEqWord } ["zmm16", "zmm17", "zmm18"] => [0x62, 0xb1, 0x7d, 0x40, 0x75, 0xc9, 0x62, 0xe2, 0xfe, 0x48, 0x28, 0xd1];
        PackedIntegerBinary512 { operation: Binary::CmpGtSignedWord } ["zmm16", "zmm17", "zmm18"] => [0x62, 0xb1, 0x7d, 0x40, 0x65, 0xc9, 0x62, 0xe2, 0xfe, 0x48, 0x28, 0xd1];
        PackedIntegerBinary512 { operation: Binary::CmpEqDword } ["zmm24", "zmm31", "zmm25"] => [0x62, 0x91, 0x3d, 0x40, 0x76, 0xcf, 0x62, 0x62, 0x7e, 0x48, 0x38, 0xc9];
        PackedIntegerBinary512 { operation: Binary::CmpGtSignedDword } ["zmm24", "zmm31", "zmm25"] => [0x62, 0x91, 0x3d, 0x40, 0x66, 0xcf, 0x62, 0x62, 0x7e, 0x48, 0x38, 0xc9];
        PackedIntegerBinary512 { operation: Binary::CmpEqQword } ["zmm16", "zmm17", "zmm25"] => [0x62, 0xb2, 0xfd, 0x40, 0x29, 0xc9, 0x62, 0x62, 0xfe, 0x48, 0x38, 0xc9];
        PackedIntegerBinary512 { operation: Binary::CmpGtSignedQword } ["zmm16", "zmm17", "zmm25"] => [0x62, 0xb2, 0xfd, 0x40, 0x37, 0xc9, 0x62, 0x62, 0xfe, 0x48, 0x38, 0xc9];
    } {
        form.check_bytes(register_names, expected);
    }
}

#[test]
fn packed_forms_match_golden_bytes_and_reject_corruptions() {
    #[track_caller]
    fn check_wrapped(
        prefix: &[u8],
        suffix: &[u8],
        registers: &[&str],
        entries: &[(PackedForm, &[u8])],
    ) {
        let mut expected = Vec::new();
        for &(form, body) in entries {
            expected.clear();
            expected.extend_from_slice(prefix);
            expected.extend_from_slice(body);
            expected.extend_from_slice(suffix);
            form.check_fragile(registers, Some(&expected));
        }
    }

    // SSE binary memory ops: movdqu xmm0,[rdi]; movdqu xmm1,[rsi]; <body>; movdqu [rdx],xmm0
    check_wrapped(
        &[0xf3, 0x0f, 0x6f, 0x07, 0xf3, 0x0f, 0x6f, 0x0e],
        &[0xf3, 0x0f, 0x7f, 0x02],
        &["rdi", "rsi", "rdx"],
        wrapped_bytes! {
            PackedAesEncryptRound => [0x66, 0x0f, 0x38, 0xdc, 0xc1];
            PackedAesEncryptLastRound => [0x66, 0x0f, 0x38, 0xdd, 0xc1];
            PackedAesDecryptRound => [0x66, 0x0f, 0x38, 0xde, 0xc1];
            PackedAesDecryptLastRound => [0x66, 0x0f, 0x38, 0xdf, 0xc1];
            PackedSha256Message1 => [0x0f, 0x38, 0xcc, 0xc1];
            PackedSha256Message2 => [0x0f, 0x38, 0xcd, 0xc1];
        },
    );

    // VEX binary memory ops: vmovdqu xmm0,[rdi]; vmovdqu xmm1,[rsi]; <body>; vmovdqu [rdx],xmm0
    check_wrapped(
        &[0xc5, 0xfa, 0x6f, 0x07, 0xc5, 0xfa, 0x6f, 0x0e],
        &[0xc5, 0xfa, 0x7f, 0x02],
        &["rdi", "rsi", "rdx"],
        wrapped_bytes! {
            PackedBitOrU8x16 => [0xc5, 0xf9, 0xeb, 0xc1];
            PackedSubI32x4 => [0xc5, 0xf9, 0xfa, 0xc1];
            PackedMulI32x4 => [0xc4, 0xe2, 0x79, 0x40, 0xc1];
            PackedBitXorU64x2 => [0xc5, 0xf9, 0xef, 0xc1];
            PackedAddI16x8 => [0xc5, 0xf9, 0xfd, 0xc1];
            PackedSubI16x8 => [0xc5, 0xf9, 0xf9, 0xc1];
            PackedCmpEqU8x16 => [0xc5, 0xf9, 0x74, 0xc1];
            PackedCmpGtI8x16 => [0xc5, 0xf9, 0x64, 0xc1];
            PackedBitAndU8x16 => [0xc5, 0xf9, 0xdb, 0xc1];
            PackedSubU8x16 => [0xc5, 0xf9, 0xf8, 0xc1];
            PackedMinU8x16 => [0xc5, 0xf9, 0xda, 0xc1];
            PackedMaxU8x16 => [0xc5, 0xf9, 0xde, 0xc1];
            PackedCmpEqU32x4 => [0xc5, 0xf9, 0x76, 0xc1];
            PackedCmpGtI32x4 => [0xc5, 0xf9, 0x66, 0xc1];
            PackedDivF32x4 => [0xc5, 0xf8, 0x5e, 0xc1];
            PackedAddF64x2 => [0xc5, 0xf9, 0x58, 0xc1];
            PackedSubF64x2 => [0xc5, 0xf9, 0x5c, 0xc1];
            PackedMulF64x2 => [0xc5, 0xf9, 0x59, 0xc1];
            PackedDivF64x2 => [0xc5, 0xf9, 0x5e, 0xc1];
            PackedCmpEqF32x4 => [0xc5, 0xf8, 0xc2, 0xc1, 0x00];
            PackedCmpLtF32x4 => [0xc5, 0xf8, 0xc2, 0xc1, 0x01];
            PackedCmpLeF32x4 => [0xc5, 0xf8, 0xc2, 0xc1, 0x02];
            PackedCmpEqF64x2 => [0xc5, 0xf9, 0xc2, 0xc1, 0x00];
            PackedCmpLtF64x2 => [0xc5, 0xf9, 0xc2, 0xc1, 0x01];
            PackedCmpLeF64x2 => [0xc5, 0xf9, 0xc2, 0xc1, 0x02];
            PackedMulHighI16x8 => [0xc5, 0xf9, 0xe5, 0xc1];
            PackedAddU64x2 => [0xc5, 0xf9, 0xd4, 0xc1];
            PackedSubU64x2 => [0xc5, 0xf9, 0xfb, 0xc1];
            PackedMaxI16x8 => [0xc5, 0xf9, 0xee, 0xc1];
            PackedCmpEqI16x8 => [0xc5, 0xf9, 0x75, 0xc1];
            PackedSaturatingAddU8x16 => [0xc5, 0xf9, 0xdc, 0xc1];
            PackedSaturatingSubU8x16 => [0xc5, 0xf9, 0xd8, 0xc1];
            PackedSaturatingAddI8x16 => [0xc5, 0xf9, 0xec, 0xc1];
            PackedSaturatingSubI8x16 => [0xc5, 0xf9, 0xe8, 0xc1];
            PackedSaturatingAddI16x8 => [0xc5, 0xf9, 0xed, 0xc1];
            PackedSaturatingSubI16x8 => [0xc5, 0xf9, 0xe9, 0xc1];
            PackedSaturatingAddU16x8 => [0xc5, 0xf9, 0xdd, 0xc1];
            PackedSaturatingSubU16x8 => [0xc5, 0xf9, 0xd9, 0xc1];
            PackedMinI8x16 => [0xc4, 0xe2, 0x79, 0x38, 0xc1];
            PackedMaxI8x16 => [0xc4, 0xe2, 0x79, 0x3c, 0xc1];
            PackedMinU16x8 => [0xc4, 0xe2, 0x79, 0x3a, 0xc1];
            PackedMaxU16x8 => [0xc4, 0xe2, 0x79, 0x3e, 0xc1];
            PackedMinI32x4 => [0xc4, 0xe2, 0x79, 0x39, 0xc1];
            PackedMaxI32x4 => [0xc4, 0xe2, 0x79, 0x3d, 0xc1];
            PackedMinU32x4 => [0xc4, 0xe2, 0x79, 0x3b, 0xc1];
            PackedMaxU32x4 => [0xc4, 0xe2, 0x79, 0x3f, 0xc1];
            PackedAvgU8x16 => [0xc5, 0xf9, 0xe0, 0xc1];
            PackedAvgU16x8 => [0xc5, 0xf9, 0xe3, 0xc1];
            PackedMulHighU16x8 => [0xc5, 0xf9, 0xe4, 0xc1];
            PackedMulAddWordsToI32x4 => [0xc5, 0xf9, 0xf5, 0xc1];
            PackedMulAddBytesU8I8SatToI16x8 => [0xc4, 0xe2, 0x79, 0x04, 0xc1];
            PackedCmpEqU64x2 => [0xc4, 0xe2, 0x79, 0x29, 0xc1];
            PackedCmpGtI64x2 => [0xc4, 0xe2, 0x79, 0x37, 0xc1];
            PackedAlignRightBytesU8x16 { count: 4 } => [0xc4, 0xe3, 0x79, 0x0f, 0xc1, 0x04];
            PackedMulHighRoundScaleI16x8 => [
                0xc4, 0xe2, 0x79, 0x0b, 0xc1, 0xc5, 0xe9, 0x75, 0xd2, 0xc5, 0xe9, 0x71, 0xf2,
                0x0f, 0xc5, 0xe9, 0x75, 0xd0, 0xc5, 0xf9, 0xef, 0xc2,
            ];
            PackedBitAndU32x4 => [0xc5, 0xf9, 0xdb, 0xc1];
            PackedBitAndNotU32x4 => [0xc5, 0xf9, 0xdf, 0xc1];
            PackedBitXorU32x4 => [0xc5, 0xf9, 0xef, 0xc1];
            PackedBitOrU32x4 => [0xc5, 0xf9, 0xeb, 0xc1];
            PackedAddU32x4 => [0xc5, 0xf9, 0xfe, 0xc1];
            PackedAbsDiffI16x8 => [
                0xc5, 0xe9, 0xef, 0xd2, 0xc5, 0xe9, 0xeb, 0xd0, 0xc5, 0xe9, 0xea, 0xd1, 0xc5,
                0xe9, 0xfd, 0xd2, 0xc5, 0xf9, 0xfd, 0xc1, 0xc5, 0xf9, 0xf9, 0xc2,
            ];
            PackedMulI16x8 => [0xc5, 0xf9, 0xd5, 0xc1];
        },
    );

    // VEX unary memory ops: vmovdqu xmm0,[rdi]; <body>; vmovdqu [rsi],xmm0
    check_wrapped(
        &[0xc5, 0xfa, 0x6f, 0x07],
        &[0xc5, 0xfa, 0x7f, 0x06],
        &["rdi", "rsi"],
        wrapped_bytes! {
            PackedShiftRightArithmeticI16x8 { count: 4 } => [0xc5, 0xf9, 0x71, 0xe0, 0x04];
            PackedAbsI8x16 => [0xc4, 0xe2, 0x79, 0x1c, 0xc0];
            PackedAbsI32x4 => [0xc4, 0xe2, 0x79, 0x1e, 0xc0];
            PackedSqrtF32x4 => [0xc5, 0xf8, 0x51, 0xc0];
            PackedSqrtF64x2 => [0xc5, 0xf9, 0x51, 0xc0];
            PackedConvertI32x4ToF32x4 => [0xc5, 0xf8, 0x5b, 0xc0];
            PackedShiftLeftI16x8 { count: 7 } => [0xc5, 0xf9, 0x71, 0xf0, 0x07];
            PackedShiftRightLogicalI16x8 { count: 15 } => [0xc5, 0xf9, 0x71, 0xd0, 0x0f];
            PackedShiftLeftU64x2 { count: 40 } => [0xc5, 0xf9, 0x73, 0xf0, 0x28];
            PackedShiftRightLogicalU64x2 { count: 63 } => [0xc5, 0xf9, 0x73, 0xd0, 0x3f];
            PackedShiftLeftBytesU8x16 { count: 4 } => [0xc5, 0xf9, 0x73, 0xf8, 0x04];
            PackedShiftRightBytesU8x16 { count: 15 } => [0xc5, 0xf9, 0x73, 0xd8, 0x0f];
            PackedShuffleU32x4 { control: 0x1b } => [0xc5, 0xf9, 0x70, 0xc0, 0x1b];
            PackedShiftLeftU32x4 { count: 0 } => [0xc5, 0xf9, 0x72, 0xf0, 0x00];
            PackedShiftLeftU32x4 { count: 31 } => [0xc5, 0xf9, 0x72, 0xf0, 0x1f];
            PackedShiftRightArithmeticI32x4 { count: 0 } => [0xc5, 0xf9, 0x72, 0xe0, 0x00];
            PackedShiftRightLogicalU32x4 { count: 0 } => [0xc5, 0xf9, 0x72, 0xd0, 0x00];
            PackedShiftRightArithmeticI32x4 { count: 31 } => [0xc5, 0xf9, 0x72, 0xe0, 0x1f];
            PackedShiftRightLogicalU32x4 { count: 31 } => [0xc5, 0xf9, 0x72, 0xd0, 0x1f];
        },
    );

    let cases: &[(PackedForm, &[&str], &[u8])] = golden_bytes! {
        PackedSha256Rounds2 ["rdi", "rsi", "rdx", "rcx"] => [
            0xf3, 0x0f, 0x6f, 0x0f, 0xf3, 0x0f, 0x6f, 0x16, 0xf3, 0x0f, 0x6f, 0x02,
            0x0f, 0x38, 0xcb, 0xca, 0xf3, 0x0f, 0x7f, 0x09,
        ];
        PackedBitOrU8x16 ["r12", "r13", "r13"] => [
            0xc4, 0xc1, 0x7a, 0x6f, 0x04, 0x24, 0xc4, 0xc1, 0x7a, 0x6f, 0x4d, 0x00,
            0xc5, 0xf9, 0xeb, 0xc1, 0xc4, 0xc1, 0x7a, 0x7f, 0x45, 0x00,
        ];
        PackedBitOrU8x16Reg ["xmm15", "xmm9", "xmm9"] => [0xc4, 0x41, 0x01, 0xeb, 0xc9];
        PackedSubI32x4 ["r12", "r13", "r12"] => [
            0xc4, 0xc1, 0x7a, 0x6f, 0x04, 0x24, 0xc4, 0xc1, 0x7a, 0x6f, 0x4d, 0x00,
            0xc5, 0xf9, 0xfa, 0xc1, 0xc4, 0xc1, 0x7a, 0x7f, 0x04, 0x24,
        ];
        PackedSubI32x4Reg ["xmm9", "xmm15", "xmm9"] => [0xc4, 0x41, 0x31, 0xfa, 0xcf];
        PackedMulI32x4 ["r12", "r13", "r12"] => [
            0xc4, 0xc1, 0x7a, 0x6f, 0x04, 0x24, 0xc4, 0xc1, 0x7a, 0x6f, 0x4d, 0x00,
            0xc4, 0xe2, 0x79, 0x40, 0xc1, 0xc4, 0xc1, 0x7a, 0x7f, 0x04, 0x24,
        ];
        PackedMulI32x4Reg ["xmm9", "xmm15", "xmm15"] => [0xc4, 0x42, 0x31, 0x40, 0xff];
        PackedUdotU8x16ToU32x4 ["rdi", "rsi", "rdx"] => [
            0xc5, 0xfa, 0x6f, 0x1f, 0xc5, 0xfa, 0x6f, 0x26, 0xc4, 0xe2, 0x79, 0x30,
            0xc3, 0xc4, 0xe2, 0x79, 0x30, 0xcc, 0xc5, 0xf9, 0xf5, 0xc1, 0xc5, 0xe1,
            0x6d, 0xd3, 0xc5, 0xd9, 0x6d, 0xcc, 0xc4, 0xe2, 0x79, 0x30, 0xd2, 0xc4,
            0xe2, 0x79, 0x30, 0xc9, 0xc5, 0xe9, 0xf5, 0xd1, 0xc4, 0xe2, 0x79, 0x2,
            0xc2, 0xc5, 0xfa, 0x7f, 0x2,
        ];
        PackedUdotU8x16ToU32x4Reg ["xmm0", "xmm1", "xmm0"] => [
            0xc4, 0xe2, 0x79, 0x30, 0xd0, 0xc4, 0xe2, 0x79, 0x30, 0xd9, 0xc5, 0xe9,
            0xf5, 0xd3, 0xc5, 0xf9, 0x6d, 0xe0, 0xc5, 0xf1, 0x6d, 0xd9, 0xc4, 0xe2,
            0x79, 0x30, 0xe4, 0xc4, 0xe2, 0x79, 0x30, 0xdb, 0xc5, 0xd9, 0xf5, 0xe3,
            0xc4, 0xe2, 0x69, 0x2, 0xc4,
        ];
        PackedUdotU8x16ToU32x4Reg ["xmm12", "xmm12", "xmm13"] => [
            0xc4, 0xc2, 0x79, 0x30, 0xc4, 0xc4, 0xc2, 0x79, 0x30, 0xcc, 0xc5, 0xf9,
            0xf5, 0xc1, 0xc4, 0xc1, 0x19, 0x6d, 0xd4, 0xc4, 0xc1, 0x19, 0x6d, 0xcc,
            0xc4, 0xe2, 0x79, 0x30, 0xd2, 0xc4, 0xe2, 0x79, 0x30, 0xc9, 0xc5, 0xe9,
            0xf5, 0xd1, 0xc4, 0x62, 0x79, 0x2, 0xea,
        ];
        PackedClmulStepU64x2 ["rdi", "rsi", "rdx"] => [
            0xc5, 0xfa, 0x6f, 0x07, 0xc5, 0xfa, 0x6f, 0x0e, 0xc4, 0xe3, 0x79, 0x44,
            0xd1, 0x00, 0xc4, 0xe3, 0x79, 0x44, 0xc1, 0x11, 0xc5, 0xe9, 0xef, 0xd0,
            0xc5, 0xfa, 0x7f, 0x12,
        ];
        PackedClmulStepU64x2Reg ["xmm9", "xmm1", "xmm0"] => [
            0xc4, 0xe3, 0x31, 0x44, 0xc1, 0x00, 0xc4, 0xe3, 0x31, 0x44, 0xc9, 0x11,
            0xc5, 0xf9, 0xef, 0xc1,
        ];
        PackedBitXorU64x2Reg ["xmm1", "xmm9", "xmm2"] => [0xc4, 0xc1, 0x71, 0xef, 0xd1];
        PackedWidenI16x4ToI32x4 ["rdi", "rsi"] =>
            [0xc5, 0xfa, 0x7e, 0x7, 0xc4, 0xe2, 0x79, 0x23, 0xc0, 0xc5, 0xfa, 0x7f, 0x6];
        PackedWidenDupU8x4ToI16x8 ["rdi", "rsi"] => [
            0xc5, 0xf9, 0x6e, 0x7, 0xc4, 0xe2, 0x79, 0x30, 0xc0, 0xc5, 0xf9, 0x61,
            0xc0, 0xc5, 0xfa, 0x7f, 0x6,
        ];
        PackedNarrowI32x4ToI16x4Saturating ["rdi", "rsi"] =>
            [0xc5, 0xfa, 0x6f, 0x7, 0xc5, 0xf9, 0x6b, 0xc0, 0xc5, 0xf9, 0xd6, 0x6];
        PackedWidenHighI16x8ToI32x4Reg ["xmm2", "xmm1"] =>
            [0xc5, 0xe9, 0x6d, 0xca, 0xc4, 0xe2, 0x79, 0x23, 0xc9];
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 18 }
            ["xmm0", "xmm2", "xmm1"] => [
            0xc5, 0xf9, 0x72, 0xe0, 0x11, 0xc5, 0xf1, 0x72, 0xe2, 0x11, 0xc5, 0xf9,
            0x6b, 0xc9, 0xc5, 0xf9, 0x75, 0xc0, 0xc5, 0xf1, 0xf9, 0xc8, 0xc5, 0xf1,
            0x71, 0xe1, 0x01,
        ];
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 31 }
            ["xmm1", "xmm1", "xmm0"] => [
            0xc5, 0xf1, 0x72, 0xe1, 0x1e, 0xc5, 0xf1, 0x6b, 0xc1, 0xc5, 0xf1, 0x75,
            0xc9, 0xc5, 0xf9, 0xf9, 0xc1, 0xc5, 0xf9, 0x71, 0xe0, 0x01,
        ];
        PackedRoundingShiftRightArithmeticI32x4Reg { count: 31 } ["xmm0", "xmm1"] => [
            0xc5, 0xf1, 0x72, 0xe0, 0x1f, 0xc5, 0xf9, 0x72, 0xf0, 0x1, 0xc5, 0xf9,
            0x72, 0xd0, 0x1f, 0xc5, 0xf1, 0xfe, 0xc8,
        ];
        PackedRoundingShiftRightArithmeticI32x4Reg { count: 1 } ["xmm1", "xmm1"] => [
            0xc5, 0xf9, 0x72, 0xf1, 0x1f, 0xc5, 0xf9, 0x72, 0xd0, 0x1f, 0xc5, 0xf1,
            0x72, 0xe1, 0x1, 0xc5, 0xf1, 0xfe, 0xc8,
        ];
        PackedWidenU8x8ToI16x8 ["rdi", "rsi"] => [
            0xc5, 0xfa, 0x7e, 0x07, 0xc5, 0xf1, 0xef, 0xc9, 0xc5, 0xf9, 0x60, 0xc1,
            0xc5, 0xfa, 0x7f, 0x06,
        ];
        PackedNarrowI16x8ToU8x8Saturating ["rdi", "rsi"] =>
            [0xc5, 0xfa, 0x6f, 0x07, 0xc5, 0xf9, 0x67, 0xc0, 0xc5, 0xf9, 0xd6, 0x06];
        PackedMaterializeZero ["xmm0"] => [0xc5, 0xf9, 0xef, 0xc0];
        PackedMaterializeZero256 ["ymm0"] => [0xc5, 0xfd, 0xef, 0xc0];
        PackedMaterializeZero256 ["ymm8"] => [0xc4, 0x41, 0x3d, 0xef, 0xc0];
        PackedBroadcastGpr { lane_bytes: 1, half_width: false } ["r12", "xmm15"] => [
            0x66, 0x4d, 0x0f, 0x6e, 0xfc, 0x66, 0x45, 0x0f, 0x60, 0xff, 0x66, 0x45,
            0x0f, 0x61, 0xff, 0x66, 0x45, 0x0f, 0x70, 0xff, 0x00,
        ];
        PackedBroadcastGpr { lane_bytes: 2, half_width: false } ["rax", "xmm0"] =>
            [0x66, 0x48, 0x0f, 0x6e, 0xc0, 0x66, 0x0f, 0x61, 0xc0, 0x66, 0x0f, 0x70, 0xc0, 0x00];
        PackedBroadcastGpr { lane_bytes: 4, half_width: false } ["rax", "xmm0"] =>
            [0x66, 0x48, 0x0f, 0x6e, 0xc0, 0x66, 0x0f, 0x70, 0xc0, 0x00];
        PackedBroadcastGpr { lane_bytes: 8, half_width: false } ["rax", "xmm0"] =>
            [0x66, 0x48, 0x0f, 0x6e, 0xc0, 0x66, 0x0f, 0x6c, 0xc0];
        PackedVexShiftLeftU32x4Reg { count: 16 } as PackedShiftLeftU32x4Reg ["xmm9", "xmm13"] =>
            [0xc4, 0xc1, 0x11, 0x72, 0xf1, 0x10];
        PackedVexShiftRightArithmeticI32x4Reg { count: 24 } as PackedShiftRightArithmeticI32x4Reg
            ["xmm9", "xmm13"] =>
            [0xc4, 0xc1, 0x11, 0x72, 0xe1, 0x18];
        PackedVexShiftLeftUniformI16x8Reg ["xmm3", "xmm1", "xmm2"] => [0xc5, 0xe1, 0xf1, 0xd1];
        PackedShiftLeftU32x4Reg { count: 16 } ["xmm9", "xmm9"] =>
            [0x66, 0x41, 0x0f, 0x72, 0xf1, 0x10];
        PackedShiftRightArithmeticI32x4Reg { count: 16 } ["xmm9", "xmm9"] =>
            [0x66, 0x41, 0x0f, 0x72, 0xe1, 0x10];
        PackedShiftRightArithmeticI32x4Reg { count: 24 } ["xmm9", "xmm13"] =>
            [0x66, 0x45, 0x0f, 0x6f, 0xe9, 0x66, 0x41, 0x0f, 0x72, 0xe5, 0x18];
        PackedSllI32x8Reg { count: 16 } ["ymm1", "ymm2"] => [0xc5, 0xed, 0x72, 0xf1, 0x10];
        PackedSllI32x8Reg { count: 24 } ["ymm9", "ymm13"] => [0xc4, 0xc1, 0x15, 0x72, 0xf1, 0x18];
        PackedSraI32x8Reg { count: 24 } ["ymm13", "ymm9"] => [0xc4, 0xc1, 0x35, 0x72, 0xe5, 0x18];
        PackedBroadcastGpr256 { lane_bytes: 1 } ["rdi", "ymm0"] =>
            [0xc4, 0xe1, 0xf9, 0x6e, 0xc7, 0xc4, 0xe2, 0x7d, 0x78, 0xc0];
        PackedBroadcastGpr256 { lane_bytes: 2 } ["rdx", "ymm3"] =>
            [0xc4, 0xe1, 0xf9, 0x6e, 0xda, 0xc4, 0xe2, 0x7d, 0x79, 0xdb];
        PackedBroadcastGpr256 { lane_bytes: 4 } ["rax", "ymm10"] =>
            [0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4, 0x42, 0x7d, 0x58, 0xd2];
        PackedBroadcastGpr256 { lane_bytes: 8 } ["r15", "ymm15"] =>
            [0xc4, 0x41, 0xf9, 0x6e, 0xff, 0xc4, 0x42, 0x7d, 0x59, 0xff];
        PackedBroadcastGpr512 { lane_bytes: 8 } ["rdi", "zmm0"] =>
            [0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xc7];
        PackedAddI16x16Reg ["ymm25", "ymm31", "ymm24"] => [0x62, 0x01, 0x35, 0x20, 0xfd, 0xc7];
        PackedAddF32x4Reg ["xmm25", "xmm31", "xmm24"] => [0x62, 0x01, 0x34, 0x00, 0x58, 0xc7];
        PackedLoad128 { byte_offset: 64 } ["r12", "xmm31"] =>
            [0x62, 0x41, 0x7e, 0x08, 0x6f, 0x7c, 0x24, 4];
        PackedInsertHigh256Of512Reg ["ymm0", "ymm1", "zmm16"] =>
            [0x62, 0xe3, 0xfd, 0x48, 0x3a, 0xc1, 1];
        PackedExtract256Of512Reg { high: false, linear_pack: false } ["zmm16", "ymm1"] =>
            [0x62, 0xe3, 0xfd, 0x48, 0x3b, 0xc1, 0];
        PackedExtract256Of512Reg { high: true, linear_pack: true } ["zmm16", "ymm0"] =>
            [0x62, 0xe3, 0xfd, 0x48, 0x3b, 0xc0, 1, 0xc4, 0xe3, 0xfd, 0x00, 0xc0, 0xd8];
        PackedWidenU8x32ToI16x32Reg ["ymm0", "zmm16"] => [0x62, 0xe2, 0x7d, 0x48, 0x30, 0xc0];
        PackedAddI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xfd, 0xc2];
        PackedTblU8x16 ["rdi", "rsi", "rdx"] => [
            0xc5, 0xfa, 0x6f, 0x0e, 0xc5, 0xf1, 0x74, 0xc1, 0xc5, 0xf9, 0x72, 0xd0,
            0x1c, 0xc5, 0xf9, 0x67, 0xc0, 0xc5, 0xf9, 0x67, 0xc0, 0xc5, 0xf1, 0x64,
            0xc0, 0xc5, 0xf1, 0xeb, 0xc0, 0xc5, 0xfa, 0x6f, 0x0f, 0xc4, 0xe2, 0x71,
            0x00, 0xc0, 0xc5, 0xfa, 0x7f, 0x02,
        ];
        PackedTblU8x16Reg ["xmm1", "xmm2", "xmm0"] => [
            0xc5, 0xe9, 0x74, 0xc2, 0xc5, 0xf9, 0x72, 0xd0, 0x1c, 0xc5, 0xf9, 0x67,
            0xc0, 0xc5, 0xf9, 0x67, 0xc0, 0xc5, 0xe9, 0x64, 0xc0, 0xc5, 0xe9, 0xeb,
            0xc0, 0xc4, 0xe2, 0x71, 0x00, 0xc0,
        ];
        PackedMovemaskU8x16 ["rdi", "rsi", "rax"] =>
            [0xc5, 0xfa, 0x6f, 0x07, 0xc5, 0xf9, 0xd7, 0xc0, 0x89, 0x06];
        PackedCmpEqU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x74, 0xc2];
        PackedCmpGtI8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x64, 0xc2];
        PackedBitAndU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xdb, 0xc2];
        PackedSubU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xf8, 0xc2];
        PackedMinU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xda, 0xc2];
        PackedMaxU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xde, 0xc2];
        PackedCmpEqU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x76, 0xc2];
        PackedCmpGtI32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x66, 0xc2];
        PackedDivF32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf0, 0x5e, 0xc2];
        PackedAddF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x58, 0xc2];
        PackedSubF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x5c, 0xc2];
        PackedMulF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x59, 0xc2];
        PackedDivF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x5e, 0xc2];
        PackedCmpEqF32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf0, 0xc2, 0xc2, 0x00];
        PackedCmpLtF32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf0, 0xc2, 0xc2, 0x01];
        PackedCmpLeF32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf0, 0xc2, 0xc2, 0x02];
        PackedCmpEqF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xc2, 0xc2, 0x00];
        PackedCmpLtF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xc2, 0xc2, 0x01];
        PackedCmpLeF64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xc2, 0xc2, 0x02];
        PackedAbsI8x16Reg ["xmm1", "xmm0"] => [0xc4, 0xe2, 0x79, 0x1c, 0xc1];
        PackedAbsI32x4Reg ["xmm1", "xmm0"] => [0xc4, 0xe2, 0x79, 0x1e, 0xc1];
        PackedFmaF64x2 ["rdi", "rsi", "rdx", "rcx"] => [
            0xc5, 0xfa, 0x6f, 0x02, 0xc5, 0xfa, 0x6f, 0x0f, 0xc5, 0xfa, 0x6f, 0x16,
            0xc4, 0xe2, 0xf1, 0xb8, 0xc2, 0xc5, 0xfa, 0x7f, 0x01,
        ];
        PackedFmaF64x2Reg ["xmm1", "xmm2", "xmm0", "xmm0"] => [0xc4, 0xe2, 0xf1, 0xb8, 0xc2];
        PackedMulHighI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe5, 0xc2];
        PackedAddU64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xd4, 0xc2];
        PackedSubU64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xfb, 0xc2];
        PackedMaxI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xee, 0xc2];
        PackedCmpEqI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0x75, 0xc2];
        PackedSaturatingAddU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xdc, 0xc2];
        PackedSaturatingSubU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xd8, 0xc2];
        PackedSaturatingAddI8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xec, 0xc2];
        PackedSaturatingSubI8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe8, 0xc2];
        PackedSaturatingAddI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xed, 0xc2];
        PackedSaturatingSubI16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe9, 0xc2];
        PackedSaturatingAddU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xdd, 0xc2];
        PackedSaturatingSubU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xd9, 0xc2];
        PackedMinI8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x38, 0xc2];
        PackedMaxI8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3c, 0xc2];
        PackedMinU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3a, 0xc2];
        PackedMaxU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3e, 0xc2];
        PackedMinI32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x39, 0xc2];
        PackedMaxI32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3d, 0xc2];
        PackedMinU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3b, 0xc2];
        PackedMaxU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x3f, 0xc2];
        PackedAvgU8x16Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe0, 0xc2];
        PackedAvgU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe3, 0xc2];
        PackedMulHighU16x8Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xe4, 0xc2];
        PackedMulAddWordsToI32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xf5, 0xc2];
        PackedMulAddBytesU8I8SatToI16x8Reg ["xmm1", "xmm2", "xmm0"] =>
            [0xc4, 0xe2, 0x71, 0x04, 0xc2];
        PackedCmpEqU64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x29, 0xc2];
        PackedCmpGtI64x2Reg ["xmm1", "xmm2", "xmm0"] => [0xc4, 0xe2, 0x71, 0x37, 0xc2];
        PackedSqrtF32x4Reg ["xmm1", "xmm0"] => [0xc5, 0xf8, 0x51, 0xc1];
        PackedSqrtF64x2Reg ["xmm1", "xmm0"] => [0xc5, 0xf9, 0x51, 0xc1];
        PackedAlignRightBytesU8x16Reg { count: 4 } ["xmm1", "xmm2", "xmm0"] =>
            [0xc4, 0xe3, 0x71, 0x0f, 0xc2, 0x04];
        PackedConvertI32x4ToF32x4Reg ["xmm1", "xmm0"] => [0xc5, 0xf8, 0x5b, 0xc1];
        PackedShiftLeftI16x8Reg { count: 7 } ["xmm1", "xmm0"] => [0xc5, 0xf9, 0x71, 0xf1, 0x07];
        PackedShiftRightLogicalI16x8Reg { count: 15 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x71, 0xd1, 0x0f];
        PackedShiftLeftU64x2Reg { count: 40 } ["xmm1", "xmm0"] => [0xc5, 0xf9, 0x73, 0xf1, 0x28];
        PackedShiftRightLogicalU64x2Reg { count: 63 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x73, 0xd1, 0x3f];
        PackedShiftLeftBytesU8x16Reg { count: 4 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x73, 0xf9, 0x04];
        PackedShiftRightBytesU8x16Reg { count: 15 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x73, 0xd9, 0x0f];
        PackedShuffleU32x4Reg { control: 0x1b } ["xmm1", "xmm0"] => [0xc5, 0xf9, 0x70, 0xc1, 0x1b];
        PackedMulHighRoundScaleI16x8Reg ["xmm1", "xmm2", "xmm0"] => [
            0xc4, 0xe2, 0x71, 0x0b, 0xc2, 0xc5, 0xe1, 0x75, 0xdb, 0xc5, 0xe1, 0x71,
            0xf3, 0x0f, 0xc5, 0xf9, 0x75, 0xdb, 0xc5, 0xf9, 0xef, 0xc3,
        ];
        PackedShiftLeftU32x4Reg { count: 0 } ["xmm1", "xmm0"] =>
            [0x66, 0x0f, 0x6f, 0xc1, 0x66, 0x0f, 0x72, 0xf0, 0x00];
        PackedShiftLeftU32x4Reg { count: 31 } ["xmm1", "xmm0"] =>
            [0x66, 0x0f, 0x6f, 0xc1, 0x66, 0x0f, 0x72, 0xf0, 0x1f];
        PackedShiftRightArithmeticI32x4Reg { count: 0 } ["xmm1", "xmm0"] =>
            [0x66, 0x0f, 0x6f, 0xc1, 0x66, 0x0f, 0x72, 0xe0, 0x00];
        PackedShiftRightLogicalU32x4Reg { count: 0 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x72, 0xd1, 0x00];
        PackedShiftRightArithmeticI32x4Reg { count: 31 } ["xmm1", "xmm0"] =>
            [0x66, 0x0f, 0x6f, 0xc1, 0x66, 0x0f, 0x72, 0xe0, 0x1f];
        PackedShiftRightLogicalU32x4Reg { count: 31 } ["xmm1", "xmm0"] =>
            [0xc5, 0xf9, 0x72, 0xd1, 0x1f];
        PackedBitAndU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xdb, 0xc2];
        PackedBitAndNotU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xdf, 0xc2];
        PackedBitXorU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xef, 0xc2];
        PackedBitOrU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xeb, 0xc2];
        PackedAddU32x4Reg ["xmm1", "xmm2", "xmm0"] => [0xc5, 0xf1, 0xfe, 0xc2];
        PackedAbsDiffI16x8 ["r12", "r13", "r13"] => [
            0xc4, 0xc1, 0x7a, 0x6f, 0x04, 0x24, 0xc4, 0xc1, 0x7a, 0x6f, 0x4d, 0x00,
            0xc5, 0xe9, 0xef, 0xd2, 0xc5, 0xe9, 0xeb, 0xd0, 0xc5, 0xe9, 0xea, 0xd1,
            0xc5, 0xe9, 0xfd, 0xd2, 0xc5, 0xf9, 0xfd, 0xc1, 0xc5, 0xf9, 0xf9, 0xc2,
            0xc4, 0xc1, 0x7a, 0x7f, 0x45, 0x00,
        ];
        PackedAbsDiffI16x8Reg ["xmm15", "xmm9", "xmm9"] => [
            0xc4, 0xc1, 0x01, 0xea, 0xc1, 0xc4, 0x41, 0x01, 0xfd, 0xc9, 0xc5, 0xf9,
            0xfd, 0xc0, 0xc5, 0x31, 0xf9, 0xc8,
        ];
        PackedAbsDiffI16x8Reg ["xmm0", "xmm1", "xmm2"] => [
            0xc5, 0xf9, 0xea, 0xd9, 0xc5, 0xf9, 0xfd, 0xd1, 0xc5, 0xe1, 0xfd, 0xdb,
            0xc5, 0xe9, 0xf9, 0xd3,
        ];
        PackedMulI16x8 ["r12", "r13", "r13"] => [
            0xc4, 0xc1, 0x7a, 0x6f, 0x04, 0x24, 0xc4, 0xc1, 0x7a, 0x6f, 0x4d, 0x00,
            0xc5, 0xf9, 0xd5, 0xc1, 0xc4, 0xc1, 0x7a, 0x7f, 0x45, 0x00,
        ];
        PackedMulI16x8Reg ["xmm15", "xmm9", "xmm9"] => [0xc4, 0x41, 0x01, 0xd5, 0xc9];
    };
    for &(form, register_names, expected) in cases {
        form.check_fragile(register_names, Some(expected));
    }
    for &(form, register_names) in packed_cases! {
        PackedShiftRightArithmeticI16x8 { count: 16 } => ["rdi", "rsi"];
        PackedShiftLeftU32x4 { count: 32 } => ["rdi", "rsi"];
        PackedShiftRightArithmeticI32x4 { count: 32 } => ["rdi", "rsi"];
        PackedShiftRightLogicalU32x4 { count: 32 } => ["rdi", "rsi"];
        PackedShiftLeftU32x4Reg { count: 32 } => ["xmm1", "xmm0"];
        PackedShiftRightArithmeticI32x4Reg { count: 32 } => ["xmm1", "xmm0"];
        PackedShiftRightLogicalU32x4Reg { count: 32 } => ["xmm1", "xmm0"];
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 17 } => ["xmm0", "xmm2", "xmm1"];
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count: 32 } => ["xmm0", "xmm2", "xmm1"];
        PackedShuffleGeneralI16x8 { lanes: [16, 0, 0, 0, 0, 0, 0, 0] } => ["rdi", "rsi", "rdx", "r8"];
    } {
        assert!(form.encode(register_names).is_err(), "{:?}", form.0);
    }
}

#[test]
fn packed_forms_obey_declared_effects_size_and_alias_constraints() {
    use crate::selected_form_encoding::{
        X86_64SelectedFormScratch, encode_x86_64_selected_form_into,
    };
    use selected_instructions::MachineSizeKnowledge;
    use target::NativeTarget;
    use target_x86_64::{
        X86_64_PACKED_ADD_F32X4_REG, X86_64_PACKED_ADD_F32X8_REG,
        X86_64_PACKED_BIT_SELECT_I16X8_REG, X86_64_PACKED_CLMUL_XOR_U64X2_REG,
        X86_64_PACKED_CONCAT_U8X8, X86_64_PACKED_CONCAT_U8X8_REG,
        X86_64_PACKED_DEINTERLEAVE3_U8X16, X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
        X86_64_PACKED_DEINTERLEAVE4_U8X16, X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
        X86_64_PACKED_INTERLEAVE3_U8X16, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
        X86_64_PACKED_INTERLEAVE4_U8X8, X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
        X86_64_PACKED_INTERLEAVE4_U8X16, X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
        X86_64_PACKED_LOAD_128, X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
        validate_x86_64_register_constraint_catalog, x86_64_machine_effect_catalog,
        x86_64_register_constraint_catalog,
    };

    let register_model = physical_register_model();
    let prepared = validate_x86_64_register_constraint_catalog(
        x86_64_register_constraint_catalog(register_model),
        register_model,
    )
    .unwrap();
    let catalogs = [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
    ]
    .map(|target| x86_64_machine_effect_catalog(target, &prepared).unwrap());
    let mut scratch = X86_64SelectedFormScratch::new();
    let lanes: [u8; 8] = [0, 8, 3, 15, 7, 9, 2, 14];

    for &(form, constraint_key, register_names) in effect_cases! {
        PackedLoad128 { byte_offset: 64 }, X86_64_PACKED_LOAD_128 => ["r12", "xmm31"];
        PackedAddF32x4Reg, X86_64_PACKED_ADD_F32X4_REG => ["xmm25", "xmm31", "xmm24"];
        PackedAddF32x8Reg, X86_64_PACKED_ADD_F32X8_REG => ["ymm25", "ymm31", "ymm24"];
        PackedConcatU8x8, X86_64_PACKED_CONCAT_U8X8 => ["r12", "r13", "rdi"];
        PackedConcatU8x8Reg, X86_64_PACKED_CONCAT_U8X8_REG => ["xmm0", "xmm15", "xmm0"];
        PackedBitSelectI16x8Reg, X86_64_PACKED_BIT_SELECT_I16X8_REG => ["xmm0", "xmm1", "xmm2", "xmm0"];
        PackedBitSelectI16x8Reg, X86_64_PACKED_BIT_SELECT_I16X8_REG => ["xmm8", "xmm9", "xmm10", "xmm9"];
        PackedClmulXorU64x2Reg, X86_64_PACKED_CLMUL_XOR_U64X2_REG => ["xmm0", "xmm1", "xmm2", "xmm3"];
        PackedClmulXorU64x2Reg, X86_64_PACKED_CLMUL_XOR_U64X2_REG => ["xmm8", "xmm9", "xmm10", "xmm8"];
        PackedShuffleGeneralI16x8Reg { lanes }, X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG => ["xmm0", "xmm15", "xmm7"];
        PackedDeinterleave3U8x16, X86_64_PACKED_DEINTERLEAVE3_U8X16 => ["r12", "r13"];
        PackedDeinterleave3U8x16, X86_64_PACKED_DEINTERLEAVE3_U8X16 => ["rax", "r13"];
        PackedDeinterleave3U8x16, X86_64_PACKED_DEINTERLEAVE3_U8X16 => ["r12", "rax"];
        PackedInterleave3U8x16, X86_64_PACKED_INTERLEAVE3_U8X16 => ["rdi", "rsi"];
        PackedInterleave3U8x16, X86_64_PACKED_INTERLEAVE3_U8X16 => ["rdi", "rax"];
        PackedInterleave3U8x16, X86_64_PACKED_INTERLEAVE3_U8X16 => ["r12", "r12"];
        PackedDeinterleave4U8x16, X86_64_PACKED_DEINTERLEAVE4_U8X16 => ["r12", "r13"];
        PackedInterleave4U8x16, X86_64_PACKED_INTERLEAVE4_U8X16 => ["rdi", "r12"];
        PackedInterleave4U8x8, X86_64_PACKED_INTERLEAVE4_U8X8 => ["r13", "rsi"];
        PackedDeinterleave3U8x16MemToRegs, X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS => ["r12", "xmm0", "xmm1", "xmm15"];
        PackedDeinterleave3U8x16MemToRegs, X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS => ["r13", "xmm13", "xmm14", "xmm15"];
        PackedDeinterleave3U8x16MemToRegs, X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS => ["rax", "xmm0", "xmm1", "xmm2"];
        PackedInterleave3U8x16RegsToMem, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM => ["rdi", "xmm0", "xmm2", "xmm14"];
        PackedInterleave3U8x16RegsToMem, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM => ["rax", "xmm0", "xmm2", "xmm14"];
        PackedInterleave3U8x16RegsToMem, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM => ["r12", "xmm13", "xmm14", "xmm15"];
        PackedInterleave3U8x16RegsToMem, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM => ["rdi", "xmm0", "xmm2", "xmm4"];
        PackedDeinterleave4U8x16MemToRegs, X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS => ["rdi", "xmm0", "xmm1", "xmm2", "xmm3"];
        PackedDeinterleave4U8x16MemToRegs, X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS => ["r13", "xmm12", "xmm13", "xmm14", "xmm15"];
        PackedInterleave4U8x16RegsToMem, X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM => ["r12", "xmm0", "xmm1", "xmm2", "xmm15"];
        PackedInterleave4U8x8RegsToMem, X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM => ["r13", "xmm12", "xmm13", "xmm14", "xmm15"];
    } {
        let encoded = form.check_fragile(register_names, None);
        encode_x86_64_selected_form_into(
            register_model,
            form.0,
            form.key(),
            &register_view_ids(register_names),
            &mut scratch,
        )
        .unwrap();
        assert_eq!(scratch.encoding, encoded, "{:?}", form.0);

        for effects in &catalogs {
            let alternative = &effects.declaration(constraint_key).unwrap().alternatives[0];
            assert_eq!(
                encoded.footprint().encoded.implicit_unit_clobbers,
                alternative.encoded.implicit_unit_clobbers,
                "{:?}",
                form.0
            );
            assert_eq!(
                encoded.footprint().encoded.memory,
                alternative.encoded.memory,
                "{:?}",
                form.0
            );
            let encoded_length = encoded.bytes().len() as u16;
            match alternative.size {
                MachineSizeKnowledge::ExactBytes(expected_bytes) => {
                    assert_eq!(encoded_length, expected_bytes, "{:?}", form.0);
                }
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes,
                    maximum_bytes,
                } => {
                    assert!(
                        encoded_length >= minimum_bytes,
                        "{:?}: {encoded_length} < {minimum_bytes}",
                        form.0
                    );
                    if let Some(maximum) = maximum_bytes {
                        assert!(
                            encoded_length <= maximum,
                            "{:?}: {encoded_length} > {maximum}",
                            form.0
                        );
                    }
                }
            }
        }
    }

    // Invalid early-clobber aliases and out-of-range lanes must reject.
    for &(form, register_names) in packed_cases! {
        PackedShuffleGeneralI16x8Reg { lanes } => ["xmm0", "xmm1", "xmm0"];
        PackedShuffleGeneralI16x8Reg { lanes: [16, 0, 0, 0, 0, 0, 0, 0] } => ["xmm0", "xmm1", "xmm2"];
        PackedDeinterleave3U8x16MemToRegs => ["rdi", "xmm0", "xmm0", "xmm1"];
        PackedDeinterleave4U8x16MemToRegs => ["rdi", "xmm0", "xmm1", "xmm2", "xmm1"];
    } {
        assert!(form.encode(register_names).is_err(), "{:?}", form.0);
    }
}

#[test]
fn packed_to_gpr64_and_high_to_gpr64_encode_vex_and_reject_bad_operands() {
    let cases: &[(PackedForm, &[&str], &[u8])] = golden_bytes! {
        PackedToGpr64 ["xmm0", "rax"] => [0xc4, 0xe1, 0xf9, 0x7e, 0xc0];
        PackedToGpr64 ["xmm15", "r12"] => [0xc4, 0x41, 0xf9, 0x7e, 0xfc];
        PackedHighToGpr64 ["xmm0", "rdx"] => [0xc4, 0xe3, 0xf9, 0x16, 0xc2, 0x01];
        PackedHighToGpr64 ["xmm15", "r12"] => [0xc4, 0x43, 0xf9, 0x16, 0xfc, 0x01];
        PackedMovemaskU8x16Reg ["xmm0", "rdx"] => [0xc5, 0xf9, 0xd7, 0xd0];
        PackedMovemaskU8x16Reg ["xmm15", "r12"] => [0xc4, 0x41, 0x79, 0xd7, 0xe7];
    };
    for &(form, register_names, expected) in cases {
        form.check_fragile(register_names, Some(expected));
    }
    for form in [
        packed_form!(PackedToGpr64),
        packed_form!(PackedHighToGpr64),
        packed_form!(PackedMovemaskU8x16Reg),
    ] {
        for register_names in [&["rax", "xmm0"][..], &["xmm0"]] {
            assert!(
                form.encode(register_names).is_err(),
                "{:?} {register_names:?}",
                form.0
            );
        }
    }
}

#[test]
fn packed_saturating_float_conversion_uses_sign_mismatch_for_positive_overflow() {
    // GNU as reference bytes. Exercise aliasing the input and the output.
    for &(form, register_names, expected) in golden_bytes! {
        PackedConvertF32x4ToI32x4SaturatingReg ["xmm0", "xmm0"] => [
            0xc5, 0xfa, 0x5b, 0xc8, 0xc5, 0xf8, 0xc2, 0xd0, 0x00, 0xc5, 0xf1, 0xdb, 0xca, 0xc5,
            0xf9, 0xdf, 0xd1, 0xc5, 0xe9, 0x72, 0xe2, 0x1f, 0xc5, 0xf1, 0xef, 0xc2,
        ];
        PackedConvertF32x8ToI32x8SaturatingReg ["ymm0", "ymm0"] => [
            0xc5, 0xfe, 0x5b, 0xc8, 0xc5, 0xfc, 0xc2, 0xd0, 0x00, 0xc5, 0xf5, 0xdb, 0xca, 0xc5,
            0xfd, 0xdf, 0xd1, 0xc5, 0xed, 0x72, 0xe2, 0x1f, 0xc5, 0xf5, 0xef, 0xc2,
        ];
    } {
        form.check_bits(register_names, expected);
    }
}

#[test]
fn packed_float_min_max_golden_masks() {
    // GNU as encodings with the destination aliasing the first operand.
    for &(form, register_names, expected) in golden_bytes! {
        PackedMaxF32x4Reg ["xmm0", "xmm1", "xmm0"] => [
            0xc5, 0xf8, 0x5f, 0xd1, 0xc5, 0xf0, 0x5f, 0xd8, 0xc5, 0xf8, 0xc2, 0xc0, 3, 0xc5,
            0xf0, 0xc2, 0xc9, 3, 0xc5, 0xf9, 0xdf, 0xc9, 0xc5, 0xf9, 0xeb, 0xdb, 0xc5, 0xf1,
            0xeb, 0xd2, 0xc5, 0xe9, 0xdb, 0xc3,
        ];
        PackedMinF64x2Reg ["xmm0", "xmm1", "xmm0"] => [
            0xc5, 0xf9, 0x5d, 0xd1, 0xc5, 0xf1, 0x5d, 0xd8, 0xc5, 0xf9, 0xc2, 0xc0, 3, 0xc5,
            0xf1, 0xc2, 0xc9, 3, 0xc5, 0xf9, 0xdf, 0xc9, 0xc5, 0xf9, 0xdf, 0xdb, 0xc5, 0xf1,
            0xdf, 0xd2, 0xc5, 0xe9, 0xeb, 0xc3,
        ];
    } {
        form.check_bits(register_names, expected);
    }
}

#[test]
fn packed_float_min_max_encode_and_validate_within_bounds() {
    for form in [
        packed_form!(PackedMinF32x4),
        packed_form!(PackedMaxF32x4),
        packed_form!(PackedMinF64x2),
        packed_form!(PackedMaxF64x2),
    ] {
        let encoded = form.check_roundtrip(&["rdi", "rsi", "rdx"]);
        assert!(
            (46..=56).contains(&encoded.bytes().len()),
            "{:?} len {}",
            form.0,
            encoded.bytes().len()
        );
    }
    for form in [
        packed_form!(PackedMinF32x4Reg),
        packed_form!(PackedMaxF32x4Reg),
        packed_form!(PackedMinF64x2Reg),
        packed_form!(PackedMaxF64x2Reg),
    ] {
        for register_names in [
            ["xmm0", "xmm1", "xmm0"],
            ["xmm1", "xmm0", "xmm4"],
            ["xmm4", "xmm5", "xmm12"],
            ["xmm1", "xmm1", "xmm2"],
            ["xmm0", "xmm0", "xmm3"],
        ] {
            let encoded = form.check_roundtrip(&register_names);
            assert!(
                (34..=48).contains(&encoded.bytes().len()),
                "{:?} {register_names:?} len {}",
                form.0,
                encoded.bytes().len()
            );
        }
    }
}

#[test]
fn packed_i16x8_mul_add_sub_and_widen_add_encode_and_validate() {
    for &(form, register_names) in packed_cases! {
        PackedMulAddI16x8Reg => ["xmm4", "xmm5", "xmm6", "xmm7"];
        PackedMulAddI16x8Reg => ["xmm0", "xmm1", "xmm2", "xmm2"];
        PackedMulSubI16x8Reg => ["xmm4", "xmm5", "xmm6", "xmm4"];
        PackedMulSubI16x8Reg => ["xmm0", "xmm1", "xmm2", "xmm2"];
        PackedWidenAddU8x8ToI16x8Reg => ["xmm4", "xmm5", "xmm6"];
        PackedWidenAddU8x8ToI16x8Reg => ["xmm0", "xmm1", "xmm1"];
        PackedWidenAddHighU8x16ToI16x8Reg => ["xmm4", "xmm5", "xmm6"];
        PackedWidenAddHighU8x16ToI16x8Reg => ["xmm0", "xmm1", "xmm1"];
        PackedWidenMulU8x8ToU16x8Reg => ["xmm4", "xmm5", "xmm6"];
        PackedWidenMulU8x8ToU16x8Reg => ["xmm0", "xmm1", "xmm1"];
        PackedWidenMulU8x8ToU16x8Reg => ["xmm4", "xmm4", "xmm4"];
        PackedWidenMulAddU8x8ToU16x8Reg => ["xmm4", "xmm5", "xmm6", "xmm7"];
        PackedWidenMulAddU8x8ToU16x8Reg => ["xmm0", "xmm1", "xmm2", "xmm2"];
        PackedWidenMulAddU8x8ToU16x8Reg => ["xmm0", "xmm0", "xmm1", "xmm1"];
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 0 } => ["xmm4", "xmm5"];
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 1 } => ["xmm0", "xmm0"];
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count: 6 } => ["xmm4", "xmm5"];
        PackedWidenAddU8x8ToI16x8 => ["r12", "r13", "rdi"];
        PackedWidenAddLowU8x16ToI16x8 => ["r12", "r13", "rdi"];
        PackedWidenAddHighU8x16ToI16x8 => ["r12", "r13", "rdi"];
        PackedUdotAddU8x16ToU32x4Reg => ["xmm6", "xmm7", "xmm8", "xmm9"];
        PackedUdotAddU8x16ToU32x4Reg => ["xmm6", "xmm7", "xmm8", "xmm8"];
        PackedUdotAddU8x16ToU32x4Reg => ["xmm6", "xmm6", "xmm7", "xmm6"];
        PackedSdotAddI8x16ToI32x4Reg => ["xmm6", "xmm7", "xmm8", "xmm9"];
        PackedSdotAddI8x16ToI32x4Reg => ["xmm6", "xmm7", "xmm8", "xmm8"];
        PackedSdotAddI8x16ToI32x4Reg => ["xmm6", "xmm6", "xmm6", "xmm6"];
        PackedUdotAddU8x16ToU32x4 => ["r12", "r13", "r14", "rdi"];
        PackedSdotAddI8x16ToI32x4 => ["r12", "r13", "r14", "rdi"];
    } {
        form.check_fragile(register_names, None);
    }
}

#[test]
fn i32x8_to_f32x8_uses_one_register_conversion() {
    for (registers, expected_bytes) in [
        (["ymm2", "ymm3"], &[0xc5, 0xfc, 0x5b, 0xda][..]),
        (["ymm10", "ymm15"], &[0xc4, 0x41, 0x7c, 0x5b, 0xfa]),
    ] {
        packed_form!(PackedConvertI32x8ToF32x8Reg).check_bytes(&registers, expected_bytes);
    }
}

#[test]
fn avx2_f32x8_min_max_and_converts_encode_validate_and_reject_bit_flips() {
    for &(form, register_names) in packed_cases! {
        PackedMinF32x8Reg => ["ymm0", "ymm1", "ymm2"];
        PackedMinF32x8Reg => ["ymm1", "ymm0", "ymm9"];
        PackedMinF32x8Reg => ["ymm8", "ymm0", "ymm8"];
        PackedMaxF32x8Reg => ["ymm4", "ymm5", "ymm6"];
        PackedMaxF32x8Reg => ["ymm1", "ymm0", "ymm12"];
        PackedConvertF32x8ToI32x8SaturatingReg => ["ymm0", "ymm4"];
        PackedConvertF32x8ToI32x8SaturatingReg => ["ymm9", "ymm11"];
        PackedConvertI32x8ToF32x8Reg => ["ymm2", "ymm3"];
        PackedConvertI32x8ToF32x8Reg => ["ymm10", "ymm15"];
    } {
        form.check_fragile(register_names, None);
    }
}

#[test]
fn packed_integer_ymm_forms_emit_one_instruction_with_exact_operands() {
    for &(form, register_names, expected) in golden_bytes! {
        PackedSaturatingAddU8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xdc, 0xc2];
        PackedSaturatingSubU8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xd8, 0xc2];
        PackedSaturatingAddI16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xed, 0xc2];
        PackedSaturatingSubI16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xe9, 0xc2];
        PackedSaturatingAddI8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xec, 0xc2];
        PackedSaturatingAddU16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xdd, 0xc2];
        PackedSaturatingSubU16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xd9, 0xc2];
        PackedCmpEqI16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0x75, 0xc2];
        PackedAddI64x4Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xd4, 0xc2];
        PackedSubI64x4Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xfb, 0xc2];
        PackedCmpEqI64x4Reg ["ymm1", "ymm2", "ymm0"] => [0xc4, 0xe2, 0x75, 0x29, 0xc2];
        PackedCmpGtI64x4Reg ["ymm1", "ymm2", "ymm0"] => [0xc4, 0xe2, 0x75, 0x37, 0xc2];
        PackedSaturatingSubI8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xe8, 0xc2];
        PackedMinI8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc4, 0xe2, 0x75, 0x38, 0xc2];
        PackedMaxI8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc4, 0xe2, 0x75, 0x3c, 0xc2];
        PackedCmpGtI8x32Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0x64, 0xc2];
        PackedAbsI8x32Reg ["ymm2", "ymm0"] => [0xc4, 0xe2, 0x7d, 0x1c, 0xc2];
    } {
        form.check_bits(register_names, expected);
    }
}

#[test]
fn vpmulhw_i16x16_and_vpmaddubsw_encode_zero_clobber() {
    for &(form, register_names, expected_bytes) in golden_bytes! {
        PackedMulHighI16x16Reg ["ymm1", "ymm2", "ymm0"] => [0xc5, 0xf5, 0xe5, 0xc2];
        PackedMulAddBytesU8I8SatToI16x8Reg ["xmm1", "xmm2", "xmm0"] =>
            [0xc4, 0xe2, 0x71, 0x04, 0xc2];
        PackedMulAddBytesU8I8SatToI16x16Reg ["ymm1", "ymm2", "ymm0"] =>
            [0xc4, 0xe2, 0x75, 0x04, 0xc2];
        PackedAlignRightBytesU8x32Reg { count: 5 } ["ymm1", "ymm2", "ymm0"] =>
            [0xc4, 0xe3, 0x75, 0x0f, 0xc2, 0x05];
        PackedPermute2x128I16x16Reg { imm: 0x31 } ["ymm1", "ymm2", "ymm0"] =>
            [0xc4, 0xe3, 0x75, 0x46, 0xc2, 0x31];
    } {
        let encoded = form.check_bytes(register_names, expected_bytes);
        let effects = &encoded.footprint().encoded;
        assert!(
            effects.implicit_unit_clobbers.is_empty(),
            "{:?} must have zero implicit clobbers",
            form.0
        );
        assert_eq!(effects.external_operand_reads, vec![0, 1], "{:?}", form.0);
        assert_eq!(effects.external_operand_writes, vec![2], "{:?}", form.0);
    }
}

#[test]
fn every_ternary_table_survives_xmm_destination_aliases() {
    for imm8 in 0..=255 {
        for (destination, swap) in [("xmm1", 0), ("xmm2", 1), ("xmm3", 2), ("xmm4", 0)] {
            let encoded = packed_form!(Vpternlogd128 { imm8 })
                .encode(&["xmm2", "xmm3", "xmm1", destination])
                .unwrap();
            let bytes = encoded.bytes();
            if destination == "xmm4" {
                assert!(bytes.len() > 7);
            } else {
                assert_eq!(bytes.len(), 7);
            }
            for triple in 0..8 {
                let mut inputs = [1, 2, 3];
                inputs.swap(0, swap);
                let mut index = 0;
                for source in inputs {
                    index = 2 * index + ((triple >> (3 - source)) & 1);
                }
                assert_eq!((bytes.last().unwrap() >> index) & 1, (imm8 >> triple) & 1);
            }
        }
    }
}

#[test]
fn avx2_movemask_u8x32_srl_i16x16_and_popcnt_encode_and_validate() {
    for &(form, register_names, expected_bytes) in golden_bytes! {
        PackedMovemaskU8x32Reg ["ymm6", "r8"] => [0xc5, 0x7d, 0xd7, 0xc6];
        PackedMovemaskU8x32Reg ["ymm0", "rax"] => [0xc5, 0xfd, 0xd7, 0xc0];
        PackedSrlI16x16Reg { count: 4 } ["ymm6", "ymm6"] => [0xc5, 0xcd, 0x71, 0xd6, 0x04];
        Sse42CountOnesU64 ["rdx", "rdx"] => [0xf3, 0x48, 0x0f, 0xb8, 0xd2];
        Sse42CountOnesU32 ["rdi", "rax"] => [0xf3, 0x0f, 0xb8, 0xc7];
    } {
        form.check_bytes(register_names, expected_bytes);
    }

    // Baseline SSE2 SWAR CountOnesU64 / CountOnesU32 across aliasing and high registers
    for form in [packed_form!(CountOnesU64), packed_form!(CountOnesU32)] {
        for register_names in [
            ["rax", "rax"],
            ["rdi", "rsi"],
            ["r8", "r15"],
            ["rcx", "rdx"],
        ] {
            form.check_roundtrip(&register_names);
        }
    }
}

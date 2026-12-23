// Target machine-effect catalog declarations (`MachineEffectCatalog`,
// `PreparedMachineEffectCatalog`), semantic kind inventory
// (`MachineSemanticKind`), alternative families (`MachineAlternativeFamily`),
// and catalog admission (`validate_machine_effect_catalog`).
//
// Each `MachineEffectDeclaration` pairs one `MachineSemanticKind` with its
// target `RegisterConstraintKey`, its declared barrier/memory/trap/call/cleanup
// surface, and one or more `MachineAlternative` encodings. `MachineSemanticKind::ALL`
// concatenates fixed variants, carrier families, and dynamic form tables
// (`TrappingForm`, `AtomicForm`, `IeeeFloatArithmeticForm`,
// `FloatResultPolicyForm`, `AccessorScalarForm`) into a single compile-time
// sorted array so catalog rosters and identity hashes stay canonical without
// runtime sorting.

// Trusted compiler-owned ISA builders obtain a process-cached
// `Arc<PreparedMachineEffectCatalog>` via `canonical_machine_effect_catalog`,
// avoiding redundant catalog construction and hashing per compile. Separately
// supplied or untrusted catalogs must enter through
// `validate_isa_machine_effect_catalog`, which runs `validate_machine_effect_catalog`
// (roster, duplicate-key, and per-declaration admission checks) and compares the
// result against the canonical target catalog.

mod constraint_keys;
mod identity;
mod implicit_state;
pub use implicit_state::ImplicitMachineState;
#[path = "validation/validation.rs"]
mod validation;

use register_model::PreparedRegisterConstraintCatalog;

use validation::validate_declaration;

use crate::{
    AccessorScalarForm, AtomicForm, FloatResultPolicyForm, IeeeFloatArithmeticForm,
    SaturatingCarrier, SelectedConstraintKeys, TrappingForm,
};
pub use identity::{
    MachineIdentityBytes, alternative_family_tag, encode_machine_alternative_identity,
    encode_machine_alternative_key_identity, encode_machine_encoded_effects_identity,
    machine_effect_catalog_identity, saturating_family_tag, trapping_family_tag,
};
use register_model::RegisterConstraintFamily::SystemCall;
use register_model::find_register_constraint;
use register_model::{RegisterConstraintCatalogIdentity, RegisterConstraintKey, RegisterViewId};
use target::NativeTarget;

pub fn validate_machine_effect_catalog(
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: MachineEffectCatalog,
) -> Result<PreparedMachineEffectCatalog, MachineEffectCatalogValidationError> {
    if catalog.target.architecture != constraints.architecture() {
        return Err(MachineEffectCatalogValidationError::TargetArchitectureMismatch);
    }
    if catalog.register_constraints != constraints.identity() {
        return Err(MachineEffectCatalogValidationError::RegisterConstraintRootMismatch);
    }
    let mut selected = catalog.selected_keys.in_identity_order();
    if catalog.selected_keys.invoke_no_normal != catalog.selected_keys.ordinary_call_constraints() {
        return Err(MachineEffectCatalogValidationError::DeclarationRosterMismatch);
    }
    selected.sort_unstable();
    if selected.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(MachineEffectCatalogValidationError::DuplicateSelectedConstraintKey);
    }
    if catalog
        .declarations
        .windows(2)
        .any(|pair| pair[0].semantic > pair[1].semantic)
    {
        return Err(MachineEffectCatalogValidationError::NonCanonicalDeclarations);
    }
    let expected = catalog.selected_keys.declaration_keys();
    if catalog.declarations.len() != expected.len()
        || catalog
            .declarations
            .iter()
            .zip(&expected)
            .any(|(actual, (semantic, constraint))| {
                actual.semantic != *semantic || actual.constraint != *constraint
            })
    {
        return Err(MachineEffectCatalogValidationError::DeclarationRosterMismatch);
    }
    for declaration in &catalog.declarations {
        let row =
            find_register_constraint(&constraints.catalog().constraints, declaration.constraint)
                .ok_or(MachineEffectCatalogValidationError::UnknownConstraint(
                    declaration.semantic,
                ))?;
        validate_declaration(catalog.target.architecture, row, declaration)?;
    }
    let identity = machine_effect_catalog_identity(&catalog);
    Ok(PreparedMachineEffectCatalog { catalog, identity })
}

crate::identity::sha256_identity!(MachineEffectCatalogIdentity);

macro_rules! machine_semantic_kinds {
    (@count fixed $variant:ident) => { 1usize };
    (@count family $variant:ident($carrier:ident)) => { $carrier::ALL.len() };
    (@count dynamic $variant:ident($form:ident)) => { 0usize };
    (@entry ($fixed:ident, $index:ident) fixed $variant:ident) => {{
        $fixed[$index] = Self::$variant;
        $index += 1;
    }};
    (@entry ($fixed:ident, $index:ident) family $variant:ident($carrier:ident)) => {{
        let mut carrier = 0usize;
        while carrier < $carrier::ALL.len() {
            $fixed[$index] = Self::$variant($carrier::ALL[carrier]);
            $index += 1;
            carrier += 1;
        }
    }};
    (@entry ($fixed:ident, $index:ident) dynamic $variant:ident($form:ident)) => {};
    ($( { $(#[$doc:meta])* $kind:ident $variant:ident $(($payload:ident))? } ),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum MachineSemanticKind {
            $( $(#[$doc])* $variant $(($payload))?, )*
        }

        impl MachineSemanticKind {
            pub const fn indexed_load_bytes(self) -> Option<u16> {
                match self { Self::Load8Indexed | Self::LoadIndexed8 => Some(1), Self::Load16Indexed | Self::LoadIndexed16 => Some(2), Self::Load32Indexed | Self::LoadIndexed32 => Some(4), Self::Load64Indexed | Self::LoadIndexed64 => Some(8), _ => None }
            }
            #[allow(unused_assignments)]
            const FIXED: [Self; 0 $(+ machine_semantic_kinds!(@count $kind $variant $(($payload))?))*] = {
                let mut fixed = [Self::Crash; 0 $(+ machine_semantic_kinds!(@count $kind $variant $(($payload))?))*];
                let mut index = 0usize;
                $( machine_semantic_kinds!(@entry (fixed, index) $kind $variant $(($payload))?); )*
                fixed
            };
        }
    };
}

machine_semantic_kinds! {
    { fixed Crash },
    { fixed PrivilegedCrash },
    { fixed PackedAddI16x8 },
    { fixed PackedSubI16x8 },
    { fixed PackedShuffleI16x8 },
    { fixed PackedShuffleGeneralI16x8 },
    { fixed PackedShiftRightArithmeticI16x8 },
    { fixed PackedWidenU8x8ToI16x8 },
    { fixed PackedNarrowI16x8ToU8x8Saturating },
    { fixed PackedLoadI16x4ZeroExtend },
    { fixed PackedWidenU8x4ToI16x8 },
    { fixed PackedNarrowI16x8ToU8x4Saturating },
    { fixed PackedAddU8x16 },
    { fixed PackedMinI16x8 },
    { fixed PackedCmpGtI16x8 },
    { fixed PackedBitAndI16x8 },
    { fixed PackedBitAndNotI16x8 },
    { fixed PackedAbsI16x8 },
    { fixed PackedAbsI8x16 },
    { fixed PackedAbsI32x4 },
    { fixed PackedSqrtF32x4 },
    { fixed PackedSqrtF64x2 },
    { fixed PackedConvertI32x4ToF32x4 },
    { fixed PackedConvertF32x4ToI32x4Saturating },
    { fixed PackedAlignRightBytesU8x16 },
    { fixed PackedShiftLeftI16x8 },
    { fixed PackedShiftRightLogicalI16x8 },
    { fixed PackedShiftLeftU64x2 },
    { fixed PackedShiftRightLogicalU64x2 },
    { fixed PackedShiftLeftBytesU8x16 },
    { fixed PackedShiftRightBytesU8x16 },
    { fixed PackedShuffleU32x4 },
    { fixed PackedLoad128 },
    { fixed PackedStore128 },
    { fixed PackedUdotAddU8x16ToU32x4 },
    { fixed PackedSdotAddI8x16ToI32x4 },
    { fixed PackedUsdotAddU8I8x16ToI32x4 },
    { fixed PackedLoad64ZeroExtend },
    { fixed PackedStore64 },
    { fixed PackedLoad32ZeroExtend },
    { fixed PackedStore32 },
    { fixed PackedLoad32ZeroExtendIndexed },
    { fixed PackedLoad32ScaledIndexed },
    { fixed PackedStore32Indexed },
    { fixed PackedLoad64ZeroExtendIndexed },
    { fixed PackedLoad128Indexed },
    { fixed PackedStore128Indexed },
    { fixed PackedLoad256Indexed },
    { fixed PackedStore256Indexed },
    { fixed PackedStore64Indexed },
    { fixed PackedLoad128Pair },
    { fixed PackedStore128Pair },
    { fixed PackedMaterializeZero },
    { fixed PackedFromGpr64ZeroExtend },
    { fixed PackedBroadcastGpr },
    { fixed PackedToGpr64 },
    { fixed PackedHighToGpr64 },
    { fixed PackedMovemaskU8x16Reg },
    { fixed PackedMovemaskU8x32Reg },
    { fixed PackedMovemaskU32x4Reg },
    { fixed PackedMovemaskU64x2Reg },
    { fixed Float64ToVector128 },
    { fixed Vector128ToFloat64 },
    { fixed MaterializeScalarFloatImmediate },
    { fixed PackedFromGpr64Pair },
    { fixed PackedAddI16x8Reg },
    { fixed PackedSubI16x8Reg },
    { fixed PackedShiftRightArithmeticI16x8Reg },
    { fixed PackedShuffleI16x8Reg },
    { fixed PackedWidenU8x8ToI16x8Reg },
    { fixed PackedWidenHighU8x16ToI16x8Reg },
    { fixed PackedNarrowI16x8ToU8x8SaturatingReg },
    { fixed PackedAddU8x16Reg },
    { fixed PackedMinI16x8Reg },
    { fixed PackedCmpGtI16x8Reg },
    { fixed PackedBitAndI16x8Reg },
    { fixed PackedBitAndNotI16x8Reg },
    { fixed PackedAbsI16x8Reg },
    { fixed PackedAbsI8x16Reg },
    { fixed PackedAbsI32x4Reg },
    { fixed PackedSqrtF32x4Reg },
    { fixed PackedSqrtF64x2Reg },
    { fixed PackedConvertI32x4ToF32x4Reg },
    { fixed PackedConvertF16x4ToF32x4Reg },
    { fixed PackedConvertF32x4ToF16x4Reg },
    { fixed PackedConvertF32x4ToI32x4SaturatingReg },
    { fixed PackedAlignRightBytesU8x16Reg },
    { fixed PackedShiftLeftI16x8Reg },
    { fixed PackedShiftRightLogicalI16x8Reg },
    { fixed PackedShiftLeftU64x2Reg },
    { fixed PackedShiftRightLogicalU64x2Reg },
    { fixed PackedShiftLeftBytesU8x16Reg },
    { fixed PackedShiftRightBytesU8x16Reg },
    { fixed PackedShuffleU32x4Reg },
    { fixed PackedAddU32x4 },
    { fixed PackedUdotU8x16ToU32x4 },
    { fixed PackedBitXorU64x2 },
    { fixed PackedClmulStepU64x2 },
    { fixed PackedAesEncryptRound },
    { fixed PackedAesEncryptLastRound },
    { fixed PackedAesDecryptRound },
    { fixed PackedAesDecryptLastRound },
    { fixed PackedSha256Message1 },
    { fixed PackedSha256Message2 },
    { fixed PackedAddF32x4 },
    { fixed PackedIntegerBinary512 },
    { fixed PackedIntegerUnary512 },
    { fixed PackedInsertHigh256Of512Reg },
    { fixed PackedVexShiftLeftUniformI16x8Reg },
    { fixed PackedExtract256Of512Reg },
    { fixed PackedWidenU8x32ToI16x32Reg },
    { fixed PackedBroadcastGpr512 },
    { fixed PackedAddF32x16 },
    { fixed PackedSubF32x4 },
    { fixed PackedMulF32x4 },
    { fixed PackedMulF32x16 },
    { fixed PackedFmaF32x4 },
    { fixed PackedUsdotAddU8I8x64ToI32x16 },
    { fixed Vpternlogd128 },
    { fixed Vpternlogd256 },
    { fixed Vpternlogd512 },
    { fixed PackedFmaF32x16 },
    { fixed PackedSha256Rounds2 },
    { fixed PackedFmaF64x2 },
    { fixed PackedTableLookup2U8x16 },
    { fixed PackedAbsDiffI16x8 },
    { fixed PackedMulI16x8 },
    { fixed PackedTblU8x16 },
    { fixed PackedBitOrU8x16 },
    { fixed PackedMulI32x4 },
    { fixed PackedShiftRightArithmeticI32x4 },
    { fixed PackedWidenI16x4ToI32x4 },
    { fixed PackedNarrowI32x4ToI16x4Saturating },
    { fixed PackedSubI32x4 },
    { fixed PackedPackI32x4PairToI16x8Saturating },
    { fixed PackedDeinterleave3U8x16 },
    { fixed PackedInterleave3U8x16 },
    { fixed PackedDeinterleave4U8x16 },
    { fixed PackedInterleave4U8x16 },
    { fixed PackedInterleave4U8x8 },
    { fixed PackedConcatU8x8 },
    { fixed PackedWidenAddU8x8ToI16x8 },
    { fixed PackedWidenAddLowU8x16ToI16x8 },
    { fixed PackedWidenAddHighU8x16ToI16x8 },
    { fixed PackedNarrowPairI16x8ToU8x16Saturating },
    { fixed PackedWidenDupU8x4ToI16x8 },
    { fixed PackedRoundingShiftRightArithmeticI32x4 },
    { fixed PackedWidenLowI16x8ToI32x4 },
    { fixed PackedWidenHighI16x8ToI32x4 },
    { fixed PackedCmpEqU8x16 },
    { fixed PackedCmpGtI8x16 },
    { fixed PackedBitAndU8x16 },
    { fixed PackedMovemaskU8x16 },
    { fixed PackedMovemaskU32x4 },
    { fixed PackedMovemaskU64x2 },
    { fixed PackedShiftLeftU32x4 },
    { fixed PackedShiftRightLogicalU32x4 },
    { fixed PackedBitAndU32x4 },
    { fixed PackedBitAndNotU32x4 },
    { fixed PackedBitXorU32x4 },
    { fixed PackedBitOrU32x4 },
    { fixed PackedSubU8x16 },
    { fixed PackedMinU8x16 },
    { fixed PackedMaxU8x16 },
    { fixed PackedCmpEqU32x4 },
    { fixed PackedCmpGtI32x4 },
    { fixed PackedDivF32x4 },
    { fixed PackedAddF64x2 },
    { fixed PackedSubF64x2 },
    { fixed PackedMulF64x2 },
    { fixed PackedDivF64x2 },
    { fixed PackedMinF32x4 },
    { fixed PackedMaxF32x4 },
    { fixed PackedMinF64x2 },
    { fixed PackedMaxF64x2 },
    { fixed PackedNegF32x4 },
    { fixed PackedBitSelectF32x4 },
    { fixed PackedCmpEqF32x4 },
    { fixed PackedCmpLtF32x4 },
    { fixed PackedCmpLeF32x4 },
    { fixed PackedCmpEqF64x2 },
    { fixed PackedCmpLtF64x2 },
    { fixed PackedCmpLeF64x2 },
    { fixed PackedMulHighI16x8 },
    { fixed PackedMulHighRoundScaleI16x8 },
    { fixed PackedAddU64x2 },
    { fixed PackedSubU64x2 },
    { fixed PackedMaxI16x8 },
    { fixed PackedCmpEqI16x8 },
    { fixed PackedSaturatingAddU8x16 },
    { fixed PackedSaturatingSubU8x16 },
    { fixed PackedSaturatingAddI8x16 },
    { fixed PackedSaturatingSubI8x16 },
    { fixed PackedSaturatingAddI16x8 },
    { fixed PackedSaturatingSubI16x8 },
    { fixed PackedSaturatingAddU16x8 },
    { fixed PackedSaturatingSubU16x8 },
    { fixed PackedMinI8x16 },
    { fixed PackedMaxI8x16 },
    { fixed PackedMinU16x8 },
    { fixed PackedMaxU16x8 },
    { fixed PackedMinI32x4 },
    { fixed PackedMaxI32x4 },
    { fixed PackedMinU32x4 },
    { fixed PackedMaxU32x4 },
    { fixed PackedAvgU8x16 },
    { fixed PackedAvgU16x8 },
    { fixed PackedMulHighU16x8 },
    { fixed PackedMulAddWordsToI32x4 },
    { fixed PackedMulAddBytesU8I8SatToI16x8 },
    { fixed PackedCmpEqU64x2 },
    { fixed PackedCmpGtI64x2 },
    { fixed PackedAddU32x4Reg },
    { fixed PackedUdotU8x16ToU32x4Reg },
    { fixed PackedBitXorU64x2Reg },
    { fixed PackedClmulStepU64x2Reg },
    { fixed PackedClmulXorU64x2Reg },
    { fixed PackedAddF32x4Reg },
    { fixed ScalarFloatBinaryReg },
    { fixed ScalarFloatUnaryReg },
    { fixed ScalarFloatCompareReg },
    { fixed ScalarFloatCompareFlags },
    { fixed SelectI64 },
    { fixed CopyFloat64 },
    { fixed PackedSubF32x4Reg },
    { fixed PackedMulF32x4Reg },
    { fixed PackedFmaF32x4Reg },
    { fixed PackedFmaF64x2Reg },
    { fixed PackedTableLookup2U8x16Reg },
    { fixed PackedAbsDiffI16x8Reg },
    { fixed PackedDifferenceReg },
    { fixed PackedBitSelectI16x8Reg },
    { fixed PackedMulI16x8Reg },
    { fixed PackedTblU8x16Reg },
    { fixed PackedSanitizeTblIndicesU8x16Reg },
    { fixed PackedTblU8x16RawReg },
    { fixed PackedBitOrU8x16Reg },
    { fixed PackedMulI32x4Reg },
    { fixed PackedShiftRightArithmeticI32x4Reg },
    { fixed PackedWidenI16x4ToI32x4Reg },
    { fixed PackedNarrowI32x4ToI16x4SaturatingReg },
    { fixed PackedNarrowI32x4ToI16x4WrappingReg },
    { fixed PackedSubI32x4Reg },
    { fixed PackedPackI32x4PairToI16x8SaturatingReg },
    { fixed PackedNarrowPairI16x8ToU8x16SaturatingReg },
    { fixed PackedWidenDupU8x4ToI16x8Reg },
    { fixed PackedRoundingShiftRightArithmeticI32x4Reg },
    { fixed PackedWidenLowI16x8ToI32x4Reg },
    { fixed PackedWidenHighI16x8ToI32x4Reg },
    { fixed PackedCmpEqU8x16Reg },
    { fixed PackedCmpGtI8x16Reg },
    { fixed PackedBitAndU8x16Reg },
    { fixed PackedShiftLeftU32x4Reg },
    { fixed PackedShiftRightLogicalU32x4Reg },
    { fixed PackedBitAndU32x4Reg },
    { fixed PackedBitAndNotU32x4Reg },
    { fixed PackedBitXorU32x4Reg },
    { fixed PackedBitOrU32x4Reg },
    { fixed PackedSubU8x16Reg },
    { fixed PackedMinU8x16Reg },
    { fixed PackedMaxU8x16Reg },
    { fixed PackedCmpEqU32x4Reg },
    { fixed PackedCmpGtI32x4Reg },
    { fixed PackedDivF32x4Reg },
    { fixed PackedAddF64x2Reg },
    { fixed PackedSubF64x2Reg },
    { fixed PackedMulF64x2Reg },
    { fixed PackedDivF64x2Reg },
    { fixed PackedMinF32x4Reg },
    { fixed PackedMaxF32x4Reg },
    { fixed PackedMinF64x2Reg },
    { fixed PackedMaxF64x2Reg },
    { fixed PackedNegF32x4Reg },
    { fixed PackedBitSelectF32x4Reg },
    { fixed PackedCmpEqF32x4Reg },
    { fixed PackedCmpLtF32x4Reg },
    { fixed PackedCmpLeF32x4Reg },
    { fixed PackedCmpEqF64x2Reg },
    { fixed PackedCmpLtF64x2Reg },
    { fixed PackedCmpLeF64x2Reg },
    { fixed PackedMulHighI16x8Reg },
    { fixed PackedMulHighRoundScaleI16x8Reg },
    { fixed PackedMulHighRoundScaleI16x8RawReg },
    { fixed PackedAddU64x2Reg },
    { fixed PackedSubU64x2Reg },
    { fixed PackedMaxI16x8Reg },
    { fixed PackedCmpEqI16x8Reg },
    { fixed PackedSaturatingAddU8x16Reg },
    { fixed PackedSaturatingSubU8x16Reg },
    { fixed PackedSaturatingAddI8x16Reg },
    { fixed PackedSaturatingSubI8x16Reg },
    { fixed PackedSaturatingAddI16x8Reg },
    { fixed PackedSaturatingSubI16x8Reg },
    { fixed PackedSaturatingAddU16x8Reg },
    { fixed PackedSaturatingSubU16x8Reg },
    { fixed PackedMinI8x16Reg },
    { fixed PackedMaxI8x16Reg },
    { fixed PackedMinU16x8Reg },
    { fixed PackedMaxU16x8Reg },
    { fixed PackedMinI32x4Reg },
    { fixed PackedMaxI32x4Reg },
    { fixed PackedMinU32x4Reg },
    { fixed PackedMaxU32x4Reg },
    { fixed PackedAvgU8x16Reg },
    { fixed PackedAvgU16x8Reg },
    { fixed PackedMulHighU16x8Reg },
    { fixed PackedMulAddWordsToI32x4Reg },
    { fixed PackedMulAddBytesU8I8SatToI16x8Reg },
    { fixed PackedCmpEqU64x2Reg },
    { fixed PackedCmpGtI64x2Reg },
    { fixed PackedMulAddI32x4Reg },
    { fixed PackedMulAddI16x8Reg },
    { fixed PackedMulSubI16x8Reg },
    { fixed PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg },
    { fixed PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg },
    { fixed PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg },
    { fixed PackedCopy128Reg },
    { fixed VZeroUpper },
    { fixed PackedLoad512 },
    { fixed PackedLoad256 },
    { fixed PackedStore512 },
    { fixed PackedStore256 },
    { fixed PackedCopy512Reg },
    { fixed PackedCopy256Reg },
    { fixed PackedMaterializeZero256 },
    { fixed PackedMaterializeZero512 },
    { fixed PackedBroadcastGpr256 },
    { fixed PackedSplatF32x8Reg },
    { fixed PackedAddF32x8Reg },
    { fixed PackedSubF32x8Reg },
    { fixed PackedMulF32x8Reg },
    { fixed PackedFmaF32x8Reg },
    { fixed PackedSdotAddI8x32ToI32x8Reg },
    { fixed PackedUsdotAddU8I8x32ToI32x8Reg },
    { fixed PackedAvxVnniDotAddU8I8x32Reg },
    { fixed PackedConvertF16x8ToF32x8Reg },
    { fixed PackedConvertF32x8ToF16x8Reg },
    { fixed PackedHsumF32x8ToF32Reg },
    { fixed PackedAddI16x16Reg },
    { fixed PackedSubI16x16Reg },
    { fixed PackedMaddI16x16ToI32x8Reg },
    { fixed PackedAddI32x8Reg },
    { fixed PackedSubI32x8Reg },
    { fixed PackedMulI32x8Reg },
    { fixed PackedPackI32x8ToI16x16Reg },
    { fixed PackedNarrowI16x16ToU8x32Reg },
    { fixed PackedSraI16x16Reg },
    { fixed PackedSraI32x8Reg },
    { fixed PackedSllI32x8Reg },
    { fixed PackedMinI32x8Reg },
    { fixed PackedMaxI32x8Reg },
    { fixed PackedSrlI32x8Reg },
    { fixed PackedPermuteVarI32x8Reg },
    { fixed PackedMinI16x16Reg },
    { fixed PackedMaxI16x16Reg },
    { fixed PackedSllI16x16Reg },
    { fixed PackedSrlI16x16Reg },
    { fixed PackedMinF32x8Reg },
    { fixed PackedMaxF32x8Reg },
    { fixed PackedConvertF32x8ToI32x8SaturatingReg },
    { fixed PackedConvertI32x8ToF32x8Reg },
    { fixed PackedCmpGtI16x16Reg },
    { fixed PackedCmpF32x8Reg },
    { fixed PackedAndNotU8x32Reg },
    { fixed PackedAbsDiffI16x16Reg },
    { fixed PackedWidenU8x16ToI16x16Reg },
    { fixed PackedWidenI16x8ToI32x8Reg },
    { fixed PackedAddU8x32Reg },
    { fixed PackedSubU8x32Reg },
    { fixed PackedSaturatingAddU8x32Reg },
    { fixed PackedSaturatingSubU8x32Reg },
    { fixed PackedSaturatingAddI16x16Reg },
    { fixed PackedSaturatingSubI16x16Reg },
    { fixed PackedXorU8x32Reg },
    { fixed PackedAndU8x32Reg },
    { fixed PackedOrU8x32Reg },
    { fixed PackedSaturatingAddI8x32Reg },
    { fixed PackedSaturatingAddU16x16Reg },
    { fixed PackedSaturatingSubU16x16Reg },
    { fixed PackedCmpEqI16x16Reg },
    { fixed PackedAddI64x4Reg },
    { fixed PackedSubI64x4Reg },
    { fixed PackedCmpEqI64x4Reg },
    { fixed PackedCmpGtI64x4Reg },
    { fixed PackedSaturatingSubI8x32Reg },
    { fixed PackedMinI8x32Reg },
    { fixed PackedMaxI8x32Reg },
    { fixed PackedCmpGtI8x32Reg },
    { fixed PackedMinU8x32Reg },
    { fixed PackedShuffleBytesU8x32Reg },
    { fixed PackedMaxU8x32Reg },
    { fixed PackedEqualU8x32Reg },
    { fixed PackedUnpackLowWordsI16x16Reg },
    { fixed PackedUnpackHighWordsI16x16Reg },
    { fixed PackedPackInLanesI32x8ToI16x16Reg },
    { fixed PackedUnpackLowDoublewordsI16x16Reg },
    { fixed PackedUnpackHighDoublewordsI16x16Reg },
    { fixed PackedUnpackLowQuadwordsI16x16Reg },
    { fixed PackedUnpackHighQuadwordsI16x16Reg },
    { fixed PackedNarrowPairInLanesI16x16ToU8x32Reg },
    { fixed PackedBroadcastLoad64To256 },
    { fixed PackedBroadcastLoad128To256 },
    { fixed PackedExtractLow128Of256Reg },
    { fixed PackedExtractHigh128Of256Reg },
    { fixed PackedBlendHalvesI256Reg },
    { fixed PackedInsertHigh128Of256Reg },
    { fixed PackedWidenLowInLanesU8x32Reg },
    { fixed PackedWidenHighInLanesU8x32Reg },
    { fixed PackedMulI16x16Reg },
    { fixed PackedMulHighI16x16Reg },
    { fixed PackedMulHighRoundScaleI16x16Reg },
    { fixed PackedMulHighRoundScaleI16x16RawReg },
    { fixed PackedMulAddBytesU8I8SatToI16x16Reg },
    { fixed PackedAlignRightBytesU8x32Reg },
    { fixed PackedPermute2x128I16x16Reg },
    { fixed PackedWidenU8x8ToI32x8Reg },
    { fixed PackedUnpackLowBytesU8x32Reg },
    { fixed PackedUnpackHighBytesU8x32Reg },
    { fixed PackedUnpackLowBytesU8x16Reg },
    { fixed PackedUnpackHighBytesU8x16Reg },
    { fixed PackedConcatU8x8Reg },
    { fixed PackedWidenAddU8x8ToI16x8Reg },
    { fixed PackedWidenAddHighU8x16ToI16x8Reg },
    { fixed PackedWidenMulU8x8ToU16x8Reg },
    { fixed PackedWidenMulHighU8x16ToU16x8Reg },
    { fixed PackedWidenMulAddU8x8ToU16x8Reg },
    { fixed PackedWidenMulAddHighU8x16ToU16x8Reg },
    { fixed PackedWidenMulI16x4ToI32x4Reg },
    { fixed PackedWidenMulHighI16x8ToI32x4Reg },
    { fixed PackedWidenMulAddI16x4ToI32x4Reg },
    { fixed PackedWidenMulAddHighI16x8ToI32x4Reg },
    { fixed PackedUdotAddU8x16ToU32x4Reg },
    { fixed PackedSdotAddI8x16ToI32x4Reg },
    { fixed PackedUsdotAddU8I8x16ToI32x4Reg },
    { fixed PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg },
    { fixed PackedCmpGeU16x8Reg },
    { fixed PackedCmpGtU16x8Reg },
    { fixed PackedSubHalvingU16x8Reg },
    { fixed PackedShiftLanesI16x8Reg },
    { fixed PackedShiftLeftUniformI16x8Reg },
    { fixed PackedSseBinary128Reg },
    { fixed PackedSseUnary128Reg },
    { fixed PackedSseMaterializeZero },
    { fixed PackedSadU8x32Reg },
    { fixed PackedAbsI8x32Reg },
    { fixed PackedAbsI16x16Reg },
    { fixed PackedAbsI32x8Reg },
    { fixed PackedMinU16x16Reg },
    { fixed PackedMaxU16x16Reg },
    { fixed PackedMinU32x8Reg },
    { fixed PackedMaxU32x8Reg },
    { fixed PackedShiftLanesU16x8Reg },
    { fixed PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg },
    { fixed PackedAbsF32x4Reg },
    { fixed PackedAbsF64x2Reg },
    { fixed PackedNegF64x2Reg },
    { fixed PackedReduceIntReg },
    { fixed PackedReduceFloatReg },
    { fixed PackedShuffleGeneralI16x8Reg },
    { fixed PackedDeinterleave3U8x16MemToRegs },
    { fixed PackedInterleave3U8x16RegsToMem },
    { fixed PackedDeinterleave4U8x16MemToRegs },
    { fixed PackedInterleave4U8x16RegsToMem },
    { fixed PackedInterleave4U8x8RegsToMem },
    { fixed CopyBytes },
    { fixed VectorCopyBytes },
    { fixed StreamingCopy },
    { fixed Bmi1AndnI64 },
    { fixed Bmi1BlsrI64 },
    { fixed Bmi2BzhiU64 },
    { fixed BitwiseAndI64 },
    { fixed BitwiseXorI64 },
    { fixed CallAggregate },
    { fixed ReturnAggregate },
    { fixed HostedExitProcessI32 },
    { fixed LoadPacked3 },
    { fixed LoadPacked5 },
    { fixed LoadPacked6 },
    { fixed LoadPacked7 },
    { fixed StorePacked },
    { fixed Load8 },
    { fixed Load16 },
    { fixed Load32 },
    { fixed Float32ToBits },
    { fixed Float64ToBits },
    { fixed BitsToFloat32 },
    { fixed BitsToFloat64 },
    { fixed Load8Indexed },
    { fixed Load16Indexed },
    { fixed Load32Indexed },
    { fixed Load64Indexed },
    { fixed LoadIndexed8 },
    { fixed LoadIndexed16 },
    { fixed LoadIndexed32 },
    { fixed LoadIndexed64 },
    { fixed StoreIndexed },
    { fixed CompareMemI64 },
    { fixed CompareMemByteImmediate },
    { fixed CompareMemI64Immediate },
    { fixed AddMemI64 },
    { fixed CompareI64Zero },
    { fixed MaterializeI64 },
    { fixed CopyI64 },
    { fixed ExactAddI64 },
    { fixed ExactAddI64Immediate },
    { fixed ExactSubtractI64 },
    { fixed ExactDivideU64 },
    { fixed MultiplyHighU64 },
    { fixed MultiplyHighI64 },
    { fixed ExactMultiplyI64Immediate },
    { fixed WrappingMultiplyI64Immediate },
    { fixed ExactSubtractI64Immediate },
    { fixed WrappingSubtractI64Immediate },
    { fixed ShiftLeftI64Immediate },
    { fixed ShiftRightU64Immediate },
    { fixed ShiftRightI64Immediate },
    { fixed RotateRightI64Immediate },
    { fixed RotateRightI32Immediate },
    { fixed BitwiseAndI64Mask },
    { fixed ExtractBitsU64 },
    { fixed WrappingAddI64Immediate },
    { fixed BitwiseAndI64Immediate },
    { fixed BitwiseOrI64Immediate },
    { fixed BitwiseXorI64Immediate },
    { fixed ConditionalBranchNonZero },
    { fixed ConditionalBranchZero },
    { fixed BranchIfNonZeroI64 },
    { fixed BranchIfZeroI64 },
    { fixed ReturnScalar },
    { fixed ReturnUnit },
    { fixed CompareI64 },
    { fixed CompareShiftedI64 },
    { fixed CompareShiftedI32 },
    { fixed TestShiftedI64 },
    { fixed TestShiftedI32 },
    { fixed CompareI64Immediate },
    { fixed ConditionalCompareI64 },
    { fixed ConditionalCompareI64Immediate },
    { fixed ConditionalBranchU64LessThan },
    { fixed ConditionalBranchI64LessThan },
    { fixed ConditionalBranchU64GreaterOrEqual },
    { fixed ConditionalBranchI64GreaterOrEqual },
    { fixed ConditionalBranchU64LessOrEqual },
    { fixed ConditionalBranchU64GreaterThan },
    { fixed CallScalar },
    { fixed Jump },
    { fixed ZeroExtendU8 },
    { fixed ZeroExtendU32 },
    { fixed ZeroExtendU16 },
    { fixed ExtendIntegerWord },
    { fixed SignExtendI8 },
    { fixed SignExtendI16 },
    { fixed SignExtendI32 },
    { fixed Load64 },
    { fixed Load64Pair },
    { fixed Store64Pair },
    { fixed Store64 },
    { fixed Load8Frame },
    { fixed Load16Frame },
    { fixed Load32Frame },
    { fixed Load64Frame },
    { fixed Store8Frame },
    { fixed Store16Frame },
    { fixed Store32Frame },
    { fixed PackedLoad256Frame },
    { fixed PackedLoad512Frame },
    { fixed PackedLoad128Frame },
    { fixed PackedStore256Frame },
    { fixed PackedStore512Frame },
    { fixed PackedStore128Frame },
    { fixed PackedLoad128FramePair },
    { fixed PackedStore128FramePair },
    { fixed LoadFloat64Frame },
    { fixed StoreFloat64Frame },
    { fixed FrameAddress },
    { fixed CallUnit },
    { fixed ByteViewAddress },
    { fixed AddShiftedLeftI64 },
    { fixed MultiplyAddI64 },
    { fixed ShiftedAluI64 },
    { fixed ShiftedAluI32 },
    { fixed HostedWriteByteI32 },
    { fixed Store },
    { fixed AddressOffset },
    { fixed MaterializeBooleanEqual },
    { fixed MaterializeBooleanNotEqual },
    { fixed MaterializeBooleanU64LessThan },
    { fixed MaterializeBooleanI64LessThan },
    { fixed MaterializeBooleanU64LessOrEqual },
    { fixed MaterializeBooleanI64LessOrEqual },
    { fixed WrappingRemainderI64 },
    { fixed WrappingAddI64 },
    { family SaturatingAdd(SaturatingCarrier) },
    { family SaturatingSubtract(SaturatingCarrier) },
    { family SaturatingDivide(SaturatingCarrier) },
    { family SaturatingRemainder(SaturatingCarrier) },
    { fixed NormalizedForeignCall },
    { fixed ExactMultiplyI64 },
    { fixed ExactRemainderU64 },
    { fixed WrappingSubtractI64 },
    { fixed WrappingMultiplyI64 },
    { fixed WrappingDivideI64 },
    { fixed BitwiseOrI64 },
    { fixed BitwiseNotI64 },
    { fixed Bmi1TrailingZerosU64 },
    { fixed Bmi1TrailingZerosU32 },
    { fixed CountOnesU64 },
    { fixed CountOnesU32 },
    { fixed Sse42CountOnesU64 },
    { fixed Sse42CountOnesU32 },
    { fixed TrailingZerosU64 },
    { fixed TrailingZerosU32 },
    { fixed LeadingZerosU64 },
    { fixed LeadingZerosU32 },
    { fixed SwapBytesU64 },
    { fixed SwapBytesU32 },
    { fixed SaveFloatingControl },
    { fixed RestoreFloatingControl },
    { fixed WrappingShiftLeftI64 },
    { fixed WrappingShiftRightI64 },
    { fixed WrappingShiftRightU64 },
    { fixed Bmi2WrappingShiftI64 },
    { fixed Bmi2ExactShiftI64 },
    { fixed ExactShiftLeftI64 },
    { fixed ExactShiftRightI64 },
    { fixed ExactShiftRightU64 },
    { fixed ExactDivideI64 },
    { fixed ExactRemainderI64 },
    { family SaturatingMultiply(SaturatingCarrier) },
    {
        fixed ImageAddress
    },
    {
        fixed ScanByteSequence
    },
    { fixed LoadEncodedScalar },
    { fixed StoreEncodedScalar },
    {
        fixed CompareByteSequences
    },
    {
        fixed ZeroBytes
    },
    {
        fixed VectorZeroBytes
    },
    { fixed PortWrite },
    { fixed SystemRegisterRead },
    { fixed SystemRegisterWrite },
    { fixed PortRegisterRead },
    { fixed PortRegisterWrite },
    { fixed ModelSpecificRead },
    { fixed ModelSpecificWrite },
    { fixed ProcessorHalt },
    { fixed SwapGsBase },
    { fixed CpuFeatureProbe },
    { fixed TimeStampCounterRead },
    { fixed SoftwareInterrupt },
    { fixed InterruptControl },
    { fixed MemoryFence },
    { fixed CpuPause },
    { fixed PrefetchRead },
    { fixed ControlRegisterRead },
    { fixed ControlRegisterWrite },
    { fixed GlobalDescriptorTableLoad },
    { fixed GlobalDescriptorTableStore },
    { fixed FxStateSave },
    { fixed FxStateRestore },
    { fixed PrivilegeInterruptReturn },
    { fixed PrivilegeInterruptReturnFullContext },
    { fixed PrivilegeSystemReturn },
    { fixed PrivilegeSystemReturnFullContext },

    { fixed AtomicFence },
    { fixed InvokeNoNormal },
    { fixed TailCall },
    { fixed TaskRegisterActivate },
    { fixed TaskRegisterRead },
    { fixed InstalledInterruptCpuCheck },
    { fixed InstalledInterruptTaskCommit },
    { fixed InstalledInterruptTablePublication },

    { fixed CodeSegmentReload },
    { fixed DataSegmentReload },
    { fixed SegmentSelectorRead },
    {
        dynamic TrappingInteger(TrappingForm)
    },
    { dynamic AtomicAccess(AtomicForm) },
    { dynamic NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm) },
    { dynamic FloatResultPolicy(FloatResultPolicyForm) },
    { dynamic AccessorScalarAccess(AccessorScalarForm) },
}

impl MachineSemanticKind {
    pub const ALL: [Self;
        Self::FIXED.len()
            + TrappingForm::COUNT
            + AtomicForm::COUNT
            + IeeeFloatArithmeticForm::COUNT
            + FloatResultPolicyForm::COUNT
            + AccessorScalarForm::COUNT] = {
        let mut all = [Self::Crash;
            Self::FIXED.len()
                + TrappingForm::COUNT
                + AtomicForm::COUNT
                + IeeeFloatArithmeticForm::COUNT
                + FloatResultPolicyForm::COUNT
                + AccessorScalarForm::COUNT];
        let mut index = 0;
        while index < Self::FIXED.len() {
            all[index] = Self::FIXED[index];
            index += 1;
        }
        let mut form = 0;
        while form < TrappingForm::COUNT {
            all[Self::FIXED.len() + form] = Self::TrappingInteger(TrappingForm::ALL[form]);
            form += 1;
        }
        let mut atomic = 0;
        while atomic < AtomicForm::COUNT {
            all[Self::FIXED.len() + TrappingForm::COUNT + atomic] =
                Self::AtomicAccess(AtomicForm::ALL[atomic]);
            atomic += 1;
        }
        let mut float = 0;
        while float < IeeeFloatArithmeticForm::COUNT {
            all[Self::FIXED.len() + TrappingForm::COUNT + AtomicForm::COUNT + float] =
                Self::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm::ALL[float]);
            float += 1;
        }
        let mut policy = 0;
        while policy < FloatResultPolicyForm::COUNT {
            all[Self::FIXED.len()
                + TrappingForm::COUNT
                + AtomicForm::COUNT
                + IeeeFloatArithmeticForm::COUNT
                + policy] = Self::FloatResultPolicy(FloatResultPolicyForm::ALL[policy]);
            policy += 1;
        }
        let mut placed = 0;
        while placed < AccessorScalarForm::COUNT {
            all[Self::FIXED.len()
                + TrappingForm::COUNT
                + AtomicForm::COUNT
                + IeeeFloatArithmeticForm::COUNT
                + FloatResultPolicyForm::COUNT
                + placed] = Self::AccessorScalarAccess(AccessorScalarForm::ALL[placed]);
            placed += 1;
        }
        all
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[rustfmt::skip]
pub enum MachineAlternativeFamily {
    GlobalDescriptorTableLoad,
    GlobalDescriptorTableStore,
    FxStateSave,
    FxStateRestore,
    PrivilegeInterruptReturn,
    PrivilegeInterruptReturnFullContext,
    PrivilegeSystemReturn,
    PrivilegeSystemReturnFullContext,
    TaskRegisterActivate,
    TaskRegisterRead,
    InstalledInterruptCpuCheck,
    InstalledInterruptTaskCommit,
    InstalledInterruptTablePublication,

    CodeSegmentReload,
    DataSegmentReload,
    SegmentSelectorRead,
    ControlRegisterRead,
    ControlRegisterWrite,
    PortWrite,
    SystemRegisterRead,
    SystemRegisterWrite,
    PortRegisterRead,
    PortRegisterWrite,
    ModelSpecificRead,
    ModelSpecificWrite,
    ProcessorHalt,
    SwapGsBase,
    CpuFeatureProbe,
    TimeStampCounterRead,
    SoftwareInterrupt,
    InterruptControl,
    MemoryFence,
    CpuPause,
    PrefetchRead,

    AtomicFence,
    AtomicAccess(AtomicForm),
    AccessorScalarAccess(AccessorScalarForm),
    Crash,
    PrivilegedCrash,
    PackedAddI16x8,
    PackedSubI16x8,
    PackedShuffleI16x8,
    PackedShuffleGeneralI16x8,
    PackedShiftRightArithmeticI16x8,
    PackedWidenU8x8ToI16x8,
    PackedNarrowI16x8ToU8x8Saturating,
    PackedLoadI16x4ZeroExtend,
    PackedWidenU8x4ToI16x8,
    PackedNarrowI16x8ToU8x4Saturating,
    PackedAddU8x16,
    PackedMinI16x8,
    PackedCmpGtI16x8,
    PackedBitAndI16x8,
    PackedBitAndNotI16x8,
    PackedAbsI16x8,
    PackedAbsI8x16,
    PackedAbsI32x4,
    PackedSqrtF32x4,
    PackedSqrtF64x2,
    PackedConvertI32x4ToF32x4,
    PackedConvertF32x4ToI32x4Saturating,
    PackedAlignRightBytesU8x16,
    PackedShiftLeftI16x8,
    PackedShiftRightLogicalI16x8,
    PackedShiftLeftU64x2,
    PackedShiftRightLogicalU64x2,
    PackedShiftLeftBytesU8x16,
    PackedShiftRightBytesU8x16,
    PackedShuffleU32x4,
    PackedLoad128,
    PackedStore128,
    PackedUdotAddU8x16ToU32x4,
    PackedSdotAddI8x16ToI32x4,
    PackedUsdotAddU8I8x16ToI32x4,
    PackedLoad64ZeroExtend,
    PackedStore64,
    PackedLoad32ZeroExtend,
    PackedStore32,
    PackedLoad32ZeroExtendIndexed,
    PackedLoad32ScaledIndexed,
    PackedStore32Indexed,
    PackedLoad64ZeroExtendIndexed,
    PackedLoad128Indexed,
    PackedStore128Indexed,
    PackedLoad256Indexed,
    PackedStore256Indexed,
    PackedStore64Indexed,
    PackedLoad128Pair,
    PackedStore128Pair,
    PackedMaterializeZero,
    PackedFromGpr64ZeroExtend,
    PackedBroadcastGpr,
    PackedToGpr64,
    PackedHighToGpr64,
    PackedMovemaskU8x16Reg,
    PackedMovemaskU8x32Reg,
    PackedMovemaskU32x4Reg,
    PackedMovemaskU64x2Reg,
    Float64ToVector128,
    Vector128ToFloat64,
    MaterializeScalarFloatImmediate,
    PackedFromGpr64Pair,
    PackedAddI16x8Reg,
    PackedSubI16x8Reg,
    PackedShiftRightArithmeticI16x8Reg,
    PackedShuffleI16x8Reg,
    PackedWidenU8x8ToI16x8Reg,
    PackedWidenHighU8x16ToI16x8Reg,
    PackedNarrowI16x8ToU8x8SaturatingReg,
    PackedAddU8x16Reg,
    PackedMinI16x8Reg,
    PackedCmpGtI16x8Reg,
    PackedBitAndI16x8Reg,
    PackedBitAndNotI16x8Reg,
    PackedAbsI16x8Reg,
    PackedAbsI8x16Reg,
    PackedAbsI32x4Reg,
    PackedSqrtF32x4Reg,
    PackedSqrtF64x2Reg,
    PackedConvertI32x4ToF32x4Reg,
    PackedConvertF16x4ToF32x4Reg,
    PackedConvertF32x4ToF16x4Reg,
    PackedConvertF32x4ToI32x4SaturatingReg,
    PackedAlignRightBytesU8x16Reg,
    PackedShiftLeftI16x8Reg,
    PackedShiftRightLogicalI16x8Reg,
    PackedShiftLeftU64x2Reg,
    PackedShiftRightLogicalU64x2Reg,
    PackedShiftLeftBytesU8x16Reg,
    PackedShiftRightBytesU8x16Reg,
    PackedShuffleU32x4Reg,
    PackedAddU32x4,
    PackedUdotU8x16ToU32x4,
    PackedBitXorU64x2,
    PackedClmulStepU64x2,
    PackedAesEncryptRound,
    PackedAesEncryptLastRound,
    PackedAesDecryptRound,
    PackedAesDecryptLastRound,
    PackedSha256Message1,
    PackedSha256Message2,
    PackedAddF32x4,
    PackedIntegerBinary512,
    PackedIntegerUnary512,
    PackedInsertHigh256Of512Reg,
    PackedVexShiftLeftUniformI16x8Reg,
    PackedExtract256Of512Reg,
    PackedWidenU8x32ToI16x32Reg,
    PackedBroadcastGpr512,
    PackedAddF32x16,
    PackedSubF32x4,
    PackedMulF32x4,
    PackedMulF32x16,
    PackedFmaF32x4,
    PackedUsdotAddU8I8x64ToI32x16,
    Vpternlogd128,
    Vpternlogd256,
    Vpternlogd512,
    PackedFmaF32x16,
    PackedSha256Rounds2,
    PackedFmaF64x2,
    PackedTableLookup2U8x16,
    PackedAbsDiffI16x8,
    PackedMulI16x8,
    PackedTblU8x16,
    PackedBitOrU8x16,
    PackedCmpEqU8x16,
    PackedCmpGtI8x16,
    PackedBitAndU8x16,
    PackedMovemaskU8x16,
    PackedMovemaskU32x4,
    PackedMovemaskU64x2,
    PackedShiftLeftU32x4,
    PackedShiftRightLogicalU32x4,
    PackedBitAndU32x4,
    PackedBitAndNotU32x4,
    PackedBitXorU32x4,
    PackedBitOrU32x4,
    PackedSubU8x16,
    PackedMinU8x16,
    PackedMaxU8x16,
    PackedCmpEqU32x4,
    PackedCmpGtI32x4,
    PackedDivF32x4,
    PackedAddF64x2,
    PackedSubF64x2,
    PackedMulF64x2,
    PackedDivF64x2,
    PackedMinF32x4,
    PackedMaxF32x4,
    PackedMinF64x2,
    PackedMaxF64x2,
    PackedNegF32x4,
    PackedBitSelectF32x4,
    PackedCmpEqF32x4,
    PackedCmpLtF32x4,
    PackedCmpLeF32x4,
    PackedCmpEqF64x2,
    PackedCmpLtF64x2,
    PackedCmpLeF64x2,
    PackedMulHighI16x8,
    PackedMulHighRoundScaleI16x8,
    PackedAddU64x2,
    PackedSubU64x2,
    PackedMaxI16x8,
    PackedCmpEqI16x8,
    PackedSaturatingAddU8x16,
    PackedSaturatingSubU8x16,
    PackedSaturatingAddI8x16,
    PackedSaturatingSubI8x16,
    PackedSaturatingAddI16x8,
    PackedSaturatingSubI16x8,
    PackedSaturatingAddU16x8,
    PackedSaturatingSubU16x8,
    PackedMinI8x16,
    PackedMaxI8x16,
    PackedMinU16x8,
    PackedMaxU16x8,
    PackedMinI32x4,
    PackedMaxI32x4,
    PackedMinU32x4,
    PackedMaxU32x4,
    PackedAvgU8x16,
    PackedAvgU16x8,
    PackedMulHighU16x8,
    PackedMulAddWordsToI32x4,
    PackedMulAddBytesU8I8SatToI16x8,
    PackedCmpEqU64x2,
    PackedCmpGtI64x2,
    PackedMulI32x4,
    PackedShiftRightArithmeticI32x4,
    PackedWidenI16x4ToI32x4,
    PackedNarrowI32x4ToI16x4Saturating,
    PackedSubI32x4,
    PackedPackI32x4PairToI16x8Saturating,
    PackedDeinterleave3U8x16,
    PackedInterleave3U8x16,
    PackedDeinterleave4U8x16,
    PackedInterleave4U8x16,
    PackedInterleave4U8x8,
    PackedConcatU8x8,
    PackedWidenAddU8x8ToI16x8,
    PackedWidenAddLowU8x16ToI16x8,
    PackedWidenAddHighU8x16ToI16x8,
    PackedNarrowPairI16x8ToU8x16Saturating,
    PackedWidenDupU8x4ToI16x8,
    PackedRoundingShiftRightArithmeticI32x4,
    PackedWidenLowI16x8ToI32x4,
    PackedWidenHighI16x8ToI32x4,
    PackedAddU32x4Reg,
    PackedUdotU8x16ToU32x4Reg,
    PackedBitXorU64x2Reg,
    PackedClmulStepU64x2Reg,
    PackedClmulXorU64x2Reg,
    PackedAddF32x4Reg,
    ScalarFloatBinaryReg,
    ScalarFloatUnaryReg,
    ScalarFloatCompareReg,
    ScalarFloatCompareFlags,
    SelectI64,
    CopyFloat64,
    PackedSubF32x4Reg,
    PackedMulF32x4Reg,
    PackedFmaF32x4Reg,
    PackedFmaF64x2Reg,
    PackedTableLookup2U8x16Reg,
    PackedAbsDiffI16x8Reg,
    PackedDifferenceReg,
    PackedBitSelectI16x8Reg,
    PackedMulI16x8Reg,
    PackedTblU8x16Reg,
    PackedSanitizeTblIndicesU8x16Reg,
    PackedTblU8x16RawReg,
    PackedBitOrU8x16Reg,
    PackedCmpEqU8x16Reg,
    PackedCmpGtI8x16Reg,
    PackedBitAndU8x16Reg,
    PackedShiftLeftU32x4Reg,
    PackedShiftRightLogicalU32x4Reg,
    PackedBitAndU32x4Reg,
    PackedBitAndNotU32x4Reg,
    PackedBitXorU32x4Reg,
    PackedBitOrU32x4Reg,
    PackedSubU8x16Reg,
    PackedMinU8x16Reg,
    PackedMaxU8x16Reg,
    PackedCmpEqU32x4Reg,
    PackedCmpGtI32x4Reg,
    PackedDivF32x4Reg,
    PackedAddF64x2Reg,
    PackedSubF64x2Reg,
    PackedMulF64x2Reg,
    PackedDivF64x2Reg,
    PackedMinF32x4Reg,
    PackedMaxF32x4Reg,
    PackedMinF64x2Reg,
    PackedMaxF64x2Reg,
    PackedNegF32x4Reg,
    PackedBitSelectF32x4Reg,
    PackedCmpEqF32x4Reg,
    PackedCmpLtF32x4Reg,
    PackedCmpLeF32x4Reg,
    PackedCmpEqF64x2Reg,
    PackedCmpLtF64x2Reg,
    PackedCmpLeF64x2Reg,
    PackedMulHighI16x8Reg,
    PackedMulHighRoundScaleI16x8Reg,
    PackedMulHighRoundScaleI16x8RawReg,
    PackedAddU64x2Reg,
    PackedSubU64x2Reg,
    PackedMaxI16x8Reg,
    PackedCmpEqI16x8Reg,
    PackedSaturatingAddU8x16Reg,
    PackedSaturatingSubU8x16Reg,
    PackedSaturatingAddI8x16Reg,
    PackedSaturatingSubI8x16Reg,
    PackedSaturatingAddI16x8Reg,
    PackedSaturatingSubI16x8Reg,
    PackedSaturatingAddU16x8Reg,
    PackedSaturatingSubU16x8Reg,
    PackedMinI8x16Reg,
    PackedMaxI8x16Reg,
    PackedMinU16x8Reg,
    PackedMaxU16x8Reg,
    PackedMinI32x4Reg,
    PackedMaxI32x4Reg,
    PackedMinU32x4Reg,
    PackedMaxU32x4Reg,
    PackedAvgU8x16Reg,
    PackedAvgU16x8Reg,
    PackedMulHighU16x8Reg,
    PackedMulAddWordsToI32x4Reg,
    PackedMulAddBytesU8I8SatToI16x8Reg,
    PackedCmpEqU64x2Reg,
    PackedCmpGtI64x2Reg,
    PackedMulI32x4Reg,
    PackedShiftRightArithmeticI32x4Reg,
    PackedWidenI16x4ToI32x4Reg,
    PackedNarrowI32x4ToI16x4SaturatingReg,
    PackedNarrowI32x4ToI16x4WrappingReg,
    PackedSubI32x4Reg,
    PackedPackI32x4PairToI16x8SaturatingReg,
    PackedNarrowPairI16x8ToU8x16SaturatingReg,
    PackedWidenDupU8x4ToI16x8Reg,
    PackedRoundingShiftRightArithmeticI32x4Reg,
    PackedWidenLowI16x8ToI32x4Reg,
    PackedWidenHighI16x8ToI32x4Reg,
    PackedMulAddI32x4Reg,
    PackedMulAddI16x8Reg,
    PackedMulSubI16x8Reg,
    PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
    PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
    PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
    PackedCopy128Reg,
    VZeroUpper,
    PackedLoad512,
    PackedLoad256,
    PackedStore512,
    PackedStore256,
    PackedCopy512Reg,
    PackedCopy256Reg,
    PackedMaterializeZero256,
    PackedMaterializeZero512,
    PackedBroadcastGpr256,
    PackedSplatF32x8Reg,
    PackedAddF32x8Reg,
    PackedSubF32x8Reg,
    PackedMulF32x8Reg,
    PackedFmaF32x8Reg,
    PackedSdotAddI8x32ToI32x8Reg,
    PackedUsdotAddU8I8x32ToI32x8Reg,
    PackedAvxVnniDotAddU8I8x32Reg,
    PackedConvertF16x8ToF32x8Reg,
    PackedConvertF32x8ToF16x8Reg,
    PackedHsumF32x8ToF32Reg,
    PackedAddI16x16Reg,
    PackedSubI16x16Reg,
    PackedMaddI16x16ToI32x8Reg,
    PackedAddI32x8Reg,
    PackedSubI32x8Reg,
    PackedMulI32x8Reg,
    PackedPackI32x8ToI16x16Reg,
    PackedNarrowI16x16ToU8x32Reg,
    PackedSraI16x16Reg,
    PackedSraI32x8Reg,
    PackedSllI32x8Reg,
    PackedMinI32x8Reg,
    PackedMaxI32x8Reg,
    PackedSrlI32x8Reg,
    PackedPermuteVarI32x8Reg,
    PackedMinI16x16Reg,
    PackedMaxI16x16Reg,
    PackedSllI16x16Reg,
    PackedSrlI16x16Reg,
    PackedMinF32x8Reg,
    PackedMaxF32x8Reg,
    PackedConvertF32x8ToI32x8SaturatingReg,
    PackedConvertI32x8ToF32x8Reg,
    PackedCmpGtI16x16Reg,
    PackedCmpF32x8Reg,
    PackedAndNotU8x32Reg,
    PackedAbsDiffI16x16Reg,
    PackedWidenU8x16ToI16x16Reg,
    PackedWidenI16x8ToI32x8Reg,
    PackedAddU8x32Reg,
    PackedSubU8x32Reg,
    PackedSaturatingAddU8x32Reg,
    PackedSaturatingSubU8x32Reg,
    PackedSaturatingAddI16x16Reg,
    PackedSaturatingSubI16x16Reg,
    PackedXorU8x32Reg,
    PackedAndU8x32Reg,
    PackedOrU8x32Reg,
    PackedSaturatingAddI8x32Reg,
    PackedSaturatingAddU16x16Reg,
    PackedSaturatingSubU16x16Reg,
    PackedCmpEqI16x16Reg,
    PackedAddI64x4Reg,
    PackedSubI64x4Reg,
    PackedCmpEqI64x4Reg,
    PackedCmpGtI64x4Reg,
    PackedSaturatingSubI8x32Reg,
    PackedMinI8x32Reg,
    PackedMaxI8x32Reg,
    PackedCmpGtI8x32Reg,
    PackedMinU8x32Reg,
    PackedShuffleBytesU8x32Reg,
    PackedMaxU8x32Reg,
    PackedEqualU8x32Reg,
    PackedUnpackLowWordsI16x16Reg,
    PackedUnpackHighWordsI16x16Reg,
    PackedPackInLanesI32x8ToI16x16Reg,
    PackedUnpackLowDoublewordsI16x16Reg,
    PackedUnpackHighDoublewordsI16x16Reg,
    PackedUnpackLowQuadwordsI16x16Reg,
    PackedUnpackHighQuadwordsI16x16Reg,
    PackedNarrowPairInLanesI16x16ToU8x32Reg,
    PackedBroadcastLoad64To256,
    PackedBroadcastLoad128To256,
    PackedExtractLow128Of256Reg,
    PackedExtractHigh128Of256Reg,
    PackedBlendHalvesI256Reg,
    PackedInsertHigh128Of256Reg,
    PackedWidenLowInLanesU8x32Reg,
    PackedWidenHighInLanesU8x32Reg,
    PackedMulI16x16Reg,
    PackedMulHighI16x16Reg,
    PackedMulHighRoundScaleI16x16Reg,
    PackedMulHighRoundScaleI16x16RawReg,
    PackedMulAddBytesU8I8SatToI16x16Reg,
    PackedAlignRightBytesU8x32Reg,
    PackedPermute2x128I16x16Reg,
    PackedWidenU8x8ToI32x8Reg,
    PackedUnpackLowBytesU8x32Reg,
    PackedUnpackHighBytesU8x32Reg,
    PackedUnpackLowBytesU8x16Reg,
    PackedUnpackHighBytesU8x16Reg,
    PackedConcatU8x8Reg,
    PackedWidenAddU8x8ToI16x8Reg,
    PackedWidenAddHighU8x16ToI16x8Reg,
    PackedWidenMulU8x8ToU16x8Reg,
    PackedWidenMulHighU8x16ToU16x8Reg,
    PackedWidenMulAddU8x8ToU16x8Reg,
    PackedWidenMulAddHighU8x16ToU16x8Reg,
    PackedWidenMulI16x4ToI32x4Reg,
    PackedWidenMulHighI16x8ToI32x4Reg,
    PackedWidenMulAddI16x4ToI32x4Reg,
    PackedWidenMulAddHighI16x8ToI32x4Reg,
    PackedUdotAddU8x16ToU32x4Reg,
    PackedSdotAddI8x16ToI32x4Reg,
    PackedUsdotAddU8I8x16ToI32x4Reg,
    PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
    PackedCmpGeU16x8Reg,
    PackedCmpGtU16x8Reg,
    PackedSubHalvingU16x8Reg,
    PackedShiftLanesI16x8Reg,
    PackedShiftLeftUniformI16x8Reg,
    PackedSseBinary128Reg,
    PackedSseUnary128Reg,
    PackedSseMaterializeZero,
    PackedSadU8x32Reg,
    PackedAbsI8x32Reg,
    PackedAbsI16x16Reg,
    PackedAbsI32x8Reg,
    PackedMinU16x16Reg,
    PackedMaxU16x16Reg,
    PackedMinU32x8Reg,
    PackedMaxU32x8Reg,
    PackedShiftLanesU16x8Reg,
    PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
    PackedAbsF32x4Reg,
    PackedAbsF64x2Reg,
    PackedNegF64x2Reg,
    PackedReduceIntReg,
    PackedReduceFloatReg,
    PackedShuffleGeneralI16x8Reg,
    PackedDeinterleave3U8x16MemToRegs,
    PackedInterleave3U8x16RegsToMem,
    PackedDeinterleave4U8x16MemToRegs,
    PackedInterleave4U8x16RegsToMem,
    PackedInterleave4U8x8RegsToMem,
    CopyBytes,
    VectorCopyBytes,
    StreamingCopy,
    Bmi1AndnI64,
    Bmi1BlsrI64,
    Bmi2BzhiU64,
    BitwiseAndI64,
    BitwiseXorI64,
    CallAggregate,
    ReturnAggregate,
    HostedExitProcessI32,
    LoadPacked3,
    LoadPacked5,
    LoadPacked6,
    LoadPacked7,
    StorePacked,
    Load8,
    Load16,
    Load32,
    Float32ToBits,
    Float64ToBits,
    BitsToFloat32,
    BitsToFloat64,
    Load8Indexed,
    Load16Indexed,
    Load32Indexed,
    Load64Indexed,
    LoadIndexed8,
    LoadIndexed16,
    LoadIndexed32,
    LoadIndexed64,
    StoreIndexed,
    CompareMemI64,
    CompareMemByteImmediate,
    CompareMemI64Immediate,
    AddMemI64,
    CompareI64Zero,
    MaterializeI64,
    CopyI64,
    ExactAddI64,
    ExactAddI64Immediate,
    ExactSubtractI64,
    ExactDivideU64,
    MultiplyHighU64,
    MultiplyHighI64,
    ExactMultiplyI64Immediate,
    WrappingMultiplyI64Immediate,
    ExactSubtractI64Immediate,
    WrappingSubtractI64Immediate,
    ShiftLeftI64Immediate,
    ShiftRightU64Immediate,
    ShiftRightI64Immediate,
    RotateRightI64Immediate,
    RotateRightI32Immediate,
    BitwiseAndI64Mask,
    ExtractBitsU64,
    WrappingAddI64Immediate,
    BitwiseAndI64Immediate,
    BitwiseOrI64Immediate,
    BitwiseXorI64Immediate,
    ConditionalBranchNonZero,
    ConditionalBranchZero,
    BranchIfNonZeroI64,
    BranchIfZeroI64,
    ReturnScalar,
    ReturnUnit,
    CompareI64,
        CompareShiftedI64,
        CompareShiftedI32,
        TestShiftedI64,
        TestShiftedI32,
    CompareI64Immediate,
    ConditionalCompareI64,
    ConditionalCompareI64Immediate,
    ConditionalBranchU64LessThan,
    ConditionalBranchI64LessThan,
    ConditionalBranchU64GreaterOrEqual,
    ConditionalBranchI64GreaterOrEqual,
    ConditionalBranchU64LessOrEqual,
    ConditionalBranchU64GreaterThan,
    CallScalar,
    Jump,
    ZeroExtendU8,
    ZeroExtendU32,
    ZeroExtendU16,
    ExtendIntegerWord,
    SignExtendI8,
    SignExtendI16,
    SignExtendI32,
    Load64,
    Load64Pair,
    Store64Pair,
    Store64,
    Load8Frame,
    Load16Frame,
    Load32Frame,
    Load64Frame,
    Store8Frame,
    Store16Frame,
    Store32Frame,
    PackedLoad256Frame,
    PackedLoad512Frame,
    PackedLoad128Frame,
    PackedStore256Frame,
    PackedStore512Frame,
    PackedStore128Frame,
    PackedLoad128FramePair,
    PackedStore128FramePair,
    LoadFloat64Frame,
    StoreFloat64Frame,
    FrameAddress,
    CallUnit,
    ByteViewAddress,
    AddShiftedLeftI64,
    MultiplyAddI64,
    ShiftedAluI64,
        ShiftedAluI32,
    HostedWriteByteI32,
    Store,
    AddressOffset,
    MaterializeBooleanEqual,
    MaterializeBooleanNotEqual,
    MaterializeBooleanU64LessThan,
    MaterializeBooleanI64LessThan,
    MaterializeBooleanU64LessOrEqual,
    MaterializeBooleanI64LessOrEqual,
    WrappingRemainderI64,
    WrappingAddI64,
    SaturatingAdd(SaturatingCarrier),
    SaturatingSubtract(SaturatingCarrier),
    SaturatingDivide(SaturatingCarrier),
    SaturatingRemainder(SaturatingCarrier),
    NormalizedForeignCall,
    ExactMultiplyI64,
    ExactRemainderU64,
    WrappingSubtractI64,
    WrappingMultiplyI64,
    WrappingDivideI64,
    BitwiseOrI64,
    BitwiseNotI64,
    Bmi1TrailingZerosU64,
    Bmi1TrailingZerosU32,
    CountOnesU64,
    CountOnesU32,
    Sse42CountOnesU64,
    Sse42CountOnesU32,
    TrailingZerosU64,
    TrailingZerosU32,
    LeadingZerosU64,
    LeadingZerosU32,
    SwapBytesU64,
    SwapBytesU32,
    SaveFloatingControl,
    RestoreFloatingControl,
    WrappingShiftLeftI64,
    WrappingShiftRightI64,
    WrappingShiftRightU64,
    Bmi2WrappingShiftI64,
    Bmi2ExactShiftI64,
    ExactShiftLeftI64,
    ExactShiftRightI64,
    ExactShiftRightU64,
    ExactDivideI64,
    ExactRemainderI64,
    SaturatingMultiply(SaturatingCarrier),
    ImageAddress,
    ScanByteSequence,
    LoadEncodedScalar,
    StoreEncodedScalar,
    CompareByteSequences,
    ZeroBytes,
    VectorZeroBytes,
    TrappingInteger(TrappingForm),
    NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm),
    FloatResultPolicy(FloatResultPolicyForm),
    InvokeNoNormal,
    TailCall,
}

impl MachineAlternativeFamily {
    /// Whether this instruction family carries an external hardware, MMIO,
    /// `PortIo`, atomic, fence, privileged, hosted-I/O, floating-control,
    /// crash, or call barrier that post-allocation peepholes, pairing,
    /// reload-forwarding, and local schedulers must never fold, eliminate,
    /// pair, or reorder across.
    pub const fn is_external_effect_barrier(self) -> bool {
        matches!(
            self,
            Self::GlobalDescriptorTableLoad
                | Self::GlobalDescriptorTableStore
                | Self::FxStateSave
                | Self::FxStateRestore
                | Self::PrivilegeInterruptReturn
                | Self::PrivilegeInterruptReturnFullContext
                | Self::PrivilegeSystemReturn
                | Self::PrivilegeSystemReturnFullContext
                | Self::TaskRegisterActivate
                | Self::TaskRegisterRead
                | Self::InstalledInterruptCpuCheck
                | Self::InstalledInterruptTaskCommit
                | Self::InstalledInterruptTablePublication
                | Self::CodeSegmentReload
                | Self::DataSegmentReload
                | Self::SegmentSelectorRead
                | Self::ControlRegisterRead
                | Self::ControlRegisterWrite
                | Self::PortWrite
                | Self::SystemRegisterRead
                | Self::SystemRegisterWrite
                | Self::PortRegisterRead
                | Self::PortRegisterWrite
                | Self::ModelSpecificRead
                | Self::ModelSpecificWrite
                | Self::ProcessorHalt
                | Self::SwapGsBase
                | Self::CpuFeatureProbe
                | Self::TimeStampCounterRead
                | Self::SoftwareInterrupt
                | Self::InterruptControl
                | Self::MemoryFence
                | Self::CpuPause
                | Self::PrefetchRead
                | Self::AtomicFence
                | Self::AtomicAccess(_)
                | Self::AccessorScalarAccess(_)
                | Self::Crash
                | Self::PrivilegedCrash
                | Self::HostedWriteByteI32
                | Self::HostedExitProcessI32
                | Self::SaveFloatingControl
                | Self::RestoreFloatingControl
                | Self::CallUnit
                | Self::CallScalar
                | Self::CallAggregate
                | Self::NormalizedForeignCall
                | Self::InvokeNoNormal
                | Self::TailCall
        )
    }
}

impl From<MachineSemanticKind> for MachineAlternativeFamily {
    fn from(value: MachineSemanticKind) -> Self {
        match value {
            MachineSemanticKind::InvokeNoNormal => Self::InvokeNoNormal,
            MachineSemanticKind::TailCall => Self::TailCall,
            MachineSemanticKind::SystemRegisterRead => Self::SystemRegisterRead,
            MachineSemanticKind::SystemRegisterWrite => Self::SystemRegisterWrite,
            MachineSemanticKind::GlobalDescriptorTableLoad => Self::GlobalDescriptorTableLoad,
            MachineSemanticKind::GlobalDescriptorTableStore => Self::GlobalDescriptorTableStore,
            MachineSemanticKind::FxStateSave => Self::FxStateSave,
            MachineSemanticKind::FxStateRestore => Self::FxStateRestore,
            MachineSemanticKind::PrivilegeInterruptReturn => Self::PrivilegeInterruptReturn,
            MachineSemanticKind::PrivilegeInterruptReturnFullContext => {
                Self::PrivilegeInterruptReturnFullContext
            }
            MachineSemanticKind::PrivilegeSystemReturn => Self::PrivilegeSystemReturn,
            MachineSemanticKind::PrivilegeSystemReturnFullContext => {
                Self::PrivilegeSystemReturnFullContext
            }
            MachineSemanticKind::TaskRegisterActivate => Self::TaskRegisterActivate,
            MachineSemanticKind::TaskRegisterRead => Self::TaskRegisterRead,
            MachineSemanticKind::InstalledInterruptCpuCheck => Self::InstalledInterruptCpuCheck,
            MachineSemanticKind::InstalledInterruptTaskCommit => Self::InstalledInterruptTaskCommit,
            MachineSemanticKind::InstalledInterruptTablePublication => {
                Self::InstalledInterruptTablePublication
            }

            MachineSemanticKind::CodeSegmentReload => Self::CodeSegmentReload,
            MachineSemanticKind::DataSegmentReload => Self::DataSegmentReload,
            MachineSemanticKind::SegmentSelectorRead => Self::SegmentSelectorRead,
            MachineSemanticKind::ControlRegisterRead => Self::ControlRegisterRead,
            MachineSemanticKind::ControlRegisterWrite => Self::ControlRegisterWrite,
            MachineSemanticKind::PortRegisterRead => Self::PortRegisterRead,
            MachineSemanticKind::PortRegisterWrite => Self::PortRegisterWrite,
            MachineSemanticKind::ModelSpecificRead => Self::ModelSpecificRead,
            MachineSemanticKind::ModelSpecificWrite => Self::ModelSpecificWrite,
            MachineSemanticKind::ProcessorHalt => Self::ProcessorHalt,
            MachineSemanticKind::SwapGsBase => Self::SwapGsBase,
            MachineSemanticKind::CpuFeatureProbe => Self::CpuFeatureProbe,
            MachineSemanticKind::TimeStampCounterRead => Self::TimeStampCounterRead,
            MachineSemanticKind::SoftwareInterrupt => Self::SoftwareInterrupt,
            MachineSemanticKind::InterruptControl => Self::InterruptControl,
            MachineSemanticKind::MemoryFence => Self::MemoryFence,
            MachineSemanticKind::CpuPause => Self::CpuPause,
            MachineSemanticKind::PrefetchRead => Self::PrefetchRead,

            MachineSemanticKind::PackedAddI16x8 => Self::PackedAddI16x8,
            MachineSemanticKind::PackedLoad128FramePair => Self::PackedLoad128FramePair,
            MachineSemanticKind::PackedStore128FramePair => Self::PackedStore128FramePair,
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4 => Self::PackedUdotAddU8x16ToU32x4,
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg => Self::PackedUdotAddU8x16ToU32x4Reg,
            MachineSemanticKind::PackedSdotAddI8x16ToI32x4 => Self::PackedSdotAddI8x16ToI32x4,
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4 => Self::PackedUsdotAddU8I8x16ToI32x4,
            MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg => Self::PackedSdotAddI8x16ToI32x4Reg,
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
                Self::PackedUsdotAddU8I8x16ToI32x4Reg
            }
            MachineSemanticKind::PackedSubI16x8 => Self::PackedSubI16x8,
            MachineSemanticKind::PackedShuffleI16x8 => Self::PackedShuffleI16x8,
            MachineSemanticKind::PackedShuffleGeneralI16x8 => Self::PackedShuffleGeneralI16x8,
            MachineSemanticKind::PackedShiftRightArithmeticI16x8 => {
                Self::PackedShiftRightArithmeticI16x8
            }
            MachineSemanticKind::PackedWidenU8x8ToI16x8 => Self::PackedWidenU8x8ToI16x8,
            MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating => {
                Self::PackedNarrowI16x8ToU8x8Saturating
            }
            MachineSemanticKind::PackedLoadI16x4ZeroExtend => Self::PackedLoadI16x4ZeroExtend,
            MachineSemanticKind::PackedWidenU8x4ToI16x8 => Self::PackedWidenU8x4ToI16x8,
            MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating => {
                Self::PackedNarrowI16x8ToU8x4Saturating
            }
            MachineSemanticKind::PackedAddU8x16 => Self::PackedAddU8x16,
            MachineSemanticKind::PackedMinI16x8 => Self::PackedMinI16x8,
            MachineSemanticKind::PackedCmpGtI16x8 => Self::PackedCmpGtI16x8,
            MachineSemanticKind::PackedBitAndI16x8 => Self::PackedBitAndI16x8,
            MachineSemanticKind::PackedBitAndNotI16x8 => Self::PackedBitAndNotI16x8,
            MachineSemanticKind::PackedAbsI16x8 => Self::PackedAbsI16x8,
            MachineSemanticKind::PackedAbsI8x16 => Self::PackedAbsI8x16,
            MachineSemanticKind::PackedAbsI32x4 => Self::PackedAbsI32x4,
            MachineSemanticKind::PackedSqrtF32x4 => Self::PackedSqrtF32x4,
            MachineSemanticKind::PackedSqrtF64x2 => Self::PackedSqrtF64x2,
            MachineSemanticKind::PackedConvertI32x4ToF32x4 => Self::PackedConvertI32x4ToF32x4,
            MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating => {
                Self::PackedConvertF32x4ToI32x4Saturating
            }
            MachineSemanticKind::PackedAlignRightBytesU8x16 => Self::PackedAlignRightBytesU8x16,
            MachineSemanticKind::PackedShiftLeftI16x8 => Self::PackedShiftLeftI16x8,
            MachineSemanticKind::PackedShiftRightLogicalI16x8 => Self::PackedShiftRightLogicalI16x8,
            MachineSemanticKind::PackedShiftLeftU64x2 => Self::PackedShiftLeftU64x2,
            MachineSemanticKind::PackedShiftRightLogicalU64x2 => Self::PackedShiftRightLogicalU64x2,
            MachineSemanticKind::PackedShiftLeftBytesU8x16 => Self::PackedShiftLeftBytesU8x16,
            MachineSemanticKind::PackedShiftRightBytesU8x16 => Self::PackedShiftRightBytesU8x16,
            MachineSemanticKind::PackedShuffleU32x4 => Self::PackedShuffleU32x4,
            MachineSemanticKind::PackedLoad128 => Self::PackedLoad128,
            MachineSemanticKind::PackedStore128 => Self::PackedStore128,
            MachineSemanticKind::PackedLoad64ZeroExtend => Self::PackedLoad64ZeroExtend,
            MachineSemanticKind::PackedStore64 => Self::PackedStore64,
            MachineSemanticKind::PackedLoad32ZeroExtend => Self::PackedLoad32ZeroExtend,
            MachineSemanticKind::PackedStore32 => Self::PackedStore32,
            MachineSemanticKind::PackedLoad32ZeroExtendIndexed => {
                Self::PackedLoad32ZeroExtendIndexed
            }
            MachineSemanticKind::PackedLoad32ScaledIndexed => Self::PackedLoad32ScaledIndexed,
            MachineSemanticKind::PackedStore32Indexed => Self::PackedStore32Indexed,
            MachineSemanticKind::PackedLoad64ZeroExtendIndexed => {
                Self::PackedLoad64ZeroExtendIndexed
            }
            MachineSemanticKind::PackedLoad128Indexed => Self::PackedLoad128Indexed,
            MachineSemanticKind::PackedStore128Indexed => Self::PackedStore128Indexed,
            MachineSemanticKind::PackedLoad256Indexed => Self::PackedLoad256Indexed,
            MachineSemanticKind::PackedStore256Indexed => Self::PackedStore256Indexed,
            MachineSemanticKind::PackedStore64Indexed => Self::PackedStore64Indexed,
            MachineSemanticKind::PackedLoad128Pair => Self::PackedLoad128Pair,
            MachineSemanticKind::PackedStore128Pair => Self::PackedStore128Pair,
            MachineSemanticKind::PackedMaterializeZero => Self::PackedMaterializeZero,
            MachineSemanticKind::PackedFromGpr64ZeroExtend => Self::PackedFromGpr64ZeroExtend,
            MachineSemanticKind::PackedBroadcastGpr => Self::PackedBroadcastGpr,
            MachineSemanticKind::PackedToGpr64 => Self::PackedToGpr64,
            MachineSemanticKind::PackedHighToGpr64 => Self::PackedHighToGpr64,
            MachineSemanticKind::PackedMovemaskU8x16Reg => Self::PackedMovemaskU8x16Reg,
            MachineSemanticKind::PackedMovemaskU8x32Reg => Self::PackedMovemaskU8x32Reg,
            MachineSemanticKind::PackedMovemaskU32x4Reg => Self::PackedMovemaskU32x4Reg,
            MachineSemanticKind::PackedMovemaskU64x2Reg => Self::PackedMovemaskU64x2Reg,
            MachineSemanticKind::Float64ToVector128 => Self::Float64ToVector128,
            MachineSemanticKind::Vector128ToFloat64 => Self::Vector128ToFloat64,
            MachineSemanticKind::MaterializeScalarFloatImmediate => {
                Self::MaterializeScalarFloatImmediate
            }
            MachineSemanticKind::PackedFromGpr64Pair => Self::PackedFromGpr64Pair,
            MachineSemanticKind::PackedAddI16x8Reg => Self::PackedAddI16x8Reg,
            MachineSemanticKind::PackedSubI16x8Reg => Self::PackedSubI16x8Reg,
            MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg => {
                Self::PackedShiftRightArithmeticI16x8Reg
            }
            MachineSemanticKind::PackedShuffleI16x8Reg => Self::PackedShuffleI16x8Reg,
            MachineSemanticKind::PackedWidenU8x8ToI16x8Reg => Self::PackedWidenU8x8ToI16x8Reg,
            MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg => {
                Self::PackedWidenHighU8x16ToI16x8Reg
            }
            MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                Self::PackedNarrowI16x8ToU8x8SaturatingReg
            }
            MachineSemanticKind::PackedAddU8x16Reg => Self::PackedAddU8x16Reg,
            MachineSemanticKind::PackedMinI16x8Reg => Self::PackedMinI16x8Reg,
            MachineSemanticKind::PackedCmpGtI16x8Reg => Self::PackedCmpGtI16x8Reg,
            MachineSemanticKind::PackedBitAndI16x8Reg => Self::PackedBitAndI16x8Reg,
            MachineSemanticKind::PackedBitAndNotI16x8Reg => Self::PackedBitAndNotI16x8Reg,
            MachineSemanticKind::PackedAbsI16x8Reg => Self::PackedAbsI16x8Reg,
            MachineSemanticKind::PackedAbsI8x16Reg => Self::PackedAbsI8x16Reg,
            MachineSemanticKind::PackedAbsI32x4Reg => Self::PackedAbsI32x4Reg,
            MachineSemanticKind::PackedSqrtF32x4Reg => Self::PackedSqrtF32x4Reg,
            MachineSemanticKind::PackedSqrtF64x2Reg => Self::PackedSqrtF64x2Reg,
            MachineSemanticKind::PackedConvertI32x4ToF32x4Reg => Self::PackedConvertI32x4ToF32x4Reg,
            MachineSemanticKind::PackedConvertF16x4ToF32x4Reg => Self::PackedConvertF16x4ToF32x4Reg,
            MachineSemanticKind::PackedConvertF32x4ToF16x4Reg => Self::PackedConvertF32x4ToF16x4Reg,
            MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg => {
                Self::PackedConvertF32x4ToI32x4SaturatingReg
            }
            MachineSemanticKind::PackedAlignRightBytesU8x16Reg => {
                Self::PackedAlignRightBytesU8x16Reg
            }
            MachineSemanticKind::PackedShiftLeftI16x8Reg => Self::PackedShiftLeftI16x8Reg,
            MachineSemanticKind::PackedShiftRightLogicalI16x8Reg => {
                Self::PackedShiftRightLogicalI16x8Reg
            }
            MachineSemanticKind::PackedShiftLeftU64x2Reg => Self::PackedShiftLeftU64x2Reg,
            MachineSemanticKind::PackedShiftRightLogicalU64x2Reg => {
                Self::PackedShiftRightLogicalU64x2Reg
            }
            MachineSemanticKind::PackedShiftLeftBytesU8x16Reg => Self::PackedShiftLeftBytesU8x16Reg,
            MachineSemanticKind::PackedShiftRightBytesU8x16Reg => {
                Self::PackedShiftRightBytesU8x16Reg
            }
            MachineSemanticKind::PackedShuffleU32x4Reg => Self::PackedShuffleU32x4Reg,
            MachineSemanticKind::PackedAddU32x4 => Self::PackedAddU32x4,
            MachineSemanticKind::PackedUdotU8x16ToU32x4 => Self::PackedUdotU8x16ToU32x4,
            MachineSemanticKind::PackedBitXorU64x2 => Self::PackedBitXorU64x2,
            MachineSemanticKind::PackedClmulStepU64x2 => Self::PackedClmulStepU64x2,
            MachineSemanticKind::PackedAesEncryptRound => Self::PackedAesEncryptRound,
            MachineSemanticKind::PackedAesEncryptLastRound => Self::PackedAesEncryptLastRound,
            MachineSemanticKind::PackedAesDecryptRound => Self::PackedAesDecryptRound,
            MachineSemanticKind::PackedAesDecryptLastRound => Self::PackedAesDecryptLastRound,
            MachineSemanticKind::PackedSha256Message1 => Self::PackedSha256Message1,
            MachineSemanticKind::PackedSha256Message2 => Self::PackedSha256Message2,
            MachineSemanticKind::PackedAddF32x4 => Self::PackedAddF32x4,
            MachineSemanticKind::PackedIntegerBinary512 => Self::PackedIntegerBinary512,
            MachineSemanticKind::PackedIntegerUnary512 => Self::PackedIntegerUnary512,
            MachineSemanticKind::PackedInsertHigh256Of512Reg => Self::PackedInsertHigh256Of512Reg,
            MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg => {
                Self::PackedVexShiftLeftUniformI16x8Reg
            }
            MachineSemanticKind::PackedExtract256Of512Reg => Self::PackedExtract256Of512Reg,
            MachineSemanticKind::PackedWidenU8x32ToI16x32Reg => Self::PackedWidenU8x32ToI16x32Reg,
            MachineSemanticKind::PackedBroadcastGpr512 => Self::PackedBroadcastGpr512,
            MachineSemanticKind::PackedAddF32x16 => Self::PackedAddF32x16,
            MachineSemanticKind::PackedSubF32x4 => Self::PackedSubF32x4,
            MachineSemanticKind::PackedMulF32x4 => Self::PackedMulF32x4,
            MachineSemanticKind::PackedMulF32x16 => Self::PackedMulF32x16,
            MachineSemanticKind::PackedFmaF32x4 => Self::PackedFmaF32x4,
            MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16 => {
                Self::PackedUsdotAddU8I8x64ToI32x16
            }
            MachineSemanticKind::Vpternlogd128 => Self::Vpternlogd128,
            MachineSemanticKind::Vpternlogd256 => Self::Vpternlogd256,
            MachineSemanticKind::Vpternlogd512 => Self::Vpternlogd512,
            MachineSemanticKind::PackedFmaF32x16 => Self::PackedFmaF32x16,
            MachineSemanticKind::PackedSha256Rounds2 => Self::PackedSha256Rounds2,
            MachineSemanticKind::PackedFmaF64x2 => Self::PackedFmaF64x2,
            MachineSemanticKind::PackedTableLookup2U8x16 => Self::PackedTableLookup2U8x16,
            MachineSemanticKind::PackedAbsDiffI16x8 => Self::PackedAbsDiffI16x8,
            MachineSemanticKind::PackedMulI16x8 => Self::PackedMulI16x8,
            MachineSemanticKind::PackedTblU8x16 => Self::PackedTblU8x16,
            MachineSemanticKind::PackedBitOrU8x16 => Self::PackedBitOrU8x16,
            MachineSemanticKind::PackedCmpEqU8x16 => Self::PackedCmpEqU8x16,
            MachineSemanticKind::PackedCmpGtI8x16 => Self::PackedCmpGtI8x16,
            MachineSemanticKind::PackedBitAndU8x16 => Self::PackedBitAndU8x16,
            MachineSemanticKind::PackedMovemaskU8x16 => Self::PackedMovemaskU8x16,
            MachineSemanticKind::PackedMovemaskU32x4 => Self::PackedMovemaskU32x4,
            MachineSemanticKind::PackedMovemaskU64x2 => Self::PackedMovemaskU64x2,
            MachineSemanticKind::PackedShiftLeftU32x4 => Self::PackedShiftLeftU32x4,
            MachineSemanticKind::PackedShiftRightLogicalU32x4 => Self::PackedShiftRightLogicalU32x4,
            MachineSemanticKind::PackedBitAndU32x4 => Self::PackedBitAndU32x4,
            MachineSemanticKind::PackedBitAndNotU32x4 => Self::PackedBitAndNotU32x4,
            MachineSemanticKind::PackedBitXorU32x4 => Self::PackedBitXorU32x4,
            MachineSemanticKind::PackedBitOrU32x4 => Self::PackedBitOrU32x4,
            MachineSemanticKind::PackedSubU8x16 => Self::PackedSubU8x16,
            MachineSemanticKind::PackedMinU8x16 => Self::PackedMinU8x16,
            MachineSemanticKind::PackedMaxU8x16 => Self::PackedMaxU8x16,
            MachineSemanticKind::PackedCmpEqU32x4 => Self::PackedCmpEqU32x4,
            MachineSemanticKind::PackedCmpGtI32x4 => Self::PackedCmpGtI32x4,
            MachineSemanticKind::PackedDivF32x4 => Self::PackedDivF32x4,
            MachineSemanticKind::PackedAddF64x2 => Self::PackedAddF64x2,
            MachineSemanticKind::PackedSubF64x2 => Self::PackedSubF64x2,
            MachineSemanticKind::PackedMulF64x2 => Self::PackedMulF64x2,
            MachineSemanticKind::PackedDivF64x2 => Self::PackedDivF64x2,
            MachineSemanticKind::PackedMinF32x4 => Self::PackedMinF32x4,
            MachineSemanticKind::PackedMaxF32x4 => Self::PackedMaxF32x4,
            MachineSemanticKind::PackedMinF64x2 => Self::PackedMinF64x2,
            MachineSemanticKind::PackedMaxF64x2 => Self::PackedMaxF64x2,
            MachineSemanticKind::PackedNegF32x4 => Self::PackedNegF32x4,
            MachineSemanticKind::PackedBitSelectF32x4 => Self::PackedBitSelectF32x4,
            MachineSemanticKind::PackedCmpEqF32x4 => Self::PackedCmpEqF32x4,
            MachineSemanticKind::PackedCmpLtF32x4 => Self::PackedCmpLtF32x4,
            MachineSemanticKind::PackedCmpLeF32x4 => Self::PackedCmpLeF32x4,
            MachineSemanticKind::PackedCmpEqF64x2 => Self::PackedCmpEqF64x2,
            MachineSemanticKind::PackedCmpLtF64x2 => Self::PackedCmpLtF64x2,
            MachineSemanticKind::PackedCmpLeF64x2 => Self::PackedCmpLeF64x2,
            MachineSemanticKind::PackedMulHighI16x8 => Self::PackedMulHighI16x8,
            MachineSemanticKind::PackedMulHighRoundScaleI16x8 => Self::PackedMulHighRoundScaleI16x8,
            MachineSemanticKind::PackedAddU64x2 => Self::PackedAddU64x2,
            MachineSemanticKind::PackedSubU64x2 => Self::PackedSubU64x2,
            MachineSemanticKind::PackedMaxI16x8 => Self::PackedMaxI16x8,
            MachineSemanticKind::PackedCmpEqI16x8 => Self::PackedCmpEqI16x8,
            MachineSemanticKind::PackedSaturatingAddU8x16 => Self::PackedSaturatingAddU8x16,
            MachineSemanticKind::PackedSaturatingSubU8x16 => Self::PackedSaturatingSubU8x16,
            MachineSemanticKind::PackedSaturatingAddI8x16 => Self::PackedSaturatingAddI8x16,
            MachineSemanticKind::PackedSaturatingSubI8x16 => Self::PackedSaturatingSubI8x16,
            MachineSemanticKind::PackedSaturatingAddI16x8 => Self::PackedSaturatingAddI16x8,
            MachineSemanticKind::PackedSaturatingSubI16x8 => Self::PackedSaturatingSubI16x8,
            MachineSemanticKind::PackedSaturatingAddU16x8 => Self::PackedSaturatingAddU16x8,
            MachineSemanticKind::PackedSaturatingSubU16x8 => Self::PackedSaturatingSubU16x8,
            MachineSemanticKind::PackedMinI8x16 => Self::PackedMinI8x16,
            MachineSemanticKind::PackedMaxI8x16 => Self::PackedMaxI8x16,
            MachineSemanticKind::PackedMinU16x8 => Self::PackedMinU16x8,
            MachineSemanticKind::PackedMaxU16x8 => Self::PackedMaxU16x8,
            MachineSemanticKind::PackedMinI32x4 => Self::PackedMinI32x4,
            MachineSemanticKind::PackedMaxI32x4 => Self::PackedMaxI32x4,
            MachineSemanticKind::PackedMinU32x4 => Self::PackedMinU32x4,
            MachineSemanticKind::PackedMaxU32x4 => Self::PackedMaxU32x4,
            MachineSemanticKind::PackedAvgU8x16 => Self::PackedAvgU8x16,
            MachineSemanticKind::PackedAvgU16x8 => Self::PackedAvgU16x8,
            MachineSemanticKind::PackedMulHighU16x8 => Self::PackedMulHighU16x8,
            MachineSemanticKind::PackedMulAddWordsToI32x4 => Self::PackedMulAddWordsToI32x4,
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8 => {
                Self::PackedMulAddBytesU8I8SatToI16x8
            }
            MachineSemanticKind::PackedCmpEqU64x2 => Self::PackedCmpEqU64x2,
            MachineSemanticKind::PackedCmpGtI64x2 => Self::PackedCmpGtI64x2,
            MachineSemanticKind::PackedMulI32x4 => Self::PackedMulI32x4,
            MachineSemanticKind::PackedShiftRightArithmeticI32x4 => {
                Self::PackedShiftRightArithmeticI32x4
            }
            MachineSemanticKind::PackedWidenI16x4ToI32x4 => Self::PackedWidenI16x4ToI32x4,
            MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating => {
                Self::PackedNarrowI32x4ToI16x4Saturating
            }
            MachineSemanticKind::PackedSubI32x4 => Self::PackedSubI32x4,
            MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating => {
                Self::PackedPackI32x4PairToI16x8Saturating
            }
            MachineSemanticKind::PackedDeinterleave3U8x16 => Self::PackedDeinterleave3U8x16,
            MachineSemanticKind::PackedInterleave3U8x16 => Self::PackedInterleave3U8x16,
            MachineSemanticKind::PackedDeinterleave4U8x16 => Self::PackedDeinterleave4U8x16,
            MachineSemanticKind::PackedInterleave4U8x16 => Self::PackedInterleave4U8x16,
            MachineSemanticKind::PackedInterleave4U8x8 => Self::PackedInterleave4U8x8,
            MachineSemanticKind::PackedConcatU8x8 => Self::PackedConcatU8x8,
            MachineSemanticKind::PackedWidenAddU8x8ToI16x8 => Self::PackedWidenAddU8x8ToI16x8,
            MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8 => {
                Self::PackedWidenAddLowU8x16ToI16x8
            }
            MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8 => {
                Self::PackedWidenAddHighU8x16ToI16x8
            }
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating => {
                Self::PackedNarrowPairI16x8ToU8x16Saturating
            }
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8 => Self::PackedWidenDupU8x4ToI16x8,
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4 => {
                Self::PackedRoundingShiftRightArithmeticI32x4
            }
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4 => Self::PackedWidenLowI16x8ToI32x4,
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4 => Self::PackedWidenHighI16x8ToI32x4,
            MachineSemanticKind::PackedAddU32x4Reg => Self::PackedAddU32x4Reg,
            MachineSemanticKind::PackedUdotU8x16ToU32x4Reg => Self::PackedUdotU8x16ToU32x4Reg,
            MachineSemanticKind::PackedBitXorU64x2Reg => Self::PackedBitXorU64x2Reg,
            MachineSemanticKind::PackedClmulStepU64x2Reg => Self::PackedClmulStepU64x2Reg,
            MachineSemanticKind::PackedClmulXorU64x2Reg => Self::PackedClmulXorU64x2Reg,
            MachineSemanticKind::PackedAddF32x4Reg => Self::PackedAddF32x4Reg,
            MachineSemanticKind::ScalarFloatBinaryReg => Self::ScalarFloatBinaryReg,
            MachineSemanticKind::ScalarFloatUnaryReg => Self::ScalarFloatUnaryReg,
            MachineSemanticKind::ScalarFloatCompareReg => Self::ScalarFloatCompareReg,
            MachineSemanticKind::ScalarFloatCompareFlags => Self::ScalarFloatCompareFlags,
            MachineSemanticKind::SelectI64 => Self::SelectI64,
            MachineSemanticKind::CopyFloat64 => Self::CopyFloat64,
            MachineSemanticKind::PackedSubF32x4Reg => Self::PackedSubF32x4Reg,
            MachineSemanticKind::PackedMulF32x4Reg => Self::PackedMulF32x4Reg,
            MachineSemanticKind::PackedFmaF32x4Reg => Self::PackedFmaF32x4Reg,
            MachineSemanticKind::PackedFmaF64x2Reg => Self::PackedFmaF64x2Reg,
            MachineSemanticKind::PackedTableLookup2U8x16Reg => Self::PackedTableLookup2U8x16Reg,
            MachineSemanticKind::PackedAbsDiffI16x8Reg => Self::PackedAbsDiffI16x8Reg,
            MachineSemanticKind::PackedDifferenceReg => Self::PackedDifferenceReg,
            MachineSemanticKind::PackedBitSelectI16x8Reg => Self::PackedBitSelectI16x8Reg,
            MachineSemanticKind::PackedMulI16x8Reg => Self::PackedMulI16x8Reg,
            MachineSemanticKind::PackedTblU8x16Reg => Self::PackedTblU8x16Reg,
            MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg => {
                Self::PackedSanitizeTblIndicesU8x16Reg
            }
            MachineSemanticKind::PackedTblU8x16RawReg => Self::PackedTblU8x16RawReg,
            MachineSemanticKind::PackedBitOrU8x16Reg => Self::PackedBitOrU8x16Reg,
            MachineSemanticKind::PackedCmpEqU8x16Reg => Self::PackedCmpEqU8x16Reg,
            MachineSemanticKind::PackedCmpGtI8x16Reg => Self::PackedCmpGtI8x16Reg,
            MachineSemanticKind::PackedBitAndU8x16Reg => Self::PackedBitAndU8x16Reg,
            MachineSemanticKind::PackedShiftLeftU32x4Reg => Self::PackedShiftLeftU32x4Reg,
            MachineSemanticKind::PackedShiftRightLogicalU32x4Reg => {
                Self::PackedShiftRightLogicalU32x4Reg
            }
            MachineSemanticKind::PackedBitAndU32x4Reg => Self::PackedBitAndU32x4Reg,
            MachineSemanticKind::PackedBitAndNotU32x4Reg => Self::PackedBitAndNotU32x4Reg,
            MachineSemanticKind::PackedBitXorU32x4Reg => Self::PackedBitXorU32x4Reg,
            MachineSemanticKind::PackedBitOrU32x4Reg => Self::PackedBitOrU32x4Reg,
            MachineSemanticKind::PackedSubU8x16Reg => Self::PackedSubU8x16Reg,
            MachineSemanticKind::PackedMinU8x16Reg => Self::PackedMinU8x16Reg,
            MachineSemanticKind::PackedMaxU8x16Reg => Self::PackedMaxU8x16Reg,
            MachineSemanticKind::PackedCmpEqU32x4Reg => Self::PackedCmpEqU32x4Reg,
            MachineSemanticKind::PackedCmpGtI32x4Reg => Self::PackedCmpGtI32x4Reg,
            MachineSemanticKind::PackedDivF32x4Reg => Self::PackedDivF32x4Reg,
            MachineSemanticKind::PackedAddF64x2Reg => Self::PackedAddF64x2Reg,
            MachineSemanticKind::PackedSubF64x2Reg => Self::PackedSubF64x2Reg,
            MachineSemanticKind::PackedMulF64x2Reg => Self::PackedMulF64x2Reg,
            MachineSemanticKind::PackedDivF64x2Reg => Self::PackedDivF64x2Reg,
            MachineSemanticKind::PackedMinF32x4Reg => Self::PackedMinF32x4Reg,
            MachineSemanticKind::PackedMaxF32x4Reg => Self::PackedMaxF32x4Reg,
            MachineSemanticKind::PackedMinF64x2Reg => Self::PackedMinF64x2Reg,
            MachineSemanticKind::PackedMaxF64x2Reg => Self::PackedMaxF64x2Reg,
            MachineSemanticKind::PackedNegF32x4Reg => Self::PackedNegF32x4Reg,
            MachineSemanticKind::PackedBitSelectF32x4Reg => Self::PackedBitSelectF32x4Reg,
            MachineSemanticKind::PackedCmpEqF32x4Reg => Self::PackedCmpEqF32x4Reg,
            MachineSemanticKind::PackedCmpLtF32x4Reg => Self::PackedCmpLtF32x4Reg,
            MachineSemanticKind::PackedCmpLeF32x4Reg => Self::PackedCmpLeF32x4Reg,
            MachineSemanticKind::PackedCmpEqF64x2Reg => Self::PackedCmpEqF64x2Reg,
            MachineSemanticKind::PackedCmpLtF64x2Reg => Self::PackedCmpLtF64x2Reg,
            MachineSemanticKind::PackedCmpLeF64x2Reg => Self::PackedCmpLeF64x2Reg,
            MachineSemanticKind::PackedMulHighI16x8Reg => Self::PackedMulHighI16x8Reg,
            MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg => {
                Self::PackedMulHighRoundScaleI16x8Reg
            }
            MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg => {
                Self::PackedMulHighRoundScaleI16x8RawReg
            }
            MachineSemanticKind::PackedAddU64x2Reg => Self::PackedAddU64x2Reg,
            MachineSemanticKind::PackedSubU64x2Reg => Self::PackedSubU64x2Reg,
            MachineSemanticKind::PackedMaxI16x8Reg => Self::PackedMaxI16x8Reg,
            MachineSemanticKind::PackedCmpEqI16x8Reg => Self::PackedCmpEqI16x8Reg,
            MachineSemanticKind::PackedSaturatingAddU8x16Reg => Self::PackedSaturatingAddU8x16Reg,
            MachineSemanticKind::PackedSaturatingSubU8x16Reg => Self::PackedSaturatingSubU8x16Reg,
            MachineSemanticKind::PackedSaturatingAddI8x16Reg => Self::PackedSaturatingAddI8x16Reg,
            MachineSemanticKind::PackedSaturatingSubI8x16Reg => Self::PackedSaturatingSubI8x16Reg,
            MachineSemanticKind::PackedSaturatingAddI16x8Reg => Self::PackedSaturatingAddI16x8Reg,
            MachineSemanticKind::PackedSaturatingSubI16x8Reg => Self::PackedSaturatingSubI16x8Reg,
            MachineSemanticKind::PackedSaturatingAddU16x8Reg => Self::PackedSaturatingAddU16x8Reg,
            MachineSemanticKind::PackedSaturatingSubU16x8Reg => Self::PackedSaturatingSubU16x8Reg,
            MachineSemanticKind::PackedMinI8x16Reg => Self::PackedMinI8x16Reg,
            MachineSemanticKind::PackedMaxI8x16Reg => Self::PackedMaxI8x16Reg,
            MachineSemanticKind::PackedMinU16x8Reg => Self::PackedMinU16x8Reg,
            MachineSemanticKind::PackedMaxU16x8Reg => Self::PackedMaxU16x8Reg,
            MachineSemanticKind::PackedMinI32x4Reg => Self::PackedMinI32x4Reg,
            MachineSemanticKind::PackedMaxI32x4Reg => Self::PackedMaxI32x4Reg,
            MachineSemanticKind::PackedMinU32x4Reg => Self::PackedMinU32x4Reg,
            MachineSemanticKind::PackedMaxU32x4Reg => Self::PackedMaxU32x4Reg,
            MachineSemanticKind::PackedAvgU8x16Reg => Self::PackedAvgU8x16Reg,
            MachineSemanticKind::PackedAvgU16x8Reg => Self::PackedAvgU16x8Reg,
            MachineSemanticKind::PackedMulHighU16x8Reg => Self::PackedMulHighU16x8Reg,
            MachineSemanticKind::PackedMulAddWordsToI32x4Reg => Self::PackedMulAddWordsToI32x4Reg,
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg => {
                Self::PackedMulAddBytesU8I8SatToI16x8Reg
            }
            MachineSemanticKind::PackedCmpEqU64x2Reg => Self::PackedCmpEqU64x2Reg,
            MachineSemanticKind::PackedCmpGtI64x2Reg => Self::PackedCmpGtI64x2Reg,
            MachineSemanticKind::PackedMulI32x4Reg => Self::PackedMulI32x4Reg,
            MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg => {
                Self::PackedShiftRightArithmeticI32x4Reg
            }
            MachineSemanticKind::PackedWidenI16x4ToI32x4Reg => Self::PackedWidenI16x4ToI32x4Reg,
            MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg => {
                Self::PackedNarrowI32x4ToI16x4SaturatingReg
            }
            MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg => {
                Self::PackedNarrowI32x4ToI16x4WrappingReg
            }
            MachineSemanticKind::PackedSubI32x4Reg => Self::PackedSubI32x4Reg,
            MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                Self::PackedPackI32x4PairToI16x8SaturatingReg
            }
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
                Self::PackedNarrowPairI16x8ToU8x16SaturatingReg
            }
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg => Self::PackedWidenDupU8x4ToI16x8Reg,
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg => {
                Self::PackedRoundingShiftRightArithmeticI32x4Reg
            }
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg => {
                Self::PackedWidenLowI16x8ToI32x4Reg
            }
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg => {
                Self::PackedWidenHighI16x8ToI32x4Reg
            }
            MachineSemanticKind::PackedMulAddI32x4Reg => Self::PackedMulAddI32x4Reg,
            MachineSemanticKind::PackedMulAddI16x8Reg => Self::PackedMulAddI16x8Reg,
            MachineSemanticKind::PackedMulSubI16x8Reg => Self::PackedMulSubI16x8Reg,
            MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => {
                Self::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
            }
            MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg => {
                Self::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
            }
            MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => {
                Self::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
            }
            MachineSemanticKind::PackedCopy128Reg => Self::PackedCopy128Reg,
            MachineSemanticKind::VZeroUpper => Self::VZeroUpper,
            MachineSemanticKind::PackedLoad512 => Self::PackedLoad512,
            MachineSemanticKind::PackedLoad256 => Self::PackedLoad256,
            MachineSemanticKind::PackedStore512 => Self::PackedStore512,
            MachineSemanticKind::PackedStore256 => Self::PackedStore256,
            MachineSemanticKind::PackedBroadcastLoad64To256 => Self::PackedBroadcastLoad64To256,
            MachineSemanticKind::PackedBroadcastLoad128To256 => Self::PackedBroadcastLoad128To256,
            MachineSemanticKind::PackedExtractLow128Of256Reg => Self::PackedExtractLow128Of256Reg,
            MachineSemanticKind::PackedExtractHigh128Of256Reg => Self::PackedExtractHigh128Of256Reg,
            MachineSemanticKind::PackedBlendHalvesI256Reg => Self::PackedBlendHalvesI256Reg,
            MachineSemanticKind::PackedInsertHigh128Of256Reg => Self::PackedInsertHigh128Of256Reg,
            MachineSemanticKind::PackedWidenLowInLanesU8x32Reg => {
                Self::PackedWidenLowInLanesU8x32Reg
            }
            MachineSemanticKind::PackedWidenHighInLanesU8x32Reg => {
                Self::PackedWidenHighInLanesU8x32Reg
            }
            MachineSemanticKind::PackedCopy512Reg => Self::PackedCopy512Reg,
            MachineSemanticKind::PackedCopy256Reg => Self::PackedCopy256Reg,
            MachineSemanticKind::PackedMaterializeZero256 => Self::PackedMaterializeZero256,
            MachineSemanticKind::PackedMaterializeZero512 => Self::PackedMaterializeZero512,
            MachineSemanticKind::PackedBroadcastGpr256 => Self::PackedBroadcastGpr256,
            MachineSemanticKind::PackedSplatF32x8Reg => Self::PackedSplatF32x8Reg,
            MachineSemanticKind::PackedAddF32x8Reg => Self::PackedAddF32x8Reg,
            MachineSemanticKind::PackedSubF32x8Reg => Self::PackedSubF32x8Reg,
            MachineSemanticKind::PackedMulF32x8Reg => Self::PackedMulF32x8Reg,
            MachineSemanticKind::PackedFmaF32x8Reg => Self::PackedFmaF32x8Reg,
            MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg => Self::PackedSdotAddI8x32ToI32x8Reg,
            MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg => {
                Self::PackedAvxVnniDotAddU8I8x32Reg
            }
            MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg => {
                Self::PackedUsdotAddU8I8x32ToI32x8Reg
            }
            MachineSemanticKind::PackedConvertF16x8ToF32x8Reg => Self::PackedConvertF16x8ToF32x8Reg,
            MachineSemanticKind::PackedConvertF32x8ToF16x8Reg => Self::PackedConvertF32x8ToF16x8Reg,
            MachineSemanticKind::PackedHsumF32x8ToF32Reg => Self::PackedHsumF32x8ToF32Reg,
            MachineSemanticKind::PackedAddI16x16Reg => Self::PackedAddI16x16Reg,
            MachineSemanticKind::PackedSubI16x16Reg => Self::PackedSubI16x16Reg,
            MachineSemanticKind::PackedMaddI16x16ToI32x8Reg => Self::PackedMaddI16x16ToI32x8Reg,
            MachineSemanticKind::PackedAddI32x8Reg => Self::PackedAddI32x8Reg,
            MachineSemanticKind::PackedSubI32x8Reg => Self::PackedSubI32x8Reg,
            MachineSemanticKind::PackedMulI32x8Reg => Self::PackedMulI32x8Reg,
            MachineSemanticKind::PackedPackI32x8ToI16x16Reg => Self::PackedPackI32x8ToI16x16Reg,
            MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg => Self::PackedNarrowI16x16ToU8x32Reg,
            MachineSemanticKind::PackedSraI16x16Reg => Self::PackedSraI16x16Reg,
            MachineSemanticKind::PackedSraI32x8Reg => Self::PackedSraI32x8Reg,
            MachineSemanticKind::PackedSllI32x8Reg => Self::PackedSllI32x8Reg,
            MachineSemanticKind::PackedMinI32x8Reg => Self::PackedMinI32x8Reg,
            MachineSemanticKind::PackedMaxI32x8Reg => Self::PackedMaxI32x8Reg,
            MachineSemanticKind::PackedSrlI32x8Reg => Self::PackedSrlI32x8Reg,
            MachineSemanticKind::PackedPermuteVarI32x8Reg => Self::PackedPermuteVarI32x8Reg,
            MachineSemanticKind::PackedMinI16x16Reg => Self::PackedMinI16x16Reg,
            MachineSemanticKind::PackedMaxI16x16Reg => Self::PackedMaxI16x16Reg,
            MachineSemanticKind::PackedSllI16x16Reg => Self::PackedSllI16x16Reg,
            MachineSemanticKind::PackedSrlI16x16Reg => Self::PackedSrlI16x16Reg,
            MachineSemanticKind::PackedMinF32x8Reg => Self::PackedMinF32x8Reg,
            MachineSemanticKind::PackedMaxF32x8Reg => Self::PackedMaxF32x8Reg,
            MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg => {
                Self::PackedConvertF32x8ToI32x8SaturatingReg
            }
            MachineSemanticKind::PackedConvertI32x8ToF32x8Reg => Self::PackedConvertI32x8ToF32x8Reg,
            MachineSemanticKind::PackedCmpGtI16x16Reg => Self::PackedCmpGtI16x16Reg,
            MachineSemanticKind::PackedCmpF32x8Reg => Self::PackedCmpF32x8Reg,
            MachineSemanticKind::PackedAndNotU8x32Reg => Self::PackedAndNotU8x32Reg,
            MachineSemanticKind::PackedAbsDiffI16x16Reg => Self::PackedAbsDiffI16x16Reg,
            MachineSemanticKind::PackedWidenU8x16ToI16x16Reg => Self::PackedWidenU8x16ToI16x16Reg,
            MachineSemanticKind::PackedWidenI16x8ToI32x8Reg => Self::PackedWidenI16x8ToI32x8Reg,
            MachineSemanticKind::PackedAddU8x32Reg => Self::PackedAddU8x32Reg,
            MachineSemanticKind::PackedSubU8x32Reg => Self::PackedSubU8x32Reg,
            MachineSemanticKind::PackedSaturatingAddU8x32Reg => Self::PackedSaturatingAddU8x32Reg,
            MachineSemanticKind::PackedSaturatingSubU8x32Reg => Self::PackedSaturatingSubU8x32Reg,
            MachineSemanticKind::PackedSaturatingAddI16x16Reg => Self::PackedSaturatingAddI16x16Reg,
            MachineSemanticKind::PackedSaturatingSubI16x16Reg => Self::PackedSaturatingSubI16x16Reg,
            MachineSemanticKind::PackedXorU8x32Reg => Self::PackedXorU8x32Reg,
            MachineSemanticKind::PackedAndU8x32Reg => Self::PackedAndU8x32Reg,
            MachineSemanticKind::PackedOrU8x32Reg => Self::PackedOrU8x32Reg,
            MachineSemanticKind::PackedSaturatingAddI8x32Reg => Self::PackedSaturatingAddI8x32Reg,
            MachineSemanticKind::PackedSaturatingAddU16x16Reg => Self::PackedSaturatingAddU16x16Reg,
            MachineSemanticKind::PackedSaturatingSubU16x16Reg => Self::PackedSaturatingSubU16x16Reg,
            MachineSemanticKind::PackedCmpEqI16x16Reg => Self::PackedCmpEqI16x16Reg,
            MachineSemanticKind::PackedAddI64x4Reg => Self::PackedAddI64x4Reg,
            MachineSemanticKind::PackedSubI64x4Reg => Self::PackedSubI64x4Reg,
            MachineSemanticKind::PackedCmpEqI64x4Reg => Self::PackedCmpEqI64x4Reg,
            MachineSemanticKind::PackedCmpGtI64x4Reg => Self::PackedCmpGtI64x4Reg,
            MachineSemanticKind::PackedSaturatingSubI8x32Reg => Self::PackedSaturatingSubI8x32Reg,
            MachineSemanticKind::PackedMinI8x32Reg => Self::PackedMinI8x32Reg,
            MachineSemanticKind::PackedMaxI8x32Reg => Self::PackedMaxI8x32Reg,
            MachineSemanticKind::PackedCmpGtI8x32Reg => Self::PackedCmpGtI8x32Reg,
            MachineSemanticKind::PackedMinU8x32Reg => Self::PackedMinU8x32Reg,
            MachineSemanticKind::PackedShuffleBytesU8x32Reg => Self::PackedShuffleBytesU8x32Reg,
            MachineSemanticKind::PackedMaxU8x32Reg => Self::PackedMaxU8x32Reg,
            MachineSemanticKind::PackedEqualU8x32Reg => Self::PackedEqualU8x32Reg,
            MachineSemanticKind::PackedUnpackLowWordsI16x16Reg => {
                Self::PackedUnpackLowWordsI16x16Reg
            }
            MachineSemanticKind::PackedUnpackHighWordsI16x16Reg => {
                Self::PackedUnpackHighWordsI16x16Reg
            }
            MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg => {
                Self::PackedPackInLanesI32x8ToI16x16Reg
            }
            MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg => {
                Self::PackedUnpackLowDoublewordsI16x16Reg
            }
            MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg => {
                Self::PackedUnpackHighDoublewordsI16x16Reg
            }
            MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg => {
                Self::PackedUnpackLowQuadwordsI16x16Reg
            }
            MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg => {
                Self::PackedUnpackHighQuadwordsI16x16Reg
            }
            MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg => {
                Self::PackedNarrowPairInLanesI16x16ToU8x32Reg
            }
            MachineSemanticKind::PackedMulI16x16Reg => Self::PackedMulI16x16Reg,
            MachineSemanticKind::PackedMulHighI16x16Reg => Self::PackedMulHighI16x16Reg,
            MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg => {
                Self::PackedMulHighRoundScaleI16x16Reg
            }
            MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg => {
                Self::PackedMulHighRoundScaleI16x16RawReg
            }
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg => {
                Self::PackedMulAddBytesU8I8SatToI16x16Reg
            }
            MachineSemanticKind::PackedAlignRightBytesU8x32Reg => {
                Self::PackedAlignRightBytesU8x32Reg
            }
            MachineSemanticKind::PackedPermute2x128I16x16Reg => Self::PackedPermute2x128I16x16Reg,
            MachineSemanticKind::PackedWidenU8x8ToI32x8Reg => Self::PackedWidenU8x8ToI32x8Reg,
            MachineSemanticKind::PackedUnpackLowBytesU8x32Reg => Self::PackedUnpackLowBytesU8x32Reg,
            MachineSemanticKind::PackedUnpackHighBytesU8x32Reg => {
                Self::PackedUnpackHighBytesU8x32Reg
            }
            MachineSemanticKind::PackedUnpackLowBytesU8x16Reg => Self::PackedUnpackLowBytesU8x16Reg,
            MachineSemanticKind::PackedUnpackHighBytesU8x16Reg => {
                Self::PackedUnpackHighBytesU8x16Reg
            }
            MachineSemanticKind::PackedConcatU8x8Reg => Self::PackedConcatU8x8Reg,
            MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg => Self::PackedWidenAddU8x8ToI16x8Reg,
            MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg => {
                Self::PackedWidenAddHighU8x16ToI16x8Reg
            }
            MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg => Self::PackedWidenMulU8x8ToU16x8Reg,
            MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg => {
                Self::PackedWidenMulHighU8x16ToU16x8Reg
            }
            MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg => {
                Self::PackedWidenMulAddU8x8ToU16x8Reg
            }
            MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg => {
                Self::PackedWidenMulAddHighU8x16ToU16x8Reg
            }
            MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg => {
                Self::PackedWidenMulI16x4ToI32x4Reg
            }
            MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg => {
                Self::PackedWidenMulHighI16x8ToI32x4Reg
            }
            MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg => {
                Self::PackedWidenMulAddI16x4ToI32x4Reg
            }
            MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg => {
                Self::PackedWidenMulAddHighI16x8ToI32x4Reg
            }
            MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg => {
                Self::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
            }
            MachineSemanticKind::PackedCmpGeU16x8Reg => Self::PackedCmpGeU16x8Reg,
            MachineSemanticKind::PackedCmpGtU16x8Reg => Self::PackedCmpGtU16x8Reg,
            MachineSemanticKind::PackedSubHalvingU16x8Reg => Self::PackedSubHalvingU16x8Reg,
            MachineSemanticKind::PackedShiftLanesI16x8Reg => Self::PackedShiftLanesI16x8Reg,
            MachineSemanticKind::PackedSseBinary128Reg => Self::PackedSseBinary128Reg,
            MachineSemanticKind::PackedSseUnary128Reg => Self::PackedSseUnary128Reg,
            MachineSemanticKind::PackedSseMaterializeZero => Self::PackedSseMaterializeZero,
            MachineSemanticKind::PackedSadU8x32Reg => Self::PackedSadU8x32Reg,
            MachineSemanticKind::PackedAbsI8x32Reg => Self::PackedAbsI8x32Reg,
            MachineSemanticKind::PackedAbsI16x16Reg => Self::PackedAbsI16x16Reg,
            MachineSemanticKind::PackedAbsI32x8Reg => Self::PackedAbsI32x8Reg,
            MachineSemanticKind::PackedMinU16x16Reg => Self::PackedMinU16x16Reg,
            MachineSemanticKind::PackedMaxU16x16Reg => Self::PackedMaxU16x16Reg,
            MachineSemanticKind::PackedMinU32x8Reg => Self::PackedMinU32x8Reg,
            MachineSemanticKind::PackedMaxU32x8Reg => Self::PackedMaxU32x8Reg,
            MachineSemanticKind::PackedShiftLeftUniformI16x8Reg => {
                Self::PackedShiftLeftUniformI16x8Reg
            }
            MachineSemanticKind::PackedShiftLanesU16x8Reg => Self::PackedShiftLanesU16x8Reg,
            MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => {
                Self::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
            }
            MachineSemanticKind::PackedAbsF32x4Reg => Self::PackedAbsF32x4Reg,
            MachineSemanticKind::PackedAbsF64x2Reg => Self::PackedAbsF64x2Reg,
            MachineSemanticKind::PackedNegF64x2Reg => Self::PackedNegF64x2Reg,
            MachineSemanticKind::PackedReduceIntReg => Self::PackedReduceIntReg,
            MachineSemanticKind::PackedReduceFloatReg => Self::PackedReduceFloatReg,
            MachineSemanticKind::PackedShuffleGeneralI16x8Reg => Self::PackedShuffleGeneralI16x8Reg,
            MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs => {
                Self::PackedDeinterleave3U8x16MemToRegs
            }
            MachineSemanticKind::PackedInterleave3U8x16RegsToMem => {
                Self::PackedInterleave3U8x16RegsToMem
            }
            MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs => {
                Self::PackedDeinterleave4U8x16MemToRegs
            }
            MachineSemanticKind::PackedInterleave4U8x16RegsToMem => {
                Self::PackedInterleave4U8x16RegsToMem
            }
            MachineSemanticKind::PackedInterleave4U8x8RegsToMem => {
                Self::PackedInterleave4U8x8RegsToMem
            }
            MachineSemanticKind::CopyBytes => Self::CopyBytes,
            MachineSemanticKind::VectorCopyBytes => Self::VectorCopyBytes,
            MachineSemanticKind::StreamingCopy => Self::StreamingCopy,
            MachineSemanticKind::Bmi1AndnI64 => Self::Bmi1AndnI64,
            MachineSemanticKind::Bmi1BlsrI64 => Self::Bmi1BlsrI64,
            MachineSemanticKind::Bmi2BzhiU64 => Self::Bmi2BzhiU64,
            MachineSemanticKind::BitwiseAndI64 => Self::BitwiseAndI64,
            MachineSemanticKind::BitwiseXorI64 => Self::BitwiseXorI64,
            MachineSemanticKind::CallAggregate => Self::CallAggregate,
            MachineSemanticKind::ReturnAggregate => Self::ReturnAggregate,
            MachineSemanticKind::Crash => Self::Crash,
            MachineSemanticKind::PrivilegedCrash => Self::PrivilegedCrash,
            MachineSemanticKind::HostedExitProcessI32 => Self::HostedExitProcessI32,
            MachineSemanticKind::LoadPacked3 => Self::LoadPacked3,
            MachineSemanticKind::LoadPacked5 => Self::LoadPacked5,
            MachineSemanticKind::LoadPacked6 => Self::LoadPacked6,
            MachineSemanticKind::LoadPacked7 => Self::LoadPacked7,
            MachineSemanticKind::StorePacked => Self::StorePacked,
            MachineSemanticKind::Load8 => Self::Load8,
            MachineSemanticKind::Load16 => Self::Load16,
            MachineSemanticKind::Load32 => Self::Load32,
            MachineSemanticKind::Float32ToBits => Self::Float32ToBits,
            MachineSemanticKind::Float64ToBits => Self::Float64ToBits,
            MachineSemanticKind::BitsToFloat32 => Self::BitsToFloat32,
            MachineSemanticKind::BitsToFloat64 => Self::BitsToFloat64,
            MachineSemanticKind::HostedWriteByteI32 => Self::HostedWriteByteI32,
            MachineSemanticKind::SaveFloatingControl => Self::SaveFloatingControl,
            MachineSemanticKind::RestoreFloatingControl => Self::RestoreFloatingControl,
            MachineSemanticKind::Store => Self::Store,
            MachineSemanticKind::AddressOffset => Self::AddressOffset,
            MachineSemanticKind::ByteViewAddress => Self::ByteViewAddress,
            MachineSemanticKind::AddShiftedLeftI64 => Self::AddShiftedLeftI64,
            MachineSemanticKind::MultiplyAddI64 => Self::MultiplyAddI64,
            MachineSemanticKind::ShiftedAluI64 => Self::ShiftedAluI64,
            MachineSemanticKind::ShiftedAluI32 => Self::ShiftedAluI32,
            MachineSemanticKind::Load8Indexed => Self::Load8Indexed,
            MachineSemanticKind::Load16Indexed => Self::Load16Indexed,
            MachineSemanticKind::Load32Indexed => Self::Load32Indexed,
            MachineSemanticKind::Load64Indexed => Self::Load64Indexed,
            MachineSemanticKind::LoadIndexed8 => Self::LoadIndexed8,
            MachineSemanticKind::LoadIndexed16 => Self::LoadIndexed16,
            MachineSemanticKind::LoadIndexed32 => Self::LoadIndexed32,
            MachineSemanticKind::LoadIndexed64 => Self::LoadIndexed64,
            MachineSemanticKind::StoreIndexed => Self::StoreIndexed,
            MachineSemanticKind::CompareMemI64 => Self::CompareMemI64,
            MachineSemanticKind::CompareMemByteImmediate => Self::CompareMemByteImmediate,
            MachineSemanticKind::CompareMemI64Immediate => Self::CompareMemI64Immediate,
            MachineSemanticKind::AddMemI64 => Self::AddMemI64,
            MachineSemanticKind::CompareI64Zero => Self::CompareI64Zero,
            MachineSemanticKind::MaterializeI64 => Self::MaterializeI64,
            MachineSemanticKind::CopyI64 => Self::CopyI64,
            MachineSemanticKind::ExactAddI64 => Self::ExactAddI64,
            MachineSemanticKind::ExactAddI64Immediate => Self::ExactAddI64Immediate,
            MachineSemanticKind::ExactSubtractI64 => Self::ExactSubtractI64,
            MachineSemanticKind::ExactDivideU64 => Self::ExactDivideU64,
            MachineSemanticKind::MultiplyHighU64 => Self::MultiplyHighU64,
            MachineSemanticKind::MultiplyHighI64 => Self::MultiplyHighI64,
            MachineSemanticKind::WrappingRemainderI64 => Self::WrappingRemainderI64,
            MachineSemanticKind::WrappingAddI64 => Self::WrappingAddI64,
            MachineSemanticKind::SaturatingAdd(carrier) => Self::SaturatingAdd(carrier),
            MachineSemanticKind::SaturatingSubtract(carrier) => Self::SaturatingSubtract(carrier),
            MachineSemanticKind::SaturatingDivide(carrier) => Self::SaturatingDivide(carrier),
            MachineSemanticKind::SaturatingRemainder(carrier) => Self::SaturatingRemainder(carrier),
            MachineSemanticKind::ExactMultiplyI64Immediate => Self::ExactMultiplyI64Immediate,
            MachineSemanticKind::WrappingMultiplyI64Immediate => Self::WrappingMultiplyI64Immediate,
            MachineSemanticKind::ExactSubtractI64Immediate => Self::ExactSubtractI64Immediate,
            MachineSemanticKind::WrappingSubtractI64Immediate => Self::WrappingSubtractI64Immediate,
            MachineSemanticKind::ShiftLeftI64Immediate => Self::ShiftLeftI64Immediate,
            MachineSemanticKind::ShiftRightU64Immediate => Self::ShiftRightU64Immediate,
            MachineSemanticKind::ShiftRightI64Immediate => Self::ShiftRightI64Immediate,
            MachineSemanticKind::RotateRightI64Immediate => Self::RotateRightI64Immediate,
            MachineSemanticKind::RotateRightI32Immediate => Self::RotateRightI32Immediate,
            MachineSemanticKind::BitwiseAndI64Mask => Self::BitwiseAndI64Mask,
            MachineSemanticKind::ExtractBitsU64 => Self::ExtractBitsU64,
            MachineSemanticKind::WrappingAddI64Immediate => Self::WrappingAddI64Immediate,
            MachineSemanticKind::BitwiseAndI64Immediate => Self::BitwiseAndI64Immediate,
            MachineSemanticKind::BitwiseOrI64Immediate => Self::BitwiseOrI64Immediate,
            MachineSemanticKind::BitwiseXorI64Immediate => Self::BitwiseXorI64Immediate,
            MachineSemanticKind::ConditionalBranchNonZero => Self::ConditionalBranchNonZero,
            MachineSemanticKind::ConditionalBranchZero => Self::ConditionalBranchZero,
            MachineSemanticKind::BranchIfNonZeroI64 => Self::BranchIfNonZeroI64,
            MachineSemanticKind::BranchIfZeroI64 => Self::BranchIfZeroI64,
            MachineSemanticKind::ReturnScalar => Self::ReturnScalar,
            MachineSemanticKind::ReturnUnit => Self::ReturnUnit,
            MachineSemanticKind::CompareI64 => Self::CompareI64,
            MachineSemanticKind::CompareShiftedI64 => Self::CompareShiftedI64,
            MachineSemanticKind::CompareShiftedI32 => Self::CompareShiftedI32,
            MachineSemanticKind::TestShiftedI64 => Self::TestShiftedI64,
            MachineSemanticKind::TestShiftedI32 => Self::TestShiftedI32,
            MachineSemanticKind::CompareI64Immediate => Self::CompareI64Immediate,
            MachineSemanticKind::ConditionalCompareI64 => Self::ConditionalCompareI64,
            MachineSemanticKind::ConditionalCompareI64Immediate => {
                Self::ConditionalCompareI64Immediate
            }
            MachineSemanticKind::ConditionalBranchU64LessThan => Self::ConditionalBranchU64LessThan,
            MachineSemanticKind::ConditionalBranchI64LessThan => Self::ConditionalBranchI64LessThan,
            MachineSemanticKind::ConditionalBranchU64GreaterOrEqual => {
                Self::ConditionalBranchU64GreaterOrEqual
            }
            MachineSemanticKind::ConditionalBranchI64GreaterOrEqual => {
                Self::ConditionalBranchI64GreaterOrEqual
            }
            MachineSemanticKind::ConditionalBranchU64LessOrEqual => {
                Self::ConditionalBranchU64LessOrEqual
            }
            MachineSemanticKind::ConditionalBranchU64GreaterThan => {
                Self::ConditionalBranchU64GreaterThan
            }
            MachineSemanticKind::CallScalar => Self::CallScalar,
            MachineSemanticKind::Jump => Self::Jump,
            MachineSemanticKind::ZeroExtendU8 => Self::ZeroExtendU8,
            MachineSemanticKind::ZeroExtendU32 => Self::ZeroExtendU32,
            MachineSemanticKind::ZeroExtendU16 => Self::ZeroExtendU16,
            MachineSemanticKind::ExtendIntegerWord => Self::ExtendIntegerWord,
            MachineSemanticKind::SignExtendI8 => Self::SignExtendI8,
            MachineSemanticKind::SignExtendI16 => Self::SignExtendI16,
            MachineSemanticKind::SignExtendI32 => Self::SignExtendI32,
            MachineSemanticKind::MaterializeBooleanEqual => Self::MaterializeBooleanEqual,
            MachineSemanticKind::MaterializeBooleanNotEqual => Self::MaterializeBooleanNotEqual,
            MachineSemanticKind::MaterializeBooleanU64LessThan => {
                Self::MaterializeBooleanU64LessThan
            }
            MachineSemanticKind::MaterializeBooleanI64LessThan => {
                Self::MaterializeBooleanI64LessThan
            }
            MachineSemanticKind::MaterializeBooleanU64LessOrEqual => {
                Self::MaterializeBooleanU64LessOrEqual
            }
            MachineSemanticKind::MaterializeBooleanI64LessOrEqual => {
                Self::MaterializeBooleanI64LessOrEqual
            }

            MachineSemanticKind::Load64 => Self::Load64,
            MachineSemanticKind::Load64Pair => Self::Load64Pair,
            MachineSemanticKind::Store64Pair => Self::Store64Pair,
            MachineSemanticKind::Store64 => Self::Store64,
            MachineSemanticKind::Load8Frame => Self::Load8Frame,
            MachineSemanticKind::Load16Frame => Self::Load16Frame,
            MachineSemanticKind::Load32Frame => Self::Load32Frame,
            MachineSemanticKind::Load64Frame => Self::Load64Frame,
            MachineSemanticKind::Store8Frame => Self::Store8Frame,
            MachineSemanticKind::Store16Frame => Self::Store16Frame,
            MachineSemanticKind::Store32Frame => Self::Store32Frame,
            MachineSemanticKind::PackedLoad256Frame => Self::PackedLoad256Frame,
            MachineSemanticKind::PackedLoad512Frame => Self::PackedLoad512Frame,
            MachineSemanticKind::PackedLoad128Frame => Self::PackedLoad128Frame,
            MachineSemanticKind::PackedStore256Frame => Self::PackedStore256Frame,
            MachineSemanticKind::PackedStore512Frame => Self::PackedStore512Frame,
            MachineSemanticKind::PackedStore128Frame => Self::PackedStore128Frame,
            MachineSemanticKind::LoadFloat64Frame => Self::LoadFloat64Frame,
            MachineSemanticKind::StoreFloat64Frame => Self::StoreFloat64Frame,
            MachineSemanticKind::FrameAddress => Self::FrameAddress,
            MachineSemanticKind::ImageAddress => Self::ImageAddress,
            MachineSemanticKind::ScanByteSequence => Self::ScanByteSequence,
            MachineSemanticKind::LoadEncodedScalar => Self::LoadEncodedScalar,
            MachineSemanticKind::StoreEncodedScalar => Self::StoreEncodedScalar,
            MachineSemanticKind::CompareByteSequences => Self::CompareByteSequences,
            MachineSemanticKind::ZeroBytes => Self::ZeroBytes,
            MachineSemanticKind::VectorZeroBytes => Self::VectorZeroBytes,
            MachineSemanticKind::CallUnit => Self::CallUnit,
            MachineSemanticKind::NormalizedForeignCall => Self::NormalizedForeignCall,
            MachineSemanticKind::ExactMultiplyI64 => Self::ExactMultiplyI64,
            MachineSemanticKind::ExactRemainderU64 => Self::ExactRemainderU64,
            MachineSemanticKind::WrappingSubtractI64 => Self::WrappingSubtractI64,
            MachineSemanticKind::WrappingMultiplyI64 => Self::WrappingMultiplyI64,
            MachineSemanticKind::WrappingDivideI64 => Self::WrappingDivideI64,
            MachineSemanticKind::BitwiseOrI64 => Self::BitwiseOrI64,
            MachineSemanticKind::BitwiseNotI64 => Self::BitwiseNotI64,
            MachineSemanticKind::Bmi1TrailingZerosU64 => Self::Bmi1TrailingZerosU64,
            MachineSemanticKind::Bmi1TrailingZerosU32 => Self::Bmi1TrailingZerosU32,
            MachineSemanticKind::CountOnesU64 => Self::CountOnesU64,
            MachineSemanticKind::CountOnesU32 => Self::CountOnesU32,
            MachineSemanticKind::Sse42CountOnesU64 => Self::Sse42CountOnesU64,
            MachineSemanticKind::Sse42CountOnesU32 => Self::Sse42CountOnesU32,
            MachineSemanticKind::TrailingZerosU64 => Self::TrailingZerosU64,
            MachineSemanticKind::TrailingZerosU32 => Self::TrailingZerosU32,
            MachineSemanticKind::LeadingZerosU64 => Self::LeadingZerosU64,
            MachineSemanticKind::LeadingZerosU32 => Self::LeadingZerosU32,
            MachineSemanticKind::SwapBytesU64 => Self::SwapBytesU64,
            MachineSemanticKind::SwapBytesU32 => Self::SwapBytesU32,
            MachineSemanticKind::WrappingShiftLeftI64 => Self::WrappingShiftLeftI64,
            MachineSemanticKind::WrappingShiftRightI64 => Self::WrappingShiftRightI64,
            MachineSemanticKind::WrappingShiftRightU64 => Self::WrappingShiftRightU64,
            MachineSemanticKind::Bmi2WrappingShiftI64 => Self::Bmi2WrappingShiftI64,
            MachineSemanticKind::Bmi2ExactShiftI64 => Self::Bmi2ExactShiftI64,
            MachineSemanticKind::ExactShiftLeftI64 => Self::ExactShiftLeftI64,
            MachineSemanticKind::ExactShiftRightI64 => Self::ExactShiftRightI64,
            MachineSemanticKind::ExactShiftRightU64 => Self::ExactShiftRightU64,
            MachineSemanticKind::ExactDivideI64 => Self::ExactDivideI64,
            MachineSemanticKind::ExactRemainderI64 => Self::ExactRemainderI64,
            MachineSemanticKind::SaturatingMultiply(carrier) => Self::SaturatingMultiply(carrier),
            MachineSemanticKind::TrappingInteger(form) => Self::TrappingInteger(form),
            MachineSemanticKind::PortWrite => Self::PortWrite,
            MachineSemanticKind::AtomicFence => Self::AtomicFence,
            MachineSemanticKind::AtomicAccess(form) => Self::AtomicAccess(form),
            MachineSemanticKind::AccessorScalarAccess(form) => Self::AccessorScalarAccess(form),
            MachineSemanticKind::FloatResultPolicy(form) => Self::FloatResultPolicy(form),
            MachineSemanticKind::NearestIeeeFloatArithmetic(form) => {
                Self::NearestIeeeFloatArithmetic(form)
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MachineAlternativeKey {
    pub family: MachineAlternativeFamily,
    pub variant: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MachineAlternativeApplicability {
    Always,
    ResultAliasesOperand {
        result: u16,
        operand: u16,
    },
    ResultAliasesOperandAndDistinctFromOperand {
        result: u16,
        aliased_operand: u16,
        distinct_operand: u16,
    },
    ResultAliasesOperands {
        result: u16,
        left: u16,
        right: u16,
    },
    ResultDistinctFromOperands {
        result: u16,
        left: u16,
        right: u16,
    },
    AtLeastOneOperandDoesNotAliasView {
        left: u16,
        right: u16,
        excluded_view: RegisterViewId,
    },
    OptimizationSelected {
        optimization: optimization_core::Optimization,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineMemoryEffect {
    PrivateCallbackMaterializationV1,
    CatalogFenceV1,
    AtomicFenceV1,
    TemporaryStackStorageV1,
    AtomicPointerV1,
    PackedBinary16BytesV1,
    PackedUnary16To16BytesV1,
    PackedUnary8To16BytesV1,
    PackedUnary16To8BytesV1,
    PackedUnary4To16BytesV1,
    PackedUnary16To4BytesV1,
    PackedVectorLoadBytesV1,
    PackedVectorStoreBytesV1,
    PackedTernary16BytesV1,
    CopyBytesV1,
    ScanByteSequenceV1,
    ReadEncodedScalarV1,
    WriteEncodedScalarV1,
    CompareByteSequencesV1,
    ZeroBytesV1,
    HostedWriteByteV1,
    TaskRegisterActivationV1,
    InstalledInterruptCpuCheckV1,
    InstalledInterruptTaskCommitV1,
    InstalledInterruptTablePublicationV1,

    SegmentDescriptorReloadV1,
    WritePointerV1,
    NoneV1,
    ReadPointerV1,
    WriteFrameStorageV1,
    ReadFrameStorageV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineTrapBehavior {
    ExplicitCrashV1,
    TrappingIntegerV1,
    HostedExitReturnedV1,
    HostedWriteFailureV1,
    NeverV1,
    MayArchitecturalFaultV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineBarrier {
    ExternalEffect,
    None,
    ControlFlow,
    Call,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineCallEffect {
    NoneV1,
    SupervisorNormalReturnV1,
    InternalNormalReturnV1 { pre_call_stack_alignment: u16 },
    InternalNoNormalV1 { pre_call_stack_alignment: u16 },
    ExternalNormalReturnV1 { pre_call_stack_alignment: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineCleanupEffect {
    NoneV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineSizeKnowledge {
    ExactBytes(u16),
    EncoderResolved {
        minimum_bytes: u16,
        maximum_bytes: Option<u16>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineLatencyKnowledge {
    StableBaselineUnavailable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEncodedEffects {
    pub implicit_state: ImplicitMachineState,
    pub external_operand_reads: Vec<u16>,
    pub external_operand_writes: Vec<u16>,
    pub implicit_unit_uses: Vec<register_model::RegisterUnitId>,
    pub implicit_unit_defs: Vec<register_model::RegisterUnitId>,
    pub implicit_unit_clobbers: Vec<register_model::RegisterUnitId>,
    pub memory: MachineEncodedMemoryEffect,
    pub stack: MachineEncodedStackEffect,
    pub trap: MachineEncodedTrapBehavior,
    pub control: MachineEncodedControlEffect,
}

impl MachineEncodedEffects {
    pub fn catalog_fence_v1() -> Self {
        Self {
            memory: MachineEncodedMemoryEffect::CatalogFenceV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn atomic_fence_v1() -> Self {
        Self {
            memory: MachineEncodedMemoryEffect::AtomicFenceV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn fallthrough_v1(
        external_operand_reads: Vec<u16>,
        external_operand_writes: Vec<u16>,
    ) -> Self {
        Self {
            external_operand_reads,
            external_operand_writes,
            implicit_state: ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::NeverV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        }
    }

    pub fn supervisor_call_v1(row: &register_model::RegisterInstructionConstraint) -> Self {
        Self {
            external_operand_reads: row.operand_reads(),
            external_operand_writes: row.operand_writes(),
            implicit_state: ImplicitMachineState::None,
            implicit_unit_uses: row.implicit_uses.clone(),
            implicit_unit_defs: row.implicit_defs.clone(),
            implicit_unit_clobbers: row.clobbers.clone(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::SupervisorCallV1,
        }
    }

    pub fn crash_v1(program_counter: &[register_model::RegisterUnitId]) -> Self {
        Self {
            implicit_unit_uses: program_counter.to_vec(),
            implicit_unit_defs: program_counter.to_vec(),
            trap: MachineEncodedTrapBehavior::ExplicitCrashV1,
            control: MachineEncodedControlEffect::CrashV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn privileged_stop_v1(
        program_counter: &[register_model::RegisterUnitId],
        control_flags: &[register_model::RegisterUnitId],
    ) -> Self {
        Self {
            implicit_unit_uses: program_counter.to_vec(),
            implicit_unit_defs: program_counter.to_vec(),
            implicit_unit_clobbers: control_flags.to_vec(),
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::PrivilegedStopV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn float_result_policy_v1(
        inputs: u16,
        clobbers: Vec<register_model::RegisterUnitId>,
        trapping: bool,
    ) -> Self {
        let mut effects = Self {
            implicit_unit_clobbers: clobbers,
            ..Self::fallthrough_v1((0..inputs).collect(), vec![inputs])
        };
        if trapping {
            effects.trap = MachineEncodedTrapBehavior::TrappingIntegerV1;
            effects.control = MachineEncodedControlEffect::FallThroughOrTrapV1;
        }
        effects
    }
}

pub use super::memory::MachineEncodedMemoryEffect;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedStackEffect {
    TemporaryBytesV1 {
        stack_pointer: RegisterViewId,
        byte_count: u16,
    },
    UnchangedV1,
    PopBytesV1 {
        stack_pointer: RegisterViewId,
        byte_count: u16,
    },
    CallReturnAddressLifecycleV1 {
        stack_pointer: RegisterViewId,
        return_address_byte_count: u16,
    },
}

impl MachineEncodedStackEffect {
    /// Saved caller registers, link, flags and sysctl output storage.
    pub const AARCH64_CPU_PROBE_BYTES: u16 = 688;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedTrapBehavior {
    ExplicitCrashV1,
    TrappingIntegerV1,
    HostedExitReturnedV1,
    HostedWriteFailureV1,
    NeverV1,
    MayArchitecturalFaultV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedControlEffect {
    CrashV1,
    FallThroughOrTrapV1,
    FallThroughOrStopV1,
    PrivilegedStopV1,
    HostedExitOrTrapV1,
    HostedWriteReturnOrTrapV1,
    FallThroughV1,
    AtomicRetryUntilCommitV1,
    ConditionalRelativeBranchV1,
    ReturnFromActivationStackV1,
    ReturnIndirectRegisterV1 { target: RegisterViewId },
    DirectRelativeCallV1,
    DirectRelativeTailCallV1,
    IndirectExternalCallV1,
    IndirectTableCallOrTrapV1,
    SupervisorCallV1,
    UnconditionalRelativeBranchV1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineAlternative {
    pub key: MachineAlternativeKey,
    pub applicability: MachineAlternativeApplicability,
    pub size: MachineSizeKnowledge,
    pub latency: MachineLatencyKnowledge,
    pub encoded: MachineEncodedEffects,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEffectDeclaration {
    pub semantic: MachineSemanticKind,
    pub constraint: RegisterConstraintKey, // Must exist in the catalog's `PreparedRegisterConstraintCatalog`.
    pub memory: MachineMemoryEffect,
    pub trap: MachineTrapBehavior,
    pub barrier: MachineBarrier,
    pub call: MachineCallEffect,
    pub cleanup: MachineCleanupEffect,
    pub alternatives: std::sync::Arc<[std::sync::Arc<MachineAlternative>]>, // Non-empty, strictly sorted by `key`, all sharing `MachineAlternativeFamily::from(semantic)`.
}

impl MachineEffectDeclaration {
    pub fn prefetch_read(
        constraint: register_model::RegisterConstraintKey,
        size: MachineSizeKnowledge,
    ) -> Self {
        Self::single(
            MachineSemanticKind::PrefetchRead,
            constraint,
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            MachineBarrier::ExternalEffect,
            MachineAlternativeFamily::PrefetchRead,
            size,
            MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
        )
    }

    pub fn cpu_pause(constraint: register_model::RegisterConstraintKey, byte_count: u8) -> Self {
        Self::single(
            MachineSemanticKind::CpuPause,
            constraint,
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            MachineBarrier::ExternalEffect,
            MachineAlternativeFamily::CpuPause,
            MachineSizeKnowledge::ExactBytes(byte_count.into()),
            MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
        )
    }

    pub fn map_alternatives<E>(
        &mut self,
        mut f: impl FnMut(&mut MachineAlternative) -> Result<(), E>,
    ) -> Result<(), E> {
        let updated = self
            .alternatives
            .iter()
            .map(|alternative| {
                let mut cloned = (**alternative).clone();
                f(&mut cloned)?;
                Ok(std::sync::Arc::new(cloned))
            })
            .collect::<Result<Vec<_>, E>>()?;
        self.alternatives = std::sync::Arc::from(updated);
        Ok(())
    }

    pub fn edit_alternatives(&mut self, f: impl FnOnce(&mut Vec<MachineAlternative>)) {
        let mut owned: Vec<MachineAlternative> = self
            .alternatives
            .iter()
            .map(|alternative| (**alternative).clone())
            .collect();
        f(&mut owned);
        self.alternatives = owned.into_iter().map(std::sync::Arc::new).collect();
    }

    pub fn call(
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
        pre_call_stack_alignment: u16,
        byte_count: u16,
        foreign_supervisor_bytes: Option<u16>,
        encoded: MachineEncodedEffects,
    ) -> Self {
        let mut alternative = MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(byte_count),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded,
        };
        let call = match foreign_supervisor_bytes {
            Some(supervisor_byte_count) if constraint.family == SystemCall => {
                alternative.size = MachineSizeKnowledge::ExactBytes(supervisor_byte_count);
                alternative.encoded.memory = MachineEncodedMemoryEffect::NoneV1;
                alternative.encoded.stack = MachineEncodedStackEffect::UnchangedV1;
                alternative.encoded.control = MachineEncodedControlEffect::SupervisorCallV1;
                MachineCallEffect::SupervisorNormalReturnV1
            }
            Some(_) => MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
            None if matches!(
                semantic,
                MachineSemanticKind::InvokeNoNormal | MachineSemanticKind::TailCall
            ) =>
            {
                MachineCallEffect::InternalNoNormalV1 {
                    pre_call_stack_alignment,
                }
            }
            None => MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
        };
        Self {
            semantic,
            constraint,
            memory: MachineMemoryEffect::NoneV1,
            trap: MachineTrapBehavior::NeverV1,
            barrier: MachineBarrier::Call,
            call,
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from([std::sync::Arc::new(alternative)]),
        }
    }

    pub fn single(
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
        memory: MachineMemoryEffect,
        trap: MachineTrapBehavior,
        barrier: MachineBarrier,
        family: MachineAlternativeFamily,
        size: MachineSizeKnowledge,
        encoded: MachineEncodedEffects,
    ) -> Self {
        Self {
            semantic,
            constraint,
            memory,
            trap,
            barrier,
            call: MachineCallEffect::NoneV1,
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
                key: MachineAlternativeKey { family, variant: 0 },
                applicability: MachineAlternativeApplicability::Always,
                size,
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded,
            })]),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEffectCatalog {
    pub target: NativeTarget,
    pub register_constraints: RegisterConstraintCatalogIdentity, // Must match the `PreparedRegisterConstraintCatalog` passed to validation.
    pub selected_keys: SelectedConstraintKeys,
    pub declarations: Vec<MachineEffectDeclaration>, // Sorted by `semantic` and matching `selected_keys.declaration_keys()` 1:1.
}

impl MachineEffectCatalog {
    pub fn declaration(
        &self,
        constraint: RegisterConstraintKey,
    ) -> Option<&MachineEffectDeclaration> {
        self.declarations
            .iter()
            .find(|declaration| declaration.constraint == constraint)
    }

    pub fn declaration_by_semantic(
        &self,
        semantic: MachineSemanticKind,
    ) -> Option<&MachineEffectDeclaration> {
        self.declarations
            .iter()
            .find(|declaration| declaration.semantic == semantic)
    }

    pub fn declaration_by_semantic_mut(
        &mut self,
        semantic: MachineSemanticKind,
    ) -> Option<&mut MachineEffectDeclaration> {
        self.declarations
            .iter_mut()
            .find(|declaration| declaration.semantic == semantic)
    }
}

/// Identity-bound machine effects prepared by their trusted ISA producer or checked on receipt.
/// Preparation alone does not claim independent validation of the ISA description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedMachineEffectCatalog {
    catalog: MachineEffectCatalog,
    identity: MachineEffectCatalogIdentity,
}

impl PreparedMachineEffectCatalog {
    pub const fn catalog(&self) -> &MachineEffectCatalog {
        &self.catalog
    }

    pub const fn identity(&self) -> MachineEffectCatalogIdentity {
        self.identity
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEffectCatalogValidationError {
    TargetArchitectureMismatch,
    RegisterConstraintRootMismatch,
    DuplicateSelectedConstraintKey,
    NonCanonicalDeclarations,
    DeclarationRosterMismatch,
    UnknownConstraint(MachineSemanticKind),
    NonCanonicalAlternatives(MachineSemanticKind),
    EmptyAlternatives(MachineSemanticKind),
    AlternativeFamilyMismatch(MachineSemanticKind),
    InvalidAlternativeApplicability(MachineSemanticKind),
    InvalidEncodedEffects(MachineSemanticKind),
    InvalidSizeKnowledge(MachineSemanticKind),
    BarrierMismatch(MachineSemanticKind),
}

impl std::fmt::Display for MachineEffectCatalogValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "invalid machine-effect catalog: {self:?}")
    }
}

impl std::error::Error for MachineEffectCatalogValidationError {}

/// Reuses the compiler-owned ISA catalog and its identity without replaying its producer.
/// The builder must be the target's trusted ISA owner, not a decoder of supplied data.
/// Separately supplied catalogs enter through `validate_isa_machine_effect_catalog`.
pub fn canonical_machine_effect_catalog<E>(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    build: impl FnOnce(
        NativeTarget,
        &PreparedRegisterConstraintCatalog,
    ) -> Result<MachineEffectCatalog, E>,
) -> Result<std::sync::Arc<PreparedMachineEffectCatalog>, E> {
    type Canonical = (
        NativeTarget,
        RegisterConstraintCatalogIdentity,
        std::sync::Arc<PreparedMachineEffectCatalog>,
    );
    static CANONICAL: std::sync::OnceLock<std::sync::Mutex<Vec<Canonical>>> =
        std::sync::OnceLock::new();
    let cache = CANONICAL.get_or_init(Default::default);
    let constraint_identity = constraints.identity();
    if let Some(catalog) = cache.lock().ok().and_then(|cached| {
        cached
            .iter()
            .find(|(seen_target, seen_identity, _)| {
                *seen_target == target && *seen_identity == constraint_identity
            })
            .map(|(_, _, catalog)| catalog.clone())
    }) {
        return Ok(catalog);
    }
    let catalog = build(target, constraints)?;
    let identity = machine_effect_catalog_identity(&catalog);
    let catalog = std::sync::Arc::new(PreparedMachineEffectCatalog { catalog, identity });
    if let Ok(mut cached) = cache.lock() {
        // Concurrent cold preparations may finish together; publish one retained
        // value so every caller borrows the same catalog rather than a second copy.
        if let Some((_, _, retained)) = cached.iter().find(|(seen_target, seen_identity, _)| {
            *seen_target == target && *seen_identity == constraint_identity
        }) {
            return Ok(retained.clone());
        }
        cached.push((target, constraint_identity, catalog.clone()));
    }
    Ok(catalog)
}

#[derive(Debug)]
pub enum IsaCatalogValidation<E> {
    ArchitectureMismatch,
    Structural(MachineEffectCatalogValidationError),
    SemanticMismatch,
    Builder(E),
}

pub fn validate_isa_machine_effect_catalog<E>(
    architecture: target::Architecture,
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: MachineEffectCatalog,
    build: impl Fn(NativeTarget, &PreparedRegisterConstraintCatalog) -> Result<MachineEffectCatalog, E>,
) -> Result<PreparedMachineEffectCatalog, IsaCatalogValidation<E>> {
    if target.architecture != architecture || constraints.architecture() != architecture {
        return Err(IsaCatalogValidation::ArchitectureMismatch);
    }
    let canonical = canonical_machine_effect_catalog(target, constraints, build)
        .map_err(IsaCatalogValidation::Builder)?;
    let validated = validate_machine_effect_catalog(constraints, catalog)
        .map_err(IsaCatalogValidation::Structural)?;
    if validated.catalog() != canonical.catalog() {
        return Err(IsaCatalogValidation::SemanticMismatch);
    }
    Ok(validated)
}

#[macro_export]
macro_rules! isa_machine_effect_catalog_plumbing {
    ($error:ident, $validate:ident, $architecture:expr, $label:literal, $build:path) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $error {
            TargetArchitectureMismatch,
            UnsupportedTargetAbi,
            Structural($crate::MachineEffectCatalogValidationError),
            TargetSemanticMismatch,
        }

        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "invalid {} machine effects: {:?}", $label, self)
            }
        }

        impl std::error::Error for $error {}

        pub fn $validate(
            target: ::target::NativeTarget,
            constraints: &::register_model::PreparedRegisterConstraintCatalog,
            catalog: $crate::MachineEffectCatalog,
        ) -> Result<$crate::PreparedMachineEffectCatalog, $error> {
            $crate::validate_isa_machine_effect_catalog(
                $architecture,
                target,
                constraints,
                catalog,
                $build,
            )
            .map_err(|failure| match failure {
                $crate::IsaCatalogValidation::ArchitectureMismatch => {
                    $error::TargetArchitectureMismatch
                }
                $crate::IsaCatalogValidation::Structural(error) => $error::Structural(error),
                $crate::IsaCatalogValidation::SemanticMismatch => $error::TargetSemanticMismatch,
                $crate::IsaCatalogValidation::Builder(error) => error,
            })
        }
    };
}

// Top-level dispatcher for encoding and validating x86-64 selected
// instructions. Each selected form lowers to concrete machine bytes paired with
// an exact `X86_64SelectedFormFootprint` describing its explicit register
// reads/writes, `RFLAGS` behavior, and `MachineEncodedEffects`.
//
// Specialized form families (installed interrupts, byte loops, packed SIMD,
// floating-point forms, memory, and system instructions) route to dedicated
// submodules; everything else falls through to `request_validation` and
// `scalar_forms`. Validation re-encodes the canonical sequence for the request
// and requires an exact byte-for-byte match, rejecting empty byte slices unless
// the canonical encoding itself is empty (a same-register `CopyI64`).

// Scope boundary: `encode_x86_64_selected_form` and
// `validate_x86_64_selected_form_encoding` handle only self-contained forms
// whose bytes depend solely on the physical register model, alternative key,
// and operand views. Forms that require external displacements, fixup tables,
// or frame alignment (jumps, branches, memory forms, frame accesses, and call
// templates) are exposed through dedicated re-exported entry points below.

#[path = "byte_loops/byte_loops.rs"]
mod byte_loops;
mod calls;
mod control;
mod float_forms;
mod hosted;
#[path = "memory/memory.rs"]
mod memory;
#[path = "packed_integer/packed_integer.rs"]
mod packed_integer;
mod system;

pub(crate) use calls::system_call;
use calls::{normalized_foreign_call, scalar_call, table_call};
use control::{branch_forms, jump};
pub(crate) use hosted::{hosted_exit_process, hosted_write_byte};
pub(crate) use system::register_access;
use system::{atomic, installed_interrupt, memory_fence, port_write};

pub use byte_loops::{X86ByteLoopResult, specialize_x86_64_vector_byte_loop};
use byte_loops::{
    compare_byte_sequences, copy_bytes, encoded_scalar, scan_byte_sequence, zero_bytes,
};
use float_forms::{
    float_bits, float_result_policy, floating_control, ieee_float_arithmetic, scalar_float_reg,
};

pub use branch_forms::{
    encode_x86_64_selected_i64_greater_or_equal_branch_form,
    encode_x86_64_selected_i64_less_than_branch_form, encode_x86_64_selected_nonzero_branch_form,
    encode_x86_64_selected_short_nonzero_branch_form,
    encode_x86_64_selected_short_zero_branch_form,
    encode_x86_64_selected_u64_greater_or_equal_branch_form,
    encode_x86_64_selected_u64_greater_than_branch_form,
    encode_x86_64_selected_u64_less_or_equal_branch_form,
    encode_x86_64_selected_u64_less_than_branch_form, encode_x86_64_selected_zero_branch_form,
    validate_x86_64_selected_i64_greater_or_equal_branch_form,
    validate_x86_64_selected_i64_less_than_branch_form,
    validate_x86_64_selected_nonzero_branch_form,
    validate_x86_64_selected_short_nonzero_branch_form,
    validate_x86_64_selected_short_zero_branch_form,
    validate_x86_64_selected_u64_greater_or_equal_branch_form,
    validate_x86_64_selected_u64_greater_than_branch_form,
    validate_x86_64_selected_u64_less_or_equal_branch_form,
    validate_x86_64_selected_u64_less_than_branch_form, validate_x86_64_selected_zero_branch_form,
};
pub use emit::X86_64_BYTE_LITERAL_ADDRESS_FIELD_OFFSET;
pub use hosted_write_byte::{
    encode_x86_64_selected_hosted_write_byte_form, validate_x86_64_selected_hosted_write_byte_form,
};
pub use jump::{encode_x86_64_selected_jump_form, validate_x86_64_selected_jump_form};
pub use memory::frame::{
    encode as encode_x86_64_selected_frame_form,
    encode_into as encode_x86_64_selected_frame_form_into,
    validate as validate_x86_64_selected_frame_form,
};
pub use memory::{
    encode_x86_64_selected_memory_form, encode_x86_64_selected_memory_form_into,
    validate_x86_64_selected_memory_form,
};
pub use normalized_foreign_call::{
    X86_64CallbackAddressMaterialization, X86_64CallbackMaterializationDestination,
    X86_64NormalizedForeignCallFixup, X86_64NormalizedForeignCallFixupKind,
    X86_64NormalizedForeignCallFixupState, X86_64NormalizedForeignCallTemplateError,
    encode_x86_64_selected_normalized_foreign_call_template,
    validate_x86_64_selected_normalized_foreign_call_template,
};
pub use scalar_call::{
    X86_64ScalarCallFixup, X86_64ScalarCallFixupKind, X86_64ScalarCallFixupState,
    X86_64ScalarCallTemplateError, encode_x86_64_selected_dynamic_call_template,
    encode_x86_64_selected_scalar_call_template, validate_x86_64_selected_scalar_call_template,
};
pub use table_call::{
    encode_x86_64_selected_table_call_form, validate_x86_64_selected_table_call_form,
};

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, SelectedInstructionKind, is_float_bit_transfer,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86_64SelectedFormFootprint {
    pub register_reads: Vec<RegisterViewId>, // Operand views read, in instruction operand order.
    pub register_writes: Vec<RegisterViewId>, // Operand views written, in instruction operand order.
    pub writes_rflags: bool, // True whenever the encoded sequence modifies architectural RFLAGS.
    pub encoded: MachineEncodedEffects, // Full register-unit, memory, stack, trap, and control-flow effects.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedX86_64SelectedFormEncoding {
    bytes: Vec<u8>, // Canonical x86-64 machine-code bytes for this form.
    footprint: X86_64SelectedFormFootprint, // Verified register and side-effect footprint matching `bytes`.
}

impl ValidatedX86_64SelectedFormEncoding {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub const fn footprint(&self) -> &X86_64SelectedFormFootprint {
        &self.footprint
    }
}

/// Reusable per-worker encoding buffers so steady-state row encoding allocates
/// zero heap `Vec`s for encoded bytes, operand views, or implicit register sets.
#[derive(Debug, Clone)]
pub struct X86_64SelectedFormScratch {
    pub(crate) encoding: ValidatedX86_64SelectedFormEncoding,
}

impl Default for X86_64SelectedFormScratch {
    fn default() -> Self {
        Self::new()
    }
}

impl X86_64SelectedFormScratch {
    pub fn new() -> Self {
        Self {
            encoding: ValidatedX86_64SelectedFormEncoding {
                bytes: Vec::with_capacity(48),
                footprint: X86_64SelectedFormFootprint {
                    register_reads: Vec::with_capacity(4),
                    register_writes: Vec::with_capacity(4),
                    writes_rflags: false,
                    encoded: MachineEncodedEffects {
                        external_operand_reads: Vec::with_capacity(4),
                        external_operand_writes: Vec::with_capacity(4),
                        implicit_state: selected_instructions::ImplicitMachineState::None,
                        implicit_unit_uses: Vec::with_capacity(4),
                        implicit_unit_defs: Vec::with_capacity(4),
                        implicit_unit_clobbers: Vec::with_capacity(8),
                        memory: MachineEncodedMemoryEffect::NoneV1,
                        stack: MachineEncodedStackEffect::UnchangedV1,
                        trap: MachineEncodedTrapBehavior::NeverV1,
                        control: MachineEncodedControlEffect::FallThroughV1,
                    },
                },
            },
        }
    }

    #[inline]
    pub fn bytes(&self) -> &[u8] {
        &self.encoding.bytes
    }

    #[inline]
    pub fn register_reads(&self) -> &[RegisterViewId] {
        &self.encoding.footprint.register_reads
    }

    #[inline]
    pub fn register_writes(&self) -> &[RegisterViewId] {
        &self.encoding.footprint.register_writes
    }

    #[inline]
    pub fn encoded(&self) -> &MachineEncodedEffects {
        &self.encoding.footprint.encoded
    }

    #[inline]
    pub(crate) fn clear_effects(&mut self) {
        let footprint = &mut self.encoding.footprint;
        footprint.register_reads.clear();
        footprint.register_writes.clear();
        footprint.writes_rflags = false;
        footprint.encoded.external_operand_reads.clear();
        footprint.encoded.external_operand_writes.clear();
        footprint.encoded.implicit_state = selected_instructions::ImplicitMachineState::None;
        footprint.encoded.implicit_unit_uses.clear();
        footprint.encoded.implicit_unit_defs.clear();
        footprint.encoded.implicit_unit_clobbers.clear();
        footprint.encoded.memory = MachineEncodedMemoryEffect::NoneV1;
        footprint.encoded.stack = MachineEncodedStackEffect::UnchangedV1;
        footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1;
        footprint.encoded.control = MachineEncodedControlEffect::FallThroughV1;
    }

    pub(crate) fn assign_footprint(&mut self, source: X86_64SelectedFormFootprint) {
        let footprint = &mut self.encoding.footprint;
        footprint.register_reads.clear();
        footprint
            .register_reads
            .extend_from_slice(&source.register_reads);
        footprint.register_writes.clear();
        footprint
            .register_writes
            .extend_from_slice(&source.register_writes);
        footprint.writes_rflags = source.writes_rflags;
        footprint.encoded.external_operand_reads.clear();
        footprint
            .encoded
            .external_operand_reads
            .extend_from_slice(&source.encoded.external_operand_reads);
        footprint.encoded.external_operand_writes.clear();
        footprint
            .encoded
            .external_operand_writes
            .extend_from_slice(&source.encoded.external_operand_writes);
        footprint.encoded.implicit_state = source.encoded.implicit_state;
        footprint.encoded.implicit_unit_uses.clear();
        footprint
            .encoded
            .implicit_unit_uses
            .extend_from_slice(&source.encoded.implicit_unit_uses);
        footprint.encoded.implicit_unit_defs.clear();
        footprint
            .encoded
            .implicit_unit_defs
            .extend_from_slice(&source.encoded.implicit_unit_defs);
        footprint.encoded.implicit_unit_clobbers.clear();
        footprint
            .encoded
            .implicit_unit_clobbers
            .extend_from_slice(&source.encoded.implicit_unit_clobbers);
        footprint.encoded.memory = source.encoded.memory;
        footprint.encoded.stack = source.encoded.stack;
        footprint.encoded.trap = source.encoded.trap;
        footprint.encoded.control = source.encoded.control;
    }

    pub(crate) fn assign_from_validated(&mut self, validated: ValidatedX86_64SelectedFormEncoding) {
        self.encoding.bytes.clear();
        self.encoding.bytes.extend_from_slice(&validated.bytes);
        self.assign_footprint(validated.footprint);
    }

    pub(crate) fn clone_validated(&self) -> ValidatedX86_64SelectedFormEncoding {
        self.encoding.clone()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86_64SelectedFormEncodingError {
    InstalledTable(std::sync::Arc<crate::X86InstalledTableEncodingError>),
    NonCanonicalPhysicalModel,
    LayoutDependentForm,
    AlternativeMismatch,
    OperandCountMismatch,
    UnknownOrNonGpr64View(RegisterViewId),
    IntegerOutsideI64Bits,
    ImmediateOutsideU12,
    MemoryDisplacementOutsideI32,
    BranchDisplacementOutsideI32,
    MalformedEncoding,
    EncodedFormMismatch,
    BranchDisplacementOutsideI8,
}

wire::invalid_error_display!(
    X86_64SelectedFormEncodingError,
    "x86-64 selected-form encoding"
);

// Builds a standard fall-through encoding result assuming `operands[..read_count]`
// are pure reads, `operands[read_count..]` are pure writes, and the instruction
// clobbers `condition_flags`.
pub(super) fn canonical_effects_encoding(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
    bytes: &[u8],
    read_count: usize,
    memory: MachineEncodedMemoryEffect,
) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
    let flags = physical
        .model()
        .view_named("condition_flags")
        .ok_or(X86_64SelectedFormEncodingError::NonCanonicalPhysicalModel)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: X86_64SelectedFormFootprint {
            register_reads: operands[..read_count].to_vec(),
            register_writes: operands[read_count..].to_vec(),
            writes_rflags: true,
            encoded: MachineEncodedEffects {
                external_operand_reads: (0..read_count as u16).collect(),
                external_operand_writes: (read_count as u16..operands.len() as u16).collect(),
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: flags.units.clone(),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub(crate) mod emit;

pub(crate) mod request_validation;

mod scalar_forms;

#[path = "materialization/materialization.rs"]
pub(crate) mod materialization;

const fn is_packed_simd(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedAddI16x8
            | SelectedInstructionKind::PackedSubI16x8
            | SelectedInstructionKind::PackedMulI16x8
            | SelectedInstructionKind::PackedMulHighI16x8
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | SelectedInstructionKind::PackedAddU64x2
            | SelectedInstructionKind::PackedSubU64x2
            | SelectedInstructionKind::PackedMaxI16x8
            | SelectedInstructionKind::PackedCmpEqI16x8
            | SelectedInstructionKind::PackedSaturatingAddU8x16
            | SelectedInstructionKind::PackedSaturatingSubU8x16
            | SelectedInstructionKind::PackedSaturatingAddI8x16
            | SelectedInstructionKind::PackedSaturatingSubI8x16
            | SelectedInstructionKind::PackedSaturatingAddI16x8
            | SelectedInstructionKind::PackedSaturatingSubI16x8
            | SelectedInstructionKind::PackedSaturatingAddU16x8
            | SelectedInstructionKind::PackedSaturatingSubU16x8
            | SelectedInstructionKind::PackedMinI8x16
            | SelectedInstructionKind::PackedMaxI8x16
            | SelectedInstructionKind::PackedMinU16x8
            | SelectedInstructionKind::PackedMaxU16x8
            | SelectedInstructionKind::PackedMinI32x4
            | SelectedInstructionKind::PackedMaxI32x4
            | SelectedInstructionKind::PackedMinU32x4
            | SelectedInstructionKind::PackedMaxU32x4
            | SelectedInstructionKind::PackedAvgU8x16
            | SelectedInstructionKind::PackedAvgU16x8
            | SelectedInstructionKind::PackedMulHighU16x8
            | SelectedInstructionKind::PackedMulAddWordsToI32x4
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
            | SelectedInstructionKind::PackedCmpEqU64x2
            | SelectedInstructionKind::PackedCmpGtI64x2
            | SelectedInstructionKind::PackedShuffleI16x8 { .. }
            | SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
            | SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            | SelectedInstructionKind::PackedWidenU8x4ToI16x8
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4
            | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4
            | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4
            | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedMaterializeZero
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::PackedBroadcastGpr { .. }
            | SelectedInstructionKind::PackedToGpr64
            | SelectedInstructionKind::PackedHighToGpr64
            | SelectedInstructionKind::PackedMovemaskU8x16Reg
            | SelectedInstructionKind::PackedMovemaskU32x4Reg
            | SelectedInstructionKind::PackedMovemaskU64x2Reg
            | SelectedInstructionKind::PackedFromGpr64Pair
            | SelectedInstructionKind::PackedAddI16x8Reg
            | SelectedInstructionKind::PackedSubI16x8Reg
            | SelectedInstructionKind::PackedMulI16x8Reg
            | SelectedInstructionKind::PackedMulHighI16x8Reg
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg
            | SelectedInstructionKind::PackedAddU64x2Reg
            | SelectedInstructionKind::PackedSubU64x2Reg
            | SelectedInstructionKind::PackedMaxI16x8Reg
            | SelectedInstructionKind::PackedCmpEqI16x8Reg
            | SelectedInstructionKind::PackedSaturatingAddU8x16Reg
            | SelectedInstructionKind::PackedSaturatingSubU8x16Reg
            | SelectedInstructionKind::PackedSaturatingAddI8x16Reg
            | SelectedInstructionKind::PackedSaturatingSubI8x16Reg
            | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
            | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
            | SelectedInstructionKind::PackedSaturatingAddU16x8Reg
            | SelectedInstructionKind::PackedSaturatingSubU16x8Reg
            | SelectedInstructionKind::PackedMinI8x16Reg
            | SelectedInstructionKind::PackedMaxI8x16Reg
            | SelectedInstructionKind::PackedMinU16x8Reg
            | SelectedInstructionKind::PackedMaxU16x8Reg
            | SelectedInstructionKind::PackedMinI32x4Reg
            | SelectedInstructionKind::PackedMaxI32x4Reg
            | SelectedInstructionKind::PackedMinU32x4Reg
            | SelectedInstructionKind::PackedMaxU32x4Reg
            | SelectedInstructionKind::PackedAvgU8x16Reg
            | SelectedInstructionKind::PackedAvgU16x8Reg
            | SelectedInstructionKind::PackedMulHighU16x8Reg
            | SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg
            | SelectedInstructionKind::PackedCmpEqU64x2Reg
            | SelectedInstructionKind::PackedCmpGtI64x2Reg
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
            | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
            | SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAbsI16x8
            | SelectedInstructionKind::PackedAbsI8x16
            | SelectedInstructionKind::PackedAbsI32x4
            | SelectedInstructionKind::PackedSqrtF32x4
            | SelectedInstructionKind::PackedNegF32x4
            | SelectedInstructionKind::PackedSqrtF64x2
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
            | SelectedInstructionKind::PackedAddF32x4
            | SelectedInstructionKind::PackedIntegerBinary512 { .. }
            | SelectedInstructionKind::PackedIntegerUnary512 { .. }
            | SelectedInstructionKind::PackedInsertHigh256Of512Reg
            | SelectedInstructionKind::PackedExtract256Of512Reg { .. }
            | SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg
            | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
            | SelectedInstructionKind::PackedAddF32x16
            | SelectedInstructionKind::PackedSubF32x4
            | SelectedInstructionKind::PackedMulI32x4
            | SelectedInstructionKind::PackedSubI32x4
            | SelectedInstructionKind::PackedMulF32x4
            | SelectedInstructionKind::PackedMulF32x16
            | SelectedInstructionKind::PackedFmaF32x4
            | SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
            | SelectedInstructionKind::Vpternlogd128 { .. }
            | SelectedInstructionKind::Vpternlogd256 { .. }
            | SelectedInstructionKind::Vpternlogd512 { .. }
            | SelectedInstructionKind::PackedFmaF32x16
            | SelectedInstructionKind::PackedSha256Rounds2
            | SelectedInstructionKind::PackedFmaF64x2
            | SelectedInstructionKind::PackedBitSelectF32x4
            | SelectedInstructionKind::PackedTableLookup2U8x16
            | SelectedInstructionKind::PackedWidenI16x4ToI32x4
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating
            | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedTblU8x16
            | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedCmpEqU8x16
            | SelectedInstructionKind::PackedCmpGtI8x16
            | SelectedInstructionKind::PackedBitAndU8x16
            | SelectedInstructionKind::PackedMovemaskU8x16
            | SelectedInstructionKind::PackedMovemaskU32x4
            | SelectedInstructionKind::PackedMovemaskU64x2
            | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
            | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
            | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
            | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedShuffleU32x4 { .. }
            | SelectedInstructionKind::PackedBitAndU32x4
            | SelectedInstructionKind::PackedBitAndNotU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2
            | SelectedInstructionKind::PackedAesEncryptRound
            | SelectedInstructionKind::PackedAesEncryptLastRound
            | SelectedInstructionKind::PackedAesDecryptRound
            | SelectedInstructionKind::PackedAesDecryptLastRound
            | SelectedInstructionKind::PackedSha256Message1
            | SelectedInstructionKind::PackedSha256Message2
            | SelectedInstructionKind::PackedBitXorU32x4
            | SelectedInstructionKind::PackedAbsDiffI16x8
            | SelectedInstructionKind::PackedBitOrU8x16
            | SelectedInstructionKind::PackedBitOrU32x4
            | SelectedInstructionKind::PackedSubU8x16
            | SelectedInstructionKind::PackedMinU8x16
            | SelectedInstructionKind::PackedMaxU8x16
            | SelectedInstructionKind::PackedCmpEqU32x4
            | SelectedInstructionKind::PackedCmpGtI32x4
            | SelectedInstructionKind::PackedDivF32x4
            | SelectedInstructionKind::PackedAddF64x2
            | SelectedInstructionKind::PackedSubF64x2
            | SelectedInstructionKind::PackedMulF64x2
            | SelectedInstructionKind::PackedDivF64x2
            | SelectedInstructionKind::PackedMinF32x4
            | SelectedInstructionKind::PackedMaxF32x4
            | SelectedInstructionKind::PackedMinF64x2
            | SelectedInstructionKind::PackedMaxF64x2
            | SelectedInstructionKind::PackedCmpEqF32x4
            | SelectedInstructionKind::PackedCmpLtF32x4
            | SelectedInstructionKind::PackedCmpLeF32x4
            | SelectedInstructionKind::PackedCmpEqF64x2
            | SelectedInstructionKind::PackedCmpLtF64x2
            | SelectedInstructionKind::PackedCmpLeF64x2
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedAddU8x16Reg
            | SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg
            | SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg
            | SelectedInstructionKind::PackedMinI16x8Reg
            | SelectedInstructionKind::PackedCmpGtI16x8Reg
            | SelectedInstructionKind::PackedBitAndI16x8Reg
            | SelectedInstructionKind::PackedBitAndNotI16x8Reg
            | SelectedInstructionKind::PackedAbsI16x8Reg
            | SelectedInstructionKind::PackedAbsI8x16Reg
            | SelectedInstructionKind::PackedAbsI32x4Reg
            | SelectedInstructionKind::PackedSqrtF32x4Reg
            | SelectedInstructionKind::PackedNegF32x4Reg
            | SelectedInstructionKind::PackedSqrtF64x2Reg
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
            | SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
            | SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
            | SelectedInstructionKind::PackedAddF32x4Reg
            | SelectedInstructionKind::PackedSubF32x4Reg
            | SelectedInstructionKind::PackedMulI32x4Reg
            | SelectedInstructionKind::PackedSubI32x4Reg
            | SelectedInstructionKind::PackedMulF32x4Reg
            | SelectedInstructionKind::PackedFmaF32x4Reg
            | SelectedInstructionKind::PackedFmaF64x2Reg
            | SelectedInstructionKind::PackedBitSelectF32x4Reg
            | SelectedInstructionKind::PackedTableLookup2U8x16Reg
            | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
            | SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
            | SelectedInstructionKind::PackedTblU8x16Reg
            | SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg
            | SelectedInstructionKind::PackedTblU8x16RawReg
            | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
            | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
            | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. }
            | SelectedInstructionKind::PackedStore32Indexed
            | SelectedInstructionKind::PackedLoad128Indexed { .. }
            | SelectedInstructionKind::PackedStore128Indexed { .. }
            | SelectedInstructionKind::PackedStore64Indexed { .. }
            | SelectedInstructionKind::PackedLoad256Indexed { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. }
            | SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. }
            | SelectedInstructionKind::PackedCmpEqU8x16Reg
            | SelectedInstructionKind::PackedCmpGtI8x16Reg
            | SelectedInstructionKind::PackedBitAndU8x16Reg
            | SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. }
            | SelectedInstructionKind::PackedVexShiftLeftU32x4Reg { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
            | SelectedInstructionKind::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. }
            | SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. }
            | SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. }
            | SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. }
            | SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. }
            | SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. }
            | SelectedInstructionKind::PackedShuffleU32x4Reg { .. }
            | SelectedInstructionKind::PackedBitAndU32x4Reg
            | SelectedInstructionKind::PackedBitAndNotU32x4Reg
            | SelectedInstructionKind::PackedBitXorU64x2Reg
            | SelectedInstructionKind::PackedClmulStepU64x2Reg
            | SelectedInstructionKind::PackedBitXorU32x4Reg
            | SelectedInstructionKind::PackedAbsDiffI16x8Reg
            | SelectedInstructionKind::PackedBitOrU8x16Reg
            | SelectedInstructionKind::PackedBitOrU32x4Reg
            | SelectedInstructionKind::PackedSubU8x16Reg
            | SelectedInstructionKind::PackedMinU8x16Reg
            | SelectedInstructionKind::PackedMaxU8x16Reg
            | SelectedInstructionKind::PackedCmpEqU32x4Reg
            | SelectedInstructionKind::PackedCmpGtI32x4Reg
            | SelectedInstructionKind::PackedDivF32x4Reg
            | SelectedInstructionKind::PackedAddF64x2Reg
            | SelectedInstructionKind::PackedSubF64x2Reg
            | SelectedInstructionKind::PackedMulF64x2Reg
            | SelectedInstructionKind::PackedDivF64x2Reg
            | SelectedInstructionKind::PackedMinF32x4Reg
            | SelectedInstructionKind::PackedMaxF32x4Reg
            | SelectedInstructionKind::PackedMinF64x2Reg
            | SelectedInstructionKind::PackedMaxF64x2Reg
            | SelectedInstructionKind::PackedCmpEqF32x4Reg
            | SelectedInstructionKind::PackedCmpLtF32x4Reg
            | SelectedInstructionKind::PackedCmpLeF32x4Reg
            | SelectedInstructionKind::PackedCmpEqF64x2Reg
            | SelectedInstructionKind::PackedCmpLtF64x2Reg
            | SelectedInstructionKind::PackedCmpLeF64x2Reg
            | SelectedInstructionKind::PackedAddU32x4Reg
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::VZeroUpper
            | SelectedInstructionKind::PackedLoad512 { .. } | SelectedInstructionKind::PackedLoadInteger512 { .. }
            | SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedStore512 { .. } | SelectedInstructionKind::PackedStoreInteger512 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::PackedMaterializeZero256
            | SelectedInstructionKind::PackedMaterializeZero512
            | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
            | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
            | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
            | SelectedInstructionKind::PackedCopy512Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedSplatF32x8Reg
            | SelectedInstructionKind::PackedAddF32x8Reg
            | SelectedInstructionKind::PackedSubF32x8Reg
            | SelectedInstructionKind::PackedMulF32x8Reg
            | SelectedInstructionKind::PackedFmaF32x8Reg
            | SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
            | SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg
            | SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg
            | SelectedInstructionKind::PackedHsumF32x8ToF32Reg
            | SelectedInstructionKind::PackedAddI16x16Reg
            | SelectedInstructionKind::PackedSubI16x16Reg
            | SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
            | SelectedInstructionKind::PackedAddI32x8Reg
            | SelectedInstructionKind::PackedSubI32x8Reg
            | SelectedInstructionKind::PackedMulI32x8Reg
            | SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
            | SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
            | SelectedInstructionKind::PackedSraI16x16Reg { .. }
            | SelectedInstructionKind::PackedSraI32x8Reg { .. }
            | SelectedInstructionKind::PackedSllI32x8Reg { .. }
            | SelectedInstructionKind::PackedMinI32x8Reg
            | SelectedInstructionKind::PackedMaxI32x8Reg
            | SelectedInstructionKind::PackedSrlI32x8Reg { .. }
            | SelectedInstructionKind::PackedPermuteVarI32x8Reg
            | SelectedInstructionKind::PackedMinI16x16Reg
            | SelectedInstructionKind::PackedMaxI16x16Reg
            | SelectedInstructionKind::PackedSllI16x16Reg { .. }
            | SelectedInstructionKind::PackedSrlI16x16Reg { .. }
            | SelectedInstructionKind::PackedMovemaskU8x32Reg
            | SelectedInstructionKind::PackedCmpGtI16x16Reg
            | SelectedInstructionKind::PackedCmpF32x8Reg { .. }
            | SelectedInstructionKind::PackedAndNotU8x32Reg
            | SelectedInstructionKind::PackedAbsDiffI16x16Reg
            | SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
            | SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
            | SelectedInstructionKind::PackedAddU8x32Reg
            | SelectedInstructionKind::PackedSubU8x32Reg
            | SelectedInstructionKind::PackedSaturatingAddU8x32Reg
            | SelectedInstructionKind::PackedSaturatingSubU8x32Reg
            | SelectedInstructionKind::PackedSaturatingAddI16x16Reg
            | SelectedInstructionKind::PackedSaturatingSubI16x16Reg
            | SelectedInstructionKind::PackedXorU8x32Reg
            | SelectedInstructionKind::PackedAndU8x32Reg
            | SelectedInstructionKind::PackedOrU8x32Reg
            | SelectedInstructionKind::PackedSaturatingAddI8x32Reg
            | SelectedInstructionKind::PackedSaturatingAddU16x16Reg
            | SelectedInstructionKind::PackedSaturatingSubU16x16Reg
            | SelectedInstructionKind::PackedCmpEqI16x16Reg
            | SelectedInstructionKind::PackedAddI64x4Reg
            | SelectedInstructionKind::PackedSubI64x4Reg
            | SelectedInstructionKind::PackedCmpEqI64x4Reg
            | SelectedInstructionKind::PackedCmpGtI64x4Reg
            | SelectedInstructionKind::PackedSaturatingSubI8x32Reg
            | SelectedInstructionKind::PackedMinI8x32Reg
            | SelectedInstructionKind::PackedMaxI8x32Reg
            | SelectedInstructionKind::PackedCmpGtI8x32Reg
            | SelectedInstructionKind::PackedMinU8x32Reg
            | SelectedInstructionKind::PackedShuffleBytesU8x32Reg
            | SelectedInstructionKind::PackedMaxU8x32Reg
            | SelectedInstructionKind::PackedEqualU8x32Reg
            | SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
            | SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
            | SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
            | SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | SelectedInstructionKind::PackedBlendHalvesI256Reg
            | SelectedInstructionKind::PackedInsertHigh128Of256Reg
            | SelectedInstructionKind::PackedExtractLow128Of256Reg
            | SelectedInstructionKind::PackedExtractHigh128Of256Reg
            | SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
            | SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
            | SelectedInstructionKind::PackedMulI16x16Reg
            | SelectedInstructionKind::PackedMulHighI16x16Reg
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg
            | SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { .. }
            | SelectedInstructionKind::PackedPermute2x128I16x16Reg { .. }
            | SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg
            | SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg
            | SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg
            | SelectedInstructionKind::PackedMinF32x8Reg
            | SelectedInstructionKind::PackedMaxF32x8Reg
            | SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg
            | SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg
            | SelectedInstructionKind::PackedConcatU8x8
            | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8
            | SelectedInstructionKind::PackedConcatU8x8Reg
            | SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
            | SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg
            | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
            | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
            | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
            | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
            | SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | SelectedInstructionKind::PackedCmpGeU16x8Reg
            | SelectedInstructionKind::PackedCmpGtU16x8Reg
            | SelectedInstructionKind::PackedSubHalvingU16x8Reg
            | SelectedInstructionKind::PackedShiftLanesI16x8Reg
            | SelectedInstructionKind::PackedShiftLeftUniformI16x8Reg
            | SelectedInstructionKind::PackedVexShiftLeftUniformI16x8Reg
            | SelectedInstructionKind::PackedSseBinary128Reg { .. }
            | SelectedInstructionKind::PackedSseUnary128Reg { .. }
            | SelectedInstructionKind::PackedSseMaterializeZero
            | SelectedInstructionKind::PackedSadU8x32Reg
            | SelectedInstructionKind::PackedAbsI8x32Reg
            | SelectedInstructionKind::PackedAbsI16x16Reg
            | SelectedInstructionKind::PackedAbsI32x8Reg
            | SelectedInstructionKind::PackedMinU16x16Reg
            | SelectedInstructionKind::PackedMaxU16x16Reg
            | SelectedInstructionKind::PackedMinU32x8Reg
            | SelectedInstructionKind::PackedMaxU32x8Reg
            | SelectedInstructionKind::PackedShiftLanesU16x8Reg
            | SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | SelectedInstructionKind::PackedAbsF32x4Reg
            | SelectedInstructionKind::PackedAbsF64x2Reg
            | SelectedInstructionKind::PackedNegF64x2Reg
            | SelectedInstructionKind::PackedReduceIntReg { .. }
            | SelectedInstructionKind::PackedReduceFloatReg { .. }
            | SelectedInstructionKind::PackedMulAddI16x8Reg
            | SelectedInstructionKind::PackedMulSubI16x8Reg
            | SelectedInstructionKind::PackedBitSelectI16x8Reg
            | SelectedInstructionKind::PackedClmulXorU64x2Reg
            | SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. }
            | SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8
            | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
            | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
            | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
    )
}

pub fn encode_x86_64_selected_form_into(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    scratch: &mut X86_64SelectedFormScratch,
) -> Result<(), X86_64SelectedFormEncodingError> {
    if installed_interrupt::Form::from_kind(kind).is_some() {
        scratch.assign_from_validated(installed_interrupt::encode(
            physical,
            kind,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    if matches!(
        kind,
        SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::VectorCopyBytes
            | SelectedInstructionKind::StreamingCopy
    ) {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let family = match kind {
            SelectedInstructionKind::StreamingCopy => MachineAlternativeFamily::StreamingCopy,
            SelectedInstructionKind::VectorCopyBytes => MachineAlternativeFamily::VectorCopyBytes,
            _ => MachineAlternativeFamily::CopyBytes,
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        scratch.assign_from_validated(copy_bytes::encode(physical, alternative, operands, 0)?);
        return Ok(());
    }
    if is_packed_simd(kind) {
        scratch.assign_from_validated(packed_integer::encode(
            physical,
            kind,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    if matches!(
        kind,
        SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes
    ) {
        let family = if kind == SelectedInstructionKind::VectorZeroBytes {
            MachineAlternativeFamily::VectorZeroBytes
        } else {
            MachineAlternativeFamily::ZeroBytes
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        scratch.assign_from_validated(zero_bytes::encode(physical, alternative, operands)?);
        return Ok(());
    }
    if matches!(
        kind,
        SelectedInstructionKind::LoadEncodedScalar | SelectedInstructionKind::StoreEncodedScalar
    ) {
        scratch.assign_from_validated(encoded_scalar::encode(
            physical,
            kind,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    if let SelectedInstructionKind::ScanByteSequence { predicate } = kind {
        scratch.assign_from_validated(scan_byte_sequence::encode(
            physical,
            predicate,
            alternative,
            operands,
            0,
        )?);
        return Ok(());
    }
    if kind == SelectedInstructionKind::CompareByteSequences {
        scratch.assign_from_validated(compare_byte_sequences::encode(
            physical,
            alternative,
            operands,
            0,
        )?);
        return Ok(());
    }
    if is_float_bit_transfer(kind) {
        scratch.assign_from_validated(float_bits::encode(physical, kind, alternative, operands)?);
        return Ok(());
    }
    if let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = kind {
        scratch.assign_from_validated(ieee_float_arithmetic::encode(
            physical,
            form,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    if scalar_float_reg::is_scalar_float_reg(kind) {
        scratch.assign_from_validated(scalar_float_reg::encode(
            physical,
            kind,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    if let SelectedInstructionKind::FloatResultPolicy { form } = kind {
        scratch.assign_from_validated(float_result_policy::encode(
            physical,
            form,
            alternative,
            operands,
        )?);
        return Ok(());
    }
    request_validation::validate_request(physical, kind, alternative, operands)?;
    let regs = request_validation::resolve_scalar_registers(physical, kind, operands)?;
    request_validation::validate_return_home(kind, &regs)?;
    request_validation::validate_alias_partition(kind, alternative, &regs)?;
    scalar_forms::encode_unchecked_into(kind, alternative, &regs, &mut scratch.encoding.bytes)?;
    scalar_forms::fill_footprint(kind, alternative, operands, scratch);
    Ok(())
}

pub fn encode_x86_64_selected_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
    if installed_interrupt::Form::from_kind(kind).is_some() {
        return installed_interrupt::encode(physical, kind, alternative, operands);
    }
    if matches!(
        kind,
        SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::VectorCopyBytes
            | SelectedInstructionKind::StreamingCopy
    ) {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let family = match kind {
            SelectedInstructionKind::StreamingCopy => MachineAlternativeFamily::StreamingCopy,
            SelectedInstructionKind::VectorCopyBytes => MachineAlternativeFamily::VectorCopyBytes,
            _ => MachineAlternativeFamily::CopyBytes,
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        return copy_bytes::encode(physical, alternative, operands, 0);
    }
    if is_packed_simd(kind) {
        return packed_integer::encode(physical, kind, alternative, operands);
    }
    if matches!(
        kind,
        SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes
    ) {
        let family = if kind == SelectedInstructionKind::VectorZeroBytes {
            MachineAlternativeFamily::VectorZeroBytes
        } else {
            MachineAlternativeFamily::ZeroBytes
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        return zero_bytes::encode(physical, alternative, operands);
    }
    if matches!(
        kind,
        SelectedInstructionKind::LoadEncodedScalar | SelectedInstructionKind::StoreEncodedScalar
    ) {
        return encoded_scalar::encode(physical, kind, alternative, operands);
    }
    if let SelectedInstructionKind::ScanByteSequence { predicate } = kind {
        return scan_byte_sequence::encode(physical, predicate, alternative, operands, 0);
    }
    if kind == SelectedInstructionKind::CompareByteSequences {
        return compare_byte_sequences::encode(physical, alternative, operands, 0);
    }
    if is_float_bit_transfer(kind) {
        return float_bits::encode(physical, kind, alternative, operands);
    }
    if let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = kind {
        return ieee_float_arithmetic::encode(physical, form, alternative, operands);
    }
    if scalar_float_reg::is_scalar_float_reg(kind) {
        return scalar_float_reg::encode(physical, kind, alternative, operands);
    }
    if let SelectedInstructionKind::FloatResultPolicy { form } = kind {
        return float_result_policy::encode(physical, form, alternative, operands);
    }
    request_validation::validate_request(physical, kind, alternative, operands)?;
    let regs = request_validation::resolve_scalar_registers(physical, kind, operands)?;
    request_validation::validate_return_home(kind, &regs)?;
    request_validation::validate_alias_partition(kind, alternative, &regs)?;
    let bytes = scalar_forms::encode_unchecked(kind, alternative, &regs)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: scalar_forms::footprint(kind, alternative, operands),
    })
}

pub fn validate_x86_64_selected_form_encoding(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError> {
    if installed_interrupt::Form::from_kind(kind).is_some() {
        return installed_interrupt::validate(physical, kind, alternative, operands, bytes);
    }
    if let SelectedInstructionKind::RegisterAccess { operation } = kind {
        return register_access::validate(physical, operation, alternative, operands, bytes);
    }
    if let SelectedInstructionKind::PortWrite { .. } = kind {
        return port_write::validate(physical, kind, alternative, operands, bytes);
    }
    if matches!(
        kind,
        SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::VectorCopyBytes
            | SelectedInstructionKind::StreamingCopy
    ) {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let family = match kind {
            SelectedInstructionKind::StreamingCopy => MachineAlternativeFamily::StreamingCopy,
            SelectedInstructionKind::VectorCopyBytes => MachineAlternativeFamily::VectorCopyBytes,
            _ => MachineAlternativeFamily::CopyBytes,
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        return copy_bytes::validate(physical, alternative, operands, 0, bytes);
    }
    if is_packed_simd(kind) {
        return packed_integer::validate(physical, kind, alternative, operands, bytes);
    }
    if matches!(
        kind,
        SelectedInstructionKind::ZeroBytes | SelectedInstructionKind::VectorZeroBytes
    ) {
        let family = if kind == SelectedInstructionKind::VectorZeroBytes {
            MachineAlternativeFamily::VectorZeroBytes
        } else {
            MachineAlternativeFamily::ZeroBytes
        };
        if alternative.family != family {
            return Err(X86_64SelectedFormEncodingError::AlternativeMismatch);
        }
        return zero_bytes::validate(physical, alternative, operands, bytes);
    }
    if matches!(
        kind,
        SelectedInstructionKind::LoadEncodedScalar | SelectedInstructionKind::StoreEncodedScalar
    ) {
        return encoded_scalar::validate(physical, kind, alternative, operands, bytes);
    }
    if let SelectedInstructionKind::ScanByteSequence { predicate } = kind {
        return scan_byte_sequence::validate(physical, predicate, alternative, operands, 0, bytes);
    }
    if kind == SelectedInstructionKind::CompareByteSequences {
        return compare_byte_sequences::validate(physical, alternative, operands, 0, bytes);
    }
    if is_float_bit_transfer(kind) {
        return float_bits::validate(physical, kind, alternative, operands, bytes);
    }
    if let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = kind {
        return ieee_float_arithmetic::validate(physical, form, alternative, operands, bytes);
    }
    if scalar_float_reg::is_scalar_float_reg(kind) {
        return scalar_float_reg::validate(physical, kind, alternative, operands, bytes);
    }
    if let SelectedInstructionKind::FloatResultPolicy { form } = kind {
        return float_result_policy::validate(physical, form, alternative, operands, bytes);
    }
    request_validation::validate_request(physical, kind, alternative, operands)?;
    let regs = request_validation::resolve_scalar_registers(physical, kind, operands)?;
    request_validation::validate_return_home(kind, &regs)?;
    request_validation::validate_alias_partition(kind, alternative, &regs)?;
    let canonical = scalar_forms::encode_unchecked(kind, alternative, &regs)?;
    // Only a same-register copy encodes to no bytes.
    if bytes.is_empty() && !canonical.is_empty() {
        return Err(X86_64SelectedFormEncodingError::MalformedEncoding);
    }
    if bytes != canonical {
        return Err(X86_64SelectedFormEncodingError::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: canonical,
        footprint: scalar_forms::footprint(kind, alternative, operands),
    })
}

#[cfg(test)]
pub(super) fn assert_byte_fragility(encoded: &[u8], rejects: impl Fn(&[u8]) -> bool) {
    for length in 0..encoded.len() {
        assert!(rejects(&encoded[..length]));
    }
    let mut trailing = encoded.to_vec();
    trailing.push(0);
    assert!(rejects(&trailing));
}

#[cfg(test)]
pub(crate) fn assert_every_bit_flip_rejected(encoded: &[u8], rejects: impl Fn(&[u8]) -> bool) {
    for bit in 0..encoded.len() * 8 {
        let mut changed = encoded.to_vec();
        changed[bit / 8] ^= 1 << (bit % 8);
        assert!(rejects(&changed), "changed encoding bit {bit}");
    }
}

#[cfg(test)]
mod tests;

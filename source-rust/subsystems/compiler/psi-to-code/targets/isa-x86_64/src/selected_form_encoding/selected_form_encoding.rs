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

// Width and transfer roles belong to the exhaustive selected-instruction
// catalog. Frame accesses need layout, and the forms listed below use
// other target encoders. The packed encoder rejects unknown forms.
const fn is_packed_simd(kind: SelectedInstructionKind) -> bool {
    use SelectedInstructionKind as Kind;
    use selected_instructions::VectorMemoryRole;

    // Keep the common scalar path out of the vector metadata lookup.
    if !matches!(kind, selected_instructions::dedicated_selected_forms!()) {
        return false;
    }
    let Some(metadata) = kind.vector_metadata() else {
        // Clearing upper state has no fixed-width vector operand.
        return matches!(kind, Kind::VZeroUpper);
    };
    match metadata.memory_role {
        VectorMemoryRole::FrameLoad | VectorMemoryRole::FrameStore => false,
        VectorMemoryRole::Load | VectorMemoryRole::Store | VectorMemoryRole::None => !matches!(
            kind,
            Kind::Float64ToVector128
                | Kind::Vector128ToFloat64
                | Kind::PackedLoad128Pair { .. }
                | Kind::PackedStore128Pair { .. }
                | Kind::PackedStore128Streaming { .. }
                | Kind::PackedLaneToGpr { .. }
                | Kind::PackedDifferenceReg { .. }
                | Kind::PackedMulAddI32x4Reg
                | Kind::PackedMulSubI32x4Reg
                | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
                | Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. }
                | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
                | Kind::PackedWidenHighU8x16ToI16x8Reg
                | Kind::PackedWidenMulHighU8x16ToU16x8Reg
                | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
                | Kind::PackedWidenMulI16x4ToI32x4Reg
                | Kind::PackedWidenMulHighI16x8ToI32x4Reg
                | Kind::PackedWidenMulAddI16x4ToI32x4Reg
                | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
                | Kind::PackedWidenMulI32x2ToI64x2Reg
                | Kind::PackedWidenMulHighI32x4ToI64x2Reg
                | Kind::PackedWidenMulU32x2ToU64x2Reg
                | Kind::PackedWidenMulHighU32x4ToU64x2Reg
                | Kind::PackedWidenMulAddI32x2ToI64x2Reg
                | Kind::PackedWidenMulAddHighI32x4ToI64x2Reg
                | Kind::PackedWidenMulAddU32x2ToU64x2Reg
                | Kind::PackedWidenMulAddHighU32x4ToU64x2Reg
        ),
    }
}

// Dedicated encoders already produce an owned result. Scalar encoding
// instead writes directly to the caller's buffer when one is available.
#[inline]
fn encode_specialized(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Option<ValidatedX86_64SelectedFormEncoding>, X86_64SelectedFormEncodingError> {
    if installed_interrupt::Form::from_kind(kind).is_some() {
        return installed_interrupt::encode(physical, kind, alternative, operands).map(Some);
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
        return copy_bytes::encode(physical, alternative, operands, 0).map(Some);
    }
    if is_packed_simd(kind) {
        return packed_integer::encode(physical, kind, alternative, operands).map(Some);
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
        return zero_bytes::encode(physical, alternative, operands).map(Some);
    }
    if matches!(
        kind,
        SelectedInstructionKind::LoadEncodedScalar | SelectedInstructionKind::StoreEncodedScalar
    ) {
        return encoded_scalar::encode(physical, kind, alternative, operands).map(Some);
    }
    if let SelectedInstructionKind::ScanByteSequence { predicate } = kind {
        return scan_byte_sequence::encode(physical, predicate, alternative, operands, 0).map(Some);
    }
    if kind == SelectedInstructionKind::CompareByteSequences {
        return compare_byte_sequences::encode(physical, alternative, operands, 0).map(Some);
    }
    if is_float_bit_transfer(kind) {
        return float_bits::encode(physical, kind, alternative, operands).map(Some);
    }
    if let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = kind {
        return ieee_float_arithmetic::encode(physical, form, alternative, operands).map(Some);
    }
    if scalar_float_reg::is_scalar_float_reg(kind) {
        return scalar_float_reg::encode(physical, kind, alternative, operands).map(Some);
    }
    if let SelectedInstructionKind::FloatResultPolicy { form } = kind {
        return float_result_policy::encode(physical, form, alternative, operands).map(Some);
    }
    Ok(None)
}

pub fn encode_x86_64_selected_form_into(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    scratch: &mut X86_64SelectedFormScratch,
) -> Result<(), X86_64SelectedFormEncodingError> {
    if let Some(encoding) = encode_specialized(physical, kind, alternative, operands)? {
        scratch.assign_from_validated(encoding);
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
    if let Some(encoding) = encode_specialized(physical, kind, alternative, operands)? {
        return Ok(encoding);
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

// Selects chunk widths, deployment vector feature gates, and bulk-copy scratch
// operands for inline and bulk byte-extent copies.

use crate::instruction_selection::SelectedInstructionError;
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterConstraintKey, RegisterOperandAccess,
};
use selected_instructions::{SelectedInstructionId, VirtualRegister, VirtualRegisterId};
use semantic_vocabulary::IntegerSign;

pub(crate) const INLINE_MAX_BYTES: u32 = 64;

/// Minimum extent size for 16-byte AArch64 vector inline copies. Keeping
/// 16-byte copies scalar avoids store-to-load forwarding stalls when a 16-byte
/// value was just materialized via narrower 4- or 8-byte stores (for example
/// lane writes or two-GPR aggregate returns).
pub(crate) const VECTOR128_MIN_BYTES: u32 = 32;

/// Returns whether 256-bit x86-64 vector copies (`vmovups ymm`) are guaranteed
/// by the deployment's architectural CPU feature set.
pub(crate) fn allows_x86_vector256_copy(
    architecture: target::Architecture,
    x86_deployment_features: target::X86FeatureSet,
) -> bool {
    architecture == target::Architecture::X86_64
        && x86_deployment_features
            .with_implied()
            .contains(target::X86TargetFeature::Avx)
}

/// Returns whether 512-bit x86-64 vector copies (`vmovdqu64 zmm`) are
/// guaranteed by the deployment's architectural CPU feature set.
pub(crate) fn allows_x86_vector512_copy(
    architecture: target::Architecture,
    x86_deployment_features: target::X86FeatureSet,
) -> bool {
    architecture == target::Architecture::X86_64
        && x86_deployment_features
            .with_implied()
            .contains(target::X86TargetFeature::Avx512f)
}

/// Returns whether 128-bit vector zero-fill is legal for the deployment.
/// On x86-64, `PackedMaterializeZero` encodes VEX `vpxor xmm, xmm, xmm` and
/// therefore requires AVX; AArch64 NEON uses baseline `movi`.
pub(crate) fn allows_vector128_zero_fill(
    architecture: target::Architecture,
    x86_deployment_features: target::X86FeatureSet,
) -> bool {
    match architecture {
        target::Architecture::X86_64 => x86_deployment_features
            .with_implied()
            .contains(target::X86TargetFeature::Avx),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => true,
    }
}

/// Returns whether 256-bit vector zero-fill is legal for the deployment.
/// On x86-64, `PackedMaterializeZero256` encodes `vpxor ymm, ymm, ymm` (AVX2).
pub(crate) fn allows_vector256_zero_fill(
    architecture: target::Architecture,
    x86_deployment_features: target::X86FeatureSet,
) -> bool {
    architecture == target::Architecture::X86_64
        && x86_deployment_features
            .with_implied()
            .contains(target::X86TargetFeature::Avx2)
}

pub(crate) fn chunks_with_max(byte_size: u32, max_width: u32) -> impl Iterator<Item = (u32, u8)> {
    let mut offset = 0;
    std::iter::from_fn(move || {
        let width = [64u32, 32, 16, 8, 4, 2, 1]
            .into_iter()
            .find(|width| *width <= max_width && *width <= byte_size - offset)?;
        let chunk = (offset, width as u8);
        offset += width;
        Some(chunk)
    })
}

pub(crate) fn bulk_operands(
    instruction: SelectedInstructionId,
    inputs: [VirtualRegisterId; 3],
    key: RegisterConstraintKey,
    catalog: &PreparedRegisterConstraintCatalog,
    registers: &mut Vec<VirtualRegister>,
) -> Result<[VirtualRegisterId; 5], SelectedInstructionError> {
    let row = super::super::constraints::row(catalog, key)?;
    let reject = || SelectedInstructionError::MissingConstraint(key);
    // Bulk `CopyBytes` requires 3 `Use` inputs (source, destination, count)
    // followed by 2 unpinned early-clobber `Def` scratch registers for the
    // lowering's loop cursor/temporary state.
    if row.operands.len() != 5
        || row.operands.iter().enumerate().any(|(index, operand)| {
            operand.operand as usize != index
                || operand.access
                    != if index < 3 {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                || operand.tied_to.is_some()
                || (index >= 3 && (!operand.early_clobber || operand.fixed_view.is_some()))
        })
    {
        return Err(reject());
    }
    let mut operands = [inputs[0], inputs[1], inputs[2], inputs[0], inputs[0]];
    for index in 3..5 {
        operands[index] =
            crate::instruction_selection::selection::construction::scalar_graph::push_scratch(
                registers,
                row.operands[index].class,
                IntegerSign::Unsigned,
                instruction,
                index as u16,
            )
            .ok_or_else(reject)?;
    }
    Ok(operands)
}

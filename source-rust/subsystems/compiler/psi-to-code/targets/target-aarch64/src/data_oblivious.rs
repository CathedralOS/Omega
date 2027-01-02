//! AArch64 Data Independent Timing (DIT) instruction legality rules.
//!
//! Enforces that every selected instruction operating on secret virtual registers
//! or secret CPU flags (`NZCV`) belongs to the admitted AArch64 DIT subset:
//! - Admitted: register moves, integer ALU/bitwise/add/sub/mul, immediate/public-count
//!   shifts, comparisons (which propagate secrecy into `NZCV`), branchless `CSET`
//!   (`MaterializeBoolean*`) and `CSEL`/`CSINC`/`CSINV`/`CSNEG` (`SelectI64` /
//!   `SelectTransformedI64`), `CCMP` (`ConditionalCompareI64*`), and fixed-offset /
//!   public-address loads & stores.
//! - Rejected fail-closed: secret-dependent branches (`B.cond`, `CBZ`, `CBNZ`, `TBZ`,
//!   `TBNZ`), indirect calls/jumps on secret targets, secret memory base/index operands,
//!   secret variable shift counts, `SDIV`/`UDIV`, trapping ops on secret operands, and
//!   any unrecognized instruction touching secret provenance.

use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegisterId, terminator_instruction,
};
use target::SecretTimingViolationKind;

/// How an instruction affects the secrecy of architectural condition flags (`NZCV`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64DitFlagsEffect {
    /// Flags are preserved unchanged.
    Unchanged,
    /// Flags are overwritten by a public operation (clearing flag secrecy).
    Public,
    /// Flags are overwritten by an operation reading a secret operand.
    Secret,
}

/// Violation reported when an AArch64 instruction breaks DIT secrecy rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64DitViolation {
    pub instruction: SelectedInstructionId,
    pub kind: SecretTimingViolationKind,
    pub detail: &'static str,
}

fn operand_is_secret(
    instruction: &SelectedInstruction,
    operand_index: u16,
    is_secret_reg: &impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    instruction
        .operand(operand_index)
        .is_some_and(|operand| is_secret_reg(operand.virtual_register))
}

fn any_use_is_secret(
    instruction: &SelectedInstruction,
    is_secret_reg: &impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    instruction.vreg_uses().any(is_secret_reg)
}

fn any_operand_is_secret(
    instruction: &SelectedInstruction,
    is_secret_reg: &impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    instruction
        .operands
        .iter()
        .any(|operand| is_secret_reg(operand.virtual_register))
}

/// Check one AArch64 selected instruction against the DIT legality table.
pub fn check_aarch64_dit_instruction(
    instruction: &SelectedInstruction,
    flags_are_secret: bool,
    is_secret_reg: impl Fn(VirtualRegisterId) -> bool,
) -> Result<Aarch64DitFlagsEffect, Aarch64DitViolation> {
    use SelectedInstructionKind as Kind;

    let any_use_secret = any_use_is_secret(instruction, &is_secret_reg);
    let any_op_secret = any_operand_is_secret(instruction, &is_secret_reg);
    let reject = |kind, detail| {
        Err(Aarch64DitViolation {
            instruction: instruction.id,
            kind,
            detail,
        })
    };

    // Subset dispatch over the 600+ variant ISA catalog; unknown instructions
    // with secret operands fail closed below.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        // ── Control flow (B.cond / CBZ / CBNZ / indirect call) ──────────────
        Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchZero
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan
        | Kind::ConditionalBranchU64GreaterOrEqual
        | Kind::ConditionalBranchI64GreaterOrEqual
        | Kind::ConditionalBranchU64LessOrEqual
        | Kind::ConditionalBranchU64GreaterThan => {
            if flags_are_secret || any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretControlFlow,
                    "AArch64 B.cond depends on secret NZCV flags or operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
        Kind::BranchIfNonZeroI64 | Kind::BranchIfZeroI64 => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretControlFlow,
                    "AArch64 CBZ/CBNZ depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
        Kind::Jump | Kind::ReturnUnit | Kind::ReturnScalar | Kind::ReturnAggregate { .. } => {
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
        Kind::CallUnit { target }
        | Kind::CallScalar { target }
        | Kind::CallAggregate { target } => {
            if matches!(target, SelectedCallTarget::Callable { .. })
                && operand_is_secret(instruction, 0, &is_secret_reg)
            {
                return reject(
                    SecretTimingViolationKind::SecretControlFlow,
                    "AArch64 indirect call target depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Public)
        }

        // ── Comparisons (propagate secrecy to NZCV) ─────────────────────────
        Kind::CompareI64
        | Kind::CompareI64Zero
        | Kind::CompareI64Immediate { .. }
        | Kind::CompareShiftedI64 { .. }
        | Kind::CompareShiftedI32 { .. }
        | Kind::TestShiftedI64 { .. }
        | Kind::TestShiftedI32 { .. } => Ok(if any_use_secret {
            Aarch64DitFlagsEffect::Secret
        } else {
            Aarch64DitFlagsEffect::Public
        }),
        Kind::ConditionalCompareI64 { .. } | Kind::ConditionalCompareI64Immediate { .. } => {
            Ok(if flags_are_secret || any_use_secret {
                Aarch64DitFlagsEffect::Secret
            } else {
                Aarch64DitFlagsEffect::Public
            })
        }

        // ── Branchless materialization & selection (CSET / CSEL) ────────────
        Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual
        | Kind::SelectI64 { .. }
        | Kind::SelectTransformedI64 { .. } => Ok(Aarch64DitFlagsEffect::Unchanged),

        // ── Variable-time division / remainder (SDIV / UDIV FORBIDDEN) ──────
        Kind::ExactDivideU64 { .. }
        | Kind::ExactRemainderU64 { .. }
        | Kind::WrappingDivideI64 { .. }
        | Kind::WrappingRemainderI64 { .. }
        | Kind::ExactDivideI64 { .. }
        | Kind::ExactRemainderI64 { .. }
        | Kind::SaturatingDivide { .. }
        | Kind::SaturatingRemainder { .. } => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretVariableTimeDivideOrRemainder,
                    "AArch64 SDIV/UDIV is variable-time and forbidden on secret operands",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }

        // ── Trapping arithmetic (FORBIDDEN on secrets) ──────────────────────
        Kind::TrappingInteger { .. } => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretTrappingOperation,
                    "AArch64 trapping integer operation is forbidden on secret operands",
                );
            }
            Ok(Aarch64DitFlagsEffect::Public)
        }

        // ── Variable shifts (count operand 1 MUST be public) ────────────────
        Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | Kind::ExactShiftLeftI64 { .. }
        | Kind::ExactShiftRightI64 { .. }
        | Kind::ExactShiftRightU64 { .. } => {
            if operand_is_secret(instruction, 1, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretShiftCount,
                    "AArch64 variable shift count depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }

        // ── DIT-safe ALU, moves, extensions, immediate shifts ───────────────
        Kind::CopyI64
        | Kind::MaterializeI64 { .. }
        | Kind::ZeroExtendU8
        | Kind::ZeroExtendU16
        | Kind::ZeroExtendU32
        | Kind::SignExtendI8
        | Kind::SignExtendI16
        | Kind::SignExtendI32
        | Kind::ExtendIntegerWord(_)
        | Kind::SwapBytesU64
        | Kind::SwapBytesU32
        | Kind::WrappingAddI64
        | Kind::WrappingSubtractI64
        | Kind::WrappingMultiplyI64
        | Kind::WrappingMultiplyI64Immediate { .. }
        | Kind::WrappingSubtractI64Immediate { .. }
        | Kind::WrappingAddI64Immediate { .. }
        | Kind::ExactAddI64 { .. }
        | Kind::ExactSubtractI64 { .. }
        | Kind::ExactMultiplyI64 { .. }
        | Kind::ExactAddI64Immediate { .. }
        | Kind::ExactSubtractI64Immediate { .. }
        | Kind::ExactMultiplyI64Immediate { .. }
        | Kind::MultiplyHighU64
        | Kind::MultiplyHighI64
        | Kind::MultiplyAddI64
        | Kind::BitwiseAndI64
        | Kind::BitwiseOrI64
        | Kind::BitwiseXorI64
        | Kind::BitwiseNotI64
        | Kind::BitwiseAndI64Immediate { .. }
        | Kind::BitwiseOrI64Immediate { .. }
        | Kind::BitwiseXorI64Immediate { .. }
        | Kind::BitwiseAndI64Mask { .. }
        | Kind::ShiftLeftI64Immediate { .. }
        | Kind::ShiftRightU64Immediate { .. }
        | Kind::ShiftRightI64Immediate { .. }
        | Kind::RotateRightI64Immediate { .. }
        | Kind::RotateRightI32Immediate { .. }
        | Kind::ExtractBitsU64 { .. }
        | Kind::AddShiftedLeftI64 { .. }
        | Kind::ShiftedAluI64 { .. }
        | Kind::ShiftedAluI32 { .. }
        | Kind::LeadingZerosU64
        | Kind::LeadingZerosU32
        | Kind::TrailingZerosU64
        | Kind::TrailingZerosU32
        | Kind::CountOnesU64
        | Kind::CountOnesU32 => Ok(Aarch64DitFlagsEffect::Unchanged),

        // ── Fixed-slot frame loads & stores (address is static frame slot) ──
        // Fixed-width integer SIMD and immediate lane permutations preserve flags.
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedSubU8x16Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedSubI32x4Reg
        | Kind::PackedAddU64x2Reg
        | Kind::PackedSubU64x2Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedBitAndU8x16Reg
        | Kind::PackedBitAndU32x4Reg
        | Kind::PackedBitAndNotU32x4Reg
        | Kind::PackedBitXorU32x4Reg
        | Kind::PackedBitOrU32x4Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedShiftLeftBytesU8x16Reg { .. }
        | Kind::PackedShiftRightBytesU8x16Reg { .. }
        | Kind::PackedShuffleU32x4Reg { .. }
        | Kind::PackedClmulStepU64x2Reg
        | Kind::PackedClmulProductU64x2Reg { .. }
        | Kind::PackedUnaryRoundReg { .. }
        | Kind::PackedBinaryRoundReg { .. }
        | Kind::PackedTernaryRoundReg { .. }
        | Kind::PackedCopy128Reg
        | Kind::PackedFromGpr64ZeroExtend
        | Kind::PackedFromGpr64Pair
        | Kind::PackedToGpr64
        | Kind::PackedHighToGpr64
        | Kind::PackedLaneToGpr { .. }
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedStore128Frame { .. } => Ok(Aarch64DitFlagsEffect::Unchanged),

        Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::Store64 { .. } => Ok(Aarch64DitFlagsEffect::Unchanged),

        // ── Pointer-based loads & stores (address/index operands MUST be public)
        Kind::PackedLoad128 { .. }
        | Kind::Load8 { .. }
        | Kind::Load16 { .. }
        | Kind::Load32 { .. }
        | Kind::Load64 { .. }
        | Kind::Load64Pair { .. } => {
            if operand_is_secret(instruction, 0, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "AArch64 load base address depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
        Kind::PackedStore128 { .. } | Kind::Store { .. } | Kind::Store64Pair { .. } => {
            if operand_is_secret(instruction, 0, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "AArch64 store base address depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
        Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::StoreIndexed { .. }
        | Kind::AddressOffset { .. }
        | Kind::ByteViewAddress => {
            if operand_is_secret(instruction, 0, &is_secret_reg)
                || operand_is_secret(instruction, 1, &is_secret_reg)
            {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "AArch64 indexed memory address depends on secret operand",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }

        // ── Fail closed on any other instruction touching secret provenance ─
        _ => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::UnadmittedSecretInstruction,
                    "AArch64 instruction is not admitted in the DIT secret subset",
                );
            }
            Ok(Aarch64DitFlagsEffect::Unchanged)
        }
    }
}

/// Mandatory pre-emission DIT verifier for an AArch64 `SelectedFunction`.
pub fn verify_aarch64_dit_function(function: &SelectedFunction) -> Result<(), Aarch64DitViolation> {
    if !function.payloads.has_secret_registers() {
        return Ok(());
    }
    let is_secret = |reg: VirtualRegisterId| function.payloads.is_secret_register(reg);
    for block in &function.blocks {
        let mut flags_are_secret = false;
        for instruction in &block.instructions {
            match check_aarch64_dit_instruction(instruction, flags_are_secret, is_secret)? {
                Aarch64DitFlagsEffect::Unchanged => {}
                Aarch64DitFlagsEffect::Public => flags_are_secret = false,
                Aarch64DitFlagsEffect::Secret => flags_are_secret = true,
            }
        }
        let term = terminator_instruction(&block.terminator);
        let _ = check_aarch64_dit_instruction(term, flags_are_secret, is_secret)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectI64Condition, SelectedInstructionProvenance, SelectedOperand, SelectedOperands,
    };

    fn inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: &[(u32, RegisterOperandAccess)],
    ) -> SelectedInstruction {
        let mut ops = SelectedOperands::default();
        for (index, &(reg, access)) in operands.iter().enumerate() {
            ops.push(SelectedOperand {
                operand: index as u16,
                virtual_register: VirtualRegisterId(reg),
                class: register_model::RegisterClassId(0),
                access,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });
        }
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: ops,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn packed_secret_lanes_preserve_flags_and_require_public_addresses() {
        use SelectedInstructionKind as Kind;
        let secret = |register: VirtualRegisterId| register.0 == 1;
        let inputs = [
            (1, RegisterOperandAccess::Use),
            (2, RegisterOperandAccess::Use),
            (3, RegisterOperandAccess::Def),
        ];
        for kind in [
            Kind::PackedAddU32x4Reg,
            Kind::PackedBitXorU32x4Reg,
            Kind::PackedBitOrU32x4Reg,
        ] {
            assert_eq!(
                check_aarch64_dit_instruction(&inst(1, kind, &inputs), true, secret).unwrap(),
                Aarch64DitFlagsEffect::Unchanged
            );
        }
        for kind in [
            Kind::PackedShiftLeftU32x4Reg { count: 7 },
            Kind::PackedShuffleU32x4Reg { control: 27 },
            Kind::PackedLaneToGpr {
                lane_bytes: 4,
                lane_index: 3,
                sign_extend: false,
            },
        ] {
            assert_eq!(
                check_aarch64_dit_instruction(
                    &inst(2, kind, &[inputs[0], inputs[2]]),
                    true,
                    secret
                )
                .unwrap(),
                Aarch64DitFlagsEffect::Unchanged
            );
        }
        for kind in [Kind::PackedShiftLanesI16x8Reg, Kind::PackedAddF32x4Reg] {
            assert_eq!(
                check_aarch64_dit_instruction(&inst(3, kind, &inputs), false, |_| true)
                    .unwrap_err()
                    .kind,
                SecretTimingViolationKind::UnadmittedSecretInstruction
            );
        }
        let store = inst(4, Kind::PackedStore128 { byte_offset: 0 }, &inputs[..2]);
        assert_eq!(
            check_aarch64_dit_instruction(&store, false, secret)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::SecretMemoryAddressing
        );
        assert!(check_aarch64_dit_instruction(&store, false, |register| register.0 == 2).is_ok());
    }

    #[test]
    fn aarch64_dit_admits_branchless_secret_compare_cset_csel_and_public_count_shift() {
        let is_secret = |reg: VirtualRegisterId| matches!(reg.0, 1..=4);
        let cmp = inst(
            1,
            SelectedInstructionKind::CompareI64,
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Use),
            ],
        );
        let flags = check_aarch64_dit_instruction(&cmp, false, is_secret).unwrap();
        assert_eq!(flags, Aarch64DitFlagsEffect::Secret);

        let cset = inst(
            2,
            SelectedInstructionKind::MaterializeBooleanEqual,
            &[(3, RegisterOperandAccess::Def)],
        );
        assert_eq!(
            check_aarch64_dit_instruction(&cset, true, is_secret).unwrap(),
            Aarch64DitFlagsEffect::Unchanged
        );

        let csel = inst(
            3,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::NotEqual,
            },
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Use),
                (4, RegisterOperandAccess::Def),
            ],
        );
        assert!(check_aarch64_dit_instruction(&csel, true, is_secret).is_ok());

        let pub_shift = inst(
            4,
            SelectedInstructionKind::WrappingShiftLeftI64,
            &[
                (1, RegisterOperandAccess::Use),
                (5, RegisterOperandAccess::Use),
                (4, RegisterOperandAccess::Def),
            ],
        );
        assert!(check_aarch64_dit_instruction(&pub_shift, false, is_secret).is_ok());
    }

    #[test]
    fn aarch64_dit_rejects_secret_cbz_bcond_memory_index_shift_count_and_sdiv() {
        let is_secret = |reg: VirtualRegisterId| reg.0 == 1;

        // Secret flags into B.cond -> rejected.
        let bcond = inst(10, SelectedInstructionKind::ConditionalBranchNonZero, &[]);
        let err = check_aarch64_dit_instruction(&bcond, true, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretControlFlow);

        // Secret operand into CBZ -> rejected.
        let cbz = inst(
            11,
            SelectedInstructionKind::BranchIfZeroI64,
            &[(1, RegisterOperandAccess::Use)],
        );
        let err = check_aarch64_dit_instruction(&cbz, false, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretControlFlow);

        // Secret memory index -> rejected.
        let load_idx = inst(
            12,
            SelectedInstructionKind::Load64Indexed,
            &[
                (2, RegisterOperandAccess::Use),
                (1, RegisterOperandAccess::Use),
                (3, RegisterOperandAccess::Def),
            ],
        );
        let err = check_aarch64_dit_instruction(&load_idx, false, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretMemoryAddressing);

        // Secret variable shift count -> rejected.
        let bad_shift = inst(
            13,
            SelectedInstructionKind::WrappingShiftRightU64,
            &[
                (2, RegisterOperandAccess::Use),
                (1, RegisterOperandAccess::Use),
                (3, RegisterOperandAccess::Def),
            ],
        );
        let err = check_aarch64_dit_instruction(&bad_shift, false, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretShiftCount);

        // SDIV/UDIV on secret -> rejected.
        let sdiv = inst(
            14,
            SelectedInstructionKind::ExactDivideI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: selected_instructions::ExactFactHandle::from_raw(1).unwrap(),
            },
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Use),
                (3, RegisterOperandAccess::Def),
            ],
        );
        let err = check_aarch64_dit_instruction(&sdiv, false, is_secret).unwrap_err();
        assert_eq!(
            err.kind,
            SecretTimingViolationKind::SecretVariableTimeDivideOrRemainder
        );
    }
}

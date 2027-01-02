//! x86-64 Data Operand Independent Timing (DOIT) instruction legality rules.
//!
//! Enforces that every selected instruction operating on secret virtual registers
//! or secret CPU flags belongs to the admitted x86-64 DOIT subset:
//! - Admitted: register moves, integer ALU/bitwise/add/sub/mul, immediate/public-count
//!   shifts, comparisons (which propagate secrecy into `RFLAGS`), branchless `SETcc`
//!   (`MaterializeBoolean*`) and `CMOVcc` (`SelectI64`), and fixed-offset/public-address
//!   loads & stores.
//! - Rejected fail-closed: secret-dependent conditional branches, indirect calls/jumps
//!   on secret targets, secret memory base/index operands, secret variable shift counts,
//!   variable-time `DIV`/`IDIV`, trapping ops on secret operands, and any unrecognized
//!   instruction touching secret provenance.

use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegisterId, terminator_instruction,
};
use target::SecretTimingViolationKind;

/// How an instruction affects the secrecy of architectural condition flags (`RFLAGS`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86DoitFlagsEffect {
    /// Flags are preserved unchanged.
    Unchanged,
    /// Flags are overwritten by a public operation (clearing flag secrecy).
    Public,
    /// Flags are overwritten by an operation reading a secret operand.
    Secret,
}

/// Violation reported when an x86-64 instruction breaks DOIT secrecy rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86DoitViolation {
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

/// Check one x86-64 selected instruction against the DOIT legality table.
pub fn check_x86_64_doit_instruction(
    instruction: &SelectedInstruction,
    flags_are_secret: bool,
    is_secret_reg: impl Fn(VirtualRegisterId) -> bool,
) -> Result<X86DoitFlagsEffect, X86DoitViolation> {
    use SelectedInstructionKind as Kind;

    let any_use_secret = any_use_is_secret(instruction, &is_secret_reg);
    let any_op_secret = any_operand_is_secret(instruction, &is_secret_reg);
    let reject = |kind, detail| {
        Err(X86DoitViolation {
            instruction: instruction.id,
            kind,
            detail,
        })
    };

    // Subset dispatch over the 600+ variant ISA catalog; unknown instructions
    // with secret operands fail closed below.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        // ── Control flow ────────────────────────────────────────────────────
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
                    "x86-64 conditional branch depends on secret flags or operand",
                );
            }
            Ok(X86DoitFlagsEffect::Unchanged)
        }
        Kind::BranchIfNonZeroI64 | Kind::BranchIfZeroI64 => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretControlFlow,
                    "x86-64 compare-and-branch depends on secret operand",
                );
            }
            Ok(X86DoitFlagsEffect::Unchanged)
        }
        Kind::Jump | Kind::ReturnUnit | Kind::ReturnScalar | Kind::ReturnAggregate { .. } => {
            Ok(X86DoitFlagsEffect::Unchanged)
        }
        Kind::CallUnit { target }
        | Kind::CallScalar { target }
        | Kind::CallAggregate { target } => {
            if matches!(target, SelectedCallTarget::Callable { .. })
                && operand_is_secret(instruction, 0, &is_secret_reg)
            {
                return reject(
                    SecretTimingViolationKind::SecretControlFlow,
                    "x86-64 indirect call target depends on secret operand",
                );
            }
            Ok(X86DoitFlagsEffect::Public)
        }

        // ── Comparisons (propagate secrecy to RFLAGS) ───────────────────────
        Kind::CompareI64
        | Kind::CompareI64Zero
        | Kind::CompareI64Immediate { .. }
        | Kind::CompareShiftedI64 { .. }
        | Kind::CompareShiftedI32 { .. }
        | Kind::TestShiftedI64 { .. }
        | Kind::TestShiftedI32 { .. } => Ok(if any_use_secret {
            X86DoitFlagsEffect::Secret
        } else {
            X86DoitFlagsEffect::Public
        }),
        Kind::CompareMemI64 { .. } | Kind::CompareMemI64Immediate { .. } => {
            // Memory address operand (operand 0) must be public.
            if operand_is_secret(instruction, 0, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "x86-64 memory compare address depends on secret operand",
                );
            }
            Ok(if any_use_secret {
                X86DoitFlagsEffect::Secret
            } else {
                X86DoitFlagsEffect::Public
            })
        }

        // ── Branchless materialization & selection (SETcc / CMOVcc) ─────────
        Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual
        | Kind::SelectI64 { .. }
        | Kind::SelectTransformedI64 { .. } => Ok(X86DoitFlagsEffect::Unchanged),

        // ── Variable-time division / remainder (FORBIDDEN on secrets) ───────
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
                    "x86-64 DIV/IDIV is variable-time and forbidden on secret operands",
                );
            }
            Ok(X86DoitFlagsEffect::Public)
        }

        // ── Trapping arithmetic (FORBIDDEN on secrets) ──────────────────────
        Kind::TrappingInteger { .. } => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::SecretTrappingOperation,
                    "x86-64 trapping integer operation is forbidden on secret operands",
                );
            }
            Ok(X86DoitFlagsEffect::Public)
        }

        // ── Variable shifts (count operand 1 MUST be public) ────────────────
        Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | Kind::ExactShiftLeftI64 { .. }
        | Kind::ExactShiftRightI64 { .. }
        | Kind::ExactShiftRightU64 { .. }
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. } => {
            if operand_is_secret(instruction, 1, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretShiftCount,
                    "x86-64 variable shift count depends on secret operand",
                );
            }
            Ok(if any_use_secret {
                X86DoitFlagsEffect::Secret
            } else {
                X86DoitFlagsEffect::Public
            })
        }

        // ── DOIT-safe ALU, moves, extensions, immediate shifts ──────────────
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
        | Kind::SwapBytesU32 => Ok(X86DoitFlagsEffect::Unchanged),

        Kind::WrappingAddI64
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
        | Kind::AddShiftedLeftI64 { .. }
        | Kind::Bmi1AndnI64
        | Kind::Bmi1BlsrI64
        | Kind::Bmi2BzhiU64
        | Kind::CountOnesU64
        | Kind::CountOnesU32
        | Kind::Sse42CountOnesU64
        | Kind::Sse42CountOnesU32
        | Kind::LzcntU64
        | Kind::LzcntU32
        | Kind::Bmi1TrailingZerosU64
        | Kind::Bmi1TrailingZerosU32 => Ok(if any_use_secret {
            X86DoitFlagsEffect::Secret
        } else {
            X86DoitFlagsEffect::Public
        }),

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
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedStore128Frame { .. } => Ok(X86DoitFlagsEffect::Unchanged),

        Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::Store64 { .. } => Ok(X86DoitFlagsEffect::Unchanged),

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
                    "x86-64 load base address depends on secret operand",
                );
            }
            Ok(X86DoitFlagsEffect::Unchanged)
        }
        Kind::PackedStore128 { .. } | Kind::Store { .. } | Kind::Store64Pair { .. } => {
            if operand_is_secret(instruction, 0, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "x86-64 store base address depends on secret operand",
                );
            }
            Ok(X86DoitFlagsEffect::Unchanged)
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
                    "x86-64 indexed memory address depends on secret operand",
                );
            }
            Ok(X86DoitFlagsEffect::Unchanged)
        }
        Kind::AddMemI64 { .. } => {
            if operand_is_secret(instruction, 0, &is_secret_reg) {
                return reject(
                    SecretTimingViolationKind::SecretMemoryAddressing,
                    "x86-64 memory ALU address depends on secret operand",
                );
            }
            Ok(if any_use_secret {
                X86DoitFlagsEffect::Secret
            } else {
                X86DoitFlagsEffect::Public
            })
        }

        // ── Fail closed on any other instruction touching secret provenance ─
        _ => {
            if any_op_secret {
                return reject(
                    SecretTimingViolationKind::UnadmittedSecretInstruction,
                    "x86-64 instruction is not admitted in the DOIT secret subset",
                );
            }
            Ok(X86DoitFlagsEffect::Public)
        }
    }
}

/// Mandatory pre-emission DOIT verifier for an x86-64 `SelectedFunction`.
pub fn verify_x86_64_doit_function(function: &SelectedFunction) -> Result<(), X86DoitViolation> {
    if !function.payloads.has_secret_registers() {
        return Ok(());
    }
    let is_secret = |reg: VirtualRegisterId| function.payloads.is_secret_register(reg);
    for block in &function.blocks {
        let mut flags_are_secret = false;
        for instruction in &block.instructions {
            match check_x86_64_doit_instruction(instruction, flags_are_secret, is_secret)? {
                X86DoitFlagsEffect::Unchanged => {}
                X86DoitFlagsEffect::Public => flags_are_secret = false,
                X86DoitFlagsEffect::Secret => flags_are_secret = true,
            }
        }
        let term = terminator_instruction(&block.terminator);
        let _ = check_x86_64_doit_instruction(term, flags_are_secret, is_secret)?;
    }
    Ok(())
}

/// Mandatory x86-64 DOIT verifier requiring explicit processor-model or
/// OS-maintained DOITM environment evidence (`wiki/spec/language/secret_data.md#admission-and-establishment`).
///
/// Rejects secret-bearing functions fail-closed with `MissingTimingFeature` when
/// `evidence` supplies neither an unconditional ISA guarantee nor an admitted
/// `IA32_UARCH_MISC_CTL.DOITM` environment contract — no blanket x86-64 exception.
pub fn verify_x86_64_doit_function_with_evidence(
    function: &SelectedFunction,
    evidence: target::TimingFeatureEvidence,
) -> Result<(), X86DoitViolation> {
    if !function.payloads.has_secret_registers() {
        return Ok(());
    }
    if !evidence.x86_timing_admitted() {
        let site = function
            .blocks
            .first()
            .and_then(|block| block.instructions.first())
            .map(|inst| inst.id)
            .unwrap_or(SelectedInstructionId(0));
        return Err(X86DoitViolation {
            instruction: site,
            kind: SecretTimingViolationKind::MissingTimingFeature,
            detail: "x86-64 secret operations require admitted DOITM environment or unconditional ISA processor-model timing evidence",
        });
    }
    verify_x86_64_doit_function(function)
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
                check_x86_64_doit_instruction(&inst(1, kind, &inputs), true, secret).unwrap(),
                X86DoitFlagsEffect::Unchanged
            );
        }
        for kind in [
            Kind::PackedShiftLeftU32x4Reg { count: 7 },
            Kind::PackedShuffleU32x4Reg { control: 27 },
        ] {
            assert_eq!(
                check_x86_64_doit_instruction(
                    &inst(2, kind, &[inputs[0], inputs[2]]),
                    true,
                    secret
                )
                .unwrap(),
                X86DoitFlagsEffect::Unchanged
            );
        }
        for kind in [Kind::PackedShiftLanesI16x8Reg, Kind::PackedAddF32x4Reg] {
            assert_eq!(
                check_x86_64_doit_instruction(&inst(3, kind, &inputs), false, |_| true)
                    .unwrap_err()
                    .kind,
                SecretTimingViolationKind::UnadmittedSecretInstruction
            );
        }
        let store = inst(4, Kind::PackedStore128 { byte_offset: 0 }, &inputs[..2]);
        assert_eq!(
            check_x86_64_doit_instruction(&store, false, secret)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::SecretMemoryAddressing
        );
        assert!(check_x86_64_doit_instruction(&store, false, |register| register.0 == 2).is_ok());
    }

    #[test]
    fn x86_doit_admits_branchless_secret_compare_setcc_cmov_and_public_count_shift() {
        let is_secret = |reg: VirtualRegisterId| matches!(reg.0, 1..=4);
        let cmp = inst(
            1,
            SelectedInstructionKind::CompareI64,
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Use),
            ],
        );
        let flags = check_x86_64_doit_instruction(&cmp, false, is_secret).unwrap();
        assert_eq!(flags, X86DoitFlagsEffect::Secret);

        let setcc = inst(
            2,
            SelectedInstructionKind::MaterializeBooleanEqual,
            &[(3, RegisterOperandAccess::Def)],
        );
        assert_eq!(
            check_x86_64_doit_instruction(&setcc, true, is_secret).unwrap(),
            X86DoitFlagsEffect::Unchanged
        );

        let cmov = inst(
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
        assert!(check_x86_64_doit_instruction(&cmov, true, is_secret).is_ok());

        // Secret value shifted by public count (reg 5) is DOIT-safe.
        let pub_shift = inst(
            4,
            SelectedInstructionKind::WrappingShiftLeftI64,
            &[
                (1, RegisterOperandAccess::Use),
                (5, RegisterOperandAccess::Use),
                (4, RegisterOperandAccess::Def),
            ],
        );
        assert!(check_x86_64_doit_instruction(&pub_shift, false, is_secret).is_ok());

        // Storing a secret value (reg 1) to a public address (reg 5) is DOIT-safe.
        let pub_addr_store = inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            &[
                (5, RegisterOperandAccess::Use),
                (1, RegisterOperandAccess::Use),
            ],
        );
        assert!(check_x86_64_doit_instruction(&pub_addr_store, false, is_secret).is_ok());
    }

    #[test]
    fn x86_doit_rejects_secret_branch_memory_index_shift_count_and_div() {
        let is_secret = |reg: VirtualRegisterId| reg.0 == 1;

        // Secret flags into conditional branch -> rejected.
        let jcc = inst(10, SelectedInstructionKind::ConditionalBranchNonZero, &[]);
        let err = check_x86_64_doit_instruction(&jcc, true, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretControlFlow);

        // Secret memory base address -> rejected.
        let load = inst(
            11,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Def),
            ],
        );
        let err = check_x86_64_doit_instruction(&load, false, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretMemoryAddressing);

        // Secret variable shift count (operand 1) -> rejected.
        let bad_shift = inst(
            12,
            SelectedInstructionKind::WrappingShiftLeftI64,
            &[
                (2, RegisterOperandAccess::Use),
                (1, RegisterOperandAccess::Use),
                (3, RegisterOperandAccess::Def),
            ],
        );
        let err = check_x86_64_doit_instruction(&bad_shift, false, is_secret).unwrap_err();
        assert_eq!(err.kind, SecretTimingViolationKind::SecretShiftCount);

        // Variable-time DIV on secret -> rejected.
        let div = inst(
            13,
            SelectedInstructionKind::WrappingDivideI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: selected_instructions::ExactFactHandle::from_raw(1).unwrap(),
            },
            &[
                (1, RegisterOperandAccess::Use),
                (2, RegisterOperandAccess::Use),
                (3, RegisterOperandAccess::Def),
            ],
        );
        let err = check_x86_64_doit_instruction(&div, false, is_secret).unwrap_err();
        assert_eq!(
            err.kind,
            SecretTimingViolationKind::SecretVariableTimeDivideOrRemainder
        );
    }
}

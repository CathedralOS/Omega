pub(crate) use target_x86_64::form_effects::register_access::effects;

use super::super::emit::{assemble_labeled_stream, modrm, rex};
use super::super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, RegisterViewId,
    SelectedInstructionKind, ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::{
    ControlRegister, FxStateOperation, GlobalDescriptorTableOperation as DescriptorOp,
    InterruptControlKind, PrivilegeExitKind, RegisterOperation as Operation, SegmentRegister,
    SegmentReload, SystemRegister,
};

pub(crate) fn family(operation: Operation) -> Result<Family, Error> {
    target_x86_64::form_effects::register_access::family(operation)
        .ok_or(Error::AlternativeMismatch)
}

mod descriptor;

pub(crate) mod installed_table;

fn mov_reg(bytes: &mut Vec<u8>, src: u8, dst: u8, wide: bool) {
    bytes.extend([rex(wide, src, 0, dst), 0x89, modrm(3, src, dst)]);
}

fn bswap(bytes: &mut Vec<u8>, reg: u8, wide: bool) {
    let prefix = rex(wide, 0, 0, reg);
    if prefix != 0x40 {
        bytes.push(prefix);
    }
    bytes.extend([0x0f, 0xc8 | (reg & 7)]);
}

pub(crate) fn encode(op: Operation, regs: &[u8]) -> Result<Vec<u8>, Error> {
    if matches!(
        op,
        Operation::TaskRegisterActivate
            | Operation::TaskRegisterRead
            | Operation::SegmentReload(_)
            | Operation::SegmentRead(_)
    ) {
        return descriptor::encode(op, regs);
    }
    if let Operation::MemoryFence(kind) = op {
        if !regs.is_empty() {
            return Err(Error::OperandCountMismatch);
        }
        return super::super::memory_fence::encode(kind).ok_or(Error::AlternativeMismatch);
    }
    family(op)?;
    match op {
        Operation::GlobalDescriptorTable(dir) => {
            let &[ptr] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if ptr > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            mov_reg(&mut bytes, ptr, 10, true);
            bytes.extend([
                0x41,
                0x0f,
                0x01,
                if dir == DescriptorOp::Store {
                    0x02
                } else {
                    0x12
                },
            ]);
            Ok(bytes)
        }
        Operation::FxState(dir) => {
            let &[ptr] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if ptr > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            mov_reg(&mut bytes, ptr, 10, true);
            // `fxsave64 [r10]` = `49 0F AE 02` (`REX.W+B 0F AE /0`);
            // `fxrstor64 [r10]` = `49 0F AE 0A` (`REX.W+B 0F AE /1`).
            bytes.extend([
                0x49,
                0x0f,
                0xae,
                if dir == FxStateOperation::Save {
                    0x02
                } else {
                    0x0a
                },
            ]);
            Ok(bytes)
        }
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturn) => {
            let &[rip, cs, rflags, rsp_val, ss] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if [rip, cs, rflags, rsp_val, ss]
                .into_iter()
                .any(|reg| reg > 15 || reg == 4)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            // Hardware `iretq` pops RIP, CS, RFLAGS, RSP, SS in order; push in reverse.
            for reg in [ss, rsp_val, rflags, cs, rip] {
                if reg >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0x50 | (reg & 7));
            }
            // `iretq` = `48 CF`.
            bytes.extend([0x48, 0xcf]);
            Ok(bytes)
        }
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturnWithRegisters) => {
            let &[rip, cs, rflags, rsp_val, ss, regs_ptr] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if [rip, cs, rflags, rsp_val, ss, regs_ptr]
                .into_iter()
                .any(|reg| reg > 15 || reg == 4)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            // Hardware `iretq` pops RIP, CS, RFLAGS, RSP, SS in order; push in reverse
            // without clobbering `regs_ptr`.
            for reg in [ss, rsp_val, rflags, cs, rip] {
                if reg >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0x50 | (reg & 7));
            }
            // Stage the register-file base pointer in `r11` (11), then restore all
            // 14 other GPRs from `[r11 + disp8]` in `[r15..rax]` layout order, and
            // load `r11` itself last from `[r11 + 32]` before `iretq`.
            if regs_ptr != 11 {
                mov_reg(&mut bytes, regs_ptr, 11, true);
            }
            for (dst, offset) in [
                (15u8, 0u8), // r15
                (14, 8),     // r14
                (13, 16),    // r13
                (12, 24),    // r12
                (10, 40),    // r10
                (9, 48),     // r9
                (8, 56),     // r8
                (7, 64),     // rdi
                (6, 72),     // rsi
                (5, 80),     // rbp
                (2, 88),     // rdx
                (1, 96),     // rcx
                (3, 104),    // rbx
                (0, 112),    // rax
                (11, 32),    // r11 (loaded last so the base pointer stays live)
            ] {
                // `mov dst, [r11 + disp8]`: no SIB byte because `r11 & 7 == 3`.
                bytes.extend([rex(true, dst, 0, 11), 0x8b, modrm(1, dst, 11), offset]);
            }
            // `iretq` = `48 CF`.
            bytes.extend([0x48, 0xcf]);
            Ok(bytes)
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => {
            let &[rip, rflags] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if rip > 15 || rflags > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            // Hardware `sysretq` loads RIP <- RCX (1), RFLAGS <- R11 (11).
            if rflags == 1 && rip != 1 {
                if rip == 11 {
                    mov_reg(&mut bytes, 11, 10, true);
                    mov_reg(&mut bytes, 1, 11, true);
                    mov_reg(&mut bytes, 10, 1, true);
                } else {
                    mov_reg(&mut bytes, 1, 11, true);
                    mov_reg(&mut bytes, rip, 1, true);
                }
            } else {
                if rip != 1 {
                    mov_reg(&mut bytes, rip, 1, true);
                }
                if rflags != 11 {
                    mov_reg(&mut bytes, rflags, 11, true);
                }
            }
            // `sysretq` = `48 0F 07`.
            bytes.extend([0x48, 0x0f, 0x07]);
            Ok(bytes)
        }
        Operation::SystemRead(SystemRegister::Control(c))
        | Operation::SystemWrite(SystemRegister::Control(c)) => {
            let &[operand] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if operand > 15 || (op.produces_value() && operand == 4) || !op.is_admitted() {
                return Err(Error::EncodedFormMismatch);
            }
            let sel = match c {
                ControlRegister::Cr0 => 0,
                ControlRegister::Cr2 => 2,
                ControlRegister::Cr3 => 3,
                ControlRegister::Cr4 => 4,
            };
            let mut bytes = Vec::new();
            if op.produces_value() {
                bytes.extend([0x41, 0x0f, 0x20, 0xc2 | (sel << 3)]);
                mov_reg(&mut bytes, 10, 15, true);
                mov_reg(&mut bytes, 15, operand, true);
            } else {
                mov_reg(&mut bytes, operand, 10, true);
                bytes.extend([0x41, 0x0f, 0x22, 0xc2 | (sel << 3)]);
            }
            Ok(bytes)
        }
        Operation::InterruptControl(k) => {
            if !regs.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![if k == InterruptControlKind::Disable {
                0xfa
            } else {
                0xfb
            }])
        }
        Operation::ProcessorHalt => {
            if !regs.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0xf4])
        }
        Operation::SwapGs => {
            if !regs.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0x0f, 0x01, 0xf8])
        }
        Operation::SystemRead(SystemRegister::Rflags) => {
            let &[dst] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if dst > 15 || dst == 4 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = vec![0x9c, 0x41, 0x5a];
            mov_reg(&mut bytes, 10, 15, true);
            mov_reg(&mut bytes, 15, dst, true);
            Ok(bytes)
        }
        Operation::SystemWrite(SystemRegister::Rflags) => {
            let &[src] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if src > 15 || src == 4 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            mov_reg(&mut bytes, src, 10, true);
            mov_reg(&mut bytes, 10, 15, true);
            bytes.extend([0x41, 0x57, 0x9d]);
            Ok(bytes)
        }
        Operation::PortRead
        | Operation::PortWrite
        | Operation::ModelSpecificRead
        | Operation::ModelSpecificWrite => {
            let &[first, second] = regs else {
                return Err(Error::OperandCountMismatch);
            };
            if first > 15 || second > 15 || (op.produces_value() && second == 4) {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::new();
            if !op.produces_value() && second == 10 && first != 10 {
                if first == 11 {
                    mov_reg(&mut bytes, 11, 0, true);
                    mov_reg(&mut bytes, 10, 11, true);
                    mov_reg(&mut bytes, 0, 10, true);
                } else {
                    mov_reg(&mut bytes, 10, 11, true);
                    mov_reg(&mut bytes, first, 10, true);
                }
            } else {
                mov_reg(&mut bytes, first, 10, true);
                if !op.produces_value() {
                    mov_reg(&mut bytes, second, 11, true);
                }
            }
            match op {
                Operation::PortRead => {
                    mov_reg(&mut bytes, 10, 2, false);
                    bytes.extend([
                        0xec,
                        0x48 | ((second >> 3) << 2),
                        0x0f,
                        0xb6,
                        0xc0 | ((second & 7) << 3),
                    ]);
                }
                Operation::PortWrite => {
                    mov_reg(&mut bytes, 10, 2, false);
                    mov_reg(&mut bytes, 11, 0, false);
                    bytes.push(0xee);
                }
                Operation::ModelSpecificRead => {
                    mov_reg(&mut bytes, 10, 1, false);
                    bytes.extend([0x0f, 0x32]);
                    bswap(&mut bytes, 2, false);
                    bswap(&mut bytes, 2, true);
                    bytes.extend([
                        0x48 | ((second >> 3) << 2),
                        0x8d,
                        0x04 | ((second & 7) << 3),
                        0x10,
                    ]);
                }
                Operation::ModelSpecificWrite => {
                    mov_reg(&mut bytes, 10, 1, false);
                    mov_reg(&mut bytes, 11, 2, true);
                    bswap(&mut bytes, 2, true);
                    bswap(&mut bytes, 2, false);
                    mov_reg(&mut bytes, 11, 0, false);
                    bytes.extend([0x0f, 0x30]);
                }
                _ => unreachable!(),
            }
            Ok(bytes)
        }
        _ => Err(Error::AlternativeMismatch),
    }
}

pub(crate) fn footprint(op: Operation, operands: &[RegisterViewId]) -> X86_64SelectedFormFootprint {
    let inputs = op.input_carriers().len();
    X86_64SelectedFormFootprint {
        register_reads: operands[..inputs].to_vec(),
        register_writes: if op.produces_value() {
            vec![operands[inputs]]
        } else {
            Vec::new()
        },
        writes_rflags: matches!(
            op,
            Operation::SystemWrite(SystemRegister::Rflags)
                | Operation::InterruptControl(_)
                | Operation::PrivilegeExit(_)
                | Operation::TaskRegisterActivate
                | Operation::SegmentReload(_)
        ),
        encoded: effects(op),
    }
}

pub(crate) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    op: Operation,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let kind = SelectedInstructionKind::RegisterAccess { operation: op };
    super::super::request_validation::validate_request(physical, kind, alternative, operands)?;
    let regs =
        super::super::request_validation::resolve_scalar_registers(physical, kind, operands)?;
    if bytes != encode(op, &regs)? {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: footprint(op, operands),
    })
}

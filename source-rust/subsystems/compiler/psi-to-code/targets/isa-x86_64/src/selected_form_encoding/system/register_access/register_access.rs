// Encodes and validates x86-64 system, control, MSR, I/O port, privilege-exit
// (`iretq`/`sysretq`), `rdtsc`, `fxsave64`/`fxrstor64`, `prefetch`, `cpuid`
// feature-probe, and descriptor-table operations under
// `SelectedInstructionKind::RegisterAccess`.
//
// Submodules own the larger state-machine emitters: `cpu_features` (`cpuid` +
// `xgetbv` probes), `descriptor` (GDT/TSS/segment reload sequences), and
// `installed_table` (fixed-register GDT/IDT verification and commit streams).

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

mod cpu_features;
mod descriptor;

pub(crate) mod installed_table;

fn mov_reg(bytes: &mut Vec<u8>, source: u8, destination: u8, wide: bool) {
    bytes.extend([
        rex(wide, source, 0, destination),
        0x89,
        modrm(3, source, destination),
    ]);
}

fn bswap(bytes: &mut Vec<u8>, register: u8, wide: bool) {
    let prefix = rex(wide, 0, 0, register);
    if prefix != 0x40 {
        bytes.push(prefix);
    }
    bytes.extend([0x0f, 0xc8 | (register & 7)]);
}

pub(crate) fn encode(operation: Operation, registers: &[u8]) -> Result<Vec<u8>, Error> {
    if matches!(
        operation,
        Operation::TaskRegisterActivate
            | Operation::TaskRegisterRead
            | Operation::SegmentReload(_)
            | Operation::SegmentRead(_)
    ) {
        return descriptor::encode(operation, registers);
    }
    if let Operation::MemoryFence(kind) = operation {
        if !registers.is_empty() {
            return Err(Error::OperandCountMismatch);
        }
        return super::super::memory_fence::encode(kind).ok_or(Error::AlternativeMismatch);
    }
    family(operation)?;
    match operation {
        Operation::GlobalDescriptorTable(dir) => {
            let &[ptr] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if ptr > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(7);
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
            let &[ptr] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if ptr > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(7);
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
            let &[rip, cs, rflags, rsp_val, ss] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if [rip, cs, rflags, rsp_val, ss]
                .into_iter()
                .any(|reg| reg > 15 || reg == 4)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(12);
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
        Operation::PrivilegeExit(PrivilegeExitKind::InterruptReturnFullContext) => {
            let &[rip, cs, rflags, rsp_val, ss, regs_ptr] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if [rip, cs, rflags, rsp_val, ss, regs_ptr]
                .into_iter()
                .any(|reg| reg > 15 || reg == 4)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(80);
            // Push hardware `iretq` frame `[ss, rsp, rflags, cs, rip]` without
            // clobbering `regs_ptr`.
            for reg in [ss, rsp_val, rflags, cs, rip] {
                if reg >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0x50 | (reg & 7));
            }
            // Move base pointer of `[u64; 15]` into `rax`, load the other 14
            // GPRs in canonical order `[rax, rbx, rcx, rdx, rsi, rdi, rbp, r8..r15]`,
            // then load `rax` last and execute `iretq`.
            if regs_ptr != 0 {
                mov_reg(&mut bytes, regs_ptr, 0, true);
            }
            const NON_RAX_SLOTS: [(u8, u8); 14] = [
                (3, 1),   // rbx
                (1, 2),   // rcx
                (2, 3),   // rdx
                (6, 4),   // rsi
                (7, 5),   // rdi
                (5, 6),   // rbp
                (8, 7),   // r8
                (9, 8),   // r9
                (10, 9),  // r10
                (11, 10), // r11
                (12, 11), // r12
                (13, 12), // r13
                (14, 13), // r14
                (15, 14), // r15
            ];
            for (destination, slot) in NON_RAX_SLOTS {
                bytes.extend([
                    rex(true, destination, 0, 0),
                    0x8b,
                    modrm(1, destination, 0),
                    slot * 8,
                ]);
            }
            // `mov rax, [rax]`
            bytes.extend([rex(true, 0, 0, 0), 0x8b, modrm(0, 0, 0)]);
            // `iretq` = `48 CF`.
            bytes.extend([0x48, 0xcf]);
            Ok(bytes)
        }
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturn) => {
            let &[rip, rflags] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if rip > 15 || rflags > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(12);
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
        Operation::PrivilegeExit(PrivilegeExitKind::SystemReturnFullContext) => {
            let &[rip, rflags, user_rsp, regs_ptr] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if [rip, rflags, user_rsp, regs_ptr]
                .into_iter()
                .any(|reg| reg > 15 || reg == 4)
            {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(80);
            // Stage all four operands through the kernel stack so arbitrary
            // register assignments (including `rcx`, `r11`, `r10`, `rax`, or
            // duplicate operands) never alias.
            for reg in [regs_ptr, user_rsp, rflags, rip] {
                if reg >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0x50 | (reg & 7));
            }
            // Pop into `rcx` (rip), `r11` (rflags), `r10` (user_rsp), `rax` (regs_ptr).
            for reg in [1u8, 11, 10, 0] {
                if reg >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0x58 | (reg & 7));
            }
            // Restore all GPRs except `rcx`/`r11` (hardware inputs to `sysretq`),
            // `r10` (holds `user_rsp`), and `rax` (base pointer to `[u64; 15]`).
            const PRE_STACK_SWITCH_SLOTS: [(u8, u8); 11] = [
                (3, 1),   // rbx
                (2, 3),   // rdx
                (6, 4),   // rsi
                (7, 5),   // rdi
                (5, 6),   // rbp
                (8, 7),   // r8
                (9, 8),   // r9
                (12, 11), // r12
                (13, 12), // r13
                (14, 13), // r14
                (15, 14), // r15
            ];
            for (destination, slot) in PRE_STACK_SWITCH_SLOTS {
                bytes.extend([
                    rex(true, destination, 0, 0),
                    0x8b,
                    modrm(1, destination, 0),
                    slot * 8,
                ]);
            }
            // Switch `rsp` to `user_rsp`, then restore `r10` and `rax` last.
            mov_reg(&mut bytes, 10, 4, true);
            // `mov r10, [rax + 72]` (slot 9).
            bytes.extend([rex(true, 10, 0, 0), 0x8b, modrm(1, 10, 0), 9 * 8]);
            // `mov rax, [rax]` (slot 0).
            bytes.extend([rex(true, 0, 0, 0), 0x8b, modrm(0, 0, 0)]);
            // `sysretq` = `48 0F 07`.
            bytes.extend([0x48, 0x0f, 0x07]);
            Ok(bytes)
        }
        Operation::SystemRead(SystemRegister::Control(control))
        | Operation::SystemWrite(SystemRegister::Control(control)) => {
            let &[operand] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if operand > 15
                || (operation.produces_value() && operand == 4)
                || !operation.is_admitted()
            {
                return Err(Error::EncodedFormMismatch);
            }
            let sel = match control {
                ControlRegister::Cr0 => 0,
                ControlRegister::Cr2 => 2,
                ControlRegister::Cr3 => 3,
                ControlRegister::Cr4 => 4,
            };
            let mut bytes = Vec::with_capacity(10);
            if operation.produces_value() {
                bytes.extend([0x41, 0x0f, 0x20, 0xc2 | (sel << 3)]);
                mov_reg(&mut bytes, 10, 15, true);
                mov_reg(&mut bytes, 15, operand, true);
            } else {
                mov_reg(&mut bytes, operand, 10, true);
                bytes.extend([0x41, 0x0f, 0x22, 0xc2 | (sel << 3)]);
            }
            Ok(bytes)
        }
        Operation::InterruptControl(interrupt_kind) => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![if interrupt_kind == InterruptControlKind::Disable {
                0xfa
            } else {
                0xfb
            }])
        }
        Operation::PrefetchRead { streaming } => {
            let &[base] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if base > 15 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(5);
            if base >= 8 {
                bytes.push(0x41);
            }
            let hint = u8::from(!streaming); // /0 = NTA and /1 = T0.
            let low_base = base & 7;
            bytes.extend([0x0f, 0x18, modrm(u8::from(low_base == 5), hint, base)]);
            match low_base {
                4 => bytes.push(0x24),
                5 => bytes.push(0),
                _ => {}
            }
            Ok(bytes)
        }
        Operation::CpuPause => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0xf3, 0x90])
        }
        Operation::CpuNop => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0x90])
        }
        Operation::ProcessorHalt => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0xf4])
        }
        Operation::SwapGsBase => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0x0f, 0x01, 0xf8])
        }
        Operation::SoftwareInterrupt(vector) => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(vec![0xcd, vector])
        }
        Operation::SystemRead(SystemRegister::Rflags) => {
            let &[destination] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if destination > 15 || destination == 4 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(9);
            bytes.extend([0x9c, 0x41, 0x5a]);
            mov_reg(&mut bytes, 10, 15, true);
            mov_reg(&mut bytes, 15, destination, true);
            Ok(bytes)
        }
        Operation::SystemWrite(SystemRegister::Rflags) => {
            let &[src] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if src > 15 || src == 4 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(9);
            mov_reg(&mut bytes, src, 10, true);
            mov_reg(&mut bytes, 10, 15, true);
            bytes.extend([0x41, 0x57, 0x9d]);
            Ok(bytes)
        }
        Operation::CpuFeatureProbe(feature) => {
            let &[destination] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            let target::CpuFeature::X86_64(feature) = feature else {
                return Err(Error::AlternativeMismatch);
            };
            cpu_features::encode(feature, destination)
        }
        Operation::TimeStampCounterRead => {
            let &[destination] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if destination > 15 || destination == 4 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(11);
            // `rdtsc` splits the 64-bit counter across `edx:eax`. `bswap edx`
            // (zero-extending the upper 32 bits) followed by `bswap rdx` shifts
            // `edx` into bits 32..63 without modifying RFLAGS, and `lea destination, [rax + rdx]`
            // combines both halves flag-free.
            bytes.extend([0x0f, 0x31]);
            bswap(&mut bytes, 2, false);
            bswap(&mut bytes, 2, true);
            bytes.extend([
                0x48 | ((destination >> 3) << 2),
                0x8d,
                0x04 | ((destination & 7) << 3),
                0x10,
            ]);
            Ok(bytes)
        }
        Operation::PortRead
        | Operation::PortWrite
        | Operation::PortRead16
        | Operation::PortWrite16
        | Operation::PortRead32
        | Operation::PortWrite32
        | Operation::ModelSpecificRead
        | Operation::ModelSpecificWrite => {
            let &[first, second] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if first > 15 || second > 15 || (operation.produces_value() && second == 4) {
                return Err(Error::EncodedFormMismatch);
            }
            let mut bytes = Vec::with_capacity(24);
            // Stage `(first, second)` into scratch pair `(r10, r11)` without
            // clobbering either input before moving them into hardware-fixed
            // `dx`/`ax`/`cx` registers.
            if !operation.produces_value() && second == 10 && first != 10 {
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
                if !operation.produces_value() {
                    mov_reg(&mut bytes, second, 11, true);
                }
            }
            match operation {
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
                Operation::PortRead16 => {
                    mov_reg(&mut bytes, 10, 2, false);
                    bytes.extend([
                        0x66,
                        0xed,
                        0x48 | ((second >> 3) << 2),
                        0x0f,
                        0xb7,
                        0xc0 | ((second & 7) << 3),
                    ]);
                }
                Operation::PortWrite16 => {
                    mov_reg(&mut bytes, 10, 2, false);
                    mov_reg(&mut bytes, 11, 0, false);
                    bytes.extend([0x66, 0xef]);
                }
                Operation::PortRead32 => {
                    mov_reg(&mut bytes, 10, 2, false);
                    bytes.push(0xed);
                    mov_reg(&mut bytes, 0, second, false);
                }
                Operation::PortWrite32 => {
                    mov_reg(&mut bytes, 10, 2, false);
                    mov_reg(&mut bytes, 11, 0, false);
                    bytes.push(0xef);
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
                Operation::CpuPause
                | Operation::CpuNop
                | Operation::Aarch64ReadDit
                | Operation::Aarch64EnableDit
                | Operation::Aarch64RestoreDit
                | Operation::Aarch64SpeculationBarrier
                | Operation::PrefetchRead { .. }
                | Operation::ProcessorHalt
                | Operation::SwapGsBase
                | Operation::InterruptControl(_)
                | Operation::MemoryFence(_)
                | Operation::SystemRead(_)
                | Operation::SystemWrite(_)
                | Operation::ModelSpecificEntryWrite
                | Operation::TimeStampCounterRead
                | Operation::CpuFeatureProbe(_)
                | Operation::GlobalDescriptorTable(_)
                | Operation::TaskRegisterActivate
                | Operation::TaskRegisterRead
                | Operation::SegmentReload(_)
                | Operation::SegmentRead(_)
                | Operation::PrivilegeExit(_)
                | Operation::FxState(_)
                | Operation::SoftwareInterrupt(_) => unreachable!(),
            }
            Ok(bytes)
        }
        Operation::MemoryFence(_)
        | Operation::SystemRead(_)
        | Operation::SystemWrite(_)
        | Operation::Aarch64ReadDit
        | Operation::Aarch64EnableDit
        | Operation::Aarch64RestoreDit
        | Operation::Aarch64SpeculationBarrier
        | Operation::ModelSpecificEntryWrite
        | Operation::TaskRegisterActivate
        | Operation::TaskRegisterRead
        | Operation::SegmentReload(_)
        | Operation::SegmentRead(_) => Err(Error::AlternativeMismatch),
    }
}

pub(crate) fn footprint(
    operation: Operation,
    operands: &[RegisterViewId],
) -> X86_64SelectedFormFootprint {
    let inputs = operation.input_carriers().len();
    X86_64SelectedFormFootprint {
        register_reads: operands[..inputs].to_vec(),
        register_writes: if operation.produces_value() {
            vec![operands[inputs]]
        } else {
            Vec::new()
        },
        writes_rflags: matches!(
            operation,
            Operation::SystemWrite(SystemRegister::Rflags)
                | Operation::InterruptControl(_)
                | Operation::PrivilegeExit(_)
                | Operation::TaskRegisterActivate
                | Operation::SegmentReload(_)
                | Operation::CpuFeatureProbe(_)
        ),
        encoded: effects(operation),
    }
}

pub(crate) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    operation: Operation,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let kind = SelectedInstructionKind::RegisterAccess { operation };
    super::super::request_validation::validate_request(physical, kind, alternative, operands)?;
    let mut registers = [0u8; 6];
    let count = operands.len();
    if count > registers.len() {
        return Err(Error::OperandCountMismatch);
    }
    for (slot, &id) in registers[..count].iter_mut().zip(operands) {
        *slot = super::super::request_validation::resolve_gpr64_code(physical, id)?;
    }
    if bytes != encode(operation, &registers[..count])? {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: footprint(operation, operands),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpu_feature_probe_footprint_reports_rflags_write() {
        let physical = crate::validated_x86_64_physical_register_model();
        let rax = physical.model().view_named("rax").unwrap().id;
        for feature in target::X86TargetFeature::ALL {
            let operation = Operation::CpuFeatureProbe(target::CpuFeature::X86_64(feature));
            let fp = footprint(operation, &[rax]);
            assert!(fp.writes_rflags, "{feature:?} must report writes_rflags");
        }
    }
}

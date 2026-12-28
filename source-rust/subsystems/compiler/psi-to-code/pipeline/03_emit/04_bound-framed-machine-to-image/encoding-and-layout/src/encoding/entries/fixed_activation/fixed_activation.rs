// We encode cooperative fixed-activation runtime routines (`Prepare`, `Step`,
// `StepSplit`, `Park`, `Resume`, `ParkLease`, `OpenLease`, `LeaseGet`, and
// `ResumeLease`) and per-site split-stack switch stubs for x86-64 (System V
// AMD64 and Win64), dispatching AArch64 targets to `aarch64.rs`. `encode_call`
// wraps the action-specific core routine with the caller's planned `before`,
// `zero`/`nonzero`/`rejected`, and `finish` adapter sequences, patches internal
// forward branches, and chains any worker entry bridge so at most one
// unresolved worker-call relocation remains for the linker.
//
// We rely on `FixedControlLayout` offsets and stack bounds settled during
// physical planning. At runtime, `Prepare` and `StepSplit` validate caller
// buffers against overflow and alignment and return a rejection code without
// touching memory, while phase-custody violations trap (`ud2` on x86-64,
// `brk #0` on AArch64).
//
// End-to-end native execution tests assemble these bytes and link them against
// `tests/fixed_activation.c` on Linux x86-64 (`mod tests` below) and AArch64
// (`aarch64::tests`).

mod aarch64;
use super::adapters::{AdapterEncodingError, NativeAdapterArch, encode_operation};
use calling_conventions::{CallingPolicy, MachineRegister};
use physical_recipes::fixed_activation::{
    CALLER_CONTEXT, EXECUTION_STACK_TOP, FixedControlLayout, FixedTransfer, LEASE_PAYLOAD,
    LEASE_TAG, MXCSR, PENDING_PUBLICATION, PHASE, Phase, REPLY_DESTINATION, REPLY_SIZE, REPLY_TYPE,
    SAVED_REGISTERS, SplitSwitchSite, WIN64_SAVED_GPRS, WORKER_CONTEXT, X87_CONTROL,
};
use post_allocation_machine::adapters::AdapterOperation;
use target::Architecture;

/// The link in the first step targets the selected worker's argument/result adapter.
/// No parked activation supplies executable code to the linker.
#[cfg(any(
    all(test, target_os = "linux", target_arch = "x86_64"),
    all(test, target_arch = "aarch64")
))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct EncodedFixedTransfer {
    step: Vec<u8>,
    worker_call: usize,
    park: Vec<u8>,
    resume: Vec<u8>,
}

#[derive(Clone, Copy)]
struct AbiEncoding {
    win64: bool,
    layout: FixedControlLayout,
}

impl AbiEncoding {
    fn sysv() -> Self {
        Self {
            win64: false,
            layout: FixedControlLayout {
                phase: PHASE,
                caller_context: CALLER_CONTEXT,
                worker_context: WORKER_CONTEXT,
                backing_base: physical_recipes::fixed_activation::BACKING_BASE,
                backing_length: physical_recipes::fixed_activation::BACKING_LENGTH,
                pending_publication: PENDING_PUBLICATION,
                reply_destination: REPLY_DESTINATION,
                reply_type: REPLY_TYPE,
                reply_size: REPLY_SIZE,
                lease_payload: LEASE_PAYLOAD,
                lease_tag: LEASE_TAG,
                execution_stack_top: EXECUTION_STACK_TOP,
                control_bytes: 0,
                fp_control_offset: MXCSR,
                vector_offset: 0,
            },
        }
    }

    fn for_mode(win64: bool, layout: FixedControlLayout) -> Self {
        if win64 {
            Self {
                win64: true,
                layout,
            }
        } else {
            Self::sysv()
        }
    }

    fn base_reg(self) -> MachineRegister {
        if self.win64 {
            MachineRegister::X86Rcx
        } else {
            MachineRegister::X86Rdi
        }
    }

    fn owner_mov_to_r12(self) -> [u8; 3] {
        if self.win64 {
            [0x49, 0x89, 0xcc]
        } else {
            [0x49, 0x89, 0xfc]
        }
    }

    fn r12_to_base(self) -> [u8; 3] {
        if self.win64 {
            [0x4c, 0x89, 0xe1]
        } else {
            [0x4c, 0x89, 0xe7]
        }
    }

    fn compare_phase(self, bytes: &mut Vec<u8>, phase: Phase) {
        let modrm = if self.win64 { 0xb9 } else { 0xbf };
        bytes.extend_from_slice(&[0x80, modrm]);
        bytes.extend_from_slice(&self.layout.phase.to_le_bytes());
        bytes.push(phase as u8);
    }

    fn expect_phase(self, bytes: &mut Vec<u8>, phase: Phase) {
        self.compare_phase(bytes, phase);
        // This internal call consumes linear custody of the named phase.
        bytes.extend_from_slice(&[0x74, 2, 0x0f, 0x0b]); // je +2; ud2
    }

    fn set_phase(self, bytes: &mut Vec<u8>, phase: Phase) {
        let modrm = if self.win64 { 0x81 } else { 0x87 };
        bytes.extend_from_slice(&[0xc6, modrm]);
        bytes.extend_from_slice(&self.layout.phase.to_le_bytes());
        bytes.push(phase as u8);
    }

    fn zero_slots(self, bytes: &mut Vec<u8>, offsets: &[u32]) -> Result<(), AdapterEncodingError> {
        bytes.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
        for &offset in offsets {
            pointer_word(
                bytes,
                MachineRegister::X86Rax,
                self.base_reg(),
                offset,
                false,
            )?;
        }
        Ok(())
    }

    fn context(
        self,
        bytes: &mut Vec<u8>,
        offset: u32,
        load: bool,
    ) -> Result<(), AdapterEncodingError> {
        let registers = if self.win64 {
            WIN64_SAVED_GPRS.as_slice()
        } else {
            SAVED_REGISTERS.as_slice()
        };
        let rsp_modrm = if self.win64 { 0xa1 } else { 0xa7 };
        for (index, register) in registers.iter().copied().enumerate() {
            let member = offset + 8 * index as u32;
            if register == MachineRegister::X86Rsp {
                // The ordinary value encoder excludes RSP. Only this private
                // context transfer saves or restores the live stack pointer.
                bytes.extend_from_slice(&[0x48, if load { 0x8b } else { 0x89 }, rsp_modrm]);
                bytes.extend_from_slice(&member.to_le_bytes());
            } else {
                pointer_word(bytes, register, self.base_reg(), member, load)?;
            }
        }
        let mxcsr_op = match (self.win64, load) {
            (true, true) => 0x91,
            (true, false) => 0x99,
            (false, true) => 0x97,
            (false, false) => 0x9f,
        };
        let x87_op = match (self.win64, load) {
            (true, true) => 0xa9,
            (true, false) => 0xb9,
            (false, true) => 0xaf,
            (false, false) => 0xbf,
        };
        let x87_rel = if self.win64 {
            self.layout.fp_control_offset + 4
        } else {
            X87_CONTROL
        };
        bytes.extend_from_slice(&[0x0f, 0xae, mxcsr_op]);
        bytes.extend_from_slice(&(offset + self.layout.fp_control_offset).to_le_bytes());
        bytes.extend_from_slice(&[0xd9, x87_op]);
        bytes.extend_from_slice(&(offset + x87_rel).to_le_bytes());
        if self.win64 {
            for index in 0..10u32 {
                let reg = 6 + index as u8;
                let member = offset + self.layout.vector_offset + 16 * index;
                if reg >= 8 {
                    bytes.push(0x44); // REX.R
                }
                bytes.extend_from_slice(&[
                    0x0f,
                    if load { 0x10 } else { 0x11 },
                    0x81 | ((reg & 7) << 3),
                ]);
                bytes.extend_from_slice(&member.to_le_bytes());
            }
        }
        Ok(())
    }

    fn emit_worker_step_call(self, bytes: &mut Vec<u8>, stack_top: u32) -> usize {
        let lea_modrm = if self.win64 { 0xa1 } else { 0xa7 };
        bytes.extend_from_slice(&self.owner_mov_to_r12());
        bytes.extend_from_slice(&[0x48, 0x8d, lea_modrm]); // lea stack_top(base), %rsp
        bytes.extend_from_slice(&stack_top.to_le_bytes());
        if self.win64 {
            bytes.extend_from_slice(&[0x48, 0x83, 0xec, 32]); // Win64 shadow space
        }
        bytes.push(0xe8);
        let worker_call = bytes.len();
        bytes.extend_from_slice(&[0; 4]);
        worker_call
    }
}

fn emit_jcc(bytes: &mut Vec<u8>, condition: u8) -> usize {
    bytes.extend_from_slice(&[0x0f, condition]);
    let offset = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    offset
}

fn emit_align_bounds(
    bytes: &mut Vec<u8>,
    prologue: &[u8],
    add_modrm: u8,
    and_modrm: u8,
    sub_modrm: u8,
    alignment: u32,
    limit: u32,
    rejected: &mut [usize; 5],
) {
    rejected[0] = emit_jcc(bytes, 0x84);
    bytes.extend_from_slice(prologue);
    rejected[1] = emit_jcc(bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, add_modrm]);
    bytes.extend_from_slice(&(alignment - 1).to_le_bytes());
    rejected[2] = emit_jcc(bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, and_modrm]);
    bytes.extend_from_slice(&alignment.wrapping_neg().to_le_bytes());
    bytes.extend_from_slice(&[0x48, 0x29, sub_modrm]);
    rejected[3] = emit_jcc(bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x3d]);
    bytes.extend_from_slice(&limit.to_le_bytes());
    rejected[4] = emit_jcc(bytes, 0x82);
}

fn patch_all(
    code: &mut [u8],
    offsets: &[usize],
    destination: usize,
) -> Result<(), AdapterEncodingError> {
    for &offset in offsets {
        patch_forward(code, offset, destination)?;
    }
    Ok(())
}

fn encode_step_only(
    transfer: &FixedTransfer,
    win64: bool,
    layout: FixedControlLayout,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let (mut step, mut worker_call) =
        encode_step_core(AbiEncoding::for_mode(win64, layout), transfer.stack_top)?;
    // The start path calls this measured adapter on the worker stack. Only
    // the adapter's own call remains to be linked to the published entry.
    let (adapter, adapter_call) = super::adapters::encode_instructions(&transfer.job)?;
    let adapter_offset = step.len();
    patch_forward(&mut step, worker_call, adapter_offset)?;
    worker_call = adapter_offset
        .checked_add(adapter_call)
        .ok_or(AdapterEncodingError)?;
    step.extend_from_slice(&adapter);
    Ok((step, worker_call))
}

fn encode_step_core(
    abi: AbiEncoding,
    stack_top: u32,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let mut step = Vec::with_capacity(if abi.win64 { 512 } else { 256 });
    abi.expect_phase(&mut step, Phase::Ready);
    abi.set_phase(&mut step, Phase::Running);
    abi.context(&mut step, abi.layout.caller_context, false)?;
    let cmp_modrm = if abi.win64 { 0xb9 } else { 0xbf };
    step.extend_from_slice(&[0x48, 0x83, cmp_modrm]); // cmpq $0, WORKER_CONTEXT(base)
    step.extend_from_slice(&abi.layout.worker_context.to_le_bytes());
    step.push(0);
    let resume_offset = emit_jcc(&mut step, 0x85);
    let worker_call = abi.emit_worker_step_call(&mut step, stack_top);
    // Worker returned normally: restore caller and return 0 (Returned).
    step.extend_from_slice(&abi.r12_to_base());
    step.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    abi.set_phase(&mut step, Phase::Finished);
    abi.context(&mut step, abi.layout.caller_context, true)?;
    step.push(0xc3);
    let resume_entry = step.len();
    patch_forward(&mut step, resume_offset, resume_entry)?;
    abi.context(&mut step, abi.layout.worker_context, true)?;
    step.push(0xc3);
    Ok((step, worker_call))
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
fn encode_stack(stack_top: u32) -> Result<EncodedFixedTransfer, AdapterEncodingError> {
    let abi = AbiEncoding::sysv();
    let (step, worker_call) = encode_step_core(abi, stack_top)?;
    Ok(EncodedFixedTransfer {
        step,
        worker_call,
        park: encode_park(abi)?,
        resume: encode_resume(abi)?,
    })
}

fn encode_park(abi: AbiEncoding) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut park = Vec::with_capacity(if abi.win64 { 448 } else { 256 });
    let (prelude, slots): ([u8; 6], [(MachineRegister, u32); 4]) = if abi.win64 {
        (
            [0x49, 0x89, 0xca, 0x4c, 0x89, 0xe1], // mov rcx,r10; mov r12,rcx
            [
                (R::X86R10, l.pending_publication),
                (R::X86Rdx, l.reply_destination),
                (R::X86R8, l.reply_type),
                (R::X86R9, l.reply_size),
            ],
        )
    } else {
        (
            [0x49, 0x89, 0xf9, 0x4c, 0x89, 0xe7], // mov rdi,r9; mov r12,rdi
            [
                (R::X86R9, l.pending_publication),
                (R::X86Rsi, l.reply_destination),
                (R::X86Rdx, l.reply_type),
                (R::X86Rcx, l.reply_size),
            ],
        )
    };
    park.extend_from_slice(&prelude);
    abi.expect_phase(&mut park, Phase::Running);
    for (register, offset) in slots {
        pointer_word(&mut park, register, R::X86R12, offset, false)?;
    }
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    for offset in [l.lease_payload, l.lease_tag, l.execution_stack_top] {
        pointer_word(&mut park, R::X86Rax, R::X86R12, offset, false)?;
    }
    abi.set_phase(&mut park, Phase::Parked);
    abi.context(&mut park, l.worker_context, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1,%eax (Parked)
    abi.context(&mut park, l.caller_context, true)?;
    park.push(0xc3);
    Ok(park)
}

fn patch_forward(
    code: &mut [u8],
    offset: usize,
    destination: usize,
) -> Result<(), AdapterEncodingError> {
    let displacement = destination
        .checked_sub(offset + 4)
        .and_then(|delta| i32::try_from(delta).ok())
        .ok_or(AdapterEncodingError)?;
    code[offset..offset + 4].copy_from_slice(&displacement.to_le_bytes());
    Ok(())
}

// Arguments are the exclusive backing address, its original length and the job
// address. Rejected preparation must leave all three untouched.
fn encode_prepare(
    abi: AbiEncoding,
    stack_top: u32,
    alignment: u32,
    argument_offset: u32,
    argument_bytes: u32,
) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut bytes = Vec::with_capacity(if abi.win64 { 224 } else { 200 });
    let mut rejected = [0usize; 5];
    if abi.win64 {
        bytes.extend_from_slice(&[0x48, 0x85, 0xc9]); // test %rcx, %rcx
        emit_align_bounds(
            &mut bytes,
            &[0x49, 0x89, 0xca, 0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0],
            0xc1,
            0xe1,
            0xc8,
            alignment,
            stack_top,
            &mut rejected,
        );
        pointer_word(&mut bytes, R::X86R10, R::X86Rcx, l.backing_base, false)?;
        pointer_word(&mut bytes, R::X86Rdx, R::X86Rcx, l.backing_length, false)?;
    } else {
        bytes.extend_from_slice(&[0x48, 0x85, 0xff]); // test %rdi,%rdi
        emit_align_bounds(
            &mut bytes,
            &[0x49, 0x89, 0xf9, 0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0],
            0xc7,
            0xe7,
            0xf8,
            alignment,
            stack_top,
            &mut rejected,
        );
        bytes.extend_from_slice(&[0x49, 0x89, 0xf8]); // mov %rdi,%r8 (owner)
        pointer_word(&mut bytes, R::X86R9, R::X86Rdi, l.backing_base, false)?;
        pointer_word(&mut bytes, R::X86Rsi, R::X86Rdi, l.backing_length, false)?;
    }
    abi.set_phase(&mut bytes, Phase::Ready);
    abi.zero_slots(
        &mut bytes,
        &[
            l.worker_context,
            l.pending_publication,
            l.reply_destination,
            l.reply_type,
            l.reply_size,
            l.lease_payload,
            l.lease_tag,
            l.execution_stack_top,
        ],
    )?;
    if argument_bytes != 0 {
        if abi.win64 {
            bytes.extend_from_slice(&[0x4c, 0x8d, 0x99]); // lea argument_offset(%rcx), %r11
            bytes.extend_from_slice(&argument_offset.to_le_bytes());
            bytes.extend_from_slice(&[0x41, 0xb9]); // mov $argument_bytes, %r9d
            bytes.extend_from_slice(&argument_bytes.to_le_bytes());
            win64_copy_bytes_r11_r8_r9(&mut bytes);
        } else {
            bytes.extend_from_slice(&[0x48, 0x89, 0xd6, 0x48, 0x8d, 0xbf]); // mov %rdx,%rsi; lea arg(%rdi),%rdi
            bytes.extend_from_slice(&argument_offset.to_le_bytes());
            bytes.push(0xb9);
            bytes.extend_from_slice(&argument_bytes.to_le_bytes());
            bytes.extend_from_slice(&[0xf3, 0xa4]); // rep movsb
        }
    }
    let owner_to_rdx = if abi.win64 {
        [0x48, 0x89, 0xca]
    } else {
        [0x4c, 0x89, 0xc2]
    };
    bytes.extend_from_slice(&owner_to_rdx);
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]); // Ready, private owner in RDX
    let failure = bytes.len();
    patch_all(&mut bytes, &rejected, failure)?;
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]); // Rejected
    Ok(bytes)
}

fn encode_resume(abi: AbiEncoding) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut bytes = Vec::with_capacity(if abi.win64 { 160 } else { 144 });
    let (test_anchor, cmp_anchor, cmp_type, cmp_size, cmp_lease, dst_reg): (
        [u8; 3],
        [u8; 3],
        [u8; 3],
        [u8; 3],
        [u8; 3],
        MachineRegister,
    ) = if abi.win64 {
        (
            [0x48, 0x85, 0xd2],
            [0x48, 0x39, 0x91],
            [0x4c, 0x39, 0x91],
            [0x4c, 0x39, 0x89],
            [0x48, 0x83, 0xb9],
            R::X86R11,
        )
    } else {
        (
            [0x48, 0x85, 0xf6],
            [0x48, 0x39, 0xb7],
            [0x4c, 0x39, 0x87],
            [0x48, 0x39, 0x8f],
            [0x48, 0x83, 0xbf],
            R::X86R9,
        )
    };
    bytes.extend_from_slice(&test_anchor);
    let null = emit_jcc(&mut bytes, 0x84);
    abi.compare_phase(&mut bytes, Phase::Parked);
    let wrong_phase = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_anchor);
    bytes.extend_from_slice(&l.pending_publication.to_le_bytes());
    let wrong_anchor = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_type);
    bytes.extend_from_slice(&l.reply_type.to_le_bytes());
    let wrong_type = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_size);
    bytes.extend_from_slice(&l.reply_size.to_le_bytes());
    let wrong_size = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_lease);
    bytes.extend_from_slice(&l.lease_tag.to_le_bytes());
    bytes.push(0);
    let wrong_lease = emit_jcc(&mut bytes, 0x85);
    abi.set_phase(&mut bytes, Phase::Ready);
    pointer_word(
        &mut bytes,
        dst_reg,
        abi.base_reg(),
        l.reply_destination,
        true,
    )?;
    abi.zero_slots(&mut bytes, &[l.pending_publication, l.reply_destination])?;
    if abi.win64 {
        win64_copy_bytes_r11_r8_r9(&mut bytes);
    } else {
        bytes.extend_from_slice(&[0x4c, 0x89, 0xcf, 0x48, 0x89, 0xd6, 0xf3, 0xa4]);
    }
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    patch_all(
        &mut bytes,
        &[
            null,
            wrong_phase,
            wrong_anchor,
            wrong_type,
            wrong_size,
            wrong_lease,
        ],
        failure,
    )?;
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_park_lease(abi: AbiEncoding, lease_tag: u64) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut park = Vec::with_capacity(if abi.win64 { 448 } else { 256 });
    let (prelude, slots, tag_mov, tag_reg): (
        [u8; 6],
        [(MachineRegister, u32); 5],
        [u8; 2],
        MachineRegister,
    ) = if abi.win64 {
        (
            [0x49, 0x89, 0xcb, 0x4c, 0x89, 0xe1], // mov rcx,r11; mov r12,rcx
            [
                (R::X86R11, l.pending_publication),
                (R::X86Rdx, l.reply_destination),
                (R::X86R8, l.lease_payload),
                (R::X86R9, l.reply_type),
                (R::X86R10, l.reply_size),
            ],
            [0x48, 0xb8], // movabs $lease_tag, %rax
            R::X86Rax,
        )
    } else {
        (
            [0x49, 0x89, 0xf9, 0x4c, 0x89, 0xe7], // mov rdi,r9; mov r12,rdi
            [
                (R::X86R9, l.pending_publication),
                (R::X86Rsi, l.reply_destination),
                (R::X86Rdx, l.lease_payload),
                (R::X86Rcx, l.reply_type),
                (R::X86R8, l.reply_size),
            ],
            [0x49, 0xbb], // movabs $lease_tag, %r11
            R::X86R11,
        )
    };
    park.extend_from_slice(&prelude);
    abi.expect_phase(&mut park, Phase::Running);
    for (register, offset) in slots {
        pointer_word(&mut park, register, R::X86R12, offset, false)?;
    }
    park.extend_from_slice(&tag_mov);
    park.extend_from_slice(&lease_tag.to_le_bytes());
    pointer_word(&mut park, tag_reg, R::X86R12, l.lease_tag, false)?;
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    pointer_word(
        &mut park,
        R::X86Rax,
        R::X86R12,
        l.execution_stack_top,
        false,
    )?;
    abi.set_phase(&mut park, Phase::Parked);
    abi.context(&mut park, l.worker_context, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1,%eax (Parked)
    abi.context(&mut park, l.caller_context, true)?;
    park.push(0xc3);
    Ok(park)
}

fn encode_open_lease(abi: AbiEncoding) -> Result<Vec<u8>, AdapterEncodingError> {
    let l = abi.layout;
    let mut bytes = Vec::with_capacity(96);
    let (test_owner, test_anchor, cmp_anchor, cmp_type, cmp_tag): (
        [u8; 3],
        [u8; 3],
        [u8; 3],
        [u8; 3],
        [u8; 3],
    ) = if abi.win64 {
        (
            [0x48, 0x85, 0xc9],
            [0x48, 0x85, 0xd2],
            [0x48, 0x39, 0x91],
            [0x4c, 0x39, 0x81],
            [0x4c, 0x39, 0x89],
        )
    } else {
        (
            [0x48, 0x85, 0xff],
            [0x48, 0x85, 0xf6],
            [0x48, 0x39, 0xb7],
            [0x48, 0x39, 0x97],
            [0x48, 0x39, 0x8f],
        )
    };
    bytes.extend_from_slice(&test_owner);
    let null_owner = emit_jcc(&mut bytes, 0x84);
    bytes.extend_from_slice(&test_anchor);
    let null_anchor = emit_jcc(&mut bytes, 0x84);
    abi.compare_phase(&mut bytes, Phase::Parked);
    let wrong_phase = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_anchor);
    bytes.extend_from_slice(&l.pending_publication.to_le_bytes());
    let wrong_anchor = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_type);
    bytes.extend_from_slice(&l.reply_type.to_le_bytes());
    let wrong_type = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_tag);
    bytes.extend_from_slice(&l.lease_tag.to_le_bytes());
    let wrong_tag = emit_jcc(&mut bytes, 0x85);
    abi.set_phase(&mut bytes, Phase::Leased);
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    patch_all(
        &mut bytes,
        &[
            null_owner,
            null_anchor,
            wrong_phase,
            wrong_anchor,
            wrong_type,
            wrong_tag,
        ],
        failure,
    )?;
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_lease_get(abi: AbiEncoding) -> Result<Vec<u8>, AdapterEncodingError> {
    let mut bytes = Vec::with_capacity(32);
    bytes.extend_from_slice(&if abi.win64 {
        [0x48, 0x8b, 0x09] // mov (%rcx), %rcx
    } else {
        [0x48, 0x8b, 0x3f] // mov (%rdi), %rdi
    });
    abi.expect_phase(&mut bytes, Phase::Leased);
    pointer_word(
        &mut bytes,
        MachineRegister::X86Rax,
        abi.base_reg(),
        abi.layout.lease_payload,
        true,
    )?;
    bytes.push(0xc3);
    Ok(bytes)
}

fn encode_resume_lease(abi: AbiEncoding) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut bytes = Vec::with_capacity(if abi.win64 { 160 } else { 144 });
    abi.expect_phase(&mut bytes, Phase::Leased);
    let (cmp_type, cmp_size, cmp_tag, dst_reg): ([u8; 3], [u8; 3], [u8; 3], MachineRegister) =
        if abi.win64 {
            (
                [0x4c, 0x39, 0x89],
                [0x4c, 0x39, 0x81],
                [0x4c, 0x39, 0x91],
                R::X86R11,
            )
        } else {
            (
                [0x48, 0x39, 0x8f],
                [0x48, 0x39, 0x97],
                [0x4c, 0x39, 0x87],
                R::X86R9,
            )
        };
    bytes.extend_from_slice(&cmp_type);
    bytes.extend_from_slice(&l.reply_type.to_le_bytes());
    let wrong_type = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_size);
    bytes.extend_from_slice(&l.reply_size.to_le_bytes());
    let wrong_size = emit_jcc(&mut bytes, 0x85);
    bytes.extend_from_slice(&cmp_tag);
    bytes.extend_from_slice(&l.lease_tag.to_le_bytes());
    let wrong_tag = emit_jcc(&mut bytes, 0x85);
    abi.set_phase(&mut bytes, Phase::Ready);
    pointer_word(
        &mut bytes,
        dst_reg,
        abi.base_reg(),
        l.reply_destination,
        true,
    )?;
    abi.zero_slots(
        &mut bytes,
        &[
            l.pending_publication,
            l.reply_destination,
            l.lease_payload,
            l.lease_tag,
            l.execution_stack_top,
        ],
    )?;
    if abi.win64 {
        bytes.extend_from_slice(&[0x4d, 0x89, 0xc1, 0x49, 0x89, 0xd0]); // mov r8,r9; mov rdx,r8
        win64_copy_bytes_r11_r8_r9(&mut bytes);
        bytes.push(0xc3);
    } else {
        bytes.extend_from_slice(&[0x4c, 0x89, 0xcf, 0x48, 0x89, 0xd1, 0xf3, 0xa4, 0xc3]);
    }
    let trap = bytes.len();
    patch_all(&mut bytes, &[wrong_type, wrong_size, wrong_tag], trap)?;
    bytes.extend_from_slice(&[0x0f, 0x0b]); // ud2
    Ok(bytes)
}

fn pointer_word(
    bytes: &mut Vec<u8>,
    register: MachineRegister,
    base: MachineRegister,
    offset: u32,
    load: bool,
) -> Result<(), AdapterEncodingError> {
    encode_operation(
        Architecture::X86_64,
        isa_x86_64::validated_x86_64_physical_register_model(),
        &AdapterOperation::PointerMemory {
            register,
            base,
            offset,
            size: 8,
            load,
        },
        bytes,
    )
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use std::{fmt::Write, process::Command};

    #[test]
    fn two_parked_workers_resume_their_own_calls_and_run_cleanup_once() {
        // Each worker has a 64 KiB region below its own initial stack pointer.
        const TOP: u32 = 65_536;
        let code = encode_stack(TOP).unwrap();
        let prepare = encode_prepare(AbiEncoding::sysv(), TOP, 16, 256, 4).unwrap();
        let mut assembly = String::from(".text\n.globl step\nstep:\n");
        let bytes = |out: &mut String, data: &[u8]| {
            for chunk in data.chunks(16) {
                let row = chunk
                    .iter()
                    .map(u8::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                writeln!(out, ".byte {row}").unwrap();
            }
        };
        bytes(&mut assembly, &code.step[..code.worker_call - 1]);
        assembly.push_str("call run_worker\n");
        bytes(&mut assembly, &code.step[code.worker_call + 4..]);
        // C supplies the owner explicitly. The Omega call selector places it
        // in R12 at every suspending call, including when the caller has locals.
        assembly.push_str(".globl prepare\nprepare:\n");
        bytes(&mut assembly, &prepare);
        assembly.push_str(".globl answer\nanswer:\n");
        bytes(&mut assembly, &code.resume);
        assembly.push_str(
            ".globl park_with_owner\npark_with_owner:\n\
            push %r12\nmov %rdi,%r12\nmov %rsi,%rdi\nmov %rdx,%rsi\nmov $42,%edx\nmov $4,%ecx\n\
            call park\npop %r12\nret\npark:\n",
        );
        bytes(&mut assembly, &code.park);
        assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
        let work = std::env::temp_dir().join(format!("omega-fixed-workers-{}", std::process::id()));
        std::fs::create_dir_all(&work).unwrap();
        let source = work.join("transfer.s");
        let binary = work.join("fixed-workers");
        std::fs::write(&source, assembly).unwrap();
        let driver =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixed_activation.c");
        let built = Command::new("cc")
            .arg("-std=c11")
            .arg("-O1")
            .arg(format!("-DTOP={TOP}"))
            .arg(format!("-DPENDING={PENDING_PUBLICATION}"))
            .arg(format!(
                "-DBASE={}",
                physical_recipes::fixed_activation::BACKING_BASE
            ))
            .arg(format!(
                "-DLENGTH={}",
                physical_recipes::fixed_activation::BACKING_LENGTH
            ))
            .arg(format!("-DREPLY={REPLY_DESTINATION}"))
            .arg(&source)
            .arg(driver)
            .arg("-lm")
            .arg("-o")
            .arg(&binary)
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let ran = Command::new(binary).output().unwrap();
        assert_eq!(
            ran.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert!(ran.stdout.is_empty() && ran.stderr.is_empty());
        std::fs::remove_dir_all(work).unwrap();
    }
}

fn win64_copy_bytes_r11_r8_r9(bytes: &mut Vec<u8>) {
    bytes.extend_from_slice(&[0x4d, 0x85, 0xc9]); // test r9, r9
    bytes.extend_from_slice(&[0x74, 17]); // jz +17 (skip loop)
    // loop (17 bytes: 3 + 3 + 3 + 3 + 3 + 2):
    bytes.extend_from_slice(&[0x41, 0x8a, 0x00]); // mov al, [r8]
    bytes.extend_from_slice(&[0x41, 0x88, 0x03]); // mov [r11], al
    bytes.extend_from_slice(&[0x49, 0xff, 0xc0]); // inc r8
    bytes.extend_from_slice(&[0x49, 0xff, 0xc3]); // inc r11
    bytes.extend_from_slice(&[0x49, 0xff, 0xc9]); // dec r9
    bytes.extend_from_slice(&[0x75, 0xef]); // jnz -17
}

fn encode_split_step(
    abi: AbiEncoding,
    transfer: &FixedTransfer,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    use MachineRegister as R;
    let l = abi.layout;
    let mut step = Vec::with_capacity(if abi.win64 { 640 } else { 384 });
    let mut rejected = [0usize; 5];
    let has_exec = transfer.execution_stack_bytes != 0;
    if has_exec {
        let align = transfer.execution_alignment.max(16);
        let exec_bytes = transfer.execution_stack_bytes;
        if abi.win64 {
            step.extend_from_slice(&[0x48, 0x85, 0xd2]); // test %rdx, %rdx
            emit_align_bounds(
                &mut step,
                &[0x48, 0x89, 0xd0, 0x4c, 0x01, 0xc0],
                0xc2,
                0xe2,
                0xd0,
                align,
                exec_bytes,
                &mut rejected,
            );
            step.extend_from_slice(&[0x4c, 0x8d, 0x92]); // lea exec_bytes(%rdx), %r10
        } else {
            step.extend_from_slice(&[0x48, 0x85, 0xf6]); // test %rsi, %rsi
            emit_align_bounds(
                &mut step,
                &[0x48, 0x89, 0xf0, 0x48, 0x01, 0xd0],
                0xc6,
                0xe6,
                0xf0,
                align,
                exec_bytes,
                &mut rejected,
            );
            step.extend_from_slice(&[0x4c, 0x8d, 0x96]); // lea exec_bytes(%rsi), %r10
        }
        step.extend_from_slice(&exec_bytes.to_le_bytes());
    } else {
        step.extend_from_slice(&[0x45, 0x31, 0xd2]); // xor %r10d, %r10d
    }
    abi.expect_phase(&mut step, Phase::Ready);
    abi.set_phase(&mut step, Phase::Running);
    abi.context(&mut step, l.caller_context, false)?;
    let worker_call;
    if !transfer.root_may_suspend {
        step.extend_from_slice(&abi.owner_mov_to_r12());
        step.extend_from_slice(&[0x4c, 0x89, 0xd4]); // mov %r10, %rsp
        if abi.win64 {
            step.extend_from_slice(&[0x48, 0x83, 0xec, 32]); // sub $32, %rsp
        }
        step.push(0xe8);
        worker_call = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&abi.r12_to_base());
        step.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
        abi.set_phase(&mut step, Phase::Finished);
        abi.context(&mut step, l.caller_context, true)?;
        step.push(0xc3);
    } else {
        pointer_word(
            &mut step,
            R::X86R10,
            abi.base_reg(),
            l.execution_stack_top,
            false,
        )?;
        let cmp_modrm = if abi.win64 { 0xb9 } else { 0xbf };
        step.extend_from_slice(&[0x48, 0x83, cmp_modrm]); // cmpq $0, WORKER_CONTEXT(base)
        step.extend_from_slice(&l.worker_context.to_le_bytes());
        step.push(0);
        let resume_offset = emit_jcc(&mut step, 0x85);
        worker_call = abi.emit_worker_step_call(&mut step, transfer.stack_top);
        step.extend_from_slice(&abi.r12_to_base());
        abi.zero_slots(&mut step, &[l.execution_stack_top])?;
        abi.set_phase(&mut step, Phase::Finished);
        abi.context(&mut step, l.caller_context, true)?;
        step.push(0xc3);
        let resume_entry = step.len();
        patch_forward(&mut step, resume_offset, resume_entry)?;
        abi.context(&mut step, l.worker_context, true)?;
        step.push(0xc3);
    }
    let reject_entry = step.len();
    if has_exec {
        patch_all(&mut step, &rejected, reject_entry)?;
    }
    step.extend_from_slice(&[0xb8, 2, 0, 0, 0, 0xc3]); // mov $2, %eax; ret
    let (adapter, adapter_call) = super::adapters::encode_instructions(&transfer.job)?;
    let adapter_offset = step.len();
    patch_forward(&mut step, worker_call, adapter_offset)?;
    let final_call = adapter_offset
        .checked_add(adapter_call)
        .ok_or(AdapterEncodingError)?;
    step.extend_from_slice(&adapter);
    Ok((step, final_call))
}

fn encode_x86_64_split_switch_stub(
    layout: FixedControlLayout,
    win64: bool,
    site: SplitSwitchSite,
) -> Result<machine_code::fixed_activation::EncodedSplitSwitchStub, AdapterEncodingError> {
    use MachineRegister as R;
    let mut bytes = Vec::with_capacity(64 + (site.outgoing_copy_bytes as usize) * 2);
    pointer_word(
        &mut bytes,
        R::X86R11,
        R::X86R12,
        layout.execution_stack_top,
        true,
    )?;
    bytes.extend_from_slice(&[0x4d, 0x85, 0xdb]); // test %r11, %r11
    bytes.extend_from_slice(&[0x75, 5]); // jnz +5 (skip jmp rel32)
    bytes.push(0xe9);
    let direct_jump = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    let shadow = if win64 { 32u32 } else { 0u32 };
    let frame = shadow
        .checked_add(site.outgoing_copy_bytes)
        .and_then(|size| size.checked_add(8))
        .and_then(|size| size.checked_next_multiple_of(16))
        .ok_or(AdapterEncodingError)?;
    let saved_rsp_off = frame - 8;
    bytes.extend_from_slice(&[0x49, 0x81, 0xeb]); // sub $frame, %r11
    bytes.extend_from_slice(&frame.to_le_bytes());
    bytes.extend_from_slice(&[0x49, 0x89, 0xa3]); // mov %rsp, saved_rsp_off(%r11)
    bytes.extend_from_slice(&saved_rsp_off.to_le_bytes());
    let mut offset = 0u32;
    while offset + 8 <= site.outgoing_copy_bytes {
        let source_stack_offset = 8 + shadow + offset;
        let destination_stack_offset = shadow + offset;
        bytes.extend_from_slice(&[0x4c, 0x8b, 0x94, 0x24]); // mov src_off(%rsp), %r10
        bytes.extend_from_slice(&source_stack_offset.to_le_bytes());
        bytes.extend_from_slice(&[0x4d, 0x89, 0x93]); // mov %r10, dst_off(%r11)
        bytes.extend_from_slice(&destination_stack_offset.to_le_bytes());
        offset += 8;
    }
    while offset < site.outgoing_copy_bytes {
        let source_stack_offset = 8 + shadow + offset;
        let destination_stack_offset = shadow + offset;
        bytes.extend_from_slice(&[0x44, 0x8a, 0x94, 0x24]); // movb src_off(%rsp), %r10b
        bytes.extend_from_slice(&source_stack_offset.to_le_bytes());
        bytes.extend_from_slice(&[0x45, 0x88, 0x93]); // movb %r10b, dst_off(%r11)
        bytes.extend_from_slice(&destination_stack_offset.to_le_bytes());
        offset += 1;
    }
    bytes.extend_from_slice(&[0x4c, 0x89, 0xdc]); // mov %r11, %rsp
    bytes.push(0xe8);
    let switched_call = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x8b, 0xa4, 0x24]); // mov saved_rsp_off(%rsp), %rsp
    bytes.extend_from_slice(&saved_rsp_off.to_le_bytes());
    bytes.push(0xc3);
    Ok(machine_code::fixed_activation::EncodedSplitSwitchStub {
        caller: site.caller,
        callee: site.callee,
        bytes,
        direct_jump,
        switched_call,
    })
}

fn append_step_and_bridge(
    code: &mut Vec<u8>,
    helper: usize,
    step_bytes: Vec<u8>,
    step_call: usize,
    entry_bridge: Option<&post_allocation_machine::adapters::AdapterInstructions>,
) -> Result<usize, AdapterEncodingError> {
    let mut field = helper.checked_add(step_call).ok_or(AdapterEncodingError)?;
    code.extend(step_bytes);
    if let Some(instructions) = entry_bridge {
        let (bridge, callee) = super::adapters::encode_instructions(instructions)?;
        let at = code.len();
        patch_forward(code, field, at)?;
        field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
        code.extend(bridge);
    }
    Ok(field)
}

/// Emit the call issued by physical planning. Each public entry calls only its
/// own action and optional, statically selected worker in this text section.
pub fn encode_call<Origin>(
    plan: &bound_framed_machine::entries::BoundFixedActivationCall<Origin>,
) -> Result<encoded_body::entries::IssuedFixedActivationCall, AdapterEncodingError> {
    use physical_recipes::fixed_activation::FixedActivationAction as Action;
    let call = plan.parts().call();
    match NativeAdapterArch::from_architecture(call.target.architecture)? {
        NativeAdapterArch::Aarch64 => return aarch64::encode_call(plan),
        NativeAdapterArch::X86_64 => {}
    }
    let win64 = CallingPolicy::native_for_target(call.target) == CallingPolicy::MicrosoftX64;
    let layout = FixedControlLayout::for_target(call.target);
    let abi = AbiEncoding::for_mode(win64, layout);
    let fixed = call
        .binding
        .fixed_activation()
        .ok_or(AdapterEncodingError)?;
    let mut code = Vec::new();
    let emit = |code: &mut Vec<u8>,
                seq: &post_allocation_machine::adapters::AdapterInstructions| {
        let model = isa_x86_64::validated_x86_64_physical_register_model();
        for operation in &seq.operations {
            encode_operation(Architecture::X86_64, model, operation, code)?;
        }
        Ok::<_, AdapterEncodingError>(())
    };
    emit(&mut code, &call.before)?;
    code.push(0xe8);
    let helper_call = code.len();
    code.extend_from_slice(&[0; 4]);
    if let Some(success) = &call.nonzero {
        code.extend_from_slice(&[0x85, 0xc0]); // test eax,eax; jne nonzero
        let nonzero = emit_jcc(&mut code, 0x85);
        emit(&mut code, &call.zero)?;
        code.push(0xe9);
        let finish_from_zero = code.len();
        code.extend_from_slice(&[0; 4]);
        let at = code.len();
        patch_forward(&mut code, nonzero, at)?;
        if let Some(rejected) = &call.rejected {
            code.extend_from_slice(&[0x83, 0xf8, 1]); // cmp $1, %eax; jne rejected
            let rejected_jmp = emit_jcc(&mut code, 0x85);
            emit(&mut code, success)?;
            code.push(0xe9);
            let finish_from_nonzero = code.len();
            code.extend_from_slice(&[0; 4]);
            let at = code.len();
            patch_forward(&mut code, rejected_jmp, at)?;
            emit(&mut code, rejected)?;
            let at = code.len();
            patch_forward(&mut code, finish_from_nonzero, at)?;
        } else {
            emit(&mut code, success)?;
        }
        let at = code.len();
        patch_forward(&mut code, finish_from_zero, at)?;
    } else {
        emit(&mut code, &call.zero)?;
    }
    emit(&mut code, &call.finish)?;
    let helper = code.len();
    patch_forward(&mut code, helper_call, helper)?;
    let mut split_switch_stubs = Vec::new();
    let transfer = || {
        call.transfer
            .as_ref()
            .ok_or(AdapterEncodingError)
            .map(|entry| entry.transfer())
    };
    let entry_bridge = call
        .entry_bridge
        .as_ref()
        .map(|bridge| bridge.instructions());
    let worker_call = match fixed.action {
        Action::Prepare { .. } => {
            let transfer = transfer()?;
            code.extend(encode_prepare(
                abi,
                transfer.stack_top,
                transfer.alignment,
                transfer.argument_offset,
                transfer.argument_bytes,
            )?);
            None
        }
        Action::Step { worker, .. } => {
            let (step_bytes, step_call) = encode_step_only(transfer()?, win64, layout)?;
            Some((
                append_step_and_bridge(&mut code, helper, step_bytes, step_call, entry_bridge)?,
                worker,
            ))
        }
        Action::StepSplit { worker, .. } => {
            let transfer = transfer()?;
            let (step_bytes, step_call) = encode_split_step(abi, transfer)?;
            let field =
                append_step_and_bridge(&mut code, helper, step_bytes, step_call, entry_bridge)?;
            split_switch_stubs.reserve_exact(transfer.split_switches.len());
            for &site in &transfer.split_switches {
                split_switch_stubs.push(encode_x86_64_split_switch_stub(layout, win64, site)?);
            }
            Some((field, worker))
        }
        Action::Park { .. } => {
            code.extend(encode_park(abi)?);
            None
        }
        Action::Resume { .. } => {
            code.extend(encode_resume(abi)?);
            None
        }
        Action::ParkLease {
            mode, payload_type, ..
        } => {
            let lease_tag = (u64::from(mode) << 32) | u64::from(payload_type.0);
            code.extend(encode_park_lease(abi, lease_tag)?);
            None
        }
        Action::OpenLease { .. } => {
            code.extend(encode_open_lease(abi)?);
            None
        }
        Action::LeaseGet { .. } => {
            code.extend(encode_lease_get(abi)?);
            None
        }
        Action::ResumeLease { .. } => {
            code.extend(encode_resume_lease(abi)?);
            None
        }
    };
    Ok(
        machine_code::fixed_activation::EncodedFixedActivationCall::from_encoder(
            encoded_body::entries::encoding_origin(encoded_body::issuer::ENCODER),
            call.physical_identity,
            std::sync::Arc::clone(&call.frame),
            call.binding.clone(),
            code,
            worker_call,
            split_switch_stubs,
            call.caller_stack_bytes,
        ),
    )
}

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

fn encode_step_only(
    transfer: &FixedTransfer,
    win64: bool,
    layout: FixedControlLayout,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let (mut step, mut worker_call) = if win64 {
        encode_win64_step_core(layout, transfer.stack_top)?
    } else {
        encode_sysv_step_core(transfer.stack_top)?
    };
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

fn encode_sysv_step_core(stack_top: u32) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let mut step = Vec::with_capacity(256);
    // RDI is the exclusively owned job. Its saved worker stack is empty until
    // park first records a real, unfinished invocation on that stack.
    expect_phase(&mut step, Phase::Ready);
    set_phase(&mut step, Phase::Running);
    context(&mut step, CALLER_CONTEXT, false)?;
    step.extend_from_slice(&[0x48, 0x83, 0xbf]); // cmpq $0, WORKER_CONTEXT(%rdi)
    step.extend_from_slice(&WORKER_CONTEXT.to_le_bytes());
    step.extend_from_slice(&[0, 0x0f, 0x85]); // jne resume
    let resume_offset = step.len();
    step.extend_from_slice(&[0; 4]);
    step.extend_from_slice(&[0x49, 0x89, 0xfc]); // mov %rdi,%r12 (execution owner)
    step.extend_from_slice(&[0x48, 0x8d, 0xa7]); // lea stack_top(%rdi),%rsp
    step.extend_from_slice(&stack_top.to_le_bytes());
    step.push(0xe8);
    let worker_call = step.len();
    step.extend_from_slice(&[0; 4]);
    // The worker adapter wrote its result by ordinary return. Restore the
    // caller with the Returned discriminator; its cleanup already ran.
    step.extend_from_slice(&[0x4c, 0x89, 0xe7, 0x31, 0xc0]); // mov %r12,%rdi; xor %eax,%eax
    set_phase(&mut step, Phase::Finished);
    context(&mut step, CALLER_CONTEXT, true)?;
    step.push(0xc3);
    let resume_entry = step.len();
    patch_forward(&mut step, resume_offset, resume_entry)?;
    context(&mut step, WORKER_CONTEXT, true)?;
    step.push(0xc3);
    Ok((step, worker_call))
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
fn encode_stack(stack_top: u32) -> Result<EncodedFixedTransfer, AdapterEncodingError> {
    let (step, worker_call) = encode_sysv_step_core(stack_top)?;
    Ok(EncodedFixedTransfer {
        step,
        worker_call,
        park: encode_park()?,
        resume: encode_resume()?,
    })
}

fn encode_park() -> Result<Vec<u8>, AdapterEncodingError> {
    // A park takes the actual publication and the typed result destination.
    // The latter remains live on this worker's stack until a matching reply.
    let mut park = Vec::with_capacity(256);
    // RDI carries the issued publication; use volatile R9 to keep it while
    // authenticating the running owner before touching the pending record.
    park.extend_from_slice(&[0x49, 0x89, 0xf9, 0x4c, 0x89, 0xe7]); // mov rdi,r9; mov r12,rdi
    expect_phase(&mut park, Phase::Running);
    pointer_word(
        &mut park,
        MachineRegister::X86R9,
        MachineRegister::X86R12,
        PENDING_PUBLICATION,
        false,
    )?;
    pointer_word(
        &mut park,
        MachineRegister::X86Rsi,
        MachineRegister::X86R12,
        REPLY_DESTINATION,
        false,
    )?;
    pointer_word(
        &mut park,
        MachineRegister::X86Rdx,
        MachineRegister::X86R12,
        REPLY_TYPE,
        false,
    )?;
    pointer_word(
        &mut park,
        MachineRegister::X86Rcx,
        MachineRegister::X86R12,
        REPLY_SIZE,
        false,
    )?;
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    pointer_word(
        &mut park,
        MachineRegister::X86Rax,
        MachineRegister::X86R12,
        LEASE_PAYLOAD,
        false,
    )?;
    pointer_word(
        &mut park,
        MachineRegister::X86Rax,
        MachineRegister::X86R12,
        LEASE_TAG,
        false,
    )?;
    pointer_word(
        &mut park,
        MachineRegister::X86Rax,
        MachineRegister::X86R12,
        EXECUTION_STACK_TOP,
        false,
    )?;
    set_phase(&mut park, Phase::Parked);
    context(&mut park, WORKER_CONTEXT, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1,%eax (Parked)
    context(&mut park, CALLER_CONTEXT, true)?;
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
    stack_top: u32,
    alignment: u32,
    argument_offset: u32,
    argument_bytes: u32,
) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    use physical_recipes::fixed_activation::{BACKING_BASE, BACKING_LENGTH};
    let mut bytes = Vec::with_capacity(200);
    let mut rejected = [0usize; 5];
    let mut rejected_len = 0usize;
    let mut refuse = |bytes: &mut Vec<u8>, condition: u8| {
        bytes.extend_from_slice(&[0x0f, condition]);
        rejected[rejected_len] = bytes.len();
        rejected_len += 1;
        bytes.extend_from_slice(&[0; 4]);
    };
    bytes.extend_from_slice(&[0x48, 0x85, 0xff]); // test %rdi,%rdi
    refuse(&mut bytes, 0x84);
    // The public input is a byte view and may begin at any address. Save its
    // full bounds, then align the private header inside that same view.
    bytes.extend_from_slice(&[0x49, 0x89, 0xf9]); // mov %rdi,%r9 (original base)
    bytes.extend_from_slice(&[0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0]); // end = base + length
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, 0xc7]); // add alignment-1,%rdi
    bytes.extend_from_slice(&(alignment - 1).to_le_bytes());
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, 0xe7]); // and -alignment,%rdi
    bytes.extend_from_slice(&alignment.wrapping_neg().to_le_bytes());
    bytes.extend_from_slice(&[0x48, 0x29, 0xf8]); // remaining = end - aligned base
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x3d]); // cmp stack_top,%rax
    bytes.extend_from_slice(&stack_top.to_le_bytes());
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x49, 0x89, 0xf8]); // mov %rdi,%r8 (owner)
    pointer_word(&mut bytes, R::X86R9, R::X86Rdi, BACKING_BASE, false)?;
    pointer_word(&mut bytes, R::X86Rsi, R::X86Rdi, BACKING_LENGTH, false)?;
    set_phase(&mut bytes, Phase::Ready);
    bytes.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    for offset in [
        WORKER_CONTEXT,
        PENDING_PUBLICATION,
        REPLY_DESTINATION,
        REPLY_TYPE,
        REPLY_SIZE,
        LEASE_PAYLOAD,
        LEASE_TAG,
        EXECUTION_STACK_TOP,
    ] {
        pointer_word(&mut bytes, R::X86Rax, R::X86Rdi, offset, false)?;
    }
    if argument_bytes != 0 {
        bytes.extend_from_slice(&[0x48, 0x89, 0xd6, 0x48, 0x8d, 0xbf]); // mov %rdx,%rsi; lea argument(%rdi),%rdi
        bytes.extend_from_slice(&argument_offset.to_le_bytes());
        bytes.push(0xb9);
        bytes.extend_from_slice(&argument_bytes.to_le_bytes());
        bytes.extend_from_slice(&[0xf3, 0xa4]); // rep movsb
    }
    bytes.extend_from_slice(&[0x4c, 0x89, 0xc2, 0xb8, 1, 0, 0, 0, 0xc3]); // Ready, private owner in RDX
    let failure = bytes.len();
    for &offset in &rejected[..rejected_len] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]); // Rejected
    Ok(bytes)
}

// RDI is the parked owner; RSI the answer's issued anchor; RDX its native
// value address; RCX the static byte width; R8 the closed reply type in this
// artifact. The caller materializes either result variant from the return bit.
fn encode_resume() -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    let mut bytes = Vec::with_capacity(144);
    bytes.extend_from_slice(&[0x48, 0x85, 0xf6, 0x0f, 0x84]); // test %rsi,%rsi; jz mismatch
    let null = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    compare_phase(&mut bytes, Phase::Parked);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_phase = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0xb7]); // cmp %rsi,pending(%rdi)
    bytes.extend_from_slice(&PENDING_PUBLICATION.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x87]); // cmp %r8,reply_type(%rdi)
    bytes.extend_from_slice(&REPLY_TYPE.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x8f]); // cmp %rcx,reply_size(%rdi)
    bytes.extend_from_slice(&REPLY_SIZE.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_size = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xbf]); // cmpq $0,lease_tag(%rdi)
    bytes.extend_from_slice(&LEASE_TAG.to_le_bytes());
    bytes.push(0);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_lease = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    set_phase(&mut bytes, Phase::Ready);
    pointer_word(&mut bytes, R::X86R9, R::X86Rdi, REPLY_DESTINATION, true)?;
    bytes.extend_from_slice(&[0x31, 0xc0]);
    pointer_word(&mut bytes, R::X86Rax, R::X86Rdi, PENDING_PUBLICATION, false)?;
    pointer_word(&mut bytes, R::X86Rax, R::X86Rdi, REPLY_DESTINATION, false)?;
    bytes.extend_from_slice(&[0x4c, 0x89, 0xcf, 0x48, 0x89, 0xd6, 0xf3, 0xa4]); // move reply to its live result home
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    for offset in [
        null,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_size,
        wrong_lease,
    ] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_park_lease(lease_tag: u64) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RDI=publication, RSI=reply_dst, RDX=payload_ptr, RCX=reply_type, R8=reply_size; R12=owner.
    let mut park = Vec::with_capacity(256);
    park.extend_from_slice(&[0x49, 0x89, 0xf9, 0x4c, 0x89, 0xe7]); // mov %rdi,%r9; mov %r12,%rdi
    expect_phase(&mut park, Phase::Running);
    pointer_word(&mut park, R::X86R9, R::X86R12, PENDING_PUBLICATION, false)?;
    pointer_word(&mut park, R::X86Rsi, R::X86R12, REPLY_DESTINATION, false)?;
    pointer_word(&mut park, R::X86Rdx, R::X86R12, LEASE_PAYLOAD, false)?;
    pointer_word(&mut park, R::X86Rcx, R::X86R12, REPLY_TYPE, false)?;
    pointer_word(&mut park, R::X86R8, R::X86R12, REPLY_SIZE, false)?;
    park.extend_from_slice(&[0x49, 0xbb]); // movabs $lease_tag, %r11
    park.extend_from_slice(&lease_tag.to_le_bytes());
    pointer_word(&mut park, R::X86R11, R::X86R12, LEASE_TAG, false)?;
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    pointer_word(&mut park, R::X86Rax, R::X86R12, EXECUTION_STACK_TOP, false)?;
    set_phase(&mut park, Phase::Parked);
    context(&mut park, WORKER_CONTEXT, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1,%eax (Parked)
    context(&mut park, CALLER_CONTEXT, true)?;
    park.push(0xc3);
    Ok(park)
}

fn encode_open_lease() -> Result<Vec<u8>, AdapterEncodingError> {
    // RDI=owner, RSI=permit_anchor, RDX=reply_type, RCX=lease_tag.
    let mut bytes = Vec::with_capacity(96);
    bytes.extend_from_slice(&[0x48, 0x85, 0xff, 0x0f, 0x84]); // test %rdi,%rdi; jz
    let null_owner = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x85, 0xf6, 0x0f, 0x84]); // test %rsi,%rsi; jz
    let null_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    compare_phase(&mut bytes, Phase::Parked);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_phase = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0xb7]); // cmp %rsi,pending(%rdi)
    bytes.extend_from_slice(&PENDING_PUBLICATION.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x97]); // cmp %rdx,reply_type(%rdi)
    bytes.extend_from_slice(&REPLY_TYPE.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x8f]); // cmp %rcx,lease_tag(%rdi)
    bytes.extend_from_slice(&LEASE_TAG.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_tag = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    set_phase(&mut bytes, Phase::Leased);
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    for offset in [
        null_owner,
        null_anchor,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_tag,
    ] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_lease_get() -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RDI = &lease.
    let mut bytes = Vec::with_capacity(32);
    bytes.extend_from_slice(&[0x48, 0x8b, 0x3f]); // mov (%rdi), %rdi
    expect_phase(&mut bytes, Phase::Leased);
    pointer_word(&mut bytes, R::X86Rax, R::X86Rdi, LEASE_PAYLOAD, true)?;
    bytes.push(0xc3);
    Ok(bytes)
}

fn encode_resume_lease() -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RDI=owner, RSI=reply_ptr, RDX=reply_size, RCX=reply_type, R8=lease_tag.
    let mut bytes = Vec::with_capacity(144);
    expect_phase(&mut bytes, Phase::Leased);
    bytes.extend_from_slice(&[0x48, 0x39, 0x8f]); // cmp %rcx,reply_type(%rdi)
    bytes.extend_from_slice(&REPLY_TYPE.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x97]); // cmp %rdx,reply_size(%rdi)
    bytes.extend_from_slice(&REPLY_SIZE.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_size = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x87]); // cmp %r8,lease_tag(%rdi)
    bytes.extend_from_slice(&LEASE_TAG.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_tag = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    set_phase(&mut bytes, Phase::Ready);
    pointer_word(&mut bytes, R::X86R9, R::X86Rdi, REPLY_DESTINATION, true)?;
    bytes.extend_from_slice(&[0x31, 0xc0]); // xor %eax,%eax
    for offset in [
        PENDING_PUBLICATION,
        REPLY_DESTINATION,
        LEASE_PAYLOAD,
        LEASE_TAG,
        EXECUTION_STACK_TOP,
    ] {
        pointer_word(&mut bytes, R::X86Rax, R::X86Rdi, offset, false)?;
    }
    // Copy RDX bytes from RSI to R9 using rep movsb (RDI=dst, RSI=src, RCX=count).
    bytes.extend_from_slice(&[0x4c, 0x89, 0xcf, 0x48, 0x89, 0xd1, 0xf3, 0xa4, 0xc3]);
    let trap = bytes.len();
    for offset in [wrong_type, wrong_size, wrong_tag] {
        patch_forward(&mut bytes, offset, trap)?;
    }
    bytes.extend_from_slice(&[0x0f, 0x0b]); // ud2
    Ok(bytes)
}

fn compare_phase(bytes: &mut Vec<u8>, phase: Phase) {
    bytes.extend_from_slice(&[0x80, 0xbf]); // cmpb phase, PHASE(%rdi)
    bytes.extend_from_slice(&PHASE.to_le_bytes());
    bytes.push(phase as u8);
}

fn expect_phase(bytes: &mut Vec<u8>, phase: Phase) {
    compare_phase(bytes, phase);
    // This internal call consumes linear custody of the named phase.
    bytes.extend_from_slice(&[0x74, 2, 0x0f, 0x0b]); // je 1f; ud2; 1:
}

fn set_phase(bytes: &mut Vec<u8>, phase: Phase) {
    bytes.extend_from_slice(&[0xc6, 0x87]); // movb phase, PHASE(%rdi)
    bytes.extend_from_slice(&PHASE.to_le_bytes());
    bytes.push(phase as u8);
}

fn context(bytes: &mut Vec<u8>, offset: u32, load: bool) -> Result<(), AdapterEncodingError> {
    for (index, register) in SAVED_REGISTERS.iter().copied().enumerate() {
        let member = offset + 8 * index as u32;
        if register == MachineRegister::X86Rsp {
            // The ordinary value encoder excludes RSP. Only this private
            // context transfer saves or restores the live stack pointer.
            bytes.extend_from_slice(&[0x48, if load { 0x8b } else { 0x89 }, 0xa7]);
            bytes.extend_from_slice(&member.to_le_bytes());
        } else {
            pointer_word(bytes, register, MachineRegister::X86Rdi, member, load)?;
        }
    }
    // Save or restore the two callee-preserved FP controls using the same job
    // base. The incoming FP environment is inherited on the first entry.
    bytes.extend_from_slice(&[0x0f, 0xae, if load { 0x97 } else { 0x9f }]);
    bytes.extend_from_slice(&(offset + MXCSR).to_le_bytes());
    bytes.extend_from_slice(&[0xd9, if load { 0xaf } else { 0xbf }]);
    bytes.extend_from_slice(&(offset + X87_CONTROL).to_le_bytes());
    Ok(())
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
        let prepare = encode_prepare(TOP, 16, 256, 4).unwrap();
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

fn encode_win64_context(
    bytes: &mut Vec<u8>,
    layout: FixedControlLayout,
    offset: u32,
    load: bool,
) -> Result<(), AdapterEncodingError> {
    // Base is in RCX (first Win64 argument).
    for (index, register) in WIN64_SAVED_GPRS.iter().copied().enumerate() {
        let member = offset + 8 * index as u32;
        if register == MachineRegister::X86Rsp {
            // mov [rcx + disp32], rsp  /  mov rsp, [rcx + disp32]
            bytes.extend_from_slice(&[0x48, if load { 0x8b } else { 0x89 }, 0xa1]);
            bytes.extend_from_slice(&member.to_le_bytes());
        } else {
            pointer_word(bytes, register, MachineRegister::X86Rcx, member, load)?;
        }
    }
    // stmxcsr/ldmxcsr [rcx + disp32] and fnstcw/fldcw [rcx + disp32]
    bytes.extend_from_slice(&[0x0f, 0xae, if load { 0x91 } else { 0x99 }]);
    bytes.extend_from_slice(&(offset + layout.fp_control_offset).to_le_bytes());
    bytes.extend_from_slice(&[0xd9, if load { 0xa9 } else { 0xb9 }]);
    bytes.extend_from_slice(&(offset + layout.fp_control_offset + 4).to_le_bytes());
    // movups xmm6..xmm15, [rcx + disp32]  /  movups [rcx + disp32], xmm6..xmm15
    for index in 0..10u32 {
        let reg = 6 + index as u8;
        let member = offset + layout.vector_offset + 16 * index;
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
    Ok(())
}

fn win64_compare_phase(bytes: &mut Vec<u8>, layout: FixedControlLayout, phase: Phase) {
    bytes.extend_from_slice(&[0x80, 0xb9]); // cmpb phase, PHASE(%rcx)
    bytes.extend_from_slice(&layout.phase.to_le_bytes());
    bytes.push(phase as u8);
}

fn win64_expect_phase(bytes: &mut Vec<u8>, layout: FixedControlLayout, phase: Phase) {
    win64_compare_phase(bytes, layout, phase);
    bytes.extend_from_slice(&[0x74, 2, 0x0f, 0x0b]); // je +2; ud2
}

fn win64_set_phase(bytes: &mut Vec<u8>, layout: FixedControlLayout, phase: Phase) {
    bytes.extend_from_slice(&[0xc6, 0x81]); // movb phase, PHASE(%rcx)
    bytes.extend_from_slice(&layout.phase.to_le_bytes());
    bytes.push(phase as u8);
}

// Win64 treats RDI and RSI as callee-saved (unlike System V AMD64), so we copy
// byte-by-byte with volatile registers instead of spilling them for `rep movsb`.
/// Volatile byte copy on Win64 without touching callee-saved RDI/RSI:
/// dst in R11, src in R8, count in R9; clobbers AL, R11, R8, R9.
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

fn encode_win64_step_core(
    layout: FixedControlLayout,
    stack_top: u32,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let mut step = Vec::with_capacity(512);
    // RCX = owner
    win64_expect_phase(&mut step, layout, Phase::Ready);
    win64_set_phase(&mut step, layout, Phase::Running);
    encode_win64_context(&mut step, layout, layout.caller_context, false)?;
    step.extend_from_slice(&[0x48, 0x83, 0xb9]); // cmpq $0, WORKER_CONTEXT(%rcx)
    step.extend_from_slice(&layout.worker_context.to_le_bytes());
    step.extend_from_slice(&[0, 0x0f, 0x85]); // jne resume
    let resume_offset = step.len();
    step.extend_from_slice(&[0; 4]);
    step.extend_from_slice(&[0x49, 0x89, 0xcc]); // mov %rcx, %r12
    step.extend_from_slice(&[0x48, 0x8d, 0xa1]); // lea stack_top(%rcx), %rsp
    step.extend_from_slice(&stack_top.to_le_bytes());
    step.extend_from_slice(&[0x48, 0x83, 0xec, 32]); // sub $32, %rsp (Win64 shadow space)
    step.push(0xe8);
    let worker_call = step.len();
    step.extend_from_slice(&[0; 4]);
    // Worker returned normally: restore caller and return 0 (Returned).
    step.extend_from_slice(&[0x4c, 0x89, 0xe1, 0x31, 0xc0]); // mov %r12,%rcx; xor %eax,%eax
    win64_set_phase(&mut step, layout, Phase::Finished);
    encode_win64_context(&mut step, layout, layout.caller_context, true)?;
    step.push(0xc3);
    let resume_entry = step.len();
    patch_forward(&mut step, resume_offset, resume_entry)?;
    encode_win64_context(&mut step, layout, layout.worker_context, true)?;
    step.push(0xc3);
    Ok((step, worker_call))
}

fn encode_win64_prepare(
    layout: FixedControlLayout,
    stack_top: u32,
    alignment: u32,
    argument_offset: u32,
    argument_bytes: u32,
) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX = base, RDX = len, R8 = job_ptr. Returns EAX=1 & RDX=owner, or EAX=0.
    let mut bytes = Vec::with_capacity(224);
    let mut rejected = [0usize; 5];
    let mut rejected_len = 0usize;
    let mut refuse = |bytes: &mut Vec<u8>, condition: u8| {
        bytes.extend_from_slice(&[0x0f, condition]);
        rejected[rejected_len] = bytes.len();
        rejected_len += 1;
        bytes.extend_from_slice(&[0; 4]);
    };
    bytes.extend_from_slice(&[0x48, 0x85, 0xc9]); // test %rcx, %rcx
    refuse(&mut bytes, 0x84);
    bytes.extend_from_slice(&[0x49, 0x89, 0xca]); // mov %rcx, %r10 (original base)
    bytes.extend_from_slice(&[0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0]); // mov rcx,rax; add rdx,rax
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, 0xc1]); // add alignment-1, %rcx
    bytes.extend_from_slice(&(alignment - 1).to_le_bytes());
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x81, 0xe1]); // and -alignment, %rcx
    bytes.extend_from_slice(&alignment.wrapping_neg().to_le_bytes());
    bytes.extend_from_slice(&[0x48, 0x29, 0xc8]); // sub %rcx, %rax
    refuse(&mut bytes, 0x82);
    bytes.extend_from_slice(&[0x48, 0x3d]); // cmp stack_top, %rax
    bytes.extend_from_slice(&stack_top.to_le_bytes());
    refuse(&mut bytes, 0x82);
    pointer_word(&mut bytes, R::X86R10, R::X86Rcx, layout.backing_base, false)?;
    pointer_word(
        &mut bytes,
        R::X86Rdx,
        R::X86Rcx,
        layout.backing_length,
        false,
    )?;
    win64_set_phase(&mut bytes, layout, Phase::Ready);
    bytes.extend_from_slice(&[0x31, 0xc0]); // xor %eax, %eax
    for offset in [
        layout.worker_context,
        layout.pending_publication,
        layout.reply_destination,
        layout.reply_type,
        layout.reply_size,
        layout.lease_payload,
        layout.lease_tag,
        layout.execution_stack_top,
    ] {
        pointer_word(&mut bytes, R::X86Rax, R::X86Rcx, offset, false)?;
    }
    if argument_bytes != 0 {
        // dst in R11 = rcx + argument_offset, src already in R8, count in R9 = argument_bytes.
        bytes.extend_from_slice(&[0x4c, 0x8d, 0x99]); // lea argument_offset(%rcx), %r11
        bytes.extend_from_slice(&argument_offset.to_le_bytes());
        bytes.extend_from_slice(&[0x41, 0xb9]); // mov $argument_bytes, %r9d
        bytes.extend_from_slice(&argument_bytes.to_le_bytes());
        win64_copy_bytes_r11_r8_r9(&mut bytes);
    }
    bytes.extend_from_slice(&[0x48, 0x89, 0xca, 0xb8, 1, 0, 0, 0, 0xc3]); // mov rcx,rdx; mov 1,eax; ret
    let failure = bytes.len();
    for &offset in &rejected[..rejected_len] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_win64_park(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX=publication, RDX=reply_dst, R8=reply_type, R9=reply_size; R12=owner.
    let mut park = Vec::with_capacity(448);
    park.extend_from_slice(&[0x49, 0x89, 0xca, 0x4c, 0x89, 0xe1]); // mov rcx,r10; mov r12,rcx
    win64_expect_phase(&mut park, layout, Phase::Running);
    pointer_word(
        &mut park,
        R::X86R10,
        R::X86Rcx,
        layout.pending_publication,
        false,
    )?;
    pointer_word(
        &mut park,
        R::X86Rdx,
        R::X86Rcx,
        layout.reply_destination,
        false,
    )?;
    pointer_word(&mut park, R::X86R8, R::X86Rcx, layout.reply_type, false)?;
    pointer_word(&mut park, R::X86R9, R::X86Rcx, layout.reply_size, false)?;
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax, %eax
    pointer_word(&mut park, R::X86Rax, R::X86Rcx, layout.lease_payload, false)?;
    pointer_word(&mut park, R::X86Rax, R::X86Rcx, layout.lease_tag, false)?;
    pointer_word(
        &mut park,
        R::X86Rax,
        R::X86Rcx,
        layout.execution_stack_top,
        false,
    )?;
    win64_set_phase(&mut park, layout, Phase::Parked);
    encode_win64_context(&mut park, layout, layout.worker_context, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1, %eax
    encode_win64_context(&mut park, layout, layout.caller_context, true)?;
    park.push(0xc3);
    Ok(park)
}

fn encode_win64_resume(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX=owner, RDX=permit_anchor, R8=reply_ptr, R9=reply_size, R10=reply_type.
    let mut bytes = Vec::with_capacity(160);
    bytes.extend_from_slice(&[0x48, 0x85, 0xd2, 0x0f, 0x84]); // test %rdx,%rdx; jz mismatch
    let null = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    win64_compare_phase(&mut bytes, layout, Phase::Parked);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_phase = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x91]); // cmp %rdx, pending(%rcx)
    bytes.extend_from_slice(&layout.pending_publication.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x91]); // cmp %r10, reply_type(%rcx)
    bytes.extend_from_slice(&layout.reply_type.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x89]); // cmp %r9, reply_size(%rcx)
    bytes.extend_from_slice(&layout.reply_size.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_size = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x83, 0xb9]); // cmpq $0, lease_tag(%rcx)
    bytes.extend_from_slice(&layout.lease_tag.to_le_bytes());
    bytes.push(0);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_lease = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    win64_set_phase(&mut bytes, layout, Phase::Ready);
    pointer_word(
        &mut bytes,
        R::X86R11,
        R::X86Rcx,
        layout.reply_destination,
        true,
    )?;
    bytes.extend_from_slice(&[0x31, 0xc0]);
    pointer_word(
        &mut bytes,
        R::X86Rax,
        R::X86Rcx,
        layout.pending_publication,
        false,
    )?;
    pointer_word(
        &mut bytes,
        R::X86Rax,
        R::X86Rcx,
        layout.reply_destination,
        false,
    )?;
    // dst in R11, src in R8, count in R9:
    win64_copy_bytes_r11_r8_r9(&mut bytes);
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    for offset in [
        null,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_size,
        wrong_lease,
    ] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_win64_park_lease(
    layout: FixedControlLayout,
    lease_tag: u64,
) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX=publication, RDX=reply_dst, R8=payload_ptr, R9=reply_type, R10=reply_size; R12=owner.
    let mut park = Vec::with_capacity(448);
    park.extend_from_slice(&[0x49, 0x89, 0xcb, 0x4c, 0x89, 0xe1]); // mov rcx,r11; mov r12,rcx
    win64_expect_phase(&mut park, layout, Phase::Running);
    pointer_word(
        &mut park,
        R::X86R11,
        R::X86Rcx,
        layout.pending_publication,
        false,
    )?;
    pointer_word(
        &mut park,
        R::X86Rdx,
        R::X86Rcx,
        layout.reply_destination,
        false,
    )?;
    pointer_word(&mut park, R::X86R8, R::X86Rcx, layout.lease_payload, false)?;
    pointer_word(&mut park, R::X86R9, R::X86Rcx, layout.reply_type, false)?;
    pointer_word(&mut park, R::X86R10, R::X86Rcx, layout.reply_size, false)?;
    park.extend_from_slice(&[0x48, 0xb8]); // movabs $lease_tag, %rax
    park.extend_from_slice(&lease_tag.to_le_bytes());
    pointer_word(&mut park, R::X86Rax, R::X86Rcx, layout.lease_tag, false)?;
    park.extend_from_slice(&[0x31, 0xc0]); // xor %eax, %eax
    pointer_word(
        &mut park,
        R::X86Rax,
        R::X86Rcx,
        layout.execution_stack_top,
        false,
    )?;
    win64_set_phase(&mut park, layout, Phase::Parked);
    encode_win64_context(&mut park, layout, layout.worker_context, false)?;
    park.extend_from_slice(&[0xb8, 1, 0, 0, 0]); // mov $1, %eax (Parked)
    encode_win64_context(&mut park, layout, layout.caller_context, true)?;
    park.push(0xc3);
    Ok(park)
}

fn encode_win64_open_lease(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    // RCX=owner, RDX=permit_anchor, R8=reply_type, R9=lease_tag.
    let mut bytes = Vec::with_capacity(96);
    bytes.extend_from_slice(&[0x48, 0x85, 0xc9, 0x0f, 0x84]); // test rcx,rcx; jz
    let null_owner = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x85, 0xd2, 0x0f, 0x84]); // test rdx,rdx; jz
    let null_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    win64_compare_phase(&mut bytes, layout, Phase::Parked);
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_phase = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x48, 0x39, 0x91]); // cmp rdx, pending(%rcx)
    bytes.extend_from_slice(&layout.pending_publication.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_anchor = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x81]); // cmp r8, reply_type(%rcx)
    bytes.extend_from_slice(&layout.reply_type.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x89]); // cmp r9, lease_tag(%rcx)
    bytes.extend_from_slice(&layout.lease_tag.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_tag = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    win64_set_phase(&mut bytes, layout, Phase::Leased);
    bytes.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0xc3]);
    let failure = bytes.len();
    for offset in [
        null_owner,
        null_anchor,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_tag,
    ] {
        patch_forward(&mut bytes, offset, failure)?;
    }
    bytes.extend_from_slice(&[0x31, 0xc0, 0xc3]);
    Ok(bytes)
}

fn encode_win64_lease_get(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX = &lease.
    let mut bytes = Vec::with_capacity(32);
    bytes.extend_from_slice(&[0x48, 0x8b, 0x09]); // mov (%rcx), %rcx
    win64_expect_phase(&mut bytes, layout, Phase::Leased);
    pointer_word(&mut bytes, R::X86Rax, R::X86Rcx, layout.lease_payload, true)?;
    bytes.push(0xc3);
    Ok(bytes)
}

fn encode_win64_resume_lease(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    use MachineRegister as R;
    // RCX=owner, RDX=reply_ptr, R8=reply_size, R9=reply_type, R10=lease_tag.
    let mut bytes = Vec::with_capacity(160);
    win64_expect_phase(&mut bytes, layout, Phase::Leased);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x89]); // cmp r9, reply_type(%rcx)
    bytes.extend_from_slice(&layout.reply_type.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_type = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x81]); // cmp r8, reply_size(%rcx)
    bytes.extend_from_slice(&layout.reply_size.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_size = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    bytes.extend_from_slice(&[0x4c, 0x39, 0x91]); // cmp r10, lease_tag(%rcx)
    bytes.extend_from_slice(&layout.lease_tag.to_le_bytes());
    bytes.extend_from_slice(&[0x0f, 0x85]);
    let wrong_tag = bytes.len();
    bytes.extend_from_slice(&[0; 4]);
    win64_set_phase(&mut bytes, layout, Phase::Ready);
    pointer_word(
        &mut bytes,
        R::X86R11,
        R::X86Rcx,
        layout.reply_destination,
        true,
    )?;
    bytes.extend_from_slice(&[0x31, 0xc0]); // xor eax, eax
    for offset in [
        layout.pending_publication,
        layout.reply_destination,
        layout.lease_payload,
        layout.lease_tag,
        layout.execution_stack_top,
    ] {
        pointer_word(&mut bytes, R::X86Rax, R::X86Rcx, offset, false)?;
    }
    // Move count (R8) -> R9, src (RDX) -> R8, dst already in R11.
    bytes.extend_from_slice(&[0x4d, 0x89, 0xc1, 0x49, 0x89, 0xd0]); // mov r8,r9; mov rdx,r8
    win64_copy_bytes_r11_r8_r9(&mut bytes);
    bytes.push(0xc3);
    let trap = bytes.len();
    for offset in [wrong_type, wrong_size, wrong_tag] {
        patch_forward(&mut bytes, offset, trap)?;
    }
    bytes.extend_from_slice(&[0x0f, 0x0b]); // ud2
    Ok(bytes)
}

fn encode_split_step(transfer: &FixedTransfer) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    use MachineRegister as R;
    // SysV: RDI = owner, RSI = exec_base, RDX = exec_len.
    // Returns 0 = Returned, 1 = Parked, 2 = Rejected.
    let mut step = Vec::with_capacity(384);
    let mut rejected = [0usize; 5];
    let mut rejected_len = 0usize;
    let mut refuse = |bytes: &mut Vec<u8>, condition: u8| {
        bytes.extend_from_slice(&[0x0f, condition]);
        rejected[rejected_len] = bytes.len();
        rejected_len += 1;
        bytes.extend_from_slice(&[0; 4]);
    };
    if transfer.execution_stack_bytes != 0 {
        let align = transfer.execution_alignment.max(16);
        let exec_bytes = transfer.execution_stack_bytes;
        step.extend_from_slice(&[0x48, 0x85, 0xf6]); // test %rsi, %rsi
        refuse(&mut step, 0x84);
        step.extend_from_slice(&[0x48, 0x89, 0xf0, 0x48, 0x01, 0xd0]); // mov %rsi,%rax; add %rdx,%rax
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x81, 0xc6]); // add align-1, %rsi
        step.extend_from_slice(&(align - 1).to_le_bytes());
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x81, 0xe6]); // and -align, %rsi
        step.extend_from_slice(&align.wrapping_neg().to_le_bytes());
        step.extend_from_slice(&[0x48, 0x29, 0xf0]); // sub %rsi, %rax
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x3d]); // cmp exec_bytes, %rax
        step.extend_from_slice(&exec_bytes.to_le_bytes());
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x4c, 0x8d, 0x96]); // lea exec_bytes(%rsi), %r10
        step.extend_from_slice(&exec_bytes.to_le_bytes());
    } else {
        step.extend_from_slice(&[0x45, 0x31, 0xd2]); // xor %r10d, %r10d
    }
    expect_phase(&mut step, Phase::Ready);
    set_phase(&mut step, Phase::Running);
    context(&mut step, CALLER_CONTEXT, false)?;
    let worker_call;
    if !transfer.root_may_suspend {
        step.extend_from_slice(&[0x49, 0x89, 0xfc]); // mov %rdi, %r12
        step.extend_from_slice(&[0x4c, 0x89, 0xd4]); // mov %r10, %rsp
        step.push(0xe8);
        worker_call = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x4c, 0x89, 0xe7, 0x31, 0xc0]); // mov %r12,%rdi; xor %eax,%eax
        set_phase(&mut step, Phase::Finished);
        context(&mut step, CALLER_CONTEXT, true)?;
        step.push(0xc3);
    } else {
        pointer_word(&mut step, R::X86R10, R::X86Rdi, EXECUTION_STACK_TOP, false)?;
        step.extend_from_slice(&[0x48, 0x83, 0xbf]); // cmpq $0, WORKER_CONTEXT(%rdi)
        step.extend_from_slice(&WORKER_CONTEXT.to_le_bytes());
        step.extend_from_slice(&[0, 0x0f, 0x85]); // jne resume
        let resume_offset = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x49, 0x89, 0xfc]); // mov %rdi, %r12
        step.extend_from_slice(&[0x48, 0x8d, 0xa7]); // lea stack_top(%rdi), %rsp
        step.extend_from_slice(&transfer.stack_top.to_le_bytes());
        step.push(0xe8);
        worker_call = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x4c, 0x89, 0xe7, 0x31, 0xc0]); // mov %r12,%rdi; xor %eax,%eax
        pointer_word(&mut step, R::X86Rax, R::X86Rdi, EXECUTION_STACK_TOP, false)?;
        set_phase(&mut step, Phase::Finished);
        context(&mut step, CALLER_CONTEXT, true)?;
        step.push(0xc3);
        let resume_entry = step.len();
        patch_forward(&mut step, resume_offset, resume_entry)?;
        context(&mut step, WORKER_CONTEXT, true)?;
        step.push(0xc3);
    }
    let reject_entry = step.len();
    for &offset in &rejected[..rejected_len] {
        patch_forward(&mut step, offset, reject_entry)?;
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

fn encode_win64_split_step(
    layout: FixedControlLayout,
    transfer: &FixedTransfer,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    use MachineRegister as R;
    // Win64: RCX = owner, RDX = exec_base, R8 = exec_len.
    // Returns 0 = Returned, 1 = Parked, 2 = Rejected.
    let mut step = Vec::with_capacity(640);
    let mut rejected = [0usize; 5];
    let mut rejected_len = 0usize;
    let mut refuse = |bytes: &mut Vec<u8>, condition: u8| {
        bytes.extend_from_slice(&[0x0f, condition]);
        rejected[rejected_len] = bytes.len();
        rejected_len += 1;
        bytes.extend_from_slice(&[0; 4]);
    };
    if transfer.execution_stack_bytes != 0 {
        let align = transfer.execution_alignment.max(16);
        let exec_bytes = transfer.execution_stack_bytes;
        step.extend_from_slice(&[0x48, 0x85, 0xd2]); // test %rdx, %rdx
        refuse(&mut step, 0x84);
        step.extend_from_slice(&[0x48, 0x89, 0xd0, 0x4c, 0x01, 0xc0]); // mov %rdx,%rax; add %r8,%rax
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x81, 0xc2]); // add align-1, %rdx
        step.extend_from_slice(&(align - 1).to_le_bytes());
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x81, 0xe2]); // and -align, %rdx
        step.extend_from_slice(&align.wrapping_neg().to_le_bytes());
        step.extend_from_slice(&[0x48, 0x29, 0xd0]); // sub %rdx, %rax
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x48, 0x3d]); // cmp exec_bytes, %rax
        step.extend_from_slice(&exec_bytes.to_le_bytes());
        refuse(&mut step, 0x82);
        step.extend_from_slice(&[0x4c, 0x8d, 0x92]); // lea exec_bytes(%rdx), %r10
        step.extend_from_slice(&exec_bytes.to_le_bytes());
    } else {
        step.extend_from_slice(&[0x45, 0x31, 0xd2]); // xor %r10d, %r10d
    }
    win64_expect_phase(&mut step, layout, Phase::Ready);
    win64_set_phase(&mut step, layout, Phase::Running);
    encode_win64_context(&mut step, layout, layout.caller_context, false)?;
    let worker_call;
    if !transfer.root_may_suspend {
        step.extend_from_slice(&[0x49, 0x89, 0xcc]); // mov %rcx, %r12
        step.extend_from_slice(&[0x4c, 0x89, 0xd4]); // mov %r10, %rsp
        step.extend_from_slice(&[0x48, 0x83, 0xec, 32]); // sub $32, %rsp
        step.push(0xe8);
        worker_call = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x4c, 0x89, 0xe1, 0x31, 0xc0]); // mov %r12,%rcx; xor %eax,%eax
        win64_set_phase(&mut step, layout, Phase::Finished);
        encode_win64_context(&mut step, layout, layout.caller_context, true)?;
        step.push(0xc3);
    } else {
        pointer_word(
            &mut step,
            R::X86R10,
            R::X86Rcx,
            layout.execution_stack_top,
            false,
        )?;
        step.extend_from_slice(&[0x48, 0x83, 0xb9]); // cmpq $0, WORKER_CONTEXT(%rcx)
        step.extend_from_slice(&layout.worker_context.to_le_bytes());
        step.extend_from_slice(&[0, 0x0f, 0x85]); // jne resume
        let resume_offset = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x49, 0x89, 0xcc]); // mov %rcx, %r12
        step.extend_from_slice(&[0x48, 0x8d, 0xa1]); // lea stack_top(%rcx), %rsp
        step.extend_from_slice(&transfer.stack_top.to_le_bytes());
        step.extend_from_slice(&[0x48, 0x83, 0xec, 32]); // sub $32, %rsp
        step.push(0xe8);
        worker_call = step.len();
        step.extend_from_slice(&[0; 4]);
        step.extend_from_slice(&[0x4c, 0x89, 0xe1, 0x31, 0xc0]); // mov %r12,%rcx; xor %eax,%eax
        pointer_word(
            &mut step,
            R::X86Rax,
            R::X86Rcx,
            layout.execution_stack_top,
            false,
        )?;
        win64_set_phase(&mut step, layout, Phase::Finished);
        encode_win64_context(&mut step, layout, layout.caller_context, true)?;
        step.push(0xc3);
        let resume_entry = step.len();
        patch_forward(&mut step, resume_offset, resume_entry)?;
        encode_win64_context(&mut step, layout, layout.worker_context, true)?;
        step.push(0xc3);
    }
    let reject_entry = step.len();
    for &offset in &rejected[..rejected_len] {
        patch_forward(&mut step, offset, reject_entry)?;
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
        let src_off = 8 + shadow + offset;
        let dst_off = shadow + offset;
        bytes.extend_from_slice(&[0x4c, 0x8b, 0x94, 0x24]); // mov src_off(%rsp), %r10
        bytes.extend_from_slice(&src_off.to_le_bytes());
        bytes.extend_from_slice(&[0x4d, 0x89, 0x93]); // mov %r10, dst_off(%r11)
        bytes.extend_from_slice(&dst_off.to_le_bytes());
        offset += 8;
    }
    while offset < site.outgoing_copy_bytes {
        let src_off = 8 + shadow + offset;
        let dst_off = shadow + offset;
        bytes.extend_from_slice(&[0x44, 0x8a, 0x94, 0x24]); // movb src_off(%rsp), %r10b
        bytes.extend_from_slice(&src_off.to_le_bytes());
        bytes.extend_from_slice(&[0x45, 0x88, 0x93]); // movb %r10b, dst_off(%r11)
        bytes.extend_from_slice(&dst_off.to_le_bytes());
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
        code.extend_from_slice(&[0x85, 0xc0, 0x0f, 0x85]); // test eax,eax; jne nonzero
        let nonzero = code.len();
        code.extend_from_slice(&[0; 4]);
        emit(&mut code, &call.zero)?;
        code.push(0xe9);
        let finish_from_zero = code.len();
        code.extend_from_slice(&[0; 4]);
        let at = code.len();
        patch_forward(&mut code, nonzero, at)?;
        if let Some(rejected) = &call.rejected {
            code.extend_from_slice(&[0x83, 0xf8, 1, 0x0f, 0x85]); // cmp $1, %eax; jne rejected
            let rejected_jmp = code.len();
            code.extend_from_slice(&[0; 4]);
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
    let worker_call = match fixed.action {
        Action::Prepare { .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            code.extend(if win64 {
                encode_win64_prepare(
                    layout,
                    transfer.stack_top,
                    transfer.alignment,
                    transfer.argument_offset,
                    transfer.argument_bytes,
                )?
            } else {
                encode_prepare(
                    transfer.stack_top,
                    transfer.alignment,
                    transfer.argument_offset,
                    transfer.argument_bytes,
                )?
            });
            None
        }
        Action::Step { worker, .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            let (step_bytes, step_call) = encode_step_only(transfer, win64, layout)?;
            let mut field = helper.checked_add(step_call).ok_or(AdapterEncodingError)?;
            code.extend(step_bytes);
            if let Some(bridge) = &call.entry_bridge {
                let (bridge, callee) = super::adapters::encode_instructions(bridge.instructions())?;
                let at = code.len();
                patch_forward(&mut code, field, at)?;
                field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
                code.extend(bridge);
            }
            Some((field, worker))
        }
        Action::StepSplit { worker, .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            let (step_bytes, step_call) = if win64 {
                encode_win64_split_step(layout, transfer)?
            } else {
                encode_split_step(transfer)?
            };
            let mut field = helper.checked_add(step_call).ok_or(AdapterEncodingError)?;
            code.extend(step_bytes);
            if let Some(bridge) = &call.entry_bridge {
                let (bridge, callee) = super::adapters::encode_instructions(bridge.instructions())?;
                let at = code.len();
                patch_forward(&mut code, field, at)?;
                field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
                code.extend(bridge);
            }
            split_switch_stubs.reserve_exact(transfer.split_switches.len());
            for &site in &transfer.split_switches {
                split_switch_stubs.push(encode_x86_64_split_switch_stub(layout, win64, site)?);
            }
            Some((field, worker))
        }
        Action::Park { .. } => {
            code.extend(if win64 {
                encode_win64_park(layout)?
            } else {
                encode_park()?
            });
            None
        }
        Action::Resume { .. } => {
            code.extend(if win64 {
                encode_win64_resume(layout)?
            } else {
                encode_resume()?
            });
            None
        }
        Action::ParkLease {
            mode, payload_type, ..
        } => {
            let lease_tag = (u64::from(mode) << 32) | u64::from(payload_type.0);
            code.extend(if win64 {
                encode_win64_park_lease(layout, lease_tag)?
            } else {
                encode_park_lease(lease_tag)?
            });
            None
        }
        Action::OpenLease { .. } => {
            code.extend(if win64 {
                encode_win64_open_lease(layout)?
            } else {
                encode_open_lease()?
            });
            None
        }
        Action::LeaseGet { .. } => {
            code.extend(if win64 {
                encode_win64_lease_get(layout)?
            } else {
                encode_lease_get()?
            });
            None
        }
        Action::ResumeLease { .. } => {
            code.extend(if win64 {
                encode_win64_resume_lease(layout)?
            } else {
                encode_resume_lease()?
            });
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

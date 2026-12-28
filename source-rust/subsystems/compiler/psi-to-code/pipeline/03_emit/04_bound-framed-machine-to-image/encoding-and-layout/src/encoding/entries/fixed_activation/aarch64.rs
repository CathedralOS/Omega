// We emit AArch64 cooperative fixed-activation transfer routines (`macos_arm64`,
// `linux_arm64`, `windows_arm64`), keeping execution-owner custody in `x19` and
// never reading or writing platform register `x18` so Darwin/Windows TEB
// ownership remains intact.
use super::super::adapters::{AdapterEncodingError, encode_instructions, encode_operation};
#[cfg(all(test, target_arch = "aarch64"))]
use super::EncodedFixedTransfer;
use physical_recipes::fixed_activation::{
    AARCH64_SAVED_D_REGS, AARCH64_SAVED_GPRS, FixedActivationAction, FixedControlLayout,
    FixedTransfer, Phase, SplitSwitchSite,
};
use target::Architecture;

const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_CS: u32 = 0x2;
const COND_CC: u32 = 0x3;

fn emit(output_bytes: &mut Vec<u8>, instruction: u32) {
    output_bytes.extend_from_slice(&instruction.to_le_bytes());
}

fn mov_imm64(output_bytes: &mut Vec<u8>, rd: u8, immediate: u64) {
    let rd = u32::from(rd);
    let mut emitted = false;
    for hw in 0..4u32 {
        let chunk = ((immediate >> (hw * 16)) & 0xffff) as u32;
        if chunk != 0 || (hw == 3 && !emitted) {
            let opcode = if !emitted { 0xd280_0000 } else { 0xf280_0000 };
            emit(output_bytes, opcode | (hw << 21) | (chunk << 5) | rd);
            emitted = true;
        }
    }
}

fn mov_reg(output_bytes: &mut Vec<u8>, rd: u8, rm: u8) {
    emit(
        output_bytes,
        0xaa00_03e0 | (u32::from(rm) << 16) | u32::from(rd),
    );
}

fn mov_from_sp(output_bytes: &mut Vec<u8>, rd: u8) {
    emit(output_bytes, 0x9100_03e0 | u32::from(rd));
}

fn mov_to_sp(output_bytes: &mut Vec<u8>, rn: u8) {
    emit(output_bytes, 0x9100_001f | (u32::from(rn) << 5));
}

fn add_reg(output_bytes: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        output_bytes,
        0x8b00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn adds_reg(output_bytes: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        output_bytes,
        0xab00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn subs_reg(output_bytes: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        output_bytes,
        0xeb00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn and_reg(output_bytes: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        output_bytes,
        0x8a00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn cmp_reg(output_bytes: &mut Vec<u8>, rn: u8, rm: u8) {
    emit(
        output_bytes,
        0xeb00_001f | (u32::from(rm) << 16) | (u32::from(rn) << 5),
    );
}

fn cmp_imm12(output_bytes: &mut Vec<u8>, rn: u8, imm12: u32) {
    emit(
        output_bytes,
        0xf100_001f | ((imm12 & 0xfff) << 10) | (u32::from(rn) << 5),
    );
}

fn subs_imm1(output_bytes: &mut Vec<u8>, rd: u8, rn: u8) {
    emit(
        output_bytes,
        0xf100_0400 | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn ldr_u64(
    output_bytes: &mut Vec<u8>,
    rt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0xf940_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn str_u64(
    output_bytes: &mut Vec<u8>,
    rt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0xf900_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn ldrb_u8(
    output_bytes: &mut Vec<u8>,
    rt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if offset >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0x3940_0000 | (offset << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn strb_u8(
    output_bytes: &mut Vec<u8>,
    rt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if offset >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0x3900_0000 | (offset << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn ldr_d(
    output_bytes: &mut Vec<u8>,
    dt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0xfd40_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(dt),
    );
    Ok(())
}

fn str_d(
    output_bytes: &mut Vec<u8>,
    dt: u8,
    rn: u8,
    offset: u32,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        output_bytes,
        0xfd00_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(dt),
    );
    Ok(())
}

fn ldrb_post1(output_bytes: &mut Vec<u8>, rt: u8, rn: u8) {
    emit(
        output_bytes,
        0x3840_1400 | (u32::from(rn) << 5) | u32::from(rt),
    );
}

fn strb_post1(output_bytes: &mut Vec<u8>, rt: u8, rn: u8) {
    emit(
        output_bytes,
        0x3800_1400 | (u32::from(rn) << 5) | u32::from(rt),
    );
}

fn patch_branch26(
    code: &mut [u8],
    offset: usize,
    destination: usize,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(4) || !destination.is_multiple_of(4) {
        return Err(AdapterEncodingError);
    }
    let delta = i64::try_from(destination)
        .map_err(|_| AdapterEncodingError)?
        .checked_sub(i64::try_from(offset).map_err(|_| AdapterEncodingError)?)
        .ok_or(AdapterEncodingError)?;
    let words = delta / 4;
    if !(-(1 << 25)..(1 << 25)).contains(&words) {
        return Err(AdapterEncodingError);
    }
    let base = u32::from_le_bytes(
        code[offset..offset + 4]
            .try_into()
            .map_err(|_| AdapterEncodingError)?,
    );
    let patched = (base & !0x03ff_ffff) | ((words as u32) & 0x03ff_ffff);
    code[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
    Ok(())
}

fn patch_branch19(
    code: &mut [u8],
    offset: usize,
    destination: usize,
) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(4) || !destination.is_multiple_of(4) {
        return Err(AdapterEncodingError);
    }
    let delta = i64::try_from(destination)
        .map_err(|_| AdapterEncodingError)?
        .checked_sub(i64::try_from(offset).map_err(|_| AdapterEncodingError)?)
        .ok_or(AdapterEncodingError)?;
    let words = delta / 4;
    if !(-(1 << 18)..(1 << 18)).contains(&words) {
        return Err(AdapterEncodingError);
    }
    let base = u32::from_le_bytes(
        code[offset..offset + 4]
            .try_into()
            .map_err(|_| AdapterEncodingError)?,
    );
    let patched = (base & !(0x7_ffff << 5)) | (((words as u32) & 0x7_ffff) << 5);
    code[offset..offset + 4].copy_from_slice(&patched.to_le_bytes());
    Ok(())
}

fn set_phase(
    output_bytes: &mut Vec<u8>,
    owner_register: u8,
    layout: FixedControlLayout,
    phase: Phase,
) -> Result<(), AdapterEncodingError> {
    mov_imm64(output_bytes, 9, u64::from(phase as u8));
    strb_u8(output_bytes, 9, owner_register, layout.phase)
}

fn expect_phase(
    output_bytes: &mut Vec<u8>,
    owner_register: u8,
    layout: FixedControlLayout,
    phase: Phase,
) -> Result<(), AdapterEncodingError> {
    ldrb_u8(output_bytes, 9, owner_register, layout.phase)?;
    cmp_imm12(output_bytes, 9, u32::from(phase as u8));
    emit(output_bytes, 0x5400_0040 | COND_EQ); // b.eq +2 instructions (skip brk)
    emit(output_bytes, 0xd420_0000); // brk #0
    Ok(())
}

/// Save or restore SP, x19..=x30, d8..=d15, and FPCR at `[owner_reg + offset]`.
/// Uses `x9` as scratch; never touches `x18` or `owner_reg` (`x0`).
fn context(
    output_bytes: &mut Vec<u8>,
    owner_register: u8,
    layout: FixedControlLayout,
    offset: u32,
    load: bool,
) -> Result<(), AdapterEncodingError> {
    if load {
        ldr_u64(output_bytes, 9, owner_register, offset)?;
        mov_to_sp(output_bytes, 9);
    } else {
        mov_from_sp(output_bytes, 9);
        str_u64(output_bytes, 9, owner_register, offset)?;
    }
    for (index, &reg) in AARCH64_SAVED_GPRS.iter().enumerate() {
        let slot = offset + 8 * (1 + index as u32);
        if load {
            ldr_u64(output_bytes, reg, owner_register, slot)?;
        } else {
            str_u64(output_bytes, reg, owner_register, slot)?;
        }
    }
    for (index, &dreg) in AARCH64_SAVED_D_REGS.iter().enumerate() {
        let slot = offset + layout.vector_offset + 8 * index as u32;
        if load {
            ldr_d(output_bytes, dreg, owner_register, slot)?;
        } else {
            str_d(output_bytes, dreg, owner_register, slot)?;
        }
    }
    let fpcr_slot = offset + layout.fp_control_offset;
    if load {
        ldr_u64(output_bytes, 9, owner_register, fpcr_slot)?;
        emit(output_bytes, 0xd51b_4409); // msr fpcr, x9
    } else {
        emit(output_bytes, 0xd53b_4409); // mrs x9, fpcr
        str_u64(output_bytes, 9, owner_register, fpcr_slot)?;
    }
    Ok(())
}

fn encode_step_only(
    layout: FixedControlLayout,
    transfer: &FixedTransfer,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let (mut step, mut worker_call) = encode_step_core(layout, transfer.stack_top)?;
    let (adapter, adapter_call) = encode_instructions(&transfer.job)?;
    let adapter_offset = step.len();
    patch_branch26(&mut step, worker_call, adapter_offset)?;
    worker_call = adapter_offset
        .checked_add(adapter_call)
        .ok_or(AdapterEncodingError)?;
    step.extend_from_slice(&adapter);
    Ok((step, worker_call))
}

fn encode_step_core(
    layout: FixedControlLayout,
    stack_top: u32,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    let mut step = Vec::with_capacity(448);
    // x0 = exclusively owned activation header.
    expect_phase(&mut step, 0, layout, Phase::Ready)?;
    set_phase(&mut step, 0, layout, Phase::Running)?;
    context(&mut step, 0, layout, layout.caller_context, false)?;
    ldr_u64(&mut step, 9, 0, layout.worker_context)?;
    let resume_branch = step.len();
    emit(&mut step, 0xb500_0009); // cbnz x9, resume
    // Fresh start on worker stack:
    mov_reg(&mut step, 19, 0); // x19 = execution owner
    mov_imm64(&mut step, 9, u64::from(stack_top));
    add_reg(&mut step, 9, 0, 9);
    mov_to_sp(&mut step, 9);
    // x0 is still the owner pointer expected by the InlineJob adapter.
    let worker_call = step.len();
    emit(&mut step, 0x9400_0000); // bl adapter (patched)
    // Worker returned normally: restore caller and return 0 (Returned).
    mov_reg(&mut step, 0, 19);
    set_phase(&mut step, 0, layout, Phase::Finished)?;
    context(&mut step, 0, layout, layout.caller_context, true)?;
    mov_imm64(&mut step, 0, 0);
    emit(&mut step, 0xd65f_03c0); // ret
    // Resume suspended worker:
    let resume_entry = step.len();
    patch_branch19(&mut step, resume_branch, resume_entry)?;
    context(&mut step, 0, layout, layout.worker_context, true)?;
    emit(&mut step, 0xd65f_03c0); // ret (returns into suspended Park call)
    Ok((step, worker_call))
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(super) fn encode_stack(
    layout: FixedControlLayout,
    stack_top: u32,
) -> Result<EncodedFixedTransfer, AdapterEncodingError> {
    let (step, worker_call) = encode_step_core(layout, stack_top)?;
    Ok(EncodedFixedTransfer {
        step,
        worker_call,
        park: encode_park(layout)?,
        resume: encode_resume(layout)?,
    })
}

pub(super) fn encode_prepare(
    layout: FixedControlLayout,
    stack_top: u32,
    alignment: u32,
    argument_offset: u32,
    argument_bytes: u32,
) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = base, x1 = length, x2 = job_ptr.
    // Ready: returns x0 = 1, x2 = aligned owner. Rejected: returns x0 = 0.
    let mut out = Vec::with_capacity(200);
    let rej_null = out.len();
    emit(&mut out, 0xb400_0000); // cbz x0, rejected
    mov_reg(&mut out, 9, 0); // x9 = original base
    adds_reg(&mut out, 10, 0, 1); // x10 = base + length
    let rej_end = out.len();
    emit(&mut out, 0x5400_0000 | COND_CS); // b.cs rejected
    mov_imm64(&mut out, 11, u64::from(alignment - 1));
    adds_reg(&mut out, 0, 0, 11);
    let rej_align = out.len();
    emit(&mut out, 0x5400_0000 | COND_CS); // b.cs rejected
    mov_imm64(&mut out, 11, (alignment as u64).wrapping_neg());
    and_reg(&mut out, 0, 0, 11); // x0 = aligned owner
    subs_reg(&mut out, 10, 10, 0); // x10 = end - aligned
    let rej_rem = out.len();
    emit(&mut out, 0x5400_0000 | COND_CC); // b.cc rejected
    mov_imm64(&mut out, 11, u64::from(stack_top));
    cmp_reg(&mut out, 10, 11);
    let rej_top = out.len();
    emit(&mut out, 0x5400_0000 | COND_CC); // b.cc rejected

    str_u64(&mut out, 9, 0, layout.backing_base)?;
    str_u64(&mut out, 1, 0, layout.backing_length)?;
    set_phase(&mut out, 0, layout, Phase::Ready)?;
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
        str_u64(&mut out, 31, 0, offset)?; // xzr
    }
    if argument_bytes != 0 {
        mov_imm64(&mut out, 11, u64::from(argument_offset));
        add_reg(&mut out, 12, 0, 11); // x12 = dst
        mov_reg(&mut out, 13, 2); // x13 = src
        mov_imm64(&mut out, 14, u64::from(argument_bytes)); // x14 = count
        let copy_loop = out.len();
        ldrb_post1(&mut out, 15, 13);
        strb_post1(&mut out, 15, 12);
        subs_imm1(&mut out, 14, 14);
        let back = out.len();
        emit(&mut out, 0x5400_0000 | COND_NE);
        patch_branch19(&mut out, back, copy_loop)?;
    }
    mov_reg(&mut out, 2, 0); // x2 = owner
    mov_imm64(&mut out, 0, 1); // x0 = 1 (Ready)
    emit(&mut out, 0xd65f_03c0); // ret

    let failure = out.len();
    for site in [rej_null, rej_end, rej_align, rej_rem, rej_top] {
        patch_branch19(&mut out, site, failure)?;
    }
    mov_imm64(&mut out, 0, 0); // x0 = 0 (Rejected)
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_park(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = publication, x1 = reply_dst, x2 = reply_type, x3 = reply_size; x19 = owner.
    let mut out = Vec::with_capacity(320);
    mov_reg(&mut out, 10, 0); // x10 = publication
    mov_reg(&mut out, 0, 19); // x0 = owner
    expect_phase(&mut out, 0, layout, Phase::Running)?;
    str_u64(&mut out, 10, 0, layout.pending_publication)?;
    str_u64(&mut out, 1, 0, layout.reply_destination)?;
    str_u64(&mut out, 2, 0, layout.reply_type)?;
    str_u64(&mut out, 3, 0, layout.reply_size)?;
    str_u64(&mut out, 31, 0, layout.lease_payload)?;
    str_u64(&mut out, 31, 0, layout.lease_tag)?;
    str_u64(&mut out, 31, 0, layout.execution_stack_top)?;
    set_phase(&mut out, 0, layout, Phase::Parked)?;
    context(&mut out, 0, layout, layout.worker_context, false)?;
    context(&mut out, 0, layout, layout.caller_context, true)?;
    mov_imm64(&mut out, 0, 1); // x0 = 1 (Parked)
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_resume(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = owner, x1 = permit_anchor, x2 = reply_ptr, x3 = reply_size, x4 = reply_type.
    let mut out = Vec::with_capacity(144);
    let null_anchor = out.len();
    emit(&mut out, 0xb400_0001); // cbz x1, mismatch
    ldrb_u8(&mut out, 9, 0, layout.phase)?;
    cmp_imm12(&mut out, 9, u32::from(Phase::Parked as u8));
    let wrong_phase = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.pending_publication)?;
    cmp_reg(&mut out, 9, 1);
    let wrong_anchor = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 4);
    let wrong_type = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_size)?;
    cmp_reg(&mut out, 9, 3);
    let wrong_size = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    let wrong_lease = out.len();
    emit(&mut out, 0xb500_0009); // cbnz x9, mismatch

    set_phase(&mut out, 0, layout, Phase::Ready)?;
    ldr_u64(&mut out, 12, 0, layout.reply_destination)?;
    str_u64(&mut out, 31, 0, layout.pending_publication)?;
    str_u64(&mut out, 31, 0, layout.reply_destination)?;
    let skip_copy = out.len();
    emit(&mut out, 0xb400_0003); // cbz x3, done_copy
    let copy_loop = out.len();
    ldrb_post1(&mut out, 11, 2);
    strb_post1(&mut out, 11, 12);
    subs_imm1(&mut out, 3, 3);
    let back = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    patch_branch19(&mut out, back, copy_loop)?;
    let done_copy = out.len();
    patch_branch19(&mut out, skip_copy, done_copy)?;
    mov_imm64(&mut out, 0, 1);
    emit(&mut out, 0xd65f_03c0); // ret

    let failure = out.len();
    for site in [
        null_anchor,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_size,
        wrong_lease,
    ] {
        patch_branch19(&mut out, site, failure)?;
    }
    mov_imm64(&mut out, 0, 0);
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_park_lease(
    layout: FixedControlLayout,
    lease_tag: u64,
) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = publication, x1 = reply_dst, x2 = payload_ptr, x3 = reply_type, x4 = reply_size; x19 = owner.
    let mut out = Vec::with_capacity(320);
    mov_reg(&mut out, 10, 0); // x10 = publication
    mov_reg(&mut out, 0, 19); // x0 = owner
    expect_phase(&mut out, 0, layout, Phase::Running)?;
    str_u64(&mut out, 10, 0, layout.pending_publication)?;
    str_u64(&mut out, 1, 0, layout.reply_destination)?;
    str_u64(&mut out, 2, 0, layout.lease_payload)?;
    str_u64(&mut out, 3, 0, layout.reply_type)?;
    str_u64(&mut out, 4, 0, layout.reply_size)?;
    mov_imm64(&mut out, 11, lease_tag);
    str_u64(&mut out, 11, 0, layout.lease_tag)?;
    str_u64(&mut out, 31, 0, layout.execution_stack_top)?;
    set_phase(&mut out, 0, layout, Phase::Parked)?;
    context(&mut out, 0, layout, layout.worker_context, false)?;
    context(&mut out, 0, layout, layout.caller_context, true)?;
    mov_imm64(&mut out, 0, 1); // x0 = 1 (Parked)
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_open_lease(
    layout: FixedControlLayout,
) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = owner, x1 = permit_anchor, x2 = reply_type, x3 = lease_tag.
    let mut out = Vec::with_capacity(96);
    let null_owner = out.len();
    emit(&mut out, 0xb400_0000); // cbz x0, mismatch
    let null_anchor = out.len();
    emit(&mut out, 0xb400_0001); // cbz x1, mismatch
    ldrb_u8(&mut out, 9, 0, layout.phase)?;
    cmp_imm12(&mut out, 9, u32::from(Phase::Parked as u8));
    let wrong_phase = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.pending_publication)?;
    cmp_reg(&mut out, 9, 1);
    let wrong_anchor = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 2);
    let wrong_type = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    cmp_reg(&mut out, 9, 3);
    let wrong_tag = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);

    set_phase(&mut out, 0, layout, Phase::Leased)?;
    mov_imm64(&mut out, 0, 1);
    emit(&mut out, 0xd65f_03c0); // ret

    let failure = out.len();
    for site in [
        null_owner,
        null_anchor,
        wrong_phase,
        wrong_anchor,
        wrong_type,
        wrong_tag,
    ] {
        patch_branch19(&mut out, site, failure)?;
    }
    mov_imm64(&mut out, 0, 0);
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_lease_get(
    layout: FixedControlLayout,
) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = &lease (pointer to 8-byte SuspensionLease handle).
    let mut out = Vec::with_capacity(32);
    ldr_u64(&mut out, 0, 0, 0)?; // x0 = ctrl
    expect_phase(&mut out, 0, layout, Phase::Leased)?;
    ldr_u64(&mut out, 0, 0, layout.lease_payload)?;
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_resume_lease(
    layout: FixedControlLayout,
) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = owner, x1 = reply_ptr, x2 = reply_size, x3 = reply_type, x4 = lease_tag.
    let mut out = Vec::with_capacity(144);
    expect_phase(&mut out, 0, layout, Phase::Leased)?;
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 3);
    let wrong_type = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_size)?;
    cmp_reg(&mut out, 9, 2);
    let wrong_size = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    cmp_reg(&mut out, 9, 4);
    let wrong_tag = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);

    set_phase(&mut out, 0, layout, Phase::Ready)?;
    ldr_u64(&mut out, 12, 0, layout.reply_destination)?;
    for offset in [
        layout.pending_publication,
        layout.reply_destination,
        layout.lease_payload,
        layout.lease_tag,
        layout.execution_stack_top,
    ] {
        str_u64(&mut out, 31, 0, offset)?; // xzr
    }
    let skip_copy = out.len();
    emit(&mut out, 0xb400_0002); // cbz x2, done_copy
    let copy_loop = out.len();
    ldrb_post1(&mut out, 11, 1);
    strb_post1(&mut out, 11, 12);
    subs_imm1(&mut out, 2, 2);
    let back = out.len();
    emit(&mut out, 0x5400_0000 | COND_NE);
    patch_branch19(&mut out, back, copy_loop)?;
    let done_copy = out.len();
    patch_branch19(&mut out, skip_copy, done_copy)?;
    emit(&mut out, 0xd65f_03c0); // ret

    let trap = out.len();
    for site in [wrong_type, wrong_size, wrong_tag] {
        patch_branch19(&mut out, site, trap)?;
    }
    emit(&mut out, 0xd420_0000); // brk #0
    Ok(out)
}

fn encode_split_step(
    layout: FixedControlLayout,
    transfer: &FixedTransfer,
) -> Result<(Vec<u8>, usize), AdapterEncodingError> {
    // x0 = owner, x1 = exec_base, x2 = exec_len.
    // Returns x0 = 0 (Returned), 1 (Parked), 2 (Rejected).
    let mut step = Vec::with_capacity(512);
    let mut rejected = [0usize; 5];
    let mut rejected_len = 0usize;
    if transfer.execution_stack_bytes != 0 {
        let align = u64::from(transfer.execution_alignment.max(16));
        let exec_bytes = u64::from(transfer.execution_stack_bytes);
        rejected[rejected_len] = step.len();
        rejected_len += 1;
        emit(&mut step, 0xb400_0001); // cbz x1, reject
        adds_reg(&mut step, 10, 1, 2); // x10 = exec_base + exec_len
        rejected[rejected_len] = step.len();
        rejected_len += 1;
        emit(&mut step, 0x5400_0000 | COND_CS); // b.cs reject
        mov_imm64(&mut step, 11, align - 1);
        adds_reg(&mut step, 1, 1, 11);
        rejected[rejected_len] = step.len();
        rejected_len += 1;
        emit(&mut step, 0x5400_0000 | COND_CS);
        mov_imm64(&mut step, 11, align.wrapping_neg());
        and_reg(&mut step, 1, 1, 11); // x1 = aligned exec_base
        subs_reg(&mut step, 10, 10, 1); // x10 = remaining
        rejected[rejected_len] = step.len();
        rejected_len += 1;
        emit(&mut step, 0x5400_0000 | COND_CC);
        mov_imm64(&mut step, 11, exec_bytes);
        cmp_reg(&mut step, 10, 11);
        rejected[rejected_len] = step.len();
        rejected_len += 1;
        emit(&mut step, 0x5400_0000 | COND_CC);
        add_reg(&mut step, 10, 1, 11); // x10 = exec_top
    } else {
        mov_imm64(&mut step, 10, 0);
    }
    expect_phase(&mut step, 0, layout, Phase::Ready)?;
    set_phase(&mut step, 0, layout, Phase::Running)?;
    context(&mut step, 0, layout, layout.caller_context, false)?;
    let worker_call;
    if !transfer.root_may_suspend {
        mov_reg(&mut step, 19, 0);
        mov_to_sp(&mut step, 10);
        worker_call = step.len();
        emit(&mut step, 0x9400_0000); // bl adapter
        mov_reg(&mut step, 0, 19);
        set_phase(&mut step, 0, layout, Phase::Finished)?;
        context(&mut step, 0, layout, layout.caller_context, true)?;
        mov_imm64(&mut step, 0, 0);
        emit(&mut step, 0xd65f_03c0); // ret
    } else {
        str_u64(&mut step, 10, 0, layout.execution_stack_top)?;
        ldr_u64(&mut step, 9, 0, layout.worker_context)?;
        let resume_branch = step.len();
        emit(&mut step, 0xb500_0009); // cbnz x9, resume
        mov_reg(&mut step, 19, 0);
        mov_imm64(&mut step, 9, u64::from(transfer.stack_top));
        add_reg(&mut step, 9, 0, 9);
        mov_to_sp(&mut step, 9);
        worker_call = step.len();
        emit(&mut step, 0x9400_0000); // bl adapter
        mov_reg(&mut step, 0, 19);
        str_u64(&mut step, 31, 0, layout.execution_stack_top)?;
        set_phase(&mut step, 0, layout, Phase::Finished)?;
        context(&mut step, 0, layout, layout.caller_context, true)?;
        mov_imm64(&mut step, 0, 0);
        emit(&mut step, 0xd65f_03c0); // ret
        let resume_entry = step.len();
        patch_branch19(&mut step, resume_branch, resume_entry)?;
        context(&mut step, 0, layout, layout.worker_context, true)?;
        emit(&mut step, 0xd65f_03c0); // ret
    }
    let reject_entry = step.len();
    for &site in &rejected[..rejected_len] {
        patch_branch19(&mut step, site, reject_entry)?;
    }
    mov_imm64(&mut step, 0, 2); // x0 = 2 (Rejected)
    emit(&mut step, 0xd65f_03c0); // ret
    let (adapter, adapter_call) = encode_instructions(&transfer.job)?;
    let adapter_offset = step.len();
    patch_branch26(&mut step, worker_call, adapter_offset)?;
    let final_call = adapter_offset
        .checked_add(adapter_call)
        .ok_or(AdapterEncodingError)?;
    step.extend_from_slice(&adapter);
    Ok((step, final_call))
}

fn encode_aarch64_split_switch_stub(
    layout: FixedControlLayout,
    site: SplitSwitchSite,
) -> Result<machine_code::fixed_activation::EncodedSplitSwitchStub, AdapterEncodingError> {
    let mut out = Vec::with_capacity(64 + (site.outgoing_copy_bytes as usize) * 2);
    ldr_u64(&mut out, 9, 19, layout.execution_stack_top)?;
    let switched_branch = out.len();
    emit(&mut out, 0xb500_0009); // cbnz x9, switched
    let direct_jump = out.len();
    emit(&mut out, 0x1400_0000); // b callee (patched)
    let switched_entry = out.len();
    patch_branch19(&mut out, switched_branch, switched_entry)?;
    let frame = site
        .outgoing_copy_bytes
        .checked_add(16)
        .and_then(|size| size.checked_next_multiple_of(16))
        .ok_or(AdapterEncodingError)?;
    let saved_sp_off = frame - 16;
    let saved_lr_off = frame - 8;
    mov_imm64(&mut out, 10, u64::from(frame));
    subs_reg(&mut out, 9, 9, 10); // x9 = exec_top - frame
    mov_from_sp(&mut out, 10); // x10 = old_sp
    str_u64(&mut out, 10, 9, saved_sp_off)?;
    str_u64(&mut out, 30, 9, saved_lr_off)?;
    let mut offset = 0u32;
    while offset + 8 <= site.outgoing_copy_bytes {
        ldr_u64(&mut out, 11, 10, offset)?;
        str_u64(&mut out, 11, 9, offset)?;
        offset += 8;
    }
    while offset < site.outgoing_copy_bytes {
        ldrb_u8(&mut out, 11, 10, offset)?;
        strb_u8(&mut out, 11, 9, offset)?;
        offset += 1;
    }
    mov_to_sp(&mut out, 9);
    let switched_call = out.len();
    emit(&mut out, 0x9400_0000); // bl callee (patched)
    mov_from_sp(&mut out, 9);
    ldr_u64(&mut out, 10, 9, saved_sp_off)?;
    ldr_u64(&mut out, 30, 9, saved_lr_off)?;
    mov_to_sp(&mut out, 10);
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(machine_code::fixed_activation::EncodedSplitSwitchStub {
        caller: site.caller,
        callee: site.callee,
        bytes: out,
        direct_jump,
        switched_call,
    })
}

pub(super) fn encode_call<Origin>(
    plan: &bound_framed_machine::entries::BoundFixedActivationCall<Origin>,
) -> Result<encoded_body::entries::IssuedFixedActivationCall, AdapterEncodingError> {
    let call = plan.parts().call();
    let fixed = call
        .binding
        .fixed_activation()
        .ok_or(AdapterEncodingError)?;
    let layout = FixedControlLayout::for_target(call.target);
    let model = isa_aarch64::validated_aarch64_physical_register_model();
    let emit_seq =
        |code: &mut Vec<u8>, seq: &post_allocation_machine::adapters::AdapterInstructions| {
            for operation in &seq.operations {
                encode_operation(Architecture::Aarch64, model, operation, code)?;
            }
            Ok::<_, AdapterEncodingError>(())
        };
    let mut code = Vec::new();
    emit_seq(&mut code, &call.before)?;
    let helper_call = code.len();
    emit(&mut code, 0x9400_0000); // bl helper
    if let Some(success) = &call.nonzero {
        let nonzero = code.len();
        emit(&mut code, 0x3500_0000); // cbnz w0, nonzero
        emit_seq(&mut code, &call.zero)?;
        let finish_jmp = code.len();
        emit(&mut code, 0x1400_0000); // b finish
        let at = code.len();
        patch_branch19(&mut code, nonzero, at)?;
        if let Some(rejected) = &call.rejected {
            cmp_imm12(&mut code, 0, 1);
            let rejected_branch = code.len();
            emit(&mut code, 0x5400_0000 | COND_NE); // b.ne rejected
            emit_seq(&mut code, success)?;
            let finish_from_nonzero = code.len();
            emit(&mut code, 0x1400_0000); // b finish
            let at = code.len();
            patch_branch19(&mut code, rejected_branch, at)?;
            emit_seq(&mut code, rejected)?;
            let at = code.len();
            patch_branch26(&mut code, finish_from_nonzero, at)?;
        } else {
            emit_seq(&mut code, success)?;
        }
        let at = code.len();
        patch_branch26(&mut code, finish_jmp, at)?;
    } else {
        emit_seq(&mut code, &call.zero)?;
    }
    emit_seq(&mut code, &call.finish)?;
    let helper = code.len();
    patch_branch26(&mut code, helper_call, helper)?;
    let mut split_switch_stubs = Vec::new();
    let worker_call = match fixed.action {
        FixedActivationAction::Prepare { .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            code.extend(encode_prepare(
                layout,
                transfer.stack_top,
                transfer.alignment,
                transfer.argument_offset,
                transfer.argument_bytes,
            )?);
            None
        }
        FixedActivationAction::Step { worker, .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            let (step_bytes, step_call) = encode_step_only(layout, transfer)?;
            let mut field = helper.checked_add(step_call).ok_or(AdapterEncodingError)?;
            code.extend(step_bytes);
            if let Some(bridge) = &call.entry_bridge {
                let (bridge_bytes, callee) = encode_instructions(bridge.instructions())?;
                let at = code.len();
                patch_branch26(&mut code, field, at)?;
                field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
                code.extend(bridge_bytes);
            }
            Some((field, worker))
        }
        FixedActivationAction::StepSplit { worker, .. } => {
            let transfer = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            let (step_bytes, step_call) = encode_split_step(layout, transfer)?;
            let mut field = helper.checked_add(step_call).ok_or(AdapterEncodingError)?;
            code.extend(step_bytes);
            if let Some(bridge) = &call.entry_bridge {
                let (bridge_bytes, callee) = encode_instructions(bridge.instructions())?;
                let at = code.len();
                patch_branch26(&mut code, field, at)?;
                field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
                code.extend(bridge_bytes);
            }
            split_switch_stubs.reserve_exact(transfer.split_switches.len());
            for &site in &transfer.split_switches {
                split_switch_stubs.push(encode_aarch64_split_switch_stub(layout, site)?);
            }
            Some((field, worker))
        }
        FixedActivationAction::Park { .. } => {
            code.extend(encode_park(layout)?);
            None
        }
        FixedActivationAction::Resume { .. } => {
            code.extend(encode_resume(layout)?);
            None
        }
        FixedActivationAction::ParkLease {
            mode, payload_type, ..
        } => {
            let lease_tag = (u64::from(mode) << 32) | u64::from(payload_type.0);
            code.extend(encode_park_lease(layout, lease_tag)?);
            None
        }
        FixedActivationAction::OpenLease { .. } => {
            code.extend(encode_open_lease(layout)?);
            None
        }
        FixedActivationAction::LeaseGet { .. } => {
            code.extend(encode_lease_get(layout)?);
            None
        }
        FixedActivationAction::ResumeLease { .. } => {
            code.extend(encode_resume_lease(layout)?);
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

#[cfg(all(test, target_arch = "aarch64"))]
mod tests {
    use super::*;
    use std::{fmt::Write, process::Command};

    #[test]
    fn aarch64_two_parked_workers_resume_their_own_calls_and_preserve_fpcr() {
        const TOP: u32 = 65_536;
        const JOB_OFFSET: u32 = 512;
        let target = if cfg!(target_os = "macos") {
            target::NativeTarget::macos_arm64()
        } else {
            target::NativeTarget::linux_arm64()
        };
        let layout = FixedControlLayout::for_target(target);
        assert!(layout.control_bytes <= JOB_OFFSET);
        let code = encode_stack(layout, TOP).unwrap();
        let prepare = encode_prepare(layout, TOP, 16, JOB_OFFSET, 4).unwrap();
        let sym = |name: &str| {
            if cfg!(target_os = "macos") {
                format!("_{name}")
            } else {
                name.to_string()
            }
        };
        let mut assembly = format!(".text\n.p2align 2\n.globl {s}\n{s}:\n", s = sym("step"));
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
        bytes(&mut assembly, &code.step[..code.worker_call]);
        writeln!(assembly, "bl {}", sym("run_worker")).unwrap();
        bytes(&mut assembly, &code.step[code.worker_call + 4..]);
        writeln!(assembly, ".p2align 2\n.globl {s}\n{s}:", s = sym("prepare")).unwrap();
        bytes(&mut assembly, &prepare);
        writeln!(assembly, ".p2align 2\n.globl {s}\n{s}:", s = sym("answer")).unwrap();
        bytes(&mut assembly, &code.resume);
        writeln!(
            assembly,
            ".p2align 2\n.globl {pwo}\n{pwo}:\n\
             stp x19, x30, [sp, #-16]!\n\
             mov x19, x0\n\
             mov x0, x1\n\
             mov x1, x2\n\
             mov x2, #42\n\
             mov x3, #4\n\
             bl Lpark\n\
             ldp x19, x30, [sp], #16\n\
             ret\n\
             .p2align 2\nLpark:",
            pwo = sym("park_with_owner")
        )
        .unwrap();
        bytes(&mut assembly, &code.park);
        let work = std::env::temp_dir().join(format!(
            "omega-aarch64-fixed-workers-{}",
            std::process::id()
        ));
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
            .arg(format!("-DJOB_OFFSET={JOB_OFFSET}"))
            .arg(format!("-DPENDING={}", layout.pending_publication))
            .arg(format!("-DBASE={}", layout.backing_base))
            .arg(format!("-DLENGTH={}", layout.backing_length))
            .arg(format!("-DREPLY={}", layout.reply_destination))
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

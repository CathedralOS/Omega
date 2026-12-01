//! AArch64 cooperative fixed-activation transfer routines (`macos_arm64`,
//! `linux_arm64`, `windows_arm64`).
//!
//! Platform register `x18` is never read or written so Darwin/Windows TEB
//! ownership remains intact. Execution owner custody lives in `x19`.
use super::super::adapters::{AdapterEncodingError, encode_instructions, encode_operation};
use super::EncodedFixedTransfer;
use physical_recipes::fixed_activation::{
    AARCH64_SAVED_D_REGS, AARCH64_SAVED_GPRS, FixedActivationAction, FixedControlLayout,
    FixedTransferPlan, Phase,
};
use target::Architecture;

const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_CS: u32 = 0x2;
const COND_CC: u32 = 0x3;

fn emit(out: &mut Vec<u8>, insn: u32) {
    out.extend_from_slice(&insn.to_le_bytes());
}

fn mov_imm64(out: &mut Vec<u8>, rd: u8, imm: u64) {
    let rd = u32::from(rd);
    let mut emitted = false;
    for hw in 0..4u32 {
        let chunk = ((imm >> (hw * 16)) & 0xffff) as u32;
        if chunk != 0 || (hw == 3 && !emitted) {
            let op = if !emitted { 0xd280_0000 } else { 0xf280_0000 };
            emit(out, op | (hw << 21) | (chunk << 5) | rd);
            emitted = true;
        }
    }
}

fn mov_reg(out: &mut Vec<u8>, rd: u8, rm: u8) {
    emit(out, 0xaa00_03e0 | (u32::from(rm) << 16) | u32::from(rd));
}

fn mov_from_sp(out: &mut Vec<u8>, rd: u8) {
    emit(out, 0x9100_03e0 | u32::from(rd));
}

fn mov_to_sp(out: &mut Vec<u8>, rn: u8) {
    emit(out, 0x9100_001f | (u32::from(rn) << 5));
}

fn add_reg(out: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        out,
        0x8b00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn adds_reg(out: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        out,
        0xab00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn subs_reg(out: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        out,
        0xeb00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn and_reg(out: &mut Vec<u8>, rd: u8, rn: u8, rm: u8) {
    emit(
        out,
        0x8a00_0000 | (u32::from(rm) << 16) | (u32::from(rn) << 5) | u32::from(rd),
    );
}

fn cmp_reg(out: &mut Vec<u8>, rn: u8, rm: u8) {
    emit(
        out,
        0xeb00_001f | (u32::from(rm) << 16) | (u32::from(rn) << 5),
    );
}

fn cmp_imm12(out: &mut Vec<u8>, rn: u8, imm12: u32) {
    emit(
        out,
        0xf100_001f | ((imm12 & 0xfff) << 10) | (u32::from(rn) << 5),
    );
}

fn subs_imm1(out: &mut Vec<u8>, rd: u8, rn: u8) {
    emit(out, 0xf100_0400 | (u32::from(rn) << 5) | u32::from(rd));
}

fn ldr_u64(out: &mut Vec<u8>, rt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0xf940_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn str_u64(out: &mut Vec<u8>, rt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0xf900_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn ldrb_u8(out: &mut Vec<u8>, rt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if offset >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0x3940_0000 | (offset << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn strb_u8(out: &mut Vec<u8>, rt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if offset >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0x3900_0000 | (offset << 10) | (u32::from(rn) << 5) | u32::from(rt),
    );
    Ok(())
}

fn ldr_d(out: &mut Vec<u8>, dt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0xfd40_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(dt),
    );
    Ok(())
}

fn str_d(out: &mut Vec<u8>, dt: u8, rn: u8, offset: u32) -> Result<(), AdapterEncodingError> {
    if !offset.is_multiple_of(8) || offset / 8 >= 4096 {
        return Err(AdapterEncodingError);
    }
    emit(
        out,
        0xfd00_0000 | ((offset / 8) << 10) | (u32::from(rn) << 5) | u32::from(dt),
    );
    Ok(())
}

fn ldrb_post1(out: &mut Vec<u8>, rt: u8, rn: u8) {
    emit(out, 0x3840_1400 | (u32::from(rn) << 5) | u32::from(rt));
}

fn strb_post1(out: &mut Vec<u8>, rt: u8, rn: u8) {
    emit(out, 0x3800_1400 | (u32::from(rn) << 5) | u32::from(rt));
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
    out: &mut Vec<u8>,
    owner_reg: u8,
    layout: FixedControlLayout,
    phase: Phase,
) -> Result<(), AdapterEncodingError> {
    mov_imm64(out, 9, u64::from(phase as u8));
    strb_u8(out, 9, owner_reg, layout.phase)
}

fn expect_phase(
    out: &mut Vec<u8>,
    owner_reg: u8,
    layout: FixedControlLayout,
    phase: Phase,
) -> Result<(), AdapterEncodingError> {
    ldrb_u8(out, 9, owner_reg, layout.phase)?;
    cmp_imm12(out, 9, u32::from(phase as u8));
    emit(out, 0x5400_0040 | COND_EQ); // b.eq +2 instructions (skip brk)
    emit(out, 0xd420_0000); // brk #0
    Ok(())
}

/// Save or restore SP, x19..=x30, d8..=d15, and FPCR at `[owner_reg + offset]`.
/// Uses `x9` as scratch; never touches `x18` or `owner_reg` (`x0`).
fn context(
    out: &mut Vec<u8>,
    owner_reg: u8,
    layout: FixedControlLayout,
    offset: u32,
    load: bool,
) -> Result<(), AdapterEncodingError> {
    if load {
        ldr_u64(out, 9, owner_reg, offset)?;
        mov_to_sp(out, 9);
    } else {
        mov_from_sp(out, 9);
        str_u64(out, 9, owner_reg, offset)?;
    }
    for (index, &reg) in AARCH64_SAVED_GPRS.iter().enumerate() {
        let slot = offset + 8 * (1 + index as u32);
        if load {
            ldr_u64(out, reg, owner_reg, slot)?;
        } else {
            str_u64(out, reg, owner_reg, slot)?;
        }
    }
    for (index, &dreg) in AARCH64_SAVED_D_REGS.iter().enumerate() {
        let slot = offset + layout.vector_offset + 8 * index as u32;
        if load {
            ldr_d(out, dreg, owner_reg, slot)?;
        } else {
            str_d(out, dreg, owner_reg, slot)?;
        }
    }
    let fpcr_slot = offset + layout.fp_control_offset;
    if load {
        ldr_u64(out, 9, owner_reg, fpcr_slot)?;
        emit(out, 0xd51b_4409); // msr fpcr, x9
    } else {
        emit(out, 0xd53b_4409); // mrs x9, fpcr
        str_u64(out, 9, owner_reg, fpcr_slot)?;
    }
    Ok(())
}

pub(super) fn encode<Origin>(
    plan: &FixedTransferPlan<Origin>,
) -> Result<EncodedFixedTransfer, AdapterEncodingError> {
    let transfer = plan.transfer();
    let layout = FixedControlLayout::for_target(transfer.target);
    let mut code = encode_stack(layout, transfer.stack_top)?;
    let (adapter, worker_call) = encode_instructions(&transfer.job)?;
    let adapter_offset = code.step.len();
    patch_branch26(&mut code.step, code.worker_call, adapter_offset)?;
    code.worker_call = adapter_offset
        .checked_add(worker_call)
        .ok_or(AdapterEncodingError)?;
    code.step.extend_from_slice(&adapter);
    code.prepare = encode_prepare(
        layout,
        transfer.stack_top,
        transfer.alignment,
        transfer.argument_offset,
        transfer.argument_bytes,
    )?;
    Ok(code)
}

pub(super) fn encode_stack(
    layout: FixedControlLayout,
    stack_top: u32,
) -> Result<EncodedFixedTransfer, AdapterEncodingError> {
    let mut step = Vec::new();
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

    Ok(EncodedFixedTransfer {
        step,
        worker_call,
        park: encode_park(layout)?,
        prepare: Vec::new(),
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
    let mut out = Vec::new();
    let mut rejected = Vec::new();
    rejected.push(out.len());
    emit(&mut out, 0xb400_0000); // cbz x0, rejected
    mov_reg(&mut out, 9, 0); // x9 = original base
    adds_reg(&mut out, 10, 0, 1); // x10 = base + length
    rejected.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_CS); // b.cs rejected
    mov_imm64(&mut out, 11, u64::from(alignment - 1));
    adds_reg(&mut out, 0, 0, 11);
    rejected.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_CS); // b.cs rejected
    mov_imm64(&mut out, 11, (alignment as u64).wrapping_neg());
    and_reg(&mut out, 0, 0, 11); // x0 = aligned owner
    subs_reg(&mut out, 10, 10, 0); // x10 = end - aligned
    rejected.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_CC); // b.cc rejected
    mov_imm64(&mut out, 11, u64::from(stack_top));
    cmp_reg(&mut out, 10, 11);
    rejected.push(out.len());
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
    for site in rejected {
        patch_branch19(&mut out, site, failure)?;
    }
    mov_imm64(&mut out, 0, 0); // x0 = 0 (Rejected)
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_park(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = publication, x1 = reply_dst, x2 = reply_type, x3 = reply_size; x19 = owner.
    let mut out = Vec::new();
    mov_reg(&mut out, 10, 0); // x10 = publication
    mov_reg(&mut out, 0, 19); // x0 = owner
    expect_phase(&mut out, 0, layout, Phase::Running)?;
    str_u64(&mut out, 10, 0, layout.pending_publication)?;
    str_u64(&mut out, 1, 0, layout.reply_destination)?;
    str_u64(&mut out, 2, 0, layout.reply_type)?;
    str_u64(&mut out, 3, 0, layout.reply_size)?;
    str_u64(&mut out, 31, 0, layout.lease_payload)?;
    str_u64(&mut out, 31, 0, layout.lease_tag)?;
    set_phase(&mut out, 0, layout, Phase::Parked)?;
    context(&mut out, 0, layout, layout.worker_context, false)?;
    context(&mut out, 0, layout, layout.caller_context, true)?;
    mov_imm64(&mut out, 0, 1); // x0 = 1 (Parked)
    emit(&mut out, 0xd65f_03c0); // ret
    Ok(out)
}

pub(super) fn encode_resume(layout: FixedControlLayout) -> Result<Vec<u8>, AdapterEncodingError> {
    // x0 = owner, x1 = permit_anchor, x2 = reply_ptr, x3 = reply_size, x4 = reply_type.
    let mut out = Vec::new();
    let mut mismatch = Vec::new();
    mismatch.push(out.len());
    emit(&mut out, 0xb400_0001); // cbz x1, mismatch
    ldrb_u8(&mut out, 9, 0, layout.phase)?;
    cmp_imm12(&mut out, 9, u32::from(Phase::Parked as u8));
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.pending_publication)?;
    cmp_reg(&mut out, 9, 1);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 4);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_size)?;
    cmp_reg(&mut out, 9, 3);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    mismatch.push(out.len());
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
    for site in mismatch {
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
    let mut out = Vec::new();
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
    let mut out = Vec::new();
    let mut mismatch = Vec::new();
    mismatch.push(out.len());
    emit(&mut out, 0xb400_0000); // cbz x0, mismatch
    mismatch.push(out.len());
    emit(&mut out, 0xb400_0001); // cbz x1, mismatch
    ldrb_u8(&mut out, 9, 0, layout.phase)?;
    cmp_imm12(&mut out, 9, u32::from(Phase::Parked as u8));
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.pending_publication)?;
    cmp_reg(&mut out, 9, 1);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 2);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    cmp_reg(&mut out, 9, 3);
    mismatch.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);

    set_phase(&mut out, 0, layout, Phase::Leased)?;
    mov_imm64(&mut out, 0, 1);
    emit(&mut out, 0xd65f_03c0); // ret

    let failure = out.len();
    for site in mismatch {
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
    let mut out = Vec::new();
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
    let mut out = Vec::new();
    expect_phase(&mut out, 0, layout, Phase::Leased)?;
    let mut traps = Vec::new();
    ldr_u64(&mut out, 9, 0, layout.reply_type)?;
    cmp_reg(&mut out, 9, 3);
    traps.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.reply_size)?;
    cmp_reg(&mut out, 9, 2);
    traps.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);
    ldr_u64(&mut out, 9, 0, layout.lease_tag)?;
    cmp_reg(&mut out, 9, 4);
    traps.push(out.len());
    emit(&mut out, 0x5400_0000 | COND_NE);

    set_phase(&mut out, 0, layout, Phase::Ready)?;
    ldr_u64(&mut out, 12, 0, layout.reply_destination)?;
    for offset in [
        layout.pending_publication,
        layout.reply_destination,
        layout.lease_payload,
        layout.lease_tag,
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
    for site in traps {
        patch_branch19(&mut out, site, trap)?;
    }
    emit(&mut out, 0xd420_0000); // brk #0
    Ok(out)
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
            for op in &seq.operations {
                encode_operation(Architecture::Aarch64, model, op, code)?;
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
        emit_seq(&mut code, success)?;
        let at = code.len();
        patch_branch26(&mut code, finish_jmp, at)?;
    } else {
        emit_seq(&mut code, &call.zero)?;
    }
    emit_seq(&mut code, &call.finish)?;
    let helper = code.len();
    patch_branch26(&mut code, helper_call, helper)?;
    let worker_call = match fixed.action {
        action if action.prepares_split() => {
            mov_imm64(&mut code, 0, 0);
            emit(&mut code, 0xd65f_03c0); // ret
            None
        }
        FixedActivationAction::Prepare { .. } => {
            let t = call
                .transfer
                .as_ref()
                .ok_or(AdapterEncodingError)?
                .transfer();
            code.extend(encode_prepare(
                layout,
                t.stack_top,
                t.alignment,
                t.argument_offset,
                t.argument_bytes,
            )?);
            None
        }
        FixedActivationAction::Step { worker, .. } => {
            let encoded = encode(call.transfer.as_ref().ok_or(AdapterEncodingError)?)?;
            let mut field = helper
                .checked_add(encoded.worker_call)
                .ok_or(AdapterEncodingError)?;
            code.extend(encoded.step);
            if let Some(bridge) = &call.entry_bridge {
                let (bridge_bytes, callee) = encode_instructions(bridge.instructions())?;
                let at = code.len();
                patch_branch26(&mut code, field, at)?;
                field = at.checked_add(callee).ok_or(AdapterEncodingError)?;
                code.extend(bridge_bytes);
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
            encoded_body::entries::encoding_origin(encoded_body_issuer::ENCODER),
            call.physical_identity,
            std::sync::Arc::clone(&call.frame),
            call.binding.clone(),
            code,
            worker_call,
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

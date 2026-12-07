use super::super::emit::{append_base_displacement, modrm, rex64};
use super::super::request_validation::byte_loop_registers as loop_regs;
use super::super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};

fn emit_vex3(
    bytes: &mut Vec<u8>,
    map: u8,
    pp: u8,
    w: bool,
    l: bool,
    vvvv: u8,
    reg: u8,
    index: u8,
    rm_or_base: u8,
    opcode: u8,
) {
    let r = (reg >> 3) & 1;
    let x = (index >> 3) & 1;
    let b = (rm_or_base >> 3) & 1;
    let byte1 = ((!r & 1) << 7) | ((!x & 1) << 6) | ((!b & 1) << 5) | (map & 0x1f);
    let byte2 = ((w as u8) << 7) | ((!vvvv & 0x0f) << 3) | ((l as u8) << 2) | (pp & 0x03);
    bytes.extend([0xc4, byte1, byte2, opcode]);
}

fn emit_mem_sib(bytes: &mut Vec<u8>, reg: u8, base: u8, index: u8, disp: i32) -> Result<(), Error> {
    if index == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    let sib = ((index & 7) << 3) | (base & 7);
    if disp == 0 && (base & 7) != 5 {
        bytes.extend([modrm(0, reg, 4), sib]);
    } else if let Ok(disp8) = i8::try_from(disp) {
        bytes.extend([modrm(1, reg, 4), sib, disp8 as u8]);
    } else {
        bytes.extend([modrm(2, reg, 4), sib]);
        bytes.extend(disp.to_le_bytes());
    }
    Ok(())
}

fn emit_vmovups_load_ymm(bytes: &mut Vec<u8>, dst_ymm: u8, base: u8, disp: i32) {
    emit_vex3(bytes, 1, 0, false, true, 0, dst_ymm, 0, base, 0x10);
    append_base_displacement(bytes, dst_ymm, base, disp);
}

fn emit_vmovups_load_ymm_sib(
    bytes: &mut Vec<u8>,
    dst_ymm: u8,
    base: u8,
    index: u8,
    disp: i32,
) -> Result<(), Error> {
    emit_vex3(bytes, 1, 0, false, true, 0, dst_ymm, index, base, 0x10);
    emit_mem_sib(bytes, dst_ymm, base, index, disp)
}

fn emit_vmovups_store_xmm(bytes: &mut Vec<u8>, base: u8, src_xmm: u8) {
    emit_vex3(bytes, 1, 0, false, false, 0, src_xmm, 0, base, 0x11);
    append_base_displacement(bytes, src_xmm, base, 0);
}

fn emit_vmovss_load_sib(
    bytes: &mut Vec<u8>,
    dst_xmm: u8,
    base: u8,
    index: u8,
    disp: i32,
) -> Result<(), Error> {
    emit_vex3(bytes, 1, 2, false, false, 0, dst_xmm, index, base, 0x10);
    emit_mem_sib(bytes, dst_xmm, base, index, disp)
}

fn emit_vmovss_store(bytes: &mut Vec<u8>, base: u8, src_xmm: u8) {
    emit_vex3(bytes, 1, 2, false, false, 0, src_xmm, 0, base, 0x11);
    append_base_displacement(bytes, src_xmm, base, 0);
}

fn emit_vmulps_ymm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 0, false, true, lhs, dst, 0, rhs, 0x59);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vaddps(bytes: &mut Vec<u8>, is_256: bool, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 0, false, is_256, lhs, dst, 0, rhs, 0x58);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vxorps_ymm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 0, false, true, lhs, dst, 0, rhs, 0x57);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vfmadd231ps_ymm(bytes: &mut Vec<u8>, dst: u8, a: u8, b: u8) {
    emit_vex3(bytes, 2, 1, false, true, a, dst, 0, b, 0xb8);
    bytes.push(modrm(3, dst, b));
}

fn emit_vfmadd231ss(bytes: &mut Vec<u8>, dst: u8, a: u8, b: u8) {
    emit_vex3(bytes, 2, 1, false, false, a, dst, 0, b, 0xb9);
    bytes.push(modrm(3, dst, b));
}

fn emit_vextractf128_hi(bytes: &mut Vec<u8>, dst_xmm: u8, src_ymm: u8) {
    // VEX.256.66.0F3A.W0 19 /r ib: MR encoding (ModRM:reg = src_ymm, ModRM:rm = dst_xmm)
    emit_vex3(bytes, 3, 1, false, true, 0, src_ymm, 0, dst_xmm, 0x19);
    bytes.extend([modrm(3, src_ymm, dst_xmm), 1]);
}

fn emit_vhaddps_xmm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 3, false, false, lhs, dst, 0, rhs, 0x7c);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vzeroupper(bytes: &mut Vec<u8>) {
    bytes.extend([0xc5, 0xf8, 0x77]);
}

fn emit_mov_r64_mem(bytes: &mut Vec<u8>, dst: u8, base: u8, disp: i32) {
    bytes.extend([rex64(dst, 0, base), 0x8b]);
    append_base_displacement(bytes, dst, base, disp);
}

fn emit_clamp_u64_imm32(bytes: &mut Vec<u8>, reg: u8, max_val: i32) {
    // cmp reg, max_val
    bytes.extend([rex64(0, 0, reg), 0x81, modrm(3, 7, reg)]);
    bytes.extend(max_val.to_le_bytes());
    // jbe +7 (skip 7-byte mov reg, imm32)
    bytes.extend([0x76, 0x07]);
    // mov reg, max_val (7 bytes)
    bytes.extend([rex64(0, 0, reg), 0xc7, modrm(3, 0, reg)]);
    bytes.extend(max_val.to_le_bytes());
}

fn emit_shl_r64_imm8(bytes: &mut Vec<u8>, reg: u8, shift: u8) {
    bytes.extend([rex64(0, 0, reg), 0xc1, modrm(3, 4, reg), shift]);
}

fn emit_add_r64_r64(bytes: &mut Vec<u8>, dst: u8, src: u8) {
    bytes.extend([rex64(src, 0, dst), 0x01, modrm(3, src, dst)]);
}

fn emit_add_r64_imm8(bytes: &mut Vec<u8>, reg: u8, imm: i8) {
    bytes.extend([rex64(0, 0, reg), 0x83, modrm(3, 0, reg), imm as u8]);
}

fn emit_sub_r64_imm8(bytes: &mut Vec<u8>, reg: u8, imm: i8) {
    bytes.extend([rex64(0, 0, reg), 0x83, modrm(3, 5, reg), imm as u8]);
}

fn emit_cmp_r64_r64(bytes: &mut Vec<u8>, lhs: u8, rhs: u8) {
    bytes.extend([rex64(rhs, 0, lhs), 0x39, modrm(3, rhs, lhs)]);
}

fn emit_xor_r64_r64(bytes: &mut Vec<u8>, reg: u8) {
    bytes.extend([rex64(reg, 0, reg), 0x31, modrm(3, reg, reg)]);
}

fn emit_vmovups_store_ymm(bytes: &mut Vec<u8>, base: u8, disp: i32, src_ymm: u8) {
    emit_vex3(bytes, 1, 0, false, true, 0, src_ymm, 0, base, 0x11);
    append_base_displacement(bytes, src_ymm, base, disp);
}

fn emit_vmovups_store_ymm_sib(
    bytes: &mut Vec<u8>,
    base: u8,
    index: u8,
    disp: i32,
    src_ymm: u8,
) -> Result<(), Error> {
    emit_vex3(bytes, 1, 0, false, true, 0, src_ymm, index, base, 0x11);
    emit_mem_sib(bytes, src_ymm, base, index, disp)
}

fn emit_vmovss_store_sib(
    bytes: &mut Vec<u8>,
    base: u8,
    index: u8,
    disp: i32,
    src_xmm: u8,
) -> Result<(), Error> {
    emit_vex3(bytes, 1, 2, false, false, 0, src_xmm, index, base, 0x11);
    emit_mem_sib(bytes, src_xmm, base, index, disp)
}

fn emit_vbroadcastss_ymm_sib(
    bytes: &mut Vec<u8>,
    dst_ymm: u8,
    base: u8,
    index: u8,
    disp: i32,
) -> Result<(), Error> {
    emit_vex3(bytes, 2, 1, false, true, 0, dst_ymm, index, base, 0x18);
    emit_mem_sib(bytes, dst_ymm, base, index, disp)
}

fn emit_vpermps_ymm(bytes: &mut Vec<u8>, dst: u8, idx: u8, src: u8) {
    emit_vex3(bytes, 2, 1, false, true, idx, dst, 0, src, 0x16);
    bytes.push(modrm(3, dst, src));
}

fn emit_vsubps_ymm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 0, false, true, lhs, dst, 0, rhs, 0x5c);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vmulss(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 2, false, false, lhs, dst, 0, rhs, 0x59);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vsubss(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 2, false, false, lhs, dst, 0, rhs, 0x5c);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_mov_m32_imm32(bytes: &mut Vec<u8>, base: u8, disp: i32, imm: u32) {
    if base >= 8 {
        bytes.push(0x41);
    }
    bytes.push(0xc7);
    append_base_displacement(bytes, 0, base, disp);
    bytes.extend(imm.to_le_bytes());
}

fn emit_mov_r64_imm32(bytes: &mut Vec<u8>, reg: u8, imm: i32) {
    bytes.extend([rex64(0, 0, reg), 0xc7, modrm(3, 0, reg)]);
    bytes.extend(imm.to_le_bytes());
}

fn emit_mov_r64_r64(bytes: &mut Vec<u8>, dst: u8, src: u8) {
    bytes.extend([rex64(src, 0, dst), 0x89, modrm(3, src, dst)]);
}

fn emit_test_r64_r64(bytes: &mut Vec<u8>, reg: u8) {
    bytes.extend([rex64(reg, 0, reg), 0x85, modrm(3, reg, reg)]);
}

fn emit_shr_r64_imm8(bytes: &mut Vec<u8>, reg: u8, shift: u8) {
    bytes.extend([rex64(0, 0, reg), 0xc1, modrm(3, 5, reg), shift]);
}

fn emit_and_r64_imm32(bytes: &mut Vec<u8>, reg: u8, imm: i32) {
    bytes.extend([rex64(0, 0, reg), 0x81, modrm(3, 4, reg)]);
    bytes.extend(imm.to_le_bytes());
}

fn emit_mov_r32_r32_self(bytes: &mut Vec<u8>, reg: u8) {
    if reg >= 8 {
        bytes.push(0x45);
    }
    bytes.extend([0x89, modrm(3, reg, reg)]);
}

fn emit_clamp_lo_u64_imm8(bytes: &mut Vec<u8>, reg: u8, min_val: i8) {
    // cmp reg, min_val
    bytes.extend([rex64(0, 0, reg), 0x83, modrm(3, 7, reg), min_val as u8]);
    // jae +7 (skip 7-byte mov reg, imm32)
    bytes.extend([0x73, 0x07]);
    // mov reg, min_val (7 bytes)
    bytes.extend([rex64(0, 0, reg), 0xc7, modrm(3, 0, reg)]);
    bytes.extend(i32::from(min_val).to_le_bytes());
}

fn emit_vperm2f128_ymm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8, imm8: u8) {
    emit_vex3(bytes, 3, 1, false, true, lhs, dst, 0, rhs, 0x06);
    bytes.extend([modrm(3, dst, rhs), imm8]);
}

fn emit_vshufps_ymm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8, imm8: u8) {
    emit_vex3(bytes, 1, 0, false, true, lhs, dst, 0, rhs, 0xc6);
    bytes.extend([modrm(3, dst, rhs), imm8]);
}

fn emit_vmovshdup_xmm(bytes: &mut Vec<u8>, dst: u8, src: u8) {
    emit_vex3(bytes, 1, 2, false, false, 0, dst, 0, src, 0x16);
    bytes.push(modrm(3, dst, src));
}

fn emit_vmovhlps_xmm(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 0, false, false, lhs, dst, 0, rhs, 0x12);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vaddss(bytes: &mut Vec<u8>, dst: u8, lhs: u8, rhs: u8) {
    emit_vex3(bytes, 1, 2, false, false, lhs, dst, 0, rhs, 0x58);
    bytes.push(modrm(3, dst, rhs));
}

fn emit_vmovss_store_disp(bytes: &mut Vec<u8>, base: u8, disp: i32, src_xmm: u8) {
    emit_vex3(bytes, 1, 2, false, false, 0, src_xmm, 0, base, 0x11);
    append_base_displacement(bytes, src_xmm, base, disp);
}

fn patch_rel32(bytes: &mut [u8], disp_offset: usize, target: usize) -> Result<(), Error> {
    let rel = i32::try_from(target as i64 - (disp_offset as i64 + 4))
        .map_err(|_| Error::MalformedEncoding)?;
    bytes[disp_offset..disp_offset + 4].copy_from_slice(&rel.to_le_bytes());
    Ok(())
}

fn encode_dot1_f32x8(a: u8, b: u8, dst: u8) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(48);
    emit_vmovups_load_ymm(&mut bytes, 0, a, 0);
    emit_vmovups_load_ymm(&mut bytes, 1, b, 0);
    emit_vmulps_ymm(&mut bytes, 0, 0, 1);
    emit_vextractf128_hi(&mut bytes, 1, 0);
    emit_vaddps(&mut bytes, false, 0, 0, 1);
    emit_vhaddps_xmm(&mut bytes, 0, 0, 0);
    emit_vhaddps_xmm(&mut bytes, 0, 0, 0);
    emit_vmovss_store(&mut bytes, dst, 0);
    emit_vzeroupper(&mut bytes);
    bytes
}

fn encode_dot1_f32x64(a: u8, b: u8, off: u8, dst: u8, s0: u8) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(280);
    // s0 = b + min([off], 64) * 4
    emit_mov_r64_mem(&mut bytes, s0, off, 0);
    emit_clamp_u64_imm32(&mut bytes, s0, 64);
    emit_shl_r64_imm8(&mut bytes, s0, 2);
    emit_add_r64_r64(&mut bytes, s0, b);

    // Pass 0: offsets 0, 32, 64, 96
    for g in 0..4u8 {
        let disp = i32::from(g) * 32;
        emit_vmovups_load_ymm(&mut bytes, g, a, disp);
        emit_vmovups_load_ymm(&mut bytes, 4, s0, disp);
        emit_vmulps_ymm(&mut bytes, g, g, 4);
    }
    // Pass 1: offsets 128, 160, 192, 224 (disp32)
    for g in 0..4u8 {
        let disp = 128 + i32::from(g) * 32;
        emit_vmovups_load_ymm(&mut bytes, 4, a, disp);
        emit_vmovups_load_ymm(&mut bytes, 5, s0, disp);
        emit_vfmadd231ps_ymm(&mut bytes, g, 4, 5);
    }
    // Combine ymm0..ymm3
    emit_vaddps(&mut bytes, true, 0, 0, 1);
    emit_vaddps(&mut bytes, true, 2, 2, 3);
    emit_vaddps(&mut bytes, true, 0, 0, 2);
    // Horizontal sum -> dst[0]
    emit_vextractf128_hi(&mut bytes, 1, 0);
    emit_vaddps(&mut bytes, false, 0, 0, 1);
    emit_vhaddps_xmm(&mut bytes, 0, 0, 0);
    emit_vhaddps_xmm(&mut bytes, 0, 0, 0);
    emit_vmovss_store(&mut bytes, dst, 0);
    emit_vzeroupper(&mut bytes);
    bytes
}

fn encode_dot4_f32_1024_2048(
    a: u8,
    b: u8,
    params: u8,
    dst: u8,
    s0: u8,
    s1: u8,
    s2: u8,
) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(384);
    // s0 = b + min(params[0], 1020) * 4
    emit_mov_r64_mem(&mut bytes, s0, params, 0);
    emit_clamp_u64_imm32(&mut bytes, s0, 1020);
    emit_shl_r64_imm8(&mut bytes, s0, 2);
    emit_add_r64_r64(&mut bytes, s0, b);

    // s1 = min(params[1], 1024) * 4 (total bytes, 0..=4096)
    emit_mov_r64_mem(&mut bytes, s1, params, 8);
    emit_clamp_u64_imm32(&mut bytes, s1, 1024);
    emit_shl_r64_imm8(&mut bytes, s1, 2);

    // s2 = 0 (byte index)
    emit_xor_r64_r64(&mut bytes, s2);

    // Zero ymm0..ymm3
    for r in 0..4u8 {
        emit_vxorps_ymm(&mut bytes, r, r, r);
    }

    // Vector loop: while s2 <= total_bytes - 32
    emit_sub_r64_imm8(&mut bytes, s1, 32);
    emit_cmp_r64_r64(&mut bytes, s2, s1);
    bytes.extend([0x0f, 0x8f]); // jg vec_done
    let jg_vec_done = bytes.len();
    bytes.extend([0; 4]);

    let vec_loop = bytes.len();
    emit_vmovups_load_ymm_sib(&mut bytes, 4, a, s2, 0)?;
    for j in 0..4u8 {
        emit_vmovups_load_ymm_sib(&mut bytes, 5, s0, s2, i32::from(j) * 4)?;
        emit_vfmadd231ps_ymm(&mut bytes, j, 4, 5);
    }
    emit_add_r64_imm8(&mut bytes, s2, 32);
    emit_cmp_r64_r64(&mut bytes, s2, s1);
    bytes.extend([0x0f, 0x8e]); // jle vec_loop
    let jle_vec_loop = bytes.len();
    bytes.extend([0; 4]);
    patch_rel32(&mut bytes, jle_vec_loop, vec_loop)?;

    let vec_done = bytes.len();
    patch_rel32(&mut bytes, jg_vec_done, vec_done)?;

    // Restore s1 = total_bytes
    emit_add_r64_imm8(&mut bytes, s1, 32);

    // Reduce ymm0..ymm3 -> xmm0..xmm3 before scalar tail (vfmadd231ss zeros upper 128 bits)
    for r in 0..4u8 {
        emit_vextractf128_hi(&mut bytes, 4, r);
        emit_vaddps(&mut bytes, false, r, r, 4);
    }

    // Scalar tail: while s2 < total_bytes
    emit_cmp_r64_r64(&mut bytes, s2, s1);
    bytes.extend([0x0f, 0x83]); // jae tail_done
    let jae_tail_done = bytes.len();
    bytes.extend([0; 4]);

    let tail_loop = bytes.len();
    emit_vmovss_load_sib(&mut bytes, 4, a, s2, 0)?;
    for j in 0..4u8 {
        emit_vmovss_load_sib(&mut bytes, 5, s0, s2, i32::from(j) * 4)?;
        emit_vfmadd231ss(&mut bytes, j, 4, 5);
    }
    emit_add_r64_imm8(&mut bytes, s2, 4);
    emit_cmp_r64_r64(&mut bytes, s2, s1);
    bytes.extend([0x0f, 0x82]); // jb tail_loop
    let jb_tail_loop = bytes.len();
    bytes.extend([0; 4]);
    patch_rel32(&mut bytes, jb_tail_loop, tail_loop)?;

    let tail_done = bytes.len();
    patch_rel32(&mut bytes, jae_tail_done, tail_done)?;

    // Horizontal reduction of xmm0..xmm3 -> xmm0
    emit_vhaddps_xmm(&mut bytes, 0, 0, 1);
    emit_vhaddps_xmm(&mut bytes, 2, 2, 3);
    emit_vhaddps_xmm(&mut bytes, 0, 0, 2);
    emit_vmovups_store_xmm(&mut bytes, dst, 0);
    emit_vzeroupper(&mut bytes);
    Ok(bytes)
}

fn encode_stepup_f32x64(
    refl: u8,
    order_ptr: u8,
    dst: u8,
    s0: u8,
    s1: u8,
    s2: u8,
    s3: u8,
) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(560);
    // Stage reverse-shuffle index vector [7, 6, 5, 4, 3, 2, 1, 0] in dst[0..8] -> ymm5.
    for i in 0..8u32 {
        emit_mov_m32_imm32(&mut bytes, dst, (i * 4) as i32, 7 - i);
    }
    emit_vmovups_load_ymm(&mut bytes, 5, dst, 0);

    // Zero dst[0..65] and set dst[0] = 1.0f32.
    emit_vxorps_ymm(&mut bytes, 0, 0, 0);
    for i in 0..8i32 {
        emit_vmovups_store_ymm(&mut bytes, dst, i * 32, 0);
    }
    emit_mov_m32_imm32(&mut bytes, dst, 256, 0);
    emit_mov_m32_imm32(&mut bytes, dst, 0, 0x3f80_0000);

    // s0 = min([order_ptr], 64) * 4 (order_b in 0..=256)
    emit_mov_r64_mem(&mut bytes, s0, order_ptr, 0);
    emit_clamp_u64_imm32(&mut bytes, s0, 64);
    emit_shl_r64_imm8(&mut bytes, s0, 2);
    emit_test_r64_r64(&mut bytes, s0);
    bytes.extend([0x0f, 0x84]); // jz done
    let jz_done = bytes.len();
    bytes.extend([0; 4]);

    // Outer loop: s1 (m_b) = 4, 8, ..., order_b
    emit_mov_r64_imm32(&mut bytes, s1, 4);
    let outer_loop = bytes.len();
    emit_vbroadcastss_ymm_sib(&mut bytes, 0, refl, s1, 0)?;

    // s2 (j_b) = 4, s3 (k_b_adj) = m_b - 64 (= (m - 1) * 4 - 60)
    emit_mov_r64_imm32(&mut bytes, s2, 4);
    emit_mov_r64_r64(&mut bytes, s3, s1);
    emit_sub_r64_imm8(&mut bytes, s3, 64);

    // AVX2 8-pair loop: while j_b <= k_b_adj (signed)
    emit_cmp_r64_r64(&mut bytes, s2, s3);
    bytes.extend([0x0f, 0x8f]); // jg vec_done
    let jg_vec_done = bytes.len();
    bytes.extend([0; 4]);

    let vec_loop = bytes.len();
    emit_vmovups_load_ymm_sib(&mut bytes, 1, dst, s2, 0)?;
    emit_vmovups_load_ymm_sib(&mut bytes, 2, dst, s3, 32)?;
    emit_vpermps_ymm(&mut bytes, 2, 5, 2);
    emit_vmulps_ymm(&mut bytes, 3, 0, 2);
    emit_vsubps_ymm(&mut bytes, 3, 1, 3);
    emit_vmulps_ymm(&mut bytes, 4, 0, 1);
    emit_vsubps_ymm(&mut bytes, 4, 2, 4);
    emit_vpermps_ymm(&mut bytes, 4, 5, 4);
    emit_vmovups_store_ymm_sib(&mut bytes, dst, s2, 0, 3)?;
    emit_vmovups_store_ymm_sib(&mut bytes, dst, s3, 32, 4)?;
    emit_add_r64_imm8(&mut bytes, s2, 32);
    emit_sub_r64_imm8(&mut bytes, s3, 32);
    emit_cmp_r64_r64(&mut bytes, s2, s3);
    bytes.extend([0x0f, 0x8e]); // jle vec_loop
    let jle_vec_loop = bytes.len();
    bytes.extend([0; 4]);
    patch_rel32(&mut bytes, jle_vec_loop, vec_loop)?;

    let vec_done = bytes.len();
    patch_rel32(&mut bytes, jg_vec_done, vec_done)?;

    // Restore s3 (k_b) = k_b_adj + 60 (= (m - j) * 4)
    emit_add_r64_imm8(&mut bytes, s3, 60);

    // Scalar remainder loop: while j_b < k_b (signed)
    emit_cmp_r64_r64(&mut bytes, s2, s3);
    bytes.extend([0x0f, 0x8d]); // jge scalar_done
    let jge_scalar_done = bytes.len();
    bytes.extend([0; 4]);

    let scalar_loop = bytes.len();
    emit_vmovss_load_sib(&mut bytes, 1, dst, s2, 0)?;
    emit_vmovss_load_sib(&mut bytes, 2, dst, s3, 0)?;
    emit_vmulss(&mut bytes, 3, 0, 2);
    emit_vsubss(&mut bytes, 3, 1, 3);
    emit_vmulss(&mut bytes, 4, 0, 1);
    emit_vsubss(&mut bytes, 4, 2, 4);
    emit_vmovss_store_sib(&mut bytes, dst, s2, 0, 3)?;
    emit_vmovss_store_sib(&mut bytes, dst, s3, 0, 4)?;
    emit_add_r64_imm8(&mut bytes, s2, 4);
    emit_sub_r64_imm8(&mut bytes, s3, 4);
    emit_cmp_r64_r64(&mut bytes, s2, s3);
    bytes.extend([0x0f, 0x8c]); // jl scalar_loop
    let jl_scalar_loop = bytes.len();
    bytes.extend([0; 4]);
    patch_rel32(&mut bytes, jl_scalar_loop, scalar_loop)?;

    let scalar_done = bytes.len();
    patch_rel32(&mut bytes, jge_scalar_done, scalar_done)?;

    // Middle element when m is even (j_b == k_b; flags already hold cmp s2, s3)
    bytes.extend([0x0f, 0x85]); // jne skip_mid
    let jne_skip_mid = bytes.len();
    bytes.extend([0; 4]);

    emit_vmovss_load_sib(&mut bytes, 1, dst, s2, 0)?;
    emit_vmulss(&mut bytes, 2, 0, 1);
    emit_vsubss(&mut bytes, 1, 1, 2);
    emit_vmovss_store_sib(&mut bytes, dst, s2, 0, 1)?;

    let skip_mid = bytes.len();
    patch_rel32(&mut bytes, jne_skip_mid, skip_mid)?;

    // dst[m] = km
    emit_vmovss_store_sib(&mut bytes, dst, s1, 0, 0)?;

    // m_b += 4; if m_b <= order_b goto outer_loop
    emit_add_r64_imm8(&mut bytes, s1, 4);
    emit_cmp_r64_r64(&mut bytes, s1, s0);
    bytes.extend([0x0f, 0x8e]); // jle outer_loop
    let jle_outer_loop = bytes.len();
    bytes.extend([0; 4]);
    patch_rel32(&mut bytes, jle_outer_loop, outer_loop)?;

    let done = bytes.len();
    patch_rel32(&mut bytes, jz_done, done)?;
    emit_vzeroupper(&mut bytes);
    Ok(bytes)
}

fn encode_sincdot2_f32x8(buf: u8, sinc: u8, idx: u8, dst: u8, s0: u8, s1: u8) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(200);
    // Load packed idx[0] into s0; s1 = &sinc[((idx[0] >> 32) & 255) * 8]
    emit_mov_r64_mem(&mut bytes, s0, idx, 0);
    emit_mov_r64_r64(&mut bytes, s1, s0);
    emit_shr_r64_imm8(&mut bytes, s1, 32);
    emit_and_r64_imm32(&mut bytes, s1, 255);
    emit_shl_r64_imm8(&mut bytes, s1, 5);
    emit_add_r64_r64(&mut bytes, s1, sinc);

    // s0 = &buf[clamp(idx[0] & 0xFFFF_FFFF, 4, 4092)]
    emit_mov_r32_r32_self(&mut bytes, s0);
    emit_clamp_lo_u64_imm8(&mut bytes, s0, 4);
    emit_clamp_u64_imm32(&mut bytes, s0, 4092);
    emit_shl_r64_imm8(&mut bytes, s0, 2);
    emit_add_r64_r64(&mut bytes, s0, buf);

    // Load [buf[base-4]..buf[base+3]] and reverse all 8 lanes -> [b0..b7]
    emit_vmovups_load_ymm(&mut bytes, 0, s0, -16);
    emit_vperm2f128_ymm(&mut bytes, 1, 0, 0, 0x01);
    emit_vshufps_ymm(&mut bytes, 0, 1, 1, 0x1b);

    // Multiply row pi and row pi+1 by reversed buffer lanes
    emit_vmovups_load_ymm(&mut bytes, 1, s1, 0);
    emit_vmulps_ymm(&mut bytes, 1, 1, 0);
    emit_vmovups_load_ymm(&mut bytes, 2, s1, 32);
    emit_vmulps_ymm(&mut bytes, 2, 2, 0);

    // Exact tree sum ((p0+p4)+(p1+p5)) + ((p2+p6)+(p3+p7)) for ymm1 and ymm2
    for reg in [1u8, 2u8] {
        emit_vextractf128_hi(&mut bytes, 3, reg);
        emit_vaddps(&mut bytes, false, reg, reg, 3);
        emit_vmovshdup_xmm(&mut bytes, 3, reg);
        emit_vaddps(&mut bytes, false, reg, reg, 3);
        emit_vmovhlps_xmm(&mut bytes, 3, 3, reg);
        emit_vaddss(&mut bytes, reg, reg, 3);
    }

    emit_vmovss_store_disp(&mut bytes, dst, 0, 1);
    emit_vmovss_store_disp(&mut bytes, dst, 4, 2);
    emit_vzeroupper(&mut bytes);
    bytes
}

fn build_validated(
    physical: &ValidatedPhysicalRegisterModel,
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    inputs: usize,
    clobbers: &[&str],
    writes_rflags: bool,
    memory: MemEff,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut clobber_units = Vec::new();
    for name in clobbers {
        let view = physical
            .model()
            .view_named(name)
            .ok_or(Error::NonCanonicalPhysicalModel)?;
        clobber_units.extend_from_slice(&view.units);
    }
    clobber_units.extend(super::avx2_vector256::ymm_high_units(physical)?);
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: operands[..inputs].to_vec(),
            register_writes: operands[inputs..].to_vec(),
            writes_rflags,
            encoded: MachineEncodedEffects {
                external_operand_reads: (0..inputs as u16).collect(),
                external_operand_writes: (inputs as u16..operands.len() as u16).collect(),
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: register_model::sorted_units(clobber_units),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: Trap::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };
    const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
        a_pointer_operand: 0,
        b_pointer_operand: 1,
        c_pointer_operand: 2,
        destination_pointer_operand: 3,
    };
    const XMM01: &[&str] = &["xmm0", "xmm1"];
    const XMM05_FLAGS: &[&str] = &[
        "xmm0",
        "xmm1",
        "xmm2",
        "xmm3",
        "xmm4",
        "xmm5",
        "condition_flags",
    ];
    match kind {
        Kind::PackedDot1F32x8 => {
            let [a, b, dst] =
                loop_regs::<3>(physical, alternative, Family::PackedDot1F32x8, operands, 3)?;
            let bytes = encode_dot1_f32x8(a, b, dst);
            build_validated(physical, bytes, operands, 3, XMM01, false, BINARY_MEM)
        }
        Kind::PackedDot1F32x64 => {
            let [a, b, off, dst, s0] =
                loop_regs::<5>(physical, alternative, Family::PackedDot1F32x64, operands, 4)?;
            let bytes = encode_dot1_f32x64(a, b, off, dst, s0);
            build_validated(physical, bytes, operands, 4, XMM05_FLAGS, true, TERNARY_MEM)
        }
        Kind::PackedDot4F32x1024x2048 => {
            let [a, b, params, dst, s0, s1, s2] = loop_regs::<7>(
                physical,
                alternative,
                Family::PackedDot4F32x1024x2048,
                operands,
                4,
            )?;
            let bytes = encode_dot4_f32_1024_2048(a, b, params, dst, s0, s1, s2)?;
            build_validated(physical, bytes, operands, 4, XMM05_FLAGS, true, TERNARY_MEM)
        }
        Kind::PackedStepUpF32x64 => {
            let [refl, order_ptr, dst, s0, s1, s2, s3] = loop_regs::<7>(
                physical,
                alternative,
                Family::PackedStepUpF32x64,
                operands,
                3,
            )?;
            let bytes = encode_stepup_f32x64(refl, order_ptr, dst, s0, s1, s2, s3)?;
            build_validated(physical, bytes, operands, 3, XMM05_FLAGS, true, BINARY_MEM)
        }
        Kind::PackedSincDot2F32x8 => {
            let [buf, sinc, idx, dst, s0, s1] = loop_regs::<6>(
                physical,
                alternative,
                Family::PackedSincDot2F32x8,
                operands,
                4,
            )?;
            let bytes = encode_sincdot2_f32x8(buf, sinc, idx, dst, s0, s1);
            build_validated(physical, bytes, operands, 4, XMM05_FLAGS, true, TERNARY_MEM)
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = encode(physical, kind, alternative, operands)?;
    if bytes != encoded.bytes.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(encoded)
}

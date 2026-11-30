use super::Aarch64SelectedFormEncodingError as Error;

pub(super) const BRK_0: u32 = 0xd420_0000;
pub(super) const DMB_ISH: u32 = 0xd503_3fbf;
pub(super) const CLREX: u32 = 0xd503_3f5f;
pub(super) const BL_ZERO: u32 = 0x9400_0000;
pub(super) const SVC_0: u32 = 0xd400_0001;
pub(super) const SVC_80: u32 = 0xd400_1001;
pub(super) const ZR: u8 = 31;

pub(super) const EQ: u8 = 0x0;
pub(super) const NE: u8 = 0x1;
pub(super) const HS: u8 = 0x2;
pub(super) const LO: u8 = 0x3;
pub(super) const VS: u8 = 0x6;
pub(super) const VC: u8 = 0x7;
pub(super) const HI: u8 = 0x8;
pub(super) const LS: u8 = 0x9;
pub(super) const GE: u8 = 0xa;
pub(super) const LT: u8 = 0xb;
pub(super) const LE: u8 = 0xd;

pub(super) const fn rrr(op: u32, rd: u8, rn: u8, rm: u8) -> u32 {
    op | ((rm as u32) << 16) | ((rn as u32) << 5) | rd as u32
}

pub(super) const fn rr(op: u32, rd: u8, rn: u8) -> u32 {
    op | ((rn as u32) << 5) | rd as u32
}

pub(super) const fn rri12(op: u32, rd: u8, rn: u8, imm: u16) -> u32 {
    op | ((imm as u32) << 10) | ((rn as u32) << 5) | rd as u32
}

pub(super) const fn mov(rd: u8, rm: u8) -> u32 {
    0xaa00_03e0 | ((rm as u32) << 16) | rd as u32
}

pub(super) const fn movz(rd: u8, imm: u16, shift: u8) -> u32 {
    0xd280_0000 | ((shift as u32) << 21) | ((imm as u32) << 5) | rd as u32
}

pub(super) const fn movk(rd: u8, imm: u16, shift: u8) -> u32 {
    0xf280_0000 | ((shift as u32) << 21) | ((imm as u32) << 5) | rd as u32
}

pub(super) const fn cmp_reg(rn: u8, rm: u8) -> u32 {
    0xeb00_001f | ((rm as u32) << 16) | ((rn as u32) << 5)
}

pub(super) const fn cmp_imm(wide: bool, rn: u8, imm: u16) -> u32 {
    (if wide { 0xf100_001f } else { 0x7100_001f }) | ((imm as u32) << 10) | ((rn as u32) << 5)
}

pub(super) const fn msub(rd: u8, rn: u8, rm: u8, ra: u8) -> u32 {
    0x9b00_8000 | ((rm as u32) << 16) | ((ra as u32) << 10) | ((rn as u32) << 5) | rd as u32
}

pub(super) const fn csel(rd: u8, rn: u8, rm: u8, cond: u8) -> u32 {
    0x9a80_0000 | ((rm as u32) << 16) | ((cond as u32) << 12) | ((rn as u32) << 5) | rd as u32
}

pub(super) const fn b(words: i32) -> u32 {
    0x1400_0000 | ((words as u32) & 0x03ff_ffff)
}

pub(super) const fn b_cond(cond: u8, words: i32) -> u32 {
    0x5400_0000 | (((words as u32) & 0x7ffff) << 5) | cond as u32
}

pub(super) const fn cbz(rt: u8, words: i32) -> u32 {
    0xb400_0000 | (((words as u32) & 0x7ffff) << 5) | rt as u32
}

pub(super) const fn cbnz(rt: u8, words: i32) -> u32 {
    0xb500_0000 | (((words as u32) & 0x7ffff) << 5) | rt as u32
}

pub(super) const fn ubfm(wide: bool, rd: u8, rn: u8, immr: u8, imms: u8) -> u32 {
    (if wide { 0xd340_0000 } else { 0x5300_0000 })
        | ((immr as u32) << 16)
        | ((imms as u32) << 10)
        | ((rn as u32) << 5)
        | rd as u32
}

pub(super) const fn sbfm(wide: bool, rd: u8, rn: u8, immr: u8, imms: u8) -> u32 {
    (if wide { 0x9340_0000 } else { 0x1300_0000 })
        | ((immr as u32) << 16)
        | ((imms as u32) << 10)
        | ((rn as u32) << 5)
        | rd as u32
}

pub(super) const fn ldst_imm(op: u32, rt: u8, rn: u8, scaled_imm: u32) -> u32 {
    op | (scaled_imm << 10) | ((rn as u32) << 5) | rt as u32
}

pub(super) const fn fmov_to_v(double: bool, vd: u8, rn: u8) -> u32 {
    (if double { 0x9e67_0000 } else { 0x1e27_0000 }) | ((rn as u32) << 5) | vd as u32
}

pub(super) const fn fmov_to_g(double: bool, rd: u8, vn: u8) -> u32 {
    (if double { 0x9e66_0000 } else { 0x1e26_0000 }) | ((vn as u32) << 5) | rd as u32
}

pub(super) fn to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &word in words {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out
}

pub(super) fn check_bytes(actual: &[u8], expected: &[u8]) -> Result<(), Error> {
    if actual.is_empty() || !actual.len().is_multiple_of(4) || actual.len() != expected.len() {
        return Err(Error::MalformedEncoding);
    }
    if actual != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

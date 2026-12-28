// Low-level AArch64 instruction-word constructors, condition-code constants,
// and fixed-capacity word-to-byte helpers shared across `selected_form_encoding`.

use super::super::Aarch64SelectedFormEncodingError as Error;

pub(in crate::selected_form_encoding) const BRK_0: u32 = 0xd420_0000;
pub(in crate::selected_form_encoding) const DMB_ISH: u32 = 0xd503_3fbf;
pub(in crate::selected_form_encoding) const CLREX: u32 = 0xd503_3f5f;
pub(in crate::selected_form_encoding) const BL_ZERO: u32 = 0x9400_0000;
pub(in crate::selected_form_encoding) const SVC_0: u32 = 0xd400_0001;
pub(in crate::selected_form_encoding) const SVC_80: u32 = 0xd400_1001;
// Register encoding 31 means `xzr`/`wzr` or `sp` depending on the opcode.
pub(in crate::selected_form_encoding) const ZR: u8 = 31;

// AArch64 4-bit condition codes (`cond[3:0]`); flipping bit 0 inverts the condition.
pub(in crate::selected_form_encoding) const EQ: u8 = 0x0;
pub(in crate::selected_form_encoding) const NE: u8 = 0x1;
pub(in crate::selected_form_encoding) const HS: u8 = 0x2;
pub(in crate::selected_form_encoding) const LO: u8 = 0x3;
pub(in crate::selected_form_encoding) const VS: u8 = 0x6;
pub(in crate::selected_form_encoding) const VC: u8 = 0x7;
pub(in crate::selected_form_encoding) const HI: u8 = 0x8;
pub(in crate::selected_form_encoding) const LS: u8 = 0x9;
pub(in crate::selected_form_encoding) const GE: u8 = 0xa;
pub(in crate::selected_form_encoding) const LT: u8 = 0xb;
pub(in crate::selected_form_encoding) const GT: u8 = 0xc;
pub(in crate::selected_form_encoding) const LE: u8 = 0xd;

pub(in crate::selected_form_encoding) const fn rrr(opcode: u32, rd: u8, rn: u8, rm: u8) -> u32 {
    opcode | ((rm as u32) << 16) | ((rn as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn rr(opcode: u32, rd: u8, rn: u8) -> u32 {
    opcode | ((rn as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn rri12(
    opcode: u32,
    rd: u8,
    rn: u8,
    immediate: u16,
) -> u32 {
    opcode | ((immediate as u32) << 10) | ((rn as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn mov(rd: u8, rm: u8) -> u32 {
    0xaa00_03e0 | ((rm as u32) << 16) | rd as u32
}

pub(in crate::selected_form_encoding) const fn movz(rd: u8, immediate: u16, shift: u8) -> u32 {
    0xd280_0000 | ((shift as u32) << 21) | ((immediate as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn movn(rd: u8, immediate: u16, shift: u8) -> u32 {
    0x9280_0000 | ((shift as u32) << 21) | ((immediate as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn movk(rd: u8, immediate: u16, shift: u8) -> u32 {
    0xf280_0000 | ((shift as u32) << 21) | ((immediate as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn cmp_reg(rn: u8, rm: u8) -> u32 {
    0xeb00_001f | ((rm as u32) << 16) | ((rn as u32) << 5)
}

pub(in crate::selected_form_encoding) const fn cmp_imm(wide: bool, rn: u8, immediate: u16) -> u32 {
    (if wide { 0xf100_001f } else { 0x7100_001f }) | ((immediate as u32) << 10) | ((rn as u32) << 5)
}

pub(in crate::selected_form_encoding) const fn msub(rd: u8, rn: u8, rm: u8, ra: u8) -> u32 {
    0x9b00_8000 | ((rm as u32) << 16) | ((ra as u32) << 10) | ((rn as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn csel(rd: u8, rn: u8, rm: u8, cond: u8) -> u32 {
    0x9a80_0000 | ((rm as u32) << 16) | ((cond as u32) << 12) | ((rn as u32) << 5) | rd as u32
}

pub(in crate::selected_form_encoding) const fn b(words: i32) -> u32 {
    0x1400_0000 | ((words as u32) & 0x03ff_ffff)
}

pub(in crate::selected_form_encoding) const fn b_cond(cond: u8, words: i32) -> u32 {
    0x5400_0000 | (((words as u32) & 0x7ffff) << 5) | cond as u32
}

pub(in crate::selected_form_encoding) const fn cbz(rt: u8, words: i32) -> u32 {
    0xb400_0000 | (((words as u32) & 0x7ffff) << 5) | rt as u32
}

pub(in crate::selected_form_encoding) const fn cbnz(rt: u8, words: i32) -> u32 {
    0xb500_0000 | (((words as u32) & 0x7ffff) << 5) | rt as u32
}

pub(in crate::selected_form_encoding) const fn ubfm(
    wide: bool,
    rd: u8,
    rn: u8,
    immr: u8,
    imms: u8,
) -> u32 {
    (if wide { 0xd340_0000 } else { 0x5300_0000 })
        | ((immr as u32) << 16)
        | ((imms as u32) << 10)
        | ((rn as u32) << 5)
        | rd as u32
}

pub(in crate::selected_form_encoding) const fn sbfm(
    wide: bool,
    rd: u8,
    rn: u8,
    immr: u8,
    imms: u8,
) -> u32 {
    (if wide { 0x9340_0000 } else { 0x1300_0000 })
        | ((immr as u32) << 16)
        | ((imms as u32) << 10)
        | ((rn as u32) << 5)
        | rd as u32
}

pub(in crate::selected_form_encoding) const fn ldst_imm(
    opcode: u32,
    rt: u8,
    rn: u8,
    scaled_imm: u32,
) -> u32 {
    opcode | (scaled_imm << 10) | ((rn as u32) << 5) | rt as u32
}

pub(in crate::selected_form_encoding) const fn fmov_to_v(double: bool, vd: u8, rn: u8) -> u32 {
    (if double { 0x9e67_0000 } else { 0x1e27_0000 }) | ((rn as u32) << 5) | vd as u32
}

pub(in crate::selected_form_encoding) const fn fmov_to_g(double: bool, rd: u8, vn: u8) -> u32 {
    (if double { 0x9e66_0000 } else { 0x1e26_0000 }) | ((vn as u32) << 5) | rd as u32
}

// Stack-allocated instruction-word buffer so short multi-word encoders avoid
// intermediate `Vec<u32>` heap allocations before packing into `Vec<u8>`.
pub(in crate::selected_form_encoding) struct WordBuf<const N: usize> {
    words: [u32; N],
    len: usize, // Number of initialized words in `words[..len]`; must stay `<= N`.
}

impl<const N: usize> WordBuf<N> {
    pub(in crate::selected_form_encoding) const fn new() -> Self {
        Self {
            words: [0; N],
            len: 0,
        }
    }

    #[inline]
    pub(in crate::selected_form_encoding) fn push(&mut self, word: u32) {
        self.words[self.len] = word;
        self.len += 1;
    }

    #[inline]
    pub(in crate::selected_form_encoding) fn extend_slice(&mut self, words: &[u32]) {
        let next = self.len + words.len();
        self.words[self.len..next].copy_from_slice(words);
        self.len = next;
    }

    pub(in crate::selected_form_encoding) fn into_bytes(self) -> Vec<u8> {
        to_bytes(&self.words[..self.len])
    }
}

pub(in crate::selected_form_encoding) fn words_to_bytes_16(words: [u32; 4]) -> [u8; 16] {
    let mut output_bytes = [0u8; 16];
    for (index, word) in words.into_iter().enumerate() {
        output_bytes[index * 4..index * 4 + 4].copy_from_slice(&word.to_le_bytes());
    }
    output_bytes
}

pub(in crate::selected_form_encoding) fn words_to_bytes_20(words: [u32; 5]) -> [u8; 20] {
    let mut output_bytes = [0u8; 20];
    for (index, word) in words.into_iter().enumerate() {
        output_bytes[index * 4..index * 4 + 4].copy_from_slice(&word.to_le_bytes());
    }
    output_bytes
}

pub(in crate::selected_form_encoding) fn to_bytes(words: &[u32]) -> Vec<u8> {
    let mut encoded_bytes = Vec::with_capacity(words.len() * 4);
    for &word in words {
        encoded_bytes.extend_from_slice(&word.to_le_bytes());
    }
    encoded_bytes
}

pub(in crate::selected_form_encoding) fn check_bytes(
    actual: &[u8],
    expected: &[u8],
) -> Result<(), Error> {
    if !actual.len().is_multiple_of(4) || actual.len() != expected.len() {
        return Err(Error::MalformedEncoding);
    }
    if actual != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

// Encodes Windows ARM64 `.xdata` unwind records, epilogue scopes, and per-instruction unwind code streams.

use super::*;

const NOP: u8 = 0xe3;
const END: u8 = 0xe4;
const END_C: u8 = 0xe5;
const MAX_CODE_BYTES: usize = u8::MAX as usize * 4;
const MAX_SCALED_OFFSET: u32 = (1 << 18) - 1;

pub(super) struct Arm64CodeBuffer {
    bytes: [u8; MAX_CODE_BYTES],
    len: usize, // Track the logical size even when the complete record would overflow.
}

impl Arm64CodeBuffer {
    pub(super) const fn new() -> Self {
        Self {
            bytes: [NOP; MAX_CODE_BYTES],
            len: 0,
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.len = 0;
    }

    #[inline]
    fn push(&mut self, byte: u8) {
        if self.len < self.bytes.len() {
            self.bytes[self.len] = byte;
        }
        self.len += 1;
    }

    #[inline]
    fn extend_from_slice(&mut self, slice: &[u8]) {
        if self.len < self.bytes.len() {
            let copy = slice.len().min(self.bytes.len() - self.len);
            self.bytes[self.len..self.len + copy].copy_from_slice(&slice[..copy]);
        }
        self.len += slice.len();
    }

    #[inline]
    fn pad_to_word(&mut self, padded_len: usize) {
        let end = padded_len.min(self.bytes.len());
        if self.len < end {
            self.bytes[self.len..end].fill(NOP);
        }
        self.len = padded_len;
    }

    #[inline]
    fn as_slice(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

pub(super) fn append_rows(
    function: &FunctionRange<'_>,
    base_rva: u32,
    xdata: &mut Vec<u8>,
    rows: &mut Vec<PdataRow>,
    codes: &mut Arm64CodeBuffer,
) -> Result<(), Diagnostic> {
    let frame = function.frame;
    if !function.begin.is_multiple_of(4) {
        return Err(unrepresentable(
            "an ARM64 function starting off a 4-byte boundary",
        ));
    }
    let length = function.end.saturating_sub(function.begin);
    if length == 0 || !length.is_multiple_of(4) || length / 4 > MAX_SCALED_OFFSET {
        return Err(unrepresentable(
            "an ARM64 function that is not a nonzero whole number of words below 1 MiB",
        ));
    }
    if !frame.epilogue_offsets.is_empty() && frame.epilogue.is_empty() {
        return Err(unrepresentable(
            "an ARM64 epilogue scope without epilogue unwind steps",
        ));
    }
    let mut previous_offset: Option<u32> = None;
    for &offset in &frame.epilogue_offsets {
        if !offset.is_multiple_of(4) || offset >= length {
            return Err(unrepresentable(
                "an ARM64 epilogue outside its function or off a word boundary",
            ));
        }
        if previous_offset.is_some_and(|previous| offset <= previous) {
            return Err(unrepresentable(
                "unsorted or duplicate ARM64 epilogue offsets",
            ));
        }
        previous_offset = Some(offset);
    }
    let mut output = Fragments {
        base_rva,
        xdata,
        rows,
        origin: function.begin,
        begin: function.begin,
    };
    codes.clear();
    for step in frame.prologue.iter().rev() {
        append_code(step.effect, codes)?;
    }
    let epilogue_index = finish_codes(codes, frame)?;
    if codes.len <= MAX_CODE_BYTES {
        return output.write(function.end, codes, epilogue_index, &frame.epilogue_offsets);
    }
    output.split_prologue(function, codes)
}

fn finish_codes(
    codes: &mut Arm64CodeBuffer,
    frame: &FunctionFrameUnwind,
) -> Result<usize, Diagnostic> {
    codes.push(END);
    let epilogue_index = codes.len;
    if !frame.epilogue_offsets.is_empty() {
        for step in &frame.epilogue {
            append_code(step.effect, codes)?;
        }
        codes.push(END);
    }
    Ok(epilogue_index)
}

struct Fragments<'a> {
    base_rva: u32,
    xdata: &'a mut Vec<u8>,
    rows: &'a mut Vec<PdataRow>,
    origin: u32,
    begin: u32,
}

impl Fragments<'_> {
    // Keep the longest ordinary prologue that fits. For the rest, a PC
    // before a stack adjustment still sees the old SP, while the next PC
    // sees the new one. Split at instruction *ends*, never at probe loads.
    // Each continuation has zero local prologue instructions (end_c) and
    // a phantom prologue describing just its already-established frame.
    fn split_prologue(
        &mut self,
        function: &FunctionRange<'_>,
        codes: &mut Arm64CodeBuffer,
    ) -> Result<(), Diagnostic> {
        let frame = function.frame;
        let body = frame
            .epilogue_offsets
            .first()
            .copied()
            .unwrap_or(function.end - function.begin);
        let mut prefix = 0;
        codes.clear();
        for (index, step) in frame.prologue.iter().enumerate() {
            if step.end_offset as usize != (index + 1) * 4 || step.end_offset > body {
                return Err(unrepresentable(
                    "an invalid ARM64 prologue instruction boundary",
                ));
            }
            if codes.len < MAX_CODE_BYTES {
                append_code(step.effect, codes)?;
                if codes.len < MAX_CODE_BYTES {
                    prefix += 1;
                }
            }
        }
        if prefix == 0
            || frame
                .prologue
                .last()
                .is_some_and(|step| step.end_offset == function.end - function.begin)
        {
            return Err(unrepresentable(
                "an ARM64 function without room for a continuation",
            ));
        }
        let (initial, remaining) = frame.prologue.split_at(prefix);
        let mut established = Vec::new();
        codes.clear();
        for step in initial.iter().rev() {
            append_code(step.effect, codes)?;
        }
        codes.push(END);
        self.write(
            function.begin + initial[prefix - 1].end_offset,
            codes,
            0,
            &[],
        )?;
        for step in initial {
            establish(&mut established, step.effect);
        }
        for step in remaining {
            if step.effect == FrameProtocolEffect::Unchanged {
                continue;
            }
            phantom_prologue(codes, &established)?;
            codes.push(END);
            self.write(function.begin + step.end_offset, codes, 0, &[])?;
            establish(&mut established, step.effect);
        }
        phantom_prologue(codes, &established)?;
        let epilogue_index = finish_codes(codes, frame)?;
        self.write(function.end, codes, epilogue_index, &frame.epilogue_offsets)
    }

    fn write(
        &mut self,
        end: u32,
        codes: &mut Arm64CodeBuffer,
        epilogue_index: usize,
        epilogue_offsets: &[u32],
    ) -> Result<(), Diagnostic> {
        let info = rva(self.base_rva, self.xdata.len())?;
        let length = end - self.begin;
        let xdata = &mut *self.xdata;
        let code_words = codes.len.div_ceil(4);
        let epilogue_count = epilogue_offsets.len();
        // Inline header fields are 5 bits wide (max 31); exceeding either count
        // zeroes both inline fields and appends the 32-bit extension word.
        let extended = epilogue_count > 31 || code_words > 31;
        let mut header = length / 4;
        if !extended {
            header |= (epilogue_count as u32) << 22 | (code_words as u32) << 27;
        }
        let padded_len = code_words * 4;
        let words = if extended {
            Some(
                u8::try_from(code_words)
                    .map_err(|_| unrepresentable("more than 255 ARM64 unwind code words"))?,
            )
        } else {
            None
        };
        let epilogues = if extended {
            Some(
                u16::try_from(epilogue_count)
                    .map_err(|_| unrepresentable("more than 65535 ARM64 epilogues"))?,
            )
        } else {
            None
        };
        codes.pad_to_word(padded_len);
        xdata.reserve(4 + usize::from(extended) * 4 + epilogue_count * 4 + padded_len);
        write_u32(xdata, header);
        if let (Some(epilogues), Some(words)) = (epilogues, words) {
            write_u32(xdata, u32::from(epilogues) | u32::from(words) << 16);
        }
        for &offset in epilogue_offsets {
            write_u32(
                xdata,
                ((offset - (self.begin - self.origin)) / 4) | ((epilogue_index as u32) << 22),
            );
        }
        xdata.extend_from_slice(codes.as_slice());
        self.rows.push(PdataRow {
            begin: self.begin,
            end,
            unwind: info,
            parent_offset: None,
        });
        self.begin = end;
        Ok(())
    }
}

// Coalesce only completed allocations at the same save depth. A register
// save separates two different SP-relative bases and must stay between them.
fn establish(effects: &mut Vec<FrameProtocolEffect>, effect: FrameProtocolEffect) {
    if effect == FrameProtocolEffect::Unchanged {
        return;
    }
    if let FrameProtocolEffect::AdjustStack { bytes } = effect
        && let Some(FrameProtocolEffect::AdjustStack { bytes: prior }) = effects.last_mut()
        && let Some(total) = prior.checked_add(bytes)
        && total < (1 << 28)
    {
        *prior = total;
        return;
    }
    effects.push(effect);
}

fn phantom_prologue(
    codes: &mut Arm64CodeBuffer,
    established: &[FrameProtocolEffect],
) -> Result<(), Diagnostic> {
    codes.clear();
    codes.push(END_C);
    for &effect in established.iter().rev() {
        append_code(effect, codes)?;
    }
    Ok(())
}

fn append_code(effect: FrameProtocolEffect, codes: &mut Arm64CodeBuffer) -> Result<(), Diagnostic> {
    match effect {
        FrameProtocolEffect::Unchanged => codes.push(NOP),
        FrameProtocolEffect::AdjustStack { bytes } => {
            if bytes == 0 || !bytes.is_multiple_of(16) {
                return Err(unrepresentable("an ARM64 stack adjustment off 16 bytes"));
            }
            let units = bytes / 16;
            if units < 32 {
                codes.push(units as u8);
            } else if units < 1 << 11 {
                codes.extend_from_slice(&[0xc0 | (units >> 8) as u8, units as u8]);
            } else if units < 1 << 24 {
                codes.extend_from_slice(&[
                    0xe0,
                    (units >> 16) as u8,
                    (units >> 8) as u8,
                    units as u8,
                ]);
            } else {
                return Err(unrepresentable(
                    "an ARM64 stack adjustment of 256 MiB or more",
                ));
            }
        }
        FrameProtocolEffect::Register {
            register,
            frame_offset_bytes,
        } => {
            // ARM64 `save_reg`/`save_freg` carry a 6-bit offset scaled by 8 bytes (max 63 * 8 = 504).
            if !frame_offset_bytes.is_multiple_of(8) || frame_offset_bytes > 504 {
                return Err(unrepresentable(
                    "an ARM64 register saved more than 504 bytes above the stack pointer",
                ));
            }
            let scaled = (frame_offset_bytes / 8) as u8;
            match register {
                // save_reg: 110100xx'xxzzzzzz, x(19 + X) at [sp + Z * 8].
                MachineRegister::Aarch64X(number @ 19..=30) => {
                    let index = number - 19;
                    codes.extend_from_slice(&[0xd0 | (index >> 2), (index & 3) << 6 | scaled]);
                }
                // save_freg: 1101110x'xxzzzzzz, d(8 + X) at [sp + Z * 8].
                MachineRegister::Aarch64V(number @ 8..=15) => {
                    let index = number - 8;
                    codes.extend_from_slice(&[0xdc | (index >> 2), (index & 3) << 6 | scaled]);
                }
                MachineRegister::Aarch64X(_)
                | MachineRegister::Aarch64V(_)
                | MachineRegister::X86Rax
                | MachineRegister::X86Rcx
                | MachineRegister::X86Rdx
                | MachineRegister::X86Rbx
                | MachineRegister::X86Rsp
                | MachineRegister::X86Rbp
                | MachineRegister::X86Rsi
                | MachineRegister::X86Rdi
                | MachineRegister::X86R8
                | MachineRegister::X86R9
                | MachineRegister::X86R10
                | MachineRegister::X86R11
                | MachineRegister::X86R12
                | MachineRegister::X86R13
                | MachineRegister::X86R14
                | MachineRegister::X86R15
                | MachineRegister::X86Xmm(_)
                | MachineRegister::Alpha(_)
                | MachineRegister::RiscvX(_)
                | MachineRegister::RiscvF(_) => {
                    return Err(unrepresentable(
                        "an ARM64 saved register outside x19-x30 and d8-d15",
                    ));
                }
            }
        }
        FrameProtocolEffect::RegisterPair {
            first,
            second,
            frame_offset_bytes,
        } => {
            // ARM64 `save_reg`/`save_freg` carry a 6-bit offset scaled by 8 bytes (max 63 * 8 = 504).
            if !frame_offset_bytes.is_multiple_of(8) || frame_offset_bytes > 504 {
                return Err(unrepresentable(
                    "an ARM64 register pair saved more than 504 bytes above the stack pointer",
                ));
            }
            let scaled = (frame_offset_bytes / 8) as u8;
            match (first, second) {
                // save_fplr: 01zzzzzz, (x29, x30) at [sp + Z * 8].
                (MachineRegister::Aarch64X(29), MachineRegister::Aarch64X(30)) => {
                    codes.push(0x40 | scaled);
                }
                // save_regp: 110010xx'xxzzzzzz, (x(19 + X), x(20 + X)) at [sp + Z * 8].
                (MachineRegister::Aarch64X(first @ 19..=27), MachineRegister::Aarch64X(second))
                    if second == first + 1 =>
                {
                    let index = first - 19;
                    codes.extend_from_slice(&[0xc8 | (index >> 2), (index & 3) << 6 | scaled]);
                }
                // save_lrpair: 1101011x'xxzzzzzz, (x(19 + 2 * X), x30) at [sp + Z * 8].
                (MachineRegister::Aarch64X(first @ 19..=27), MachineRegister::Aarch64X(30))
                    if (first - 19).is_multiple_of(2) =>
                {
                    let index = (first - 19) / 2;
                    codes.extend_from_slice(&[0xd6 | (index >> 2), (index & 3) << 6 | scaled]);
                }
                // save_fregp: 1101100x'xxzzzzzz, (d(8 + X), d(9 + X)) at [sp + Z * 8].
                (MachineRegister::Aarch64V(first @ 8..=14), MachineRegister::Aarch64V(second))
                    if second == first + 1 =>
                {
                    let index = first - 8;
                    codes.extend_from_slice(&[0xd8 | (index >> 2), (index & 3) << 6 | scaled]);
                }
                _ => {
                    return Err(unrepresentable(
                        "an ARM64 saved register pair outside consecutive x19-x28, odd x19-x27/x30, x29/x30, or d8-d15",
                    ));
                }
            }
        }
        FrameProtocolEffect::PushPopRegister { .. } => {
            return Err(unrepresentable("a single-register push/pop on ARM64"));
        }
    }
    Ok(())
}

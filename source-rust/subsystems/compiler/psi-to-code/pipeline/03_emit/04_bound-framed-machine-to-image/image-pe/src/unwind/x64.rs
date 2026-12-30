// Encodes Windows x64 `UNWIND_INFO` version 1 records and chained `.pdata` rows for prologues longer than 255 bytes.

use super::*;

const UWOP_PUSH_NONVOL: u8 = 0;
const UWOP_ALLOC_LARGE: u8 = 1;
const UWOP_ALLOC_SMALL: u8 = 2;
const UWOP_SAVE_NONVOL: u8 = 4;
const UWOP_SAVE_NONVOL_FAR: u8 = 5;
const UWOP_SAVE_XMM128: u8 = 8;
const UWOP_SAVE_XMM128_FAR: u8 = 9;
const UNW_FLAG_CHAININFO: u8 = 4;
const MAX_PROLOG_BYTES: u32 = 255;

pub(super) struct X64SlotScratch {
    slots: [u16; 255], // `CountOfCodes` in `UNWIND_INFO` is a `u8`, capping one record at 255 16-bit slots.
    len: usize,
}

impl X64SlotScratch {
    pub(super) const fn new() -> Self {
        Self {
            slots: [0; 255],
            len: 0,
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.len = 0;
    }

    #[inline]
    fn push_slots(&mut self, words: &[u16]) -> Result<(), Diagnostic> {
        let end = self.len + words.len();
        if end > self.slots.len() {
            return Err(unrepresentable("more than 255 x64 unwind code slots"));
        }
        self.slots[self.len..end].copy_from_slice(words);
        self.len = end;
        Ok(())
    }

    #[inline]
    fn as_slice(&self) -> &[u16] {
        &self.slots[..self.len]
    }
}

pub(super) fn append_rows(
    function: &FunctionRange<'_>,
    base_rva: u32,
    xdata: &mut Vec<u8>,
    rows: &mut Vec<PdataRow>,
    scratch: &mut X64SlotScratch,
) -> Result<(), Diagnostic> {
    let function_length = function
        .end
        .checked_sub(function.begin)
        .filter(|&len| len > 0)
        .ok_or_else(|| unrepresentable("an empty x64 unwind region"))?;
    let mut prev_end_offset = 0_u32;
    for step in &function.frame.prologue {
        if step.end_offset < prev_end_offset || step.end_offset > function_length {
            return Err(unrepresentable(
                "out-of-order or out-of-bounds x64 prologue unwind steps",
            ));
        }
        prev_end_offset = step.end_offset;
    }
    let mut region_start = 0_u32;
    let mut remaining = function.frame.prologue.as_slice();
    let mut parent: Option<(u32, u32, u32)> = None;
    loop {
        let take = remaining
            .iter()
            .take_while(|step| {
                step.end_offset
                    .checked_sub(region_start)
                    .is_some_and(|delta| delta <= MAX_PROLOG_BYTES)
            })
            .count();
        if take == 0 && !remaining.is_empty() {
            return Err(unrepresentable(
                "an x64 prologue instruction longer than 255 bytes",
            ));
        }
        let (region, rest) = remaining.split_at(take);
        let region_end = region.last().map_or(region_start, |step| step.end_offset);
        let begin = function
            .begin
            .checked_add(region_start)
            .ok_or_else(|| unrepresentable("a function beyond 4 GiB"))?;
        let end = if rest.is_empty() {
            function.end
        } else {
            function
                .begin
                .checked_add(region_end)
                .ok_or_else(|| unrepresentable("a function beyond 4 GiB"))?
        };
        if end <= begin {
            return Err(unrepresentable("an empty x64 unwind region"));
        }
        let info = rva(base_rva, xdata.len())?;
        append_unwind_info(region, region_start, region_end, parent, xdata, scratch)?;
        rows.push(PdataRow {
            begin,
            end,
            unwind: info,
            parent_offset: parent.map(|_| xdata.len() - 4),
        });
        if rest.is_empty() {
            return Ok(());
        }
        parent = Some((begin, end, info));
        region_start = region_end;
        remaining = rest;
    }
}

fn append_unwind_info(
    steps: &[FrameProtocolStep],
    region_start: u32,
    region_end: u32,
    parent: Option<(u32, u32, u32)>,
    xdata: &mut Vec<u8>,
    scratch: &mut X64SlotScratch,
) -> Result<(), Diagnostic> {
    // Codes run in reverse prologue order: the unwinder undoes the last
    // instruction first and skips codes whose offset it has not reached.
    scratch.clear();
    for step in steps.iter().rev() {
        let offset = u16::from((step.end_offset - region_start) as u8);
        match step.effect {
            FrameProtocolEffect::Unchanged => {}
            FrameProtocolEffect::AdjustStack { bytes } => {
                if bytes == 0 {
                    return Err(unrepresentable("a zero-byte x64 stack adjustment"));
                }
                if bytes.is_multiple_of(8) && bytes <= 128 {
                    scratch.push_slots(&[code(offset, UWOP_ALLOC_SMALL, (bytes / 8 - 1) as u8)])?;
                } else if bytes.is_multiple_of(8) && bytes / 8 <= u32::from(u16::MAX) {
                    scratch.push_slots(&[code(offset, UWOP_ALLOC_LARGE, 0), (bytes / 8) as u16])?;
                } else {
                    scratch.push_slots(&[
                        code(offset, UWOP_ALLOC_LARGE, 1),
                        bytes as u16,
                        (bytes >> 16) as u16,
                    ])?;
                }
            }
            FrameProtocolEffect::Register {
                register,
                frame_offset_bytes,
            } => {
                if let MachineRegister::X86Xmm(number @ 0..=15) = register {
                    if frame_offset_bytes.is_multiple_of(16)
                        && frame_offset_bytes / 16 <= u32::from(u16::MAX)
                    {
                        scratch.push_slots(&[
                            code(offset, UWOP_SAVE_XMM128, number),
                            (frame_offset_bytes / 16) as u16,
                        ])?;
                    } else {
                        scratch.push_slots(&[
                            code(offset, UWOP_SAVE_XMM128_FAR, number),
                            frame_offset_bytes as u16,
                            (frame_offset_bytes >> 16) as u16,
                        ])?;
                    }
                } else {
                    let number = general_register(register)?;
                    if frame_offset_bytes.is_multiple_of(8)
                        && frame_offset_bytes / 8 <= u32::from(u16::MAX)
                    {
                        scratch.push_slots(&[
                            code(offset, UWOP_SAVE_NONVOL, number),
                            (frame_offset_bytes / 8) as u16,
                        ])?;
                    } else {
                        scratch.push_slots(&[
                            code(offset, UWOP_SAVE_NONVOL_FAR, number),
                            frame_offset_bytes as u16,
                            (frame_offset_bytes >> 16) as u16,
                        ])?;
                    }
                }
            }
            FrameProtocolEffect::PushPopRegister { register } => {
                let number = general_register(register)?;
                scratch.push_slots(&[code(offset, UWOP_PUSH_NONVOL, number)])?;
            }
            FrameProtocolEffect::RegisterPair { .. } => {
                return Err(unrepresentable("a paired register save on x64"));
            }
        }
    }
    let slots = scratch.as_slice();
    let slot_len = slots.len();
    let count = slot_len as u8;
    let flags = if parent.is_some() {
        UNW_FLAG_CHAININFO
    } else {
        0
    };
    let odd_pad = (slot_len & 1) * 2;
    let chain_bytes = if parent.is_some() { 12 } else { 0 };
    xdata.reserve(4 + slot_len * 2 + odd_pad + chain_bytes);
    xdata.push(1 | (flags << 3));
    xdata.push((region_end - region_start) as u8);
    xdata.push(count);
    xdata.push(0);
    for &slot in slots {
        xdata.extend_from_slice(&slot.to_le_bytes());
    }
    // `UNWIND_INFO` pads an odd slot count with one zero `u16` so the chained
    // parent `RUNTIME_FUNCTION` (if present) starts on a 4-byte boundary.
    if slot_len & 1 == 1 {
        xdata.extend_from_slice(&[0, 0]);
    }
    if let Some((begin, end, info)) = parent {
        write_u32(xdata, begin);
        write_u32(xdata, end);
        write_u32(xdata, info);
    }
    Ok(())
}

const fn code(offset: u16, operation: u8, info: u8) -> u16 {
    offset | ((operation | (info << 4)) as u16) << 8
}

/// x64 unwind codes number registers by their instruction encoding.
fn general_register(register: MachineRegister) -> Result<u8, Diagnostic> {
    use MachineRegister as R;
    Ok(match register {
        R::X86Rax => 0,
        R::X86Rcx => 1,
        R::X86Rdx => 2,
        R::X86Rbx => 3,
        R::X86Rbp => 5,
        R::X86Rsi => 6,
        R::X86Rdi => 7,
        R::X86R8 => 8,
        R::X86R9 => 9,
        R::X86R10 => 10,
        R::X86R11 => 11,
        R::X86R12 => 12,
        R::X86R13 => 13,
        R::X86R14 => 14,
        R::X86R15 => 15,
        R::X86Rsp
        | R::X86Xmm(_)
        | R::Aarch64X(_)
        | R::Aarch64V(_)
        | R::Alpha(_)
        | R::RiscvX(_)
        | R::RiscvF(_) => {
            return Err(unrepresentable(
                "a saved register outside the x64 integer file",
            ));
        }
    })
}

//! Local x86-64 post-allocation peephole pass for `post_alloc_opt`.
//!
//! Runs over straight-line non-control-flow instruction regions before local
//! latency scheduling and `frame_application::patch_branches`. Every rewrite
//! preserves exact register and `RFLAGS` semantics:
//! 1. Elide redundant `test r64, r64` immediately after 64-bit `and`/`or`/`xor`
//!    writing the exact same register (identical SF/ZF/PF and CF=OF=0).
//! 2. Rewrite `mov r32, 0` (5–6 bytes) to `xor r32, r32` (2–3 bytes, zero-cycle
//!    dependency breaker) when `RFLAGS` is provably overwritten before any read.
//! 3. Collapse double-negation `sete r8; movzbl r8, r32; test r64, r64; sete r8;
//!    movzbl r8, r32` into `setne r8; movzbl r8, r32` when `RFLAGS` is dead.

use super::aarch64_decode::REG_FLAGS;
use super::x86_decode::decode_x86_64;
use machine_code::FunctionFragmentInstructionSpan;

/// Apply sound local x86-64 peepholes in place across a straight-line region.
/// Returns `true` if any instruction bytes were modified or cleared.
pub(super) fn optimize_x86_64_region(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
) -> bool {
    let mut changed = false;
    let len = region.len();
    let mut flags_cursor = FlagsLivenessCursor::default();

    // Pass 1: Collapse `sete; movzbl; test; sete; movzbl` -> `setne; movzbl`
    // and elide redundant `test r64, r64` after `and`/`or`/`xor` into `r64`.
    let mut i = 0;
    while i < len {
        if region[i].bytes.is_empty() {
            i += 1;
            continue;
        }
        // Double-negation collapse: 5 consecutive instructions.
        if i + 4 < len
            && let Some(r) = match_sete_r8(&region[i].bytes)
            && match_movzbl_same_reg(&region[i + 1].bytes, r)
            && match_test_r64_self(&region[i + 2].bytes) == Some(r)
            && match_sete_r8(&region[i + 3].bytes) == Some(r)
            && match_movzbl_same_reg(&region[i + 4].bytes, r)
            && flags_cursor.is_dead_from(region, i + 5, flags_dead_at_end)
        {
            flip_sete_to_setne(&mut region[i].bytes);
            region[i + 2].bytes.clear();
            region[i + 3].bytes.clear();
            region[i + 4].bytes.clear();
            changed = true;
            i += 5;
            continue;
        }
        // Redundant `test r64, r64` after `and`/`or`/`xor` into `r64`.
        if i + 1 < len
            && !region[i + 1].bytes.is_empty()
            && let Some(dst) = match_logic64_reg_dst(&region[i].bytes)
            && match_test_r64_self(&region[i + 1].bytes) == Some(dst)
        {
            region[i + 1].bytes.clear();
            changed = true;
            i += 2;
            continue;
        }
        // `mov r32, 0` -> `xor r32, r32` when flags are dead.
        if let Some(dst) = match_mov_r32_zero(&region[i].bytes)
            && flags_cursor.is_dead_from(region, i + 1, flags_dead_at_end)
        {
            encode_xor_r32_self(dst, &mut region[i].bytes);
            changed = true;
        }
        i += 1;
    }

    changed
}

/// Forward-scanning cursor tracking the next instruction in `region` that
/// either reads, writes, or acts as a barrier for `RFLAGS`. Keeps `RFLAGS`
/// liveness checks linear across the whole region with zero allocations.
#[derive(Default)]
struct FlagsLivenessCursor {
    valid: bool,
    scan_start: usize,
    next_event: usize,
    dead_before_event: bool,
}

impl FlagsLivenessCursor {
    /// Returns `true` if `RFLAGS` is unconditionally overwritten by some later
    /// instruction in `region[start..]` before any instruction that reads
    /// `RFLAGS` or is a scheduling barrier.
    fn is_dead_from(
        &mut self,
        region: &[FunctionFragmentInstructionSpan],
        start: usize,
        flags_dead_at_end: bool,
    ) -> bool {
        if self.valid && start >= self.scan_start && start <= self.next_event {
            return self.dead_before_event;
        }
        self.valid = true;
        self.scan_start = start;
        for (offset, row) in region[start..].iter().enumerate() {
            if row.bytes.is_empty() {
                continue;
            }
            let d = decode_x86_64(&row.bytes);
            if d.is_barrier || (d.reads & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = false;
                return false;
            }
            if (d.writes & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = true;
                return true;
            }
        }
        self.next_event = region.len();
        self.dead_before_event = flags_dead_at_end;
        flags_dead_at_end
    }
}

/// Match 64-bit `and`/`or`/`xor` whose destination is a GPR `0..15`.
fn match_logic64_reg_dst(bytes: &[u8]) -> Option<u8> {
    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 {
        return None;
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let op = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    match op {
        // `and`/`or`/`xor r64, imm8` (`0x83 /4, /1, /6`)
        0x83 if bytes.len() == 4 && rex_r == 0 => {
            let subop = (modrm >> 3) & 7;
            if matches!(subop, 1 | 4 | 6) {
                Some((modrm & 7) | rex_b)
            } else {
                None
            }
        }
        // `and`/`or`/`xor r64, imm32` (`0x81 /4, /1, /6`)
        0x81 if bytes.len() == 7 && rex_r == 0 => {
            let subop = (modrm >> 3) & 7;
            if matches!(subop, 1 | 4 | 6) {
                Some((modrm & 7) | rex_b)
            } else {
                None
            }
        }
        // `and`/`or`/`xor r/m64, r64` (`0x21`, `0x09`, `0x31`)
        0x21 | 0x09 | 0x31 if bytes.len() == 3 => Some((modrm & 7) | rex_b),
        // `and`/`or`/`xor r64, r/m64` (`0x23`, `0x0b`, `0x33`)
        0x23 | 0x0b | 0x33 if bytes.len() == 3 => Some(((modrm >> 3) & 7) | rex_r),
        _ => None,
    }
}

/// Match `test r64, r64` (`REX.W 0x85 /r` with `mod == 3 && reg == rm`).
fn match_test_r64_self(bytes: &[u8]) -> Option<u8> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || bytes[1] != 0x85 {
        return None;
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    if reg == rm { Some(reg) } else { None }
}

/// Match `mov r32, 0` (`b8..bf 00 00 00 00` or `41 b8..bf 00 00 00 00`).
fn match_mov_r32_zero(bytes: &[u8]) -> Option<u8> {
    match bytes {
        [op @ 0xb8..=0xbf, 0, 0, 0, 0] => Some(op - 0xb8),
        [0x41, op @ 0xb8..=0xbf, 0, 0, 0, 0] => Some(8 + (op - 0xb8)),
        _ => None,
    }
}

fn encode_xor_r32_self(reg: u8, out: &mut Vec<u8>) {
    let low = reg & 7;
    let modrm = 0xc0 | (low << 3) | low;
    out.clear();
    if reg >= 8 {
        out.extend_from_slice(&[0x45, 0x31, modrm]);
    } else {
        out.extend_from_slice(&[0x31, modrm]);
    }
}

/// Match `sete r8` (`[0x40|0x41]? 0x0f 0x94 /0` with `mod == 3`).
fn match_sete_r8(bytes: &[u8]) -> Option<u8> {
    let (rex_b, rest) = match bytes {
        [0x0f, 0x94, modrm] => (0u8, *modrm),
        [rex @ (0x40 | 0x41), 0x0f, 0x94, modrm] => ((rex & 1) << 3, *modrm),
        _ => return None,
    };
    if (rest >> 6) != 3 || ((rest >> 3) & 7) != 0 {
        return None;
    }
    let reg = (rest & 7) | rex_b;
    // Without REX, rm 4..7 refers to ah/ch/dh/bh; only match spl/bpl/sil/dil with REX.
    if bytes.len() == 3 && reg >= 4 {
        return None;
    }
    Some(reg)
}

fn flip_sete_to_setne(bytes: &mut [u8]) {
    if bytes.len() == 3 {
        bytes[1] = 0x95;
    } else if bytes.len() == 4 {
        bytes[2] = 0x95;
    }
}

/// Match `movzbl r8, r32` where source and destination are the same register `target`.
fn match_movzbl_same_reg(bytes: &[u8], target: u8) -> bool {
    let (rex_r, rex_b, modrm) = match bytes {
        [0x0f, 0xb6, m] => {
            if target >= 4 {
                return false;
            }
            (0u8, 0u8, *m)
        }
        [rex, 0x0f, 0xb6, m] if (*rex & 0xf0) == 0x40 && (*rex & 0x0a) == 0 => {
            (((*rex >> 2) & 1) << 3, (*rex & 1) << 3, *m)
        }
        _ => return false,
    };
    if (modrm >> 6) != 3 {
        return false;
    }
    let reg = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    reg == target && rm == target
}

// Multi-limb carry fusion (`setb; movzbl; lea/sub` -> `adc`/`sbb`).

use super::codec::{
    EncodedInsn16, FlagsLivenessCursor, encode_mov_r64_r64, is_gpr_dead_from, match_lea64,
    match_mov_r64_r64, match_movzbl_same_reg, match_setcc_r8, next_non_empty,
};
use crate::post_alloc_opt::aarch64::decode::REG_FLAGS;
use machine_code::FunctionFragmentInstructionSpan;

// Recognize the adjacent high limb before and after scheduling. The decoder
// tracks the implicit carry input so the scheduler respects its producer.
pub(in crate::post_alloc_opt) fn fuse_carry(
    rows: &mut [FunctionFragmentInstructionSpan],
    flags_dead: bool,
    live: u16,
) -> bool {
    let mut changed = false;
    for i in 0..rows.len() {
        let bytes = &rows[i].bytes;
        let n = if bytes.first() == Some(&0x0f) { 3 } else { 4 };
        let Some(tmp) = bytes.get(..n).and_then(|b| match_setcc_r8(b, 0x92)) else {
            continue;
        };
        let z = if bytes.len() == n {
            let Some(z) = next_non_empty(rows, i + 1) else {
                continue;
            };
            if !match_movzbl_same_reg(&rows[z].bytes, tmp) {
                continue;
            }
            z
        } else if match_movzbl_same_reg(&bytes[n..], tmp) {
            i
        } else {
            continue;
        };
        let Some(first) = next_non_empty(rows, z + 1) else {
            continue;
        };
        let Some(j) = carry_consumer(rows, first, tmp) else {
            continue;
        };
        // A zero high operand leaves just a carry increment or decrement.
        let single = if let Some((dst, l, r)) = sum(&rows[j].bytes)
            && (l == tmp || r == tmp)
        {
            Some((dst, if l == tmp { r } else { l }, 0xd0))
        } else if let Some((t, h)) = sub_regs(&rows[j].bytes)
            && t == tmp
        {
            Some((h, h, 0xd8))
        } else {
            None
        };
        if let Some((dst, src, opcode)) = single
            && (src == dst || first == j)
            && src != tmp
            && ![src, dst, tmp].contains(&4)
            && (dst == tmp || is_gpr_dead_from(rows, j + 1, tmp, live))
            && FlagsLivenessCursor::default().is_dead_from(rows, j + 1, flags_dead)
        {
            rows[i].bytes.clear();
            if src == dst {
                rows[z].bytes.clear();
            } else {
                encode_mov_r64_r64(src, dst).write_into(&mut rows[z].bytes);
            }
            EncodedInsn16::from_slice(&[0x48 | (dst >> 3), 0x83, opcode | (dst & 7), 0])
                .write_into(&mut rows[j].bytes);
            changed = true;
            continue;
        }
        let Some(k) = carry_consumer(rows, j + 1, tmp) else {
            continue;
        };
        let a = &rows[j].bytes;
        let b = &rows[k].bytes;
        let (op, h, x, dst) = if let (Some((h, l, r)), Some((dst, u, v))) = (sum(a), sum(b)) {
            if !((u == h && v == tmp) || (u == tmp && v == h)) {
                continue;
            }
            // A three-address LEA may place the partial sum in a fresh
            // register. Adjacent sums can accumulate directly into dst.
            // Neither the partial sum nor the carry byte may escape.
            if h != l
                && h != r
                && ![tmp, h, l, r, dst].contains(&4)
                && ![h, l, r].contains(&tmp)
                && next_non_empty(rows, j + 1) == Some(k)
                && (dst == tmp || is_gpr_dead_from(rows, k + 1, tmp, live))
                && (dst == h || is_gpr_dead_from(rows, k + 1, h, live))
                && FlagsLivenessCursor::default().is_dead_from(rows, k + 1, flags_dead)
            {
                let (base, addend) = if dst == r { (r, l) } else { (l, r) };
                let mut adc = encode_mov_r64_r64(addend, dst);
                adc.bytes[1] = 0x11;
                rows[i].bytes.clear();
                rows[z].bytes.clear();
                if base == dst {
                    rows[j].bytes.clear();
                } else {
                    encode_mov_r64_r64(base, dst).write_into(&mut rows[j].bytes);
                }
                adc.write_into(&mut rows[k].bytes);
                changed = true;
                continue;
            }
            let x = if l == h {
                r
            } else if r == h {
                l
            } else {
                continue;
            };
            (0x11, h, x, dst)
        } else if let (Some((x, h)), Some((t, d))) = (sub_regs(a), sub_regs(b)) {
            if d != h || t != tmp {
                continue;
            }
            (0x19, h, x, h)
        } else {
            continue;
        };
        // The high result changes at j. No intervening instruction
        // may read or overwrite the intermediate value.
        if rows[j + 1..k]
            .iter()
            .filter(|r| !r.bytes.is_empty())
            .any(|r| {
                let d = crate::post_alloc_opt::x86::decode::decode_liveness(&r.bytes);
                (d.reads | d.writes) & (1u128 << h) != 0
            })
        {
            continue;
        }
        if [tmp, h, x, dst].contains(&4)
            || tmp == h
            || tmp == x
            || (dst != tmp && !is_gpr_dead_from(rows, k + 1, tmp, live))
            || (dst != h && !is_gpr_dead_from(rows, k + 1, h, live))
            || !FlagsLivenessCursor::default().is_dead_from(rows, k + 1, flags_dead)
        {
            continue;
        }
        let mut fused = encode_mov_r64_r64(x, h);
        fused.bytes[1] = op;
        rows[i].bytes.clear();
        rows[z].bytes.clear();
        fused.write_into(&mut rows[j].bytes);
        if dst == h {
            rows[k].bytes.clear();
        } else {
            encode_mov_r64_r64(h, dst).write_into(&mut rows[k].bytes);
        }
        changed = true;
    }
    changed
}
/// Follow the carry through unrelated reloads and stores. Never cross
/// an unknown encoding, flag access, or use/definition of the carry byte.
/// Bound the search even in heavily spilled arithmetic blocks.
pub(super) fn carry_consumer(
    rows: &[FunctionFragmentInstructionSpan],
    start: usize,
    tmp: u8,
) -> Option<usize> {
    let protected = REG_FLAGS | (1u128 << tmp);
    for (offset, row) in rows[start..].iter().take(12).enumerate() {
        if row.bytes.is_empty() {
            continue;
        }
        if sum(&row.bytes).is_some() || sub_regs(&row.bytes).is_some() {
            return Some(start + offset);
        }
        let d = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if d.is_barrier || (d.reads | d.writes) & protected != 0 {
            return None;
        }
    }
    None
}
pub(super) fn sum(bytes: &[u8]) -> Option<(u8, u8, u8)> {
    let (dst, a) = match_lea64(bytes)?;
    let sib = a.sib?;
    let index = ((sib >> 3) & 7) | (a.rex_x << 3);
    if sib >> 6 != 0 || index == 4 || a.disp != [0; 4] || (a.mod_bits == 0 && sib & 7 == 5) {
        return None;
    }
    Some((dst, (sib & 7) | (a.rex_b << 3), index))
}
pub(super) fn sub_regs(bytes: &[u8]) -> Option<(u8, u8)> {
    let &[rex, op, m] = bytes else { return None };
    match_mov_r64_r64(&[
        rex,
        match op {
            0x29 => 0x89,
            0x2b => 0x8b,
            _ => return None,
        },
        m,
    ])
}

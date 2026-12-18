//! Unroll short straight-line NEON loops only when the exact trip count
//! is proved. Keep memory accesses in program order. There is no tail.
use super::aarch64_control::guard;
use super::aarch64_decode::{REG_FLAGS, read_u32_le};
use super::aarch64_ramp::registers;
use super::spill_reload::SuccessorGraph;
use super::{ForeignSiteSet, has_instruction_boundary};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentConditionalBranchPredicate as Predicate,
};

fn body(
    f: &FunctionFragment,
    edges: &SuccessorGraph,
    h: usize,
    free: u32,
) -> Option<(usize, usize, Vec<u8>)> {
    let blocks = &f.blocks;
    let header = &blocks[h];
    let (cmp, cond) = guard(header)?;
    if cond.predicate != Predicate::U64GreaterOrEqualV1
        || header.instructions.len() != 2
        || cmp & 0xffc0_001f != 0xf100_001f
        || (cmp >> 10) & 4095 < 8
        || cmp & (3 << 10) != 0
    {
        return None;
    }
    let reg = (cmp >> 5) & 31;
    if reg == 31 {
        return None;
    }
    let &[_, first] = edges.of(h) else {
        return None;
    };
    if blocks[first as usize].block != cond.when_fallthrough_block {
        return None;
    }
    let mut path = vec![h];
    let mut next = first as usize;
    let mut bytes = Vec::new();
    let mut last = None;
    let mut vector = false;
    let mut sites = ForeignSiteSet::default();
    while next != h {
        if path.len() > 8 || next == 0 || path.contains(&next) {
            return None;
        }
        path.push(next);
        let rows = &blocks[next].instructions;
        sites.populate_from_rows(rows);
        let (end, rows) = rows.split_last()?;
        if !matches!(end.branch.as_deref(), Some(Branch::Jump(_))) || !sites.is_empty() {
            return None;
        }
        for (i, row) in rows.iter().enumerate() {
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            for chunk in row.bytes.as_chunks::<4>().0 {
                let w = read_u32_le(chunk)?;
                let (reads, writes) = registers(w)?;
                if last.is_some() || (reads | writes) & REG_FLAGS != 0 || writes & (1 << 31) != 0 {
                    return None;
                }
                if writes & (1 << reg) != 0 {
                    if w != 0x9100_0400 | (reg << 5) | reg {
                        return None;
                    }
                    last = Some((next, i))
                }
                vector |= w & 0xffe0_fc00 == 0x4ea0_8400;
                bytes.extend_from_slice(chunk);
                if bytes.len() > 112 {
                    return None;
                }
            }
        }
        let &[to] = edges.of(next) else { return None };
        next = to as usize;
    }
    if !vector {
        return None;
    }
    // An unreachable edge-transfer block can also point into the body.
    // Only actual paths from the function entry can establish loop inputs.
    let mut reachable = vec![false; blocks.len()];
    let mut pending = vec![0];
    while let Some(b) = pending.pop() {
        if std::mem::replace(&mut reachable[b], true) {
            continue;
        }
        pending.extend(edges.of(b).iter().map(|&n| n as usize));
    }
    let mut init = None;
    for (b, block) in blocks.iter().enumerate() {
        if !reachable[b] {
            continue;
        }
        for &to in edges.of(b) {
            let Some(pos) = path.iter().position(|&n| n == to as usize) else {
                continue;
            };
            if b == path[(pos + path.len() - 1) % path.len()] {
                continue;
            }
            if pos != 0 || init.is_some() {
                return None;
            }
            let (end, rows) = block.instructions.split_last()?;
            if !matches!(end.branch.as_deref(), Some(Branch::Jump(_))) {
                return None;
            }
            let row = rows.last()?;
            sites.populate_from_rows(&block.instructions);
            if has_instruction_boundary(row, &sites) {
                return None;
            }
            init = Some((b, read_u32_le(&row.bytes)?));
        }
    }
    let (preheader, init) = init?;
    if init != 0xd280_0000 | reg {
        // A copy from a register initialized to zero on the straight-line
        // entry prefix, with no other definition in the entire function.
        if init & 0xffe0_ffff != 0xaa00_03e0 | reg {
            return None;
        }
        let src = (init >> 16) & 31;
        let mut zero = false;
        let mut prefix = true;
        for (b, block) in blocks.iter().enumerate() {
            sites.populate_from_rows(&block.instructions);
            for row in &block.instructions {
                if row.branch.is_some() {
                    prefix &= edges.of(b) == [b as u32 + 1];
                    continue;
                }
                if matches!(
                    row.control,
                    machine_code::FunctionFragmentControlProvenance::Return { .. }
                ) && read_u32_le(&row.bytes)? == 0xd65f_03c0
                {
                    continue;
                }
                if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                    return None;
                }
                for chunk in row.bytes.as_chunks::<4>().0 {
                    let w = read_u32_le(chunk)?;
                    if w == 0xd280_0000 | src && prefix && b <= preheader {
                        zero = true
                    } else if registers(w)?.1 & (1 << src) != 0 {
                        return None;
                    }
                }
            }
        }
        if !zero || src == 31 {
            return None;
        }
    }
    let (b, i) = last?;
    let bound = (cmp >> 10) & 4095;
    let middle = simplify_next(&bytes, reg, bound).unwrap_or_else(|| bytes.clone());
    let factor = if bound % 8 == 0 && middle.len() <= 80 {
        8
    } else {
        4
    };
    let mut extra =
        streams(&middle, reg, factor - 2, free).unwrap_or_else(|| middle.repeat(factor - 2));
    extra.extend_from_slice(&bytes);
    Some((b, i, extra))
}

pub(super) fn unroll(f: &mut FunctionFragment, edges: &SuccessorGraph, free: u32) -> bool {
    if f.blocks.len() > 64 || f.byte_count > 4096 {
        return false;
    }
    for h in 1..f.blocks.len() {
        if let Some((b, i, bytes)) = body(f, edges, h, free) {
            f.blocks[b].instructions[i].bytes.extend_from_slice(&bytes);
            return true;
        }
    }
    false
}

// In the interior copies counter+1 is strictly below the power-of-two
// cutoff. Elide its mask and reuse the increment in address arithmetic.
fn simplify_next(bytes: &[u8], reg: u32, bound: u32) -> Option<Vec<u8>> {
    if !bound.is_power_of_two() {
        return None;
    }
    let mut words = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect::<Vec<_>>();
    let &[inc, mask, ..] = words.as_slice() else {
        return None;
    };
    let tmp = inc & 31;
    if tmp == 31
        || tmp == reg
        || inc != 0x9100_0400 | (reg << 5) | tmp
        || mask != 0x9240_0000 | ((bound.trailing_zeros() - 1) << 10) | (tmp << 5) | tmp
    {
        return None;
    }
    words.remove(1);
    for i in 1..words.len() - 1 {
        let w = words[i];
        if w & !0x3e0 == 0x8b00_0000 | (reg << 16) | tmp
            && (w >> 5) & 31 != tmp
            && words[i + 1] == 0x9100_0400 | (tmp << 5) | tmp
        {
            words[i] = (w & !(31 << 16)) | (tmp << 16);
            words.remove(i + 1);
            break;
        }
        if registers(w)?.1 & (1 << tmp) != 0 {
            break;
        }
    }
    Some(words.into_iter().flat_map(u32::to_le_bytes).collect())
}

// Use one pointer per invariant base for the interior copies. Convert
// scaled indices to constant offsets so adjacent vectors can use LDP.
fn streams(bytes: &[u8], reg: u32, count: usize, mut free: u32) -> Option<Vec<u8>> {
    use super::aarch64_decode::{PairRegClass, encode_ldp_stp};
    let words = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect::<Vec<_>>();
    let (&inc, body) = words.split_first()?;
    let tmp = inc & 31;
    if tmp == 31 || inc != 0x9100_0400 | (reg << 5) | tmp {
        return None;
    }
    let mut bases = [None; 32];
    let mut written = 0u128;
    for &w in &words {
        written |= registers(w)?.1
    }
    let mut result = Vec::new();
    for k in 0..count as u32 {
        let mut next = true;
        let mut copy = Vec::new();
        for &w in body {
            let (reads, writes) = registers(w)?;
            let index = (w >> 16) & 31;
            let base = (w >> 5) & 31;
            if matches!(w & 0xffe0_fc00, 0x3ce0_7800 | 0x3ca0_7800)
                && (index == reg || (index == tmp && next))
                && base != 31
                && written & (1 << base) == 0
            {
                let slot = &mut bases[base as usize];
                let ptr = if let Some(ptr) = *slot {
                    ptr
                } else {
                    if free == 0 {
                        return None;
                    }
                    let ptr = free.trailing_zeros();
                    free &= free - 1;
                    result.push(0x8b00_1000 | (reg << 16) | (base << 5) | ptr);
                    *slot = Some(ptr);
                    ptr
                };
                let offset = k + u32::from(index == tmp);
                let load = w & 0x0040_0000 != 0;
                let rt = w & 31;
                if load
                    && offset > 0
                    && let Some(prev) = copy.last_mut()
                    && *prev & !31 == 0x3dc0_0000 | ((offset - 1) << 10) | (ptr << 5)
                    && let Some(pair) = encode_ldp_stp(
                        true,
                        PairRegClass::Q,
                        *prev & 31,
                        rt,
                        ptr,
                        i64::from(offset - 1) * 16,
                    )
                {
                    *prev = pair;
                } else {
                    copy.push(0x3d80_0000 | (w & 0x0040_0000) | (offset << 10) | (ptr << 5) | rt)
                }
                continue;
            }
            if next && reads & (1 << tmp) != 0 {
                if w & !0x3e0 != 0x8b00_0000 | (tmp << 16) | tmp || base == tmp {
                    return None;
                }
                copy.push((w & !(31 << 16)) | (reg << 16));
                copy.push(0x9100_0400 | (tmp << 5) | tmp);
            } else {
                copy.push(w)
            }
            next &= writes & (1 << tmp) == 0;
        }
        if next {
            return None;
        }
        result.extend(copy)
    }
    Some(result.into_iter().flat_map(u32::to_le_bytes).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn bytes(words: &[u32]) -> Vec<u8> {
        words.iter().copied().flat_map(u32::to_le_bytes).collect()
    }
    #[test]
    fn interior_addressing_needs_the_right_mask_and_spare_pointer() {
        let block = bytes(&[
            0x9100_04e8,
            0x9240_1508,
            0x3ce7_78a1,
            0x3ce8_78a0,
            0x8b07_00c8,
            0x9100_0508,
            0x9100_04e7,
        ]);
        assert!(simplify_next(&block, 7, 32).is_none());
        assert!(simplify_next(&block, 7, 60).is_none());
        let middle = simplify_next(&block, 7, 64).unwrap();
        assert_eq!(
            middle,
            bytes(&[
                0x9100_04e8,
                0x3ce7_78a1,
                0x3ce8_78a0,
                0x8b08_00c8,
                0x9100_04e7
            ])
        );
        assert!(streams(&middle, 7, 2, 0).is_none());
        let output = streams(&middle, 7, 2, 1 << 13).unwrap();
        assert_eq!(
            output,
            bytes(&[
                0x8b07_10ad,
                0xad40_01a1,
                0x8b07_00c8,
                0x9100_0508,
                0x9100_04e7,
                0xad40_81a1,
                0x8b07_00c8,
                0x9100_0508,
                0x9100_04e7
            ])
        );
    }
}

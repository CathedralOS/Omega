//! Lower packed affine lane constructors to a broadcast plus an invariant
//! vector of offsets. Restrict hoisting to small ordinary leaf functions
//! with spare volatile registers and no indirect control transfers.
use crate::post_alloc_opt::aarch64::decode::{decode_aarch64, gpr_or_zr, read_u32_le, simd_reg};
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentControlProvenance as Control, FunctionFragmentInstructionSpan as Row,
};
use selected_instructions::SelectedProgramContracts;

struct Ramp {
    base: u32,
    dst: u32,
    temps: u32,
    offsets: [u32; 3],
}

fn ramp(rows: &[Row]) -> Option<Ramp> {
    let [mask, one, lo, two, three, hi, pack] = rows else {
        return None;
    };
    let mask = read_u32_le(&mask.bytes)?;
    // UBFX with a result narrow enough that adding any U12 cannot carry
    // into the upper half of either packed pair.
    if mask & 0xffc0_0000 != 0xd340_0000 || (mask >> 10) & 63 > 29 || (mask >> 16) & 63 != 0 {
        return None;
    }
    let base = mask & 31;
    let add = |r: &Row| {
        let w = read_u32_le(&r.bytes)?;
        (w & 0xffc0_03e0 == 0x9100_0000 | (base << 5)).then_some((w & 31, (w >> 10) & 4095))
    };
    let (a, i) = add(one)?;
    let (b, j) = add(two)?;
    let (c, k) = add(three)?;
    if [a, b, c, base].contains(&31) || a == base || b == base || b == a || c == a || c == b {
        return None;
    }
    let pair = |d, n, m| 0xaa00_8000u32 | (m << 16) | (n << 5) | d;
    if read_u32_le(&lo.bytes)? != pair(a, base, a)
        || read_u32_le(&hi.bytes)? != pair(c, b, c)
        || pack.bytes.len() != 8
    {
        return None;
    }
    let dst = u32::from(pack.bytes[0] & 31);
    if read_u32_le(&pack.bytes[..4])? != 0x9e67_0000 | (a << 5) | dst
        || read_u32_le(&pack.bytes[4..])? != 0x4e18_1c00 | (c << 5) | dst
    {
        return None;
    }
    Some(Ramp {
        base,
        dst,
        temps: (1 << a) | (1 << b) | (1 << c),
        offsets: [i, j, k],
    })
}

// Account for GPR-to-vector transfers and shifts not modeled by the
// scheduler. All other undecoded instructions stop the proof.
pub(in crate::post_alloc_opt) fn registers(w: u32) -> Option<(u128, u128)> {
    let d = w & 31;
    let n = (w >> 5) & 31;
    match w & 0xffff_fc00 {
        0x9e66_0000 | 0x4e18_3c00 => return Some((simd_reg(n), gpr_or_zr(d))),
        0x9e67_0000 => return Some((gpr_or_zr(n), simd_reg(d))),
        // `ins vd.d[1], xn` preserves lane 0 of `vd`, so it also reads `vd`.
        0x4e18_1c00 => return Some((gpr_or_zr(n) | simd_reg(d), simd_reg(d))),
        _ => {}
    }
    if matches!(w & 0xdfe0_fc00, 0x4f20_0400 | 0x4f20_1400 | 0x4f20_5400) {
        return Some((simd_reg(n) | simd_reg(d), simd_reg(d)));
    }
    // Accept only ordinary integer arithmetic, fixed-offset transfers
    // and the packed operations used here. In particular BFM reads its
    // old destination and must not count as a new independent definition.
    if !matches!(
        w & 0xff00_0000,
        0x9100_0000
            | 0xd100_0000
            | 0xf100_0000
            | 0x8b00_0000
            | 0xcb00_0000
            | 0xeb00_0000
            | 0xaa00_0000
            | 0xca00_0000
            | 0xd300_0000
            | 0x9200_0000
            | 0xd200_0000
            | 0xf200_0000
            | 0x2900_0000
            | 0xa900_0000
            | 0xad00_0000
            | 0x3d00_0000
            | 0xf900_0000
            | 0xb900_0000
    ) && !matches!(
        w & 0xffe0_fc00,
        0x3ce0_7800 | 0x3ca0_7800 | 0x4ea0_8400 | 0x6ea0_8400 | 0x4ea0_9c00 | 0x4e00_0c00
    ) {
        return None;
    }
    let op = decode_aarch64(w);
    if op.is_barrier {
        return None;
    }
    Some((
        op.reads
            | if w & 0x7f80_0000 == 0x7280_0000 {
                op.writes
            } else {
                0
            },
        op.writes,
    ))
}

fn plan(
    f: &FunctionFragment,
    b: usize,
    start: usize,
    temps: u32,
    gprs: u32,
    vectors: u32,
    writable_gprs: u32,
    writable_vectors: u32,
) -> Option<(usize, usize, Option<(u32, u32)>, u32)> {
    if temps & !gprs != 0 {
        return None;
    }
    let mut used = 0u128;
    let mut entry = None;
    let mut sites = ForeignSiteSet::default();
    for (bi, block) in f.blocks.iter().enumerate() {
        sites.populate_from_rows(&block.instructions);
        // A deleted temporary may never be consumed at block entry, or
        // after the constructor, before an independent definition.
        let mut invalid = temps;
        for (ri, row) in block.instructions.iter().enumerate() {
            if row.internal_machine_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || sites.matches_row(row)
            {
                return None;
            }
            if let Some(branch) = row.branch.as_deref() {
                if ri + 1 != block.instructions.len() {
                    return None;
                }
                match branch {
                    Branch::Jump(_)
                        if row.bytes.is_empty() || read_u32_le(&row.bytes)? >> 26 == 5 => {}
                    Branch::Conditional(c)
                        if c.decoded_register_reads.is_empty()
                            && read_u32_le(&row.bytes)? & 0xff00_0010 == 0x5400_0000 => {}
                    Branch::Conditional(_) | Branch::Jump(_) => return None,
                }
                if entry.is_none()
                    && (!row.bytes.is_empty()
                        || !matches!(branch, Branch::Jump(j) if f.blocks.get(bi+1)?.block==j.target_block))
                {
                    return None;
                }
                continue;
            }
            if matches!(row.control, Control::Return { .. }) {
                if ri + 1 != block.instructions.len()
                    || read_u32_le(&row.bytes)? != 0xd65f_03c0
                    || entry.is_none()
                {
                    return None;
                }
                continue;
            }
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            if !row.bytes.is_empty() {
                entry.get_or_insert((bi, ri));
            }
            for bytes in row.bytes.as_chunks::<4>().0 {
                let (reads, writes) = registers(read_u32_le(bytes)?)?;
                used |= reads | writes;
                if reads as u32 & invalid != 0 {
                    return None;
                }
                invalid &= !(writes as u32);
            }
            if (bi, ri) == (b, start + 6) {
                invalid = temps
            }
        }
    }
    let (eb, ei) = entry?;
    let raw_free_gprs = gprs & 0x3fe00 & !(used as u32);
    let raw_free_vectors = vectors & !((used >> 32) as u32);
    if raw_free_gprs == 0 || raw_free_vectors == 0 {
        return None;
    }
    let free_gprs = raw_free_gprs & writable_gprs;
    let x = free_gprs.trailing_zeros();
    let v = (raw_free_vectors & writable_vectors).trailing_zeros();
    let hoist = (x < 31 && v < 32).then_some((x, v));
    Some((eb, ei, hoist, free_gprs))
}

pub(in crate::post_alloc_opt) fn fold(
    f: &mut FunctionFragment,
    edges: &crate::post_alloc_opt::spill_reload::SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
    vectors: u32,
    frame: Option<&machine_code::FunctionTargetFrameLayout>,
    writable_gprs: u32,
    writable_vectors: u32,
) -> bool {
    if vectors == 0 || f.blocks.len() > 64 || f.byte_count > 4096 {
        return false;
    }
    let Some(abi) = contracts.and_then(|c| c.function_abi(f.machine)) else {
        return false;
    };
    let gprs = crate::post_alloc_opt::aarch64::arguments::return_scratch(&abi.call_plan);
    for b in 0..f.blocks.len() {
        for i in 0..f.blocks[b].instructions.len().saturating_sub(6) {
            let Some(r) = ramp(&f.blocks[b].instructions[i..i + 7]) else {
                continue;
            };
            let Some((eb, ei, Some((x, v)), _)) = plan(
                f,
                b,
                i,
                r.temps,
                gprs,
                vectors,
                writable_gprs,
                writable_vectors,
            ) else {
                continue;
            };
            let [a, c, d] = r.offsets;
            let setup = [
                0xd2c0_0000 | (a << 5) | x,
                0x9e67_0000 | (x << 5) | v,
                0xd280_0000 | (c << 5) | x,
                0xf2c0_0000 | (d << 5) | x,
                0x4e18_1c00 | (x << 5) | v,
            ];
            let dst = if let Some((j, word, result)) = exchange(f, b, i, r.dst, edges, vectors) {
                let rows = &mut f.blocks[b].instructions;
                rows[j - 1].bytes.clear();
                rows[j].bytes.copy_from_slice(&word.to_le_bytes());
                result
            } else {
                r.dst
            };
            let rows = &mut f.blocks[b].instructions[i..i + 7];
            for row in &mut rows[1..6] {
                row.bytes.clear()
            }

            rows[6].bytes = [
                0x4e04_0c00 | (r.base << 5) | dst,
                0x4ea0_8400 | (v << 16) | (dst << 5) | dst,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
            let entry = &mut f.blocks[eb].instructions[ei].bytes;
            entry.splice(0..0, setup.into_iter().flat_map(u32::to_le_bytes));
            return true;
        }
    }
    if let Some((_, _, _, free)) = plan(f, 0, 0, 0, gprs, vectors, writable_gprs, writable_vectors)
    {
        if let Some(frame) = frame
            && crate::post_alloc_opt::aarch64::records::lower(
                f,
                edges,
                frame,
                gprs,
                vectors,
                writable_gprs,
            )
            .is_some()
        {
            return true;
        }
        return crate::post_alloc_opt::aarch64::lanes::lower(f, edges, free, vectors);
    }
    false
}

// A shift/add with the result tied to the shifted operand can instead
// accumulate in the other input if the next broadcast and final addition
// exchange roles. The last ADD is commutative, the old accumulator dies.
fn exchange(
    f: &FunctionFragment,
    b: usize,
    i: usize,
    dst: u32,
    edges: &crate::post_alloc_opt::spill_reload::SuccessorGraph,
    vectors: u32,
) -> Option<(usize, u32, u32)> {
    let rows = &f.blocks[b].instructions;
    let sum = read_u32_le(&rows.get(i + 7)?.bytes)?;
    let result = sum & 31;
    if result == dst || sum != 0x4ea0_8400 | (dst << 16) | (result << 5) | result {
        return None;
    }
    for j in (i.saturating_sub(12).max(1)..i).rev() {
        let w = read_u32_le(&rows[j].bytes)?;
        if w == 0x4ea0_8400 | (result << 16) | (dst << 5) | result {
            let shift = read_u32_le(&rows[j - 1].bytes)?;
            if shift & 0xdfe0_fc00 != 0x4f20_0400 || shift & 31 != result {
                return None;
            }
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &f.blocks,
                edges,
                b,
                i + 8,
                dst,
                vectors & (1 << dst) != 0,
            ) {
                return None;
            }
            return Some((j, (shift & !31) | 0x1000 | dst, result));
        }
        let (reads, writes) = registers(w)?;
        if (reads | writes) & (simd_reg(dst) | simd_reg(result)) != 0 {
            return None;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn packed_offsets_require_a_bounded_base_and_matching_halves() {
        let mut rows: Vec<_> = [
            0xd340_3d09u32,
            0x9100_0528,
            0xaa08_8128,
            0x9100_092a,
            0x9100_0d29,
            0xaa09_8149,
            0x9e67_0101,
        ]
        .into_iter()
        .enumerate()
        .map(|(i, w)| {
            crate::post_alloc_opt::tests::make_row(
                i as u32,
                4 * i as u64,
                w.to_le_bytes().to_vec(),
                Control::None,
            )
        })
        .collect();
        rows[6]
            .bytes
            .extend_from_slice(&0x4e18_1d21u32.to_le_bytes());
        assert_eq!(ramp(&rows).unwrap().offsets, [1, 2, 3]);
        for (i, bad) in [
            (0, 0xd340_7d09u32),
            (2, 0xaa08_8108),
            (3, 0x9100_0928),
            (5, 0xaa09_8148),
            (6, 0x9e67_0102),
        ] {
            let mut invalid = rows.clone();
            invalid[i].bytes[..4].copy_from_slice(&bad.to_le_bytes());
            assert!(ramp(&invalid).is_none());
        }
    }

    #[test]
    fn plan_rejects_non_terminal_return_row() {
        use machine_code::FunctionFragmentBlockSpan;
        use selected_instructions::SelectedBlockId;
        use semantic_vocabulary::MachineId;

        let make = |instructions: Vec<Row>| FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: (instructions.len() * 4) as u64,
            bytes: instructions
                .iter()
                .flat_map(|row| row.bytes.iter().copied())
                .collect(),
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: (instructions.len() * 4) as u64,
                instructions,
            }],
        };
        let add = crate::post_alloc_opt::tests::make_row(
            0,
            0,
            0x9100_0400_u32.to_le_bytes().to_vec(),
            Control::None,
        );
        let ret = crate::post_alloc_opt::tests::make_row(
            1,
            4,
            0xd65f_03c0_u32.to_le_bytes().to_vec(),
            Control::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
        );
        let trailing = crate::post_alloc_opt::tests::make_row(
            2,
            8,
            0x9100_0400_u32.to_le_bytes().to_vec(),
            Control::None,
        );
        let valid = make(vec![add.clone(), ret.clone()]);
        assert!(plan(&valid, 0, 0, 0, 0x3fe00, 1 << 20, 0x3fe00, 1 << 20).is_some());
        let non_terminal = make(vec![add, ret, trailing]);
        assert!(plan(&non_terminal, 0, 0, 0, 0x3fe00, 1 << 20, 0x3fe00, 1 << 20).is_none());
    }
}

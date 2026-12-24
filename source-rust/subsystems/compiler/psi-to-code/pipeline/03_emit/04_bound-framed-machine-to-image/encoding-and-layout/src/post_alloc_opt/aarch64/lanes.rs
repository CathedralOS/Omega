//! Lower a vector read consumed only as two integers to an integer LDP.
//! Keep both lanes, including the original memory footprint, and retain
//! explicit moves if a lane destination is still occupied at the load.
use crate::post_alloc_opt::aarch64::decode::{PairRegClass, encode_ldp_stp, read_u32_le, simd_reg};
use crate::post_alloc_opt::aarch64::ramp::registers;
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use machine_code::FunctionFragment;

pub(in crate::post_alloc_opt) fn lower(
    f: &mut FunctionFragment,
    edges: &SuccessorGraph,
    mut free: u32,
    vectors: u32,
) -> bool {
    let mut changed = false;
    for b in 0..f.blocks.len() {
        for i in 0..f.blocks[b].instructions.len() {
            let rows = &f.blocks[b].instructions;
            let Some(w) = read_u32_le(&rows[i].bytes) else {
                continue;
            };
            let Some((prefix, v, offset)) = transfer(w, true) else {
                continue;
            };

            let mut lanes = [None; 2];
            let mut busy = 0u128;
            let mut scratch = free;
            for (j, row) in rows.iter().enumerate().skip(i + 1).take(32) {
                if row.branch.is_some() {
                    break;
                }
                if row.bytes.is_empty() {
                    continue;
                }
                let Some(op) = read_u32_le(&row.bytes) else {
                    break;
                };
                let Some((reads, writes)) = registers(op) else {
                    break;
                };
                if (reads | writes) & simd_reg(v) != 0 {
                    let lane = match op & 0xffff_fc00 {
                        0x9e66_0000 => 0,
                        0x4e18_3c00 => 1,
                        _ => break,
                    };
                    let dst = op & 31;
                    if lanes[lane].is_some() || dst == 31 {
                        break;
                    }
                    let src = if busy & (1 << dst) == 0 {
                        dst
                    } else {
                        if scratch == 0 {
                            break;
                        }
                        let n = scratch.trailing_zeros();
                        scratch &= scratch - 1;
                        n
                    };
                    lanes[lane] = Some((j, src, dst));
                    if lanes.iter().all(Option::is_some) {
                        break;
                    }
                }
                busy |= reads | writes;
            }
            // A dead half still has to be read. Send that load to XZR.
            if lanes == [None, None] {
                continue;
            }
            let [lo, hi] = lanes.map(|lane| lane.unwrap_or((i, 31, 31)));
            let Some(pair) =
                encode_ldp_stp(true, PairRegClass::X, lo.1, hi.1, (w >> 5) & 31, offset)
            else {
                continue;
            };
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &f.blocks,
                edges,
                b,
                lo.0.max(hi.0) + 1,
                v,
                vectors & (1 << v) != 0,
            ) {
                continue;
            }
            let rows = &mut f.blocks[b].instructions;
            rows[i].bytes = prefix
                .into_iter()
                .chain([pair])
                .flat_map(u32::to_le_bytes)
                .collect();
            for (j, src, dst) in lanes.into_iter().flatten() {
                if src == dst {
                    rows[j].bytes.clear()
                } else {
                    rows[j]
                        .bytes
                        .copy_from_slice(&(0xaa00_03e0 | (src << 16) | dst).to_le_bytes())
                }
            }
            free = scratch;
            changed = true;
        }
    }
    changed |= stores(f, edges, vectors);
    changed
}

// For a nonnegative Q pair keep the first transfer and lower the second.
fn transfer(w: u32, load: bool) -> Option<(Option<u32>, u32, i64)> {
    let op = w & !0x0040_0000;
    if (w != op) != load {
        return None;
    }
    if op & 0xffc0_0000 == 0x3d80_0000 {
        return Some((None, w & 31, i64::from((w >> 10) & 4095) * 16));
    }
    if op & 0xffe0_0000 != 0xad00_0000 {
        return None;
    }
    let v = (w >> 10) & 31;
    if v == w & 31 {
        return None;
    }
    let index = (w >> 15) & 63;
    let prefix = 0x3d80_0000 | (w & 0x0040_03ff) | (index << 10);
    Some((Some(prefix), v, i64::from(index + 1) * 16))
}

fn stores(f: &mut FunctionFragment, edges: &SuccessorGraph, vectors: u32) -> bool {
    let mut changed = false;
    for b in 0..f.blocks.len() {
        for i in 1..f.blocks[b].instructions.len() {
            let rows = &f.blocks[b].instructions;
            let Some(w) = read_u32_le(&rows[i].bytes) else {
                continue;
            };
            let Some((prefix, v, off)) = transfer(w, false) else {
                continue;
            };
            let pack = &rows[i - 1].bytes;
            if pack.len() != 8 {
                continue;
            }
            let (Some(lo), Some(hi)) = (read_u32_le(&pack[..4]), read_u32_le(&pack[4..])) else {
                continue;
            };
            if lo & !0x3e0 != 0x9e67_0000 | v || hi & !0x3e0 != 0x4e18_1c00 | v {
                continue;
            }
            let Some(pair) = encode_ldp_stp(
                false,
                PairRegClass::X,
                (lo >> 5) & 31,
                (hi >> 5) & 31,
                (w >> 5) & 31,
                off,
            ) else {
                continue;
            };
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &f.blocks,
                edges,
                b,
                i + 1,
                v,
                vectors & (1 << v) != 0,
            ) {
                continue;
            }
            let rows = &mut f.blocks[b].instructions;
            rows[i - 1].bytes.clear();
            rows[i].bytes = prefix
                .into_iter()
                .chain([pair])
                .flat_map(u32::to_le_bytes)
                .collect();
            changed = true;
        }
    }
    changed
}

//! Lower a vector read consumed only as two integers to an integer LDP.
//! Keep both lanes, including the original memory footprint, and retain
//! explicit moves if a lane destination is still occupied at the load.
use crate::post_alloc_opt::aarch64::decode::{PairRegClass, encode_ldp_stp, read_u32_le, simd_reg};
use crate::post_alloc_opt::aarch64::ramp::registers;
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use machine_code::FunctionFragment;

pub(in crate::post_alloc_opt) fn lower(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    mut free: u32,
    vectors: u32,
) -> bool {
    let mut changed = false;
    for block_index in 0..fragment.blocks.len() {
        for row_index in 0..fragment.blocks[block_index].instructions.len() {
            let rows = &fragment.blocks[block_index].instructions;
            let Some(instruction_word) = read_u32_le(&rows[row_index].bytes) else {
                continue;
            };
            let Some((prefix, vector_reg, offset)) = transfer(instruction_word, true) else {
                continue;
            };

            let mut lanes = [None; 2];
            let mut busy = 0u128;
            let mut scratch = free;
            for (extract_index, row) in rows.iter().enumerate().skip(row_index + 1).take(32) {
                if row.branch.is_some() {
                    break;
                }
                if row.bytes.is_empty() {
                    continue;
                }
                let Some(extract_word) = read_u32_le(&row.bytes) else {
                    break;
                };
                let Some((reads, writes)) = registers(extract_word) else {
                    break;
                };
                if (reads | writes) & simd_reg(vector_reg) != 0 {
                    let lane = match extract_word & 0xffff_fc00 {
                        0x9e66_0000 => 0,
                        0x4e18_3c00 => 1,
                        _ => break,
                    };
                    let destination = extract_word & 31;
                    if lanes[lane].is_some() || destination == 31 {
                        break;
                    }
                    let source = if busy & (1 << destination) == 0 {
                        destination
                    } else {
                        if scratch == 0 {
                            break;
                        }
                        let free_register = scratch.trailing_zeros();
                        scratch &= scratch - 1;
                        free_register
                    };
                    lanes[lane] = Some((extract_index, source, destination));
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
            let [low_lane, high_lane] = lanes.map(|lane| lane.unwrap_or((row_index, 31, 31)));
            let Some(pair) = encode_ldp_stp(
                true,
                PairRegClass::X,
                low_lane.1,
                high_lane.1,
                (instruction_word >> 5) & 31,
                offset,
            ) else {
                continue;
            };
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &fragment.blocks,
                edges,
                block_index,
                low_lane.0.max(high_lane.0) + 1,
                vector_reg,
                vectors & (1 << vector_reg) != 0,
            ) {
                continue;
            }
            let rows = &mut fragment.blocks[block_index].instructions;
            rows[row_index].bytes = prefix
                .into_iter()
                .chain([pair])
                .flat_map(u32::to_le_bytes)
                .collect();
            for (extract_index, source, destination) in lanes.into_iter().flatten() {
                if source == destination {
                    rows[extract_index].bytes.clear()
                } else {
                    rows[extract_index].bytes.copy_from_slice(
                        &(0xaa00_03e0 | (source << 16) | destination).to_le_bytes(),
                    )
                }
            }
            free = scratch;
            changed = true;
        }
    }
    changed |= stores(fragment, edges, vectors);
    changed
}

// For a nonnegative Q pair keep the first transfer and lower the second.
fn transfer(instruction_word: u32, load: bool) -> Option<(Option<u32>, u32, i64)> {
    let opcode = instruction_word & !0x0040_0000;
    if (instruction_word != opcode) != load {
        return None;
    }
    if opcode & 0xffc0_0000 == 0x3d80_0000 {
        return Some((
            None,
            instruction_word & 31,
            i64::from((instruction_word >> 10) & 4095) * 16,
        ));
    }
    if opcode & 0xffe0_0000 != 0xad00_0000 {
        return None;
    }
    let vector_register = (instruction_word >> 10) & 31;
    if vector_register == instruction_word & 31 {
        return None;
    }
    let index = (instruction_word >> 15) & 63;
    let prefix = 0x3d80_0000 | (instruction_word & 0x0040_03ff) | (index << 10);
    Some((Some(prefix), vector_register, i64::from(index + 1) * 16))
}

fn stores(fragment: &mut FunctionFragment, edges: &SuccessorGraph, vectors: u32) -> bool {
    let mut changed = false;
    for block_index in 0..fragment.blocks.len() {
        for row_index in 1..fragment.blocks[block_index].instructions.len() {
            let rows = &fragment.blocks[block_index].instructions;
            let Some(instruction_word) = read_u32_le(&rows[row_index].bytes) else {
                continue;
            };
            let Some((prefix, vector_reg, byte_offset)) = transfer(instruction_word, false) else {
                continue;
            };
            let pack = &rows[row_index - 1].bytes;
            if pack.len() != 8 {
                continue;
            }
            let (Some(low_word), Some(high_word)) =
                (read_u32_le(&pack[..4]), read_u32_le(&pack[4..]))
            else {
                continue;
            };
            if low_word & !0x3e0 != 0x9e67_0000 | vector_reg
                || high_word & !0x3e0 != 0x4e18_1c00 | vector_reg
            {
                continue;
            }
            let Some(pair) = encode_ldp_stp(
                false,
                PairRegClass::X,
                (low_word >> 5) & 31,
                (high_word >> 5) & 31,
                (instruction_word >> 5) & 31,
                byte_offset,
            ) else {
                continue;
            };
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &fragment.blocks,
                edges,
                block_index,
                row_index + 1,
                vector_reg,
                vectors & (1 << vector_reg) != 0,
            ) {
                continue;
            }
            let rows = &mut fragment.blocks[block_index].instructions;
            rows[row_index - 1].bytes.clear();
            rows[row_index].bytes = prefix
                .into_iter()
                .chain([pair])
                .flat_map(u32::to_le_bytes)
                .collect();
            changed = true;
        }
    }
    changed
}

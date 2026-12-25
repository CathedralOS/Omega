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
    destination: u32,
    temps: u32,
    offsets: [u32; 3],
}

fn ramp(rows: &[Row]) -> Option<Ramp> {
    let [mask, one, low_pair, two, three, high_pair, pack] = rows else {
        return None;
    };
    let mask = read_u32_le(&mask.bytes)?;
    // UBFX with a result narrow enough that adding any U12 cannot carry
    // into the upper half of either packed pair.
    if mask & 0xffc0_0000 != 0xd340_0000 || (mask >> 10) & 63 > 29 || (mask >> 16) & 63 != 0 {
        return None;
    }
    let base = mask & 31;
    let add = |row: &Row| {
        let instruction_word = read_u32_le(&row.bytes)?;
        (instruction_word & 0xffc0_03e0 == 0x9100_0000 | (base << 5))
            .then_some((instruction_word & 31, (instruction_word >> 10) & 4095))
    };
    let (first_temp, first_offset) = add(one)?;
    let (second_temp, second_offset) = add(two)?;
    let (third_temp, third_offset) = add(three)?;
    if [first_temp, second_temp, third_temp, base].contains(&31)
        || first_temp == base
        || second_temp == base
        || second_temp == first_temp
        || third_temp == first_temp
        || third_temp == second_temp
    {
        return None;
    }
    let pair = |destination, first_source, second_source| {
        0xaa00_8000u32 | (second_source << 16) | (first_source << 5) | destination
    };
    if read_u32_le(&low_pair.bytes)? != pair(first_temp, base, first_temp)
        || read_u32_le(&high_pair.bytes)? != pair(third_temp, second_temp, third_temp)
        || pack.bytes.len() != 8
    {
        return None;
    }
    let destination = u32::from(pack.bytes[0] & 31);
    if read_u32_le(&pack.bytes[..4])? != 0x9e67_0000 | (first_temp << 5) | destination
        || read_u32_le(&pack.bytes[4..])? != 0x4e18_1c00 | (third_temp << 5) | destination
    {
        return None;
    }
    Some(Ramp {
        base,
        destination,
        temps: (1 << first_temp) | (1 << second_temp) | (1 << third_temp),
        offsets: [first_offset, second_offset, third_offset],
    })
}

// Account for GPR-to-vector transfers and shifts not modeled by the
// scheduler. All other undecoded instructions stop the proof.
pub(in crate::post_alloc_opt) fn registers(instruction_word: u32) -> Option<(u128, u128)> {
    let destination_register = instruction_word & 31;
    let source_register = (instruction_word >> 5) & 31;
    match instruction_word & 0xffff_fc00 {
        0x9e66_0000 | 0x4e18_3c00 => {
            return Some((simd_reg(source_register), gpr_or_zr(destination_register)));
        }
        0x9e67_0000 => {
            return Some((gpr_or_zr(source_register), simd_reg(destination_register)));
        }
        // `ins vd.d[1], xn` preserves lane 0 of `vd`, so it also reads `vd`.
        0x4e18_1c00 => {
            return Some((
                gpr_or_zr(source_register) | simd_reg(destination_register),
                simd_reg(destination_register),
            ));
        }
        _ => {}
    }
    if matches!(
        instruction_word & 0xdfe0_fc00,
        0x4f20_0400 | 0x4f20_1400 | 0x4f20_5400
    ) {
        return Some((
            simd_reg(source_register) | simd_reg(destination_register),
            simd_reg(destination_register),
        ));
    }
    // Accept only ordinary integer arithmetic, fixed-offset transfers
    // and the packed operations used here. In particular BFM reads its
    // old destination and must not count as a new independent definition.
    if !matches!(
        instruction_word & 0xff00_0000,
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
        instruction_word & 0xffe0_fc00,
        0x3ce0_7800 | 0x3ca0_7800 | 0x4ea0_8400 | 0x6ea0_8400 | 0x4ea0_9c00 | 0x4e00_0c00
    ) {
        return None;
    }
    let decoded = decode_aarch64(instruction_word);
    if decoded.is_barrier {
        return None;
    }
    Some((
        decoded.reads
            | if instruction_word & 0x7f80_0000 == 0x7280_0000 {
                decoded.writes
            } else {
                0
            },
        decoded.writes,
    ))
}

fn plan(
    fragment: &FunctionFragment,
    target_block: usize,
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
    for (block_index, block) in fragment.blocks.iter().enumerate() {
        sites.populate_from_rows(&block.instructions);
        // A deleted temporary may never be consumed at block entry, or
        // after the constructor, before an independent definition.
        let mut invalid = temps;
        for (row_index, row) in block.instructions.iter().enumerate() {
            if row.internal_machine_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || sites.matches_row(row)
            {
                return None;
            }
            if let Some(branch) = row.branch.as_deref() {
                if row_index + 1 != block.instructions.len() {
                    return None;
                }
                match branch {
                    Branch::Jump(_)
                        if row.bytes.is_empty() || read_u32_le(&row.bytes)? >> 26 == 5 => {}
                    Branch::Conditional(conditional)
                        if conditional.decoded_register_reads.is_empty()
                            && read_u32_le(&row.bytes)? & 0xff00_0010 == 0x5400_0000 => {}
                    Branch::Conditional(_) | Branch::Jump(_) => return None,
                }
                if entry.is_none()
                    && (!row.bytes.is_empty()
                        || !matches!(branch, Branch::Jump(jump) if fragment.blocks.get(block_index+1)?.block==jump.target_block))
                {
                    return None;
                }
                continue;
            }
            if matches!(row.control, Control::Return { .. }) {
                if row_index + 1 != block.instructions.len()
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
                entry.get_or_insert((block_index, row_index));
            }
            for bytes in row.bytes.as_chunks::<4>().0 {
                let (reads, writes) = registers(read_u32_le(bytes)?)?;
                used |= reads | writes;
                if reads as u32 & invalid != 0 {
                    return None;
                }
                invalid &= !(writes as u32);
            }
            if (block_index, row_index) == (target_block, start + 6) {
                invalid = temps
            }
        }
    }
    let (entry_block, entry_row) = entry?;
    let raw_free_gprs = gprs & 0x3fe00 & !(used as u32);
    let raw_free_vectors = vectors & !((used >> 32) as u32);
    if raw_free_gprs == 0 || raw_free_vectors == 0 {
        return None;
    }
    let free_gprs = raw_free_gprs & writable_gprs;
    let free_gpr = free_gprs.trailing_zeros();
    let free_vector = (raw_free_vectors & writable_vectors).trailing_zeros();
    let hoist = (free_gpr < 31 && free_vector < 32).then_some((free_gpr, free_vector));
    Some((entry_block, entry_row, hoist, free_gprs))
}

pub(in crate::post_alloc_opt) fn fold(
    fragment: &mut FunctionFragment,
    edges: &crate::post_alloc_opt::spill_reload::SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
    vectors: u32,
    frame: Option<&machine_code::FunctionTargetFrameLayout>,
    writable_gprs: u32,
    writable_vectors: u32,
) -> bool {
    if vectors == 0 || fragment.blocks.len() > 64 || fragment.byte_count > 4096 {
        return false;
    }
    let Some(abi) =
        contracts.and_then(|program_contracts| program_contracts.function_abi(fragment.machine))
    else {
        return false;
    };
    let gprs = crate::post_alloc_opt::aarch64::arguments::return_scratch(&abi.call_plan);
    for block_index in 0..fragment.blocks.len() {
        for row_index in 0..fragment.blocks[block_index]
            .instructions
            .len()
            .saturating_sub(6)
        {
            let Some(candidate) =
                ramp(&fragment.blocks[block_index].instructions[row_index..row_index + 7])
            else {
                continue;
            };
            let Some((entry_block, entry_row, Some((free_gpr, free_vector)), _)) = plan(
                fragment,
                block_index,
                row_index,
                candidate.temps,
                gprs,
                vectors,
                writable_gprs,
                writable_vectors,
            ) else {
                continue;
            };
            let [offset_one, offset_two, offset_three] = candidate.offsets;
            let setup = [
                0xd2c0_0000 | (offset_one << 5) | free_gpr,
                0x9e67_0000 | (free_gpr << 5) | free_vector,
                0xd280_0000 | (offset_two << 5) | free_gpr,
                0xf2c0_0000 | (offset_three << 5) | free_gpr,
                0x4e18_1c00 | (free_gpr << 5) | free_vector,
            ];
            let destination = if let Some((prior_index, word, result)) = exchange(
                fragment,
                block_index,
                row_index,
                candidate.destination,
                edges,
                vectors,
            ) {
                let rows = &mut fragment.blocks[block_index].instructions;
                rows[prior_index - 1].bytes.clear();
                rows[prior_index].bytes.copy_from_slice(&word.to_le_bytes());
                result
            } else {
                candidate.destination
            };
            let rows = &mut fragment.blocks[block_index].instructions[row_index..row_index + 7];
            for row in &mut rows[1..6] {
                row.bytes.clear()
            }

            rows[6].bytes = [
                0x4e04_0c00 | (candidate.base << 5) | destination,
                0x4ea0_8400 | (free_vector << 16) | (destination << 5) | destination,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
            let entry = &mut fragment.blocks[entry_block].instructions[entry_row].bytes;
            entry.splice(0..0, setup.into_iter().flat_map(u32::to_le_bytes));
            return true;
        }
    }
    if let Some((_, _, _, free)) = plan(
        fragment,
        0,
        0,
        0,
        gprs,
        vectors,
        writable_gprs,
        writable_vectors,
    ) {
        if let Some(frame) = frame
            && crate::post_alloc_opt::aarch64::records::lower(
                fragment,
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
        return crate::post_alloc_opt::aarch64::lanes::lower(fragment, edges, free, vectors);
    }
    false
}

// A shift/add with the result tied to the shifted operand can instead
// accumulate in the other input if the next broadcast and final addition
// exchange roles. The last ADD is commutative, the old accumulator dies.
fn exchange(
    fragment: &FunctionFragment,
    block_index: usize,
    row_index: usize,
    destination: u32,
    edges: &crate::post_alloc_opt::spill_reload::SuccessorGraph,
    vectors: u32,
) -> Option<(usize, u32, u32)> {
    let rows = &fragment.blocks[block_index].instructions;
    let sum = read_u32_le(&rows.get(row_index + 7)?.bytes)?;
    let result = sum & 31;
    if result == destination || sum != 0x4ea0_8400 | (destination << 16) | (result << 5) | result {
        return None;
    }
    for prior_index in (row_index.saturating_sub(12).max(1)..row_index).rev() {
        let instruction_word = read_u32_le(&rows[prior_index].bytes)?;
        if instruction_word == 0x4ea0_8400 | (result << 16) | (destination << 5) | result {
            let shift = read_u32_le(&rows[prior_index - 1].bytes)?;
            if shift & 0xdfe0_fc00 != 0x4f20_0400 || shift & 31 != result {
                return None;
            }
            if !crate::post_alloc_opt::aarch64::neon::unused(
                &fragment.blocks,
                edges,
                block_index,
                row_index + 8,
                destination,
                vectors & (1 << destination) != 0,
            ) {
                return None;
            }
            return Some((prior_index, (shift & !31) | 0x1000 | destination, result));
        }
        let (reads, writes) = registers(instruction_word)?;
        if (reads | writes) & (simd_reg(destination) | simd_reg(result)) != 0 {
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

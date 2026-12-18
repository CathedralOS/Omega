// Compute per-instruction live implicit register units (flags and ABI units) within a block so `aegraph` never emits a clobbering form across a live implicit read.

use register_model::{RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{SelectedInstruction, terminator_instruction};

/// Per-instruction live implicit register units (e.g. NZCV / RFLAGS / ABI
/// units) after each instruction in a block. Stores units `< 128` in a hoisted
/// flat `u128` bitmask array (zero per-instruction heap allocations) with a
/// lazily built CSR overflow table for any unit `>= 128`.
#[derive(Default)]
pub(in crate::aegraph) struct LiveImplicitUnits {
    masks: Vec<u128>, // Bitmask of live units `< 128` after each instruction index.
    overflow_offsets: Vec<usize>, // CSR row offsets (len `n + 1`) when any unit `>= 128` is live; empty otherwise.
    overflow_units: Vec<RegisterUnitId>, // Packed live units `>= 128` indexed by `overflow_offsets`.
}

impl LiveImplicitUnits {
    pub(in crate::aegraph) fn populate(&mut self, block: &selected_instructions::SelectedBlock) {
        let instruction_count = block.instructions.len();
        self.masks.clear();
        self.masks.resize(instruction_count, 0);
        self.overflow_offsets.clear();
        self.overflow_units.clear();

        let term = terminator_instruction(&block.terminator);
        let mut live_mask = 0u128;
        let mut live_overflow: Vec<RegisterUnitId> = Vec::new();
        for &unit in &term.implicit_uses {
            if unit.0 < 128 {
                live_mask |= 1u128 << unit.0;
            } else if !live_overflow.contains(&unit) {
                live_overflow.push(unit);
            }
        }

        let mut has_overflow = !live_overflow.is_empty();
        let mut raw_overflow: Vec<(usize, RegisterUnitId)> = Vec::new();

        for instruction_index in (0..instruction_count).rev() {
            self.masks[instruction_index] = live_mask;
            if !live_overflow.is_empty() {
                for &unit in &live_overflow {
                    raw_overflow.push((instruction_index, unit));
                }
            }
            let inst = &block.instructions[instruction_index];
            if live_mask != 0 || !live_overflow.is_empty() {
                let mut kill_mask = 0u128;
                let mut has_high_kill = false;
                for &unit in inst.implicit_defs.iter().chain(inst.clobbers.iter()) {
                    if unit.0 < 128 {
                        kill_mask |= 1u128 << unit.0;
                    } else {
                        has_high_kill = true;
                    }
                }
                live_mask &= !kill_mask;
                if has_high_kill && !live_overflow.is_empty() {
                    live_overflow.retain(|unit| {
                        !inst.implicit_defs.contains(unit) && !inst.clobbers.contains(unit)
                    });
                }
            }
            for &unit in &inst.implicit_uses {
                if unit.0 < 128 {
                    live_mask |= 1u128 << unit.0;
                } else if !live_overflow.contains(&unit) {
                    live_overflow.push(unit);
                    has_overflow = true;
                }
            }
        }

        if has_overflow && !raw_overflow.is_empty() {
            let mut counts = vec![0usize; instruction_count];
            for &(instruction_index, _) in &raw_overflow {
                counts[instruction_index] += 1;
            }
            self.overflow_offsets.reserve(instruction_count + 1);
            let mut cursor = 0usize;
            for &count in &counts {
                self.overflow_offsets.push(cursor);
                cursor += count;
            }
            self.overflow_offsets.push(cursor);
            self.overflow_units.resize(cursor, RegisterUnitId(0));
            let mut write_cursors = self.overflow_offsets[..instruction_count].to_vec();
            for (instruction_index, unit) in raw_overflow {
                let dst = write_cursors[instruction_index];
                self.overflow_units[dst] = unit;
                write_cursors[instruction_index] = dst + 1;
            }
        }
    }

    pub(in crate::aegraph) fn collect_region_units(
        &self,
        start: usize,
        end: usize,
        region_slice: &[SelectedInstruction],
        out: &mut Vec<RegisterUnitId>,
    ) {
        out.clear();
        let mut union_mask = 0u128;
        for &mask in &self.masks[start..end] {
            union_mask |= mask;
        }
        let mut has_high_region_use = false;
        for inst in region_slice {
            for &unit in &inst.implicit_uses {
                if unit.0 < 128 {
                    union_mask |= 1u128 << unit.0;
                } else {
                    has_high_region_use = true;
                }
            }
        }
        while union_mask != 0 {
            let bit = union_mask.trailing_zeros() as u16;
            union_mask &= union_mask - 1;
            out.push(RegisterUnitId(bit));
        }
        if !self.overflow_offsets.is_empty() {
            let ov_start = self.overflow_offsets[start];
            let ov_end = self.overflow_offsets[end];
            for &unit in &self.overflow_units[ov_start..ov_end] {
                if !out.contains(&unit) {
                    out.push(unit);
                }
            }
        }
        if has_high_region_use {
            for inst in region_slice {
                for &unit in &inst.implicit_uses {
                    if unit.0 >= 128 && !out.contains(&unit) {
                        out.push(unit);
                    }
                }
            }
        }
    }

    #[inline]
    pub(in crate::aegraph) fn clobbers_live_at(
        &self,
        position: usize,
        clobbers: &[RegisterUnitId],
    ) -> bool {
        if clobbers.is_empty() {
            return false;
        }
        let live_mask = self.masks[position];
        let has_overflow = !self.overflow_offsets.is_empty();
        if live_mask == 0 && !has_overflow {
            return false;
        }
        let overflow_slice = if has_overflow {
            &self.overflow_units
                [self.overflow_offsets[position]..self.overflow_offsets[position + 1]]
        } else {
            &[]
        };
        clobbers.iter().any(|unit| {
            if unit.0 < 128 {
                (live_mask & (1u128 << unit.0)) != 0
            } else {
                overflow_slice.contains(unit)
            }
        })
    }
}

#[inline]
pub(in crate::aegraph) fn row_safe_for_live_units(
    row: &RegisterInstructionConstraint,
    live_units: &[RegisterUnitId],
) -> bool {
    !row.clobbers.iter().any(|u| live_units.contains(u))
}

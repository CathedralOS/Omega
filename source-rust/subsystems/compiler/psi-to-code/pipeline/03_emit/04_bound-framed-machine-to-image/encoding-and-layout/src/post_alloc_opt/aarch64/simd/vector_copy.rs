//! Specialize canonical AArch64 `VectorCopyBytes` (176 B) and `ZeroBytes`
//! (124 B) rows in place when the incoming count register holds a known
//! constant. Propagates constants across basic blocks via a sound intersection
//! meet and only invalidates each loop's exact clobbered GPR mask so
//! consecutive loops of different or repeated sizes keep live constants intact.

use crate::post_alloc_opt::aarch64::decode::decode_aarch64;
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance as Control,
};
use selected_instructions::MachineAlternativeFamily;

#[derive(Clone, Copy, PartialEq, Eq)]
struct ConstState {
    known_mask: u32,
    values: [u64; 31],
}

impl ConstState {
    const EMPTY: Self = Self {
        known_mask: 0,
        values: [0; 31],
    };

    #[inline]
    fn clear(&mut self) {
        self.known_mask = 0;
    }

    #[inline]
    fn invalidate_mask(&mut self, mask: u32) {
        self.known_mask &= !mask & 0x7fff_ffff;
    }

    #[inline]
    fn set(&mut self, register: usize, value: u64) {
        if register < 31 {
            self.known_mask |= 1u32 << register;
            self.values[register] = value;
        }
    }

    #[inline]
    fn get(&self, register: usize) -> Option<u64> {
        if register < 31 && (self.known_mask & (1u32 << register)) != 0 {
            Some(self.values[register])
        } else {
            None
        }
    }

    #[inline]
    fn as_options(&self) -> [Option<u64>; 31] {
        let mut out = [None; 31];
        let mut mask = self.known_mask;
        while mask != 0 {
            let bit = mask.trailing_zeros() as usize;
            out[bit] = Some(self.values[bit]);
            mask &= mask - 1;
        }
        out
    }

    fn meet_with(&mut self, other: &Self) -> bool {
        let mut common = self.known_mask & other.known_mask;
        let old_mask = self.known_mask;
        let mut next_mask = common;
        while common != 0 {
            let bit = common.trailing_zeros() as usize;
            if self.values[bit] != other.values[bit] {
                next_mask &= !(1u32 << bit);
            }
            common &= common - 1;
        }
        self.known_mask = next_mask;
        next_mask != old_mask
    }
}

fn step_row(row_bytes: &[u8], state: &mut ConstState) {
    if !row_bytes.len().is_multiple_of(4) {
        state.clear();
        return;
    }
    for chunk in row_bytes.as_chunks::<4>().0 {
        let word = u32::from_le_bytes(*chunk);
        let rd = (word & 0x1f) as usize;
        // 64-bit `movz xD, #imm16, lsl #hw*16`: 0xd280_0000
        if word & 0xff80_0000 == 0xd280_0000 {
            let hw = ((word >> 21) & 3) * 16;
            let imm16 = u64::from((word >> 5) & 0xffff);
            state.set(rd, imm16 << hw);
            continue;
        }
        // 32-bit `movz wD, #imm16, lsl #hw*16`: 0x5280_0000 (zero-extends to 64 b)
        if word & 0xff80_0000 == 0x5280_0000 {
            let hw = ((word >> 21) & 3) * 16;
            let imm16 = u64::from((word >> 5) & 0xffff);
            if hw <= 16 {
                state.set(rd, imm16 << hw);
            } else {
                state.invalidate_mask(1u32 << rd);
            }
            continue;
        }
        // 64-bit `movk xD, #imm16, lsl #hw*16`: 0xf280_0000
        if word & 0xff80_0000 == 0xf280_0000 {
            if let Some(prev) = state.get(rd) {
                let hw = ((word >> 21) & 3) * 16;
                let imm16 = u64::from((word >> 5) & 0xffff);
                state.set(rd, (prev & !(0xffff_u64 << hw)) | (imm16 << hw));
            }
            continue;
        }
        // 64-bit `mov xD, xM` (`orr xD, xzr, xM`): 0xaa00_03e0
        if word & 0xffe0_ffe0 == 0xaa00_03e0 {
            let rm = ((word >> 16) & 0x1f) as usize;
            if rd < 31 {
                if rm == 31 {
                    state.set(rd, 0);
                } else if let Some(constant) = state.get(rm) {
                    state.set(rd, constant);
                } else {
                    state.invalidate_mask(1u32 << rd);
                }
            }
            continue;
        }
        // 32-bit `mov wD, wM` (`orr wD, wzr, wM`): 0x2a00_03e0
        if word & 0xffe0_ffe0 == 0x2a00_03e0 {
            let rm = ((word >> 16) & 0x1f) as usize;
            if rd < 31 {
                if rm == 31 {
                    state.set(rd, 0);
                } else if let Some(constant) = state.get(rm) {
                    state.set(rd, constant & 0xffff_ffff);
                } else {
                    state.invalidate_mask(1u32 << rd);
                }
            }
            continue;
        }
        let decoded = decode_aarch64(word);
        if decoded.is_barrier {
            state.clear();
            return;
        }
        state.invalidate_mask((decoded.writes as u32) & 0x7fff_ffff);
    }
}

fn transfer_block(
    block: &mut FunctionFragmentBlockSpan,
    mut state: ConstState,
    specialize: bool,
    changed: &mut bool,
) -> ConstState {
    for row in &mut block.instructions {
        if row.bytes.is_empty() {
            continue;
        }
        if !matches!(row.control, Control::None)
            || row.internal_machine_fixup.is_some()
            || row.normalized_foreign_call_fixup.is_some()
        {
            state.clear();
            continue;
        }
        if row.branch.is_some() {
            // Direct conditional/unconditional branches write no GPRs and their
            // targets are modeled by `SuccessorGraph`. Keep constants alive for
            // direct branches; fail closed on indirect or call-like rows.
            if row.bytes.len().is_multiple_of(4)
                && row.bytes.as_chunks::<4>().0.iter().all(|chunk| {
                    let word = u32::from_le_bytes(*chunk);
                    (word & 0xfc00_0000) == 0x1400_0000 // b
                        || (word & 0xff00_0010) == 0x5400_0000 // b.cond
                        || (word & 0x7e00_0000) == 0x3400_0000 // cbz/cbnz
                        || (word & 0x7e00_0000) == 0x3600_0000 // tbz/tbnz
                })
            {
                continue;
            }
            state.clear();
            continue;
        }
        if matches!(
            row.alternative.family,
            MachineAlternativeFamily::VectorCopyBytes | MachineAlternativeFamily::ZeroBytes
        ) {
            if specialize {
                let mut loop_bytes = row.bytes.to_vec();
                let options = state.as_options();
                if let Some(specialization) = isa_aarch64::specialize_aarch64_vector_byte_loop(
                    row.alternative,
                    &mut loop_bytes,
                    &options,
                ) {
                    if specialization.changed {
                        row.bytes = loop_bytes.into();
                        *changed = true;
                    }
                    state.invalidate_mask(specialization.clobbered_gpr_mask);
                    continue;
                }
            } else if let Some(specialization) = isa_aarch64::specialize_aarch64_vector_byte_loop(
                row.alternative,
                &mut row.bytes.to_vec(),
                &[None; 31],
            ) {
                state.invalidate_mask(specialization.clobbered_gpr_mask);
                continue;
            }
            state.clear();
            continue;
        }
        step_row(&row.bytes, &mut state);
    }
    state
}

/// Propagate 64-bit integer constants across basic blocks and specialize
/// canonical AArch64 `VectorCopyBytes` (176 B) and `ZeroBytes` (124 B) rows.
pub(in crate::post_alloc_opt) fn fold(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
) -> bool {
    let block_count = fragment.blocks.len();
    if block_count == 0 {
        return false;
    }
    let has_vector_byte_loop = fragment.blocks.iter().any(|block| {
        block.instructions.iter().any(|row| {
            matches!(
                row.alternative.family,
                MachineAlternativeFamily::VectorCopyBytes | MachineAlternativeFamily::ZeroBytes
            )
        })
    });
    if !has_vector_byte_loop {
        return false;
    }
    let mut changed = false;
    // Fast path for single-block functions: zero dataflow table allocations.
    if block_count == 1 || block_count > 512 {
        for block in &mut fragment.blocks {
            let _ = transfer_block(block, ConstState::EMPTY, true, &mut changed);
        }
        return changed;
    }
    let mut entry_states: Vec<Option<ConstState>> = vec![None; block_count];
    entry_states[0] = Some(ConstState::EMPTY);
    let mut worklist = Vec::with_capacity(block_count.min(32));
    let mut in_worklist = vec![false; block_count];
    worklist.push(0usize);
    in_worklist[0] = true;
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let Some(entry) = entry_states[block_index] else {
            continue;
        };
        let out = transfer_block(
            &mut fragment.blocks[block_index],
            entry,
            false,
            &mut changed,
        );
        for &succ in edges.of(block_index) {
            let succ = succ as usize;
            if succ >= block_count {
                continue;
            }
            let updated = match &mut entry_states[succ] {
                None => {
                    entry_states[succ] = Some(out);
                    true
                }
                Some(existing) => existing.meet_with(&out),
            };
            if updated && !in_worklist[succ] {
                in_worklist[succ] = true;
                worklist.push(succ);
            }
        }
    }
    for (block_index, block) in fragment.blocks.iter_mut().enumerate() {
        let entry = entry_states[block_index].unwrap_or(ConstState::EMPTY);
        let _ = transfer_block(block, entry, true, &mut changed);
    }
    changed
}

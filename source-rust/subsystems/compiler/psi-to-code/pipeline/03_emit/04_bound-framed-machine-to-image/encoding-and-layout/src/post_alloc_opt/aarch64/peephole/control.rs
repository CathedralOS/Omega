// Shortens AArch64 block-ending comparisons (SUB+CMP -> SUBS), threads repeated
// range-guard tests, and rotates test-only loop headers into latch backedges
// while preserving original Psi edges for later PC-relative patching.

use crate::pgo_layout::ResolvedControls;
use crate::pgo_layout::branch_flip::{invert_control_alternatives, invert_predicate};
use crate::post_alloc_opt::aarch64::decode::{
    REG_FLAGS, decode_aarch64, match_add_sub_imm64, read_u32_le,
};
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, is_region_eligible};
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan as Block, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentConditionalBranchEvidence as Conditional,
    FunctionFragmentConditionalBranchPredicate as Predicate,
    FunctionFragmentControlProvenance as Control, FunctionFragmentInstructionSpan as Row,
};
use target::Architecture;

pub(in crate::post_alloc_opt) fn fold_tests(
    fragment: &mut FunctionFragment,
    successors: &SuccessorGraph,
) -> bool {
    let blocks = &mut fragment.blocks;
    let mut changed = false;
    let mut foreign_sites = ForeignSiteSet::default();
    for source in 0..blocks.len() {
        let rows = &blocks[source].instructions;
        let Some((branch, body)) = rows.split_last() else {
            continue;
        };
        let Some(Branch::Conditional(condition)) = branch.branch.as_deref() else {
            continue;
        };
        if !condition.decoded_register_reads.is_empty() {
            continue;
        }
        let [.., update, compare] = body else {
            continue;
        };
        let (Some(arithmetic), Some(test)) =
            (read_u32_le(&update.bytes), read_u32_le(&compare.bytes))
        else {
            continue;
        };
        let Some(combined) = subtract_and_test(arithmetic, test, condition.predicate, || {
            let targets = successors.of(source);
            targets.len() == 2
                && targets
                    .iter()
                    .any(|&target| blocks[target as usize].block == condition.when_taken_block)
                && targets.iter().any(|&target| {
                    blocks[target as usize].block == condition.when_fallthrough_block
                })
                && targets
                    .iter()
                    .all(|&target| flags_unused(blocks, successors, target as usize))
        }) else {
            continue;
        };
        foreign_sites.populate_from_rows(rows);
        if !is_region_eligible(update, Architecture::Aarch64, &foreign_sites)
            || !is_region_eligible(compare, Architecture::Aarch64, &foreign_sites)
        {
            continue;
        }
        let [.., update, compare, _] = blocks[source].instructions.as_mut_slice() else {
            continue;
        };
        update.bytes.copy_from_slice(&combined.to_le_bytes());
        compare.bytes.clear();
        changed = true;
    }
    thread_repeated_tests(blocks, successors) || changed
}

const SET_FLAGS: u32 = 1 << 29;
const REGISTER: u32 = 31;

/// A compare is SUBS with a discarded result. Reusing a subtraction of the
/// same operands preserves all four flags provided neither input changed.
/// Comparing the *result* with zero preserves only N and Z. In that case
/// require an equality test and prove neither successor observes C or V.
/// A nonzero loop cutoff need not be reachable by repeated addition.
fn subtract_and_test(
    subtraction: u32,
    compare: u32,
    predicate: Predicate,
    flags_dead: impl FnOnce() -> bool,
) -> Option<u32> {
    let destination = subtraction & REGISTER;
    let source = (subtraction >> 5) & REGISTER;
    // SUB immediate (including LSL #12), or SUB with an unshifted register.
    let register_form = subtraction & 0x7fe0_fc00 == 0x4b00_0000;
    if destination == REGISTER || (!register_form && subtraction & 0x7f80_0000 != 0x5100_0000) {
        return None;
    }
    let combined = subtraction | SET_FLAGS;
    if compare == combined | REGISTER
        && destination != source
        && (!register_form || destination != (subtraction >> 16) & REGISTER)
    {
        return Some(combined);
    }
    // A write to Wn zero-extends into Xn. Testing only Wn after an Xn
    // subtraction can lose nonzero high bits.
    let width = subtraction & (1 << 31);
    let compare_zero = width | 0x7100_001f | (destination << 5);
    ((compare == compare_zero || compare == compare_zero | (1 << 31))
        && matches!(predicate, Predicate::ZeroV1 | Predicate::NonZeroV1)
        && flags_dead())
    .then_some(combined)
}

// Bound the lookahead even on empty jump cycles. An unknown instruction,
// call, conditional use or missing exit leaves the flags live.
pub(in crate::post_alloc_opt) fn flags_unused(
    blocks: &[Block],
    successors: &SuccessorGraph,
    mut index: usize,
) -> bool {
    let mut remaining = 32usize;
    while remaining != 0 {
        remaining -= 1;
        for row in &blocks[index].instructions {
            if matches!(row.control, Control::Return { .. }) {
                let (words, tail) = row.bytes.as_chunks::<4>();
                if !tail.is_empty() {
                    return false;
                }
                let Some((&last, prefix)) = words.split_last() else {
                    return false;
                };
                if u32::from_le_bytes(last) != 0xd65f_03c0 {
                    return false;
                }
                for &bytes in prefix {
                    let decoded = decode_aarch64(u32::from_le_bytes(bytes));
                    if decoded.is_barrier || decoded.reads & REG_FLAGS != 0 {
                        return false;
                    }
                    if decoded.writes & REG_FLAGS != 0 {
                        return true;
                    }
                }
                return true;
            }
            if matches!(row.branch.as_deref(), Some(Branch::Jump(_))) {
                break;
            }
            if row.branch.is_some()
                || !matches!(row.control, Control::None)
                || row.internal_machine_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.alternative.family.is_external_effect_barrier()
                || remaining == 0
            {
                return false;
            }
            remaining -= 1;
            if row.bytes.is_empty() {
                continue;
            }
            let Some(word) = read_u32_le(&row.bytes) else {
                return false;
            };
            let decoded = decode_aarch64(word);
            if decoded.is_barrier || decoded.reads & REG_FLAGS != 0 {
                return false;
            }
            if decoded.writes & REG_FLAGS != 0 {
                return true;
            }
        }
        let &[target] = successors.of(index) else {
            return false;
        };
        index = target as usize;
    }
    false
}

pub(in crate::post_alloc_opt) fn guard(block: &Block) -> Option<(u32, &Conditional)> {
    let [.., compare, branch] = block.instructions.as_slice() else {
        return None;
    };
    let Branch::Conditional(condition) = branch.branch.as_deref()? else {
        return None;
    };
    if !matches!(compare.control, Control::None)
        || !condition.decoded_register_reads.is_empty()
        || compare.branch.is_some()
        || compare.internal_machine_fixup.is_some()
        || compare.image_address_fixup.is_some()
        || compare.normalized_foreign_call_fixup.is_some()
        || compare.alternative.family.is_external_effect_barrier()
        || branch.internal_machine_fixup.is_some()
        || branch.image_address_fixup.is_some()
        || branch.normalized_foreign_call_fixup.is_some()
        || branch.alternative.family.is_external_effect_barrier()
        || matches!(
            condition.predicate,
            Predicate::BranchIfNonZeroI64V1 | Predicate::BranchIfZeroI64V1
        )
    {
        return None;
    }
    let word = read_u32_le(&compare.bytes)?;
    // CMP immediate or unshifted register, with no result other than NZCV.
    (word & 0x7f80_001f == 0x7100_001f || word & 0x7fe0_fc1f == 0x6b00_001f)
        .then_some((word, condition))
}

fn leaves_inputs_unchanged(row: &Row, inputs: u128) -> bool {
    if !matches!(row.control, Control::None)
        || row.branch.is_some()
        || row.internal_machine_fixup.is_some()
        || row.normalized_foreign_call_fixup.is_some()
        || row.image_address_fixup.is_some()
        || row.alternative.family.is_external_effect_barrier()
    {
        return false;
    }
    let Some(word) = read_u32_le(&row.bytes) else {
        return false;
    };
    let decoded = decode_aarch64(word);
    !decoded.is_barrier && decoded.writes & inputs == 0
}

/// A range guard often leads back to a second copy of the same test in
/// scalar cleanup. The taken edge knows its result. The next block on the
/// fallthrough edge knows the opposite result if it has no other entrance
/// and preserves the inputs. That path must also discard the skipped flags.
fn thread_repeated_tests(blocks: &mut [Block], successors: &SuccessorGraph) -> bool {
    let mut incoming = Vec::<u8>::new();
    let mut redirects = Vec::new();
    for (source, block) in blocks.iter().enumerate() {
        let Some((comparison, condition)) = guard(block) else {
            continue;
        };
        let Some(target) = successors
            .of(source)
            .iter()
            .map(|&index| index as usize)
            .find(|&index| blocks[index].block == condition.when_taken_block)
        else {
            continue;
        };
        if target == source || blocks[target].instructions.len() != 2 {
            continue;
        }
        let Some((repeated, test)) = guard(&blocks[target]) else {
            continue;
        };
        if comparison == repeated {
            if condition.predicate == test.predicate {
                if test.when_taken_block != condition.when_taken_block {
                    redirects.push((source, test.when_taken_block));
                }
                continue;
            }
            if condition.predicate == invert_predicate(test.predicate) {
                if test.when_fallthrough_block != condition.when_taken_block {
                    redirects.push((source, test.when_fallthrough_block));
                }
                continue;
            }
        }
        let Some(previous) = source.checked_sub(1) else {
            continue;
        };
        let Some((prior, predecessor)) = guard(&blocks[previous]) else {
            continue;
        };
        if prior != repeated
            || predecessor.predicate != test.predicate
            || predecessor.when_fallthrough_block != block.block
            || predecessor.when_taken_block == block.block
        {
            continue;
        }
        if incoming.is_empty() {
            incoming.resize(blocks.len(), 0);
            for index in 0..blocks.len() {
                for &destination in successors.of(index) {
                    let count = &mut incoming[destination as usize];
                    *count = count.saturating_add(1);
                }
            }
        }
        let inputs = decode_aarch64(repeated).reads;
        if incoming[source] != 1
            || !block.instructions[..block.instructions.len() - 1]
                .iter()
                .all(|row| leaves_inputs_unchanged(row, inputs))
        {
            continue;
        }
        if blocks
            .get(target + 1)
            .is_some_and(|next| next.block == test.when_fallthrough_block)
            && test.when_fallthrough_block != condition.when_taken_block
            && flags_unused(blocks, successors, target + 1)
        {
            redirects.push((source, test.when_fallthrough_block));
        }
    }
    let redirected = !redirects.is_empty();
    for (source, destination) in redirects {
        if let Some(Branch::Conditional(condition)) = blocks[source]
            .instructions
            .last_mut()
            .and_then(|row| row.branch.as_mut().map(std::sync::Arc::make_mut))
        {
            condition.when_taken_block = destination;
        }
    }
    redirected
}

fn inert(row: &Row) -> bool {
    row.bytes.is_empty()
        && row.branch.is_none()
        && matches!(row.control, Control::None)
        && row.internal_machine_fixup.is_none()
        && row.image_address_fixup.is_none()
        && row.normalized_foreign_call_fixup.is_none()
        && !row.alternative.family.is_external_effect_barrier()
}

/// A compare-only header can repeat its exact comparison at the end of the
/// counter update. Both paths then see the same NZCV, even for a stride that
/// steps past the bound. Keep the branch in its own row for PC-relative patching.
fn append_counter_test(header: &Block, body: &mut [Row], sites: &ForeignSiteSet) -> bool {
    let Some((compare, _)) = guard(header) else {
        return false;
    };
    if !header.instructions[..header.instructions.len() - 2]
        .iter()
        .all(inert)
    {
        return false;
    }
    // Edge transfers can put the increment in a predecessor and leave
    // only zero-byte copies in the latch. Repeat CMP at the original
    // jump, after all incoming paths have finished their updates.
    if body.iter().all(inert)
        && let Some(slot) = body.last_mut()
        && !sites.matches_row(slot)
    {
        slot.bytes.extend_from_slice(&compare.to_le_bytes());
        return true;
    }
    let Some(update) = body.iter_mut().rev().find(|row| !inert(row)) else {
        return false;
    };
    if !is_region_eligible(update, Architecture::Aarch64, sites) {
        return false;
    }
    let Some(counter) = read_u32_le(&update.bytes).and_then(match_add_sub_imm64) else {
        return false;
    };
    if counter.rd == REGISTER
        || counter.rd != counter.rn
        || counter.delta == 0
        || decode_aarch64(compare).reads & (1 << counter.rd) == 0
    {
        return false;
    }
    update.bytes.extend_from_slice(&compare.to_le_bytes());
    true
}

/// Repeat a test-only loop header at the latch. The original guard rejects
/// zero trips. The latch branches directly to the body and falls through to
/// the adjacent exit. Both paths still take the original unconditional Psi
/// edge. CBZ and CBNZ leave flags intact, and ordinary CMP reproduces them.
pub(in crate::post_alloc_opt) fn rotate_loop_tests(
    fragment: &mut FunctionFragment,
    controls: &mut ResolvedControls<'_>,
    successors: &SuccessorGraph,
) -> bool {
    let mut backedges = Vec::new();
    let mut sites = ForeignSiteSet::default();
    for index in 1..fragment.blocks.len().saturating_sub(1) {
        let &[target] = successors.of(index) else {
            continue;
        };
        let (earlier, rest) = fragment.blocks.split_at_mut(index);
        let [body, exit, ..] = rest else { continue };
        let Some(header) = earlier.get(target as usize) else {
            continue;
        };
        let Some((test, prefix)) = header.instructions.split_last() else {
            continue;
        };
        let Some(word) = read_u32_le(&test.bytes) else {
            continue;
        };
        let first_body_block = earlier
            .get(target as usize + 1)
            .map_or(body.block, |block| block.block);
        let register_test = word & 0x7e00_0000 == 0x3400_0000;
        let Some((latch, updates)) = body.instructions.split_last_mut() else {
            continue;
        };
        let (Some(Branch::Conditional(condition)), Some(Branch::Jump(jump))) =
            (test.branch.as_deref(), latch.branch.as_deref())
        else {
            continue;
        };
        if jump.target_block != header.block
            || condition.when_taken_block != exit.block
            || condition.when_fallthrough_block != first_body_block
            || (register_test
                && (condition.decoded_register_reads.len() != 1 || !prefix.iter().all(inert)))
            || (!register_test && word & 0xff00_0010 != 0x5400_0000)
            || latch.bytes.len() != 4
            || latch.internal_machine_fixup.is_some()
            || latch.image_address_fixup.is_some()
            || latch.normalized_foreign_call_fixup.is_some()
            || latch.alternative.family.is_external_effect_barrier()
            || test.internal_machine_fixup.is_some()
            || test.image_address_fixup.is_some()
            || test.normalized_foreign_call_fixup.is_some()
            || test.alternative.family.is_external_effect_barrier()
        {
            continue;
        }
        let predicate = invert_predicate(condition.predicate);
        let Some(forms) = controls.get(test.instruction).and_then(|original| {
            invert_control_alternatives(Architecture::Aarch64, original, predicate)
        }) else {
            continue;
        };
        let template = &forms.baseline;
        if template.bytes.len() != 4
            || template.footprint.register_reads.as_slice()
                != condition.decoded_register_reads.as_ref()
            || template.footprint.encoded != *condition.decoded_effects
        {
            continue;
        }
        if !register_test {
            sites.populate_from_rows(updates);
            if !append_counter_test(header, updates, &sites) {
                continue;
            }
        }
        let mut backedge = condition.clone();
        backedge.source_block = body.block;
        backedge.predicate = predicate;
        backedge.when_taken_edge = jump.target_edge;
        backedge.when_fallthrough_edge = jump.target_edge;
        backedge.when_taken_block = first_body_block;
        backedge.when_fallthrough_block = exit.block;
        latch.branch = Some(std::sync::Arc::new(Branch::Conditional(backedge)));
        latch.alternative = template.alternative;
        latch.bytes.copy_from_slice(&template.bytes);
        backedges.push((latch.instruction, forms));
    }
    let changed = !backedges.is_empty();
    controls.extend_backedges(backedges);
    changed
}

#[cfg(test)]
mod tests {
    use super::flags_unused;
    use crate::post_alloc_opt::{spill_reload::build_successors, tests::make_row};
    use machine_code::{
        FunctionFragment, FunctionFragmentBlockSpan as Block,
        FunctionFragmentControlProvenance as Control,
    };
    use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId};
    use semantic_vocabulary::{EdgeId, MachineId};

    fn single_block_fragment(
        instructions: Vec<machine_code::FunctionFragmentInstructionSpan>,
    ) -> FunctionFragment {
        FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 0,
            bytes: Vec::new(),
            blocks: vec![Block {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 0,
                instructions,
            }],
        }
    }

    #[test]
    fn flags_unused_checks_return_epilogue_and_external_barriers() {
        let ret = 0xd65f_03c0u32;
        let add_sp = 0x9100_43ffu32; // add sp, sp, #16
        let csel_eq = 0x9a82_0020u32; // csel x0, x1, x2, eq (reads NZCV)
        let return_control = Control::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        };

        // Plain epilogue (`add sp, sp, #16; ret`) does not read flags.
        let mut epilogue_bytes = add_sp.to_le_bytes().to_vec();
        epilogue_bytes.extend_from_slice(&ret.to_le_bytes());
        let plain =
            single_block_fragment(vec![make_row(0, 0, epilogue_bytes, return_control.clone())]);
        let succ = build_successors(&plain).unwrap();
        assert!(flags_unused(&plain.blocks, &succ, 0));

        // Return row with a flag-reading word before `ret` must keep flags live.
        let mut reading_bytes = csel_eq.to_le_bytes().to_vec();
        reading_bytes.extend_from_slice(&ret.to_le_bytes());
        let reading =
            single_block_fragment(vec![make_row(0, 0, reading_bytes, return_control.clone())]);
        let succ = build_successors(&reading).unwrap();
        assert!(!flags_unused(&reading.blocks, &succ, 0));

        // External-effect barrier before return must keep flags live.
        let mut barrier = make_row(0, 0, 0x9100_0400u32.to_le_bytes().to_vec(), Control::None);
        barrier.alternative = MachineAlternativeKey {
            family: MachineAlternativeFamily::HostedWriteByteI32,
            variant: 0,
        };
        let with_barrier = single_block_fragment(vec![
            barrier,
            make_row(1, 4, ret.to_le_bytes().to_vec(), return_control),
        ]);
        let succ = build_successors(&with_barrier).unwrap();
        assert!(!flags_unused(&with_barrier.blocks, &succ, 0));
    }

    #[test]
    fn guard_and_thread_repeated_tests_reject_barriers_and_self_loops() {
        use super::{guard, thread_repeated_tests};
        use machine_code::{
            FunctionFragmentBranchEvidence as Branch,
            FunctionFragmentConditionalBranchEvidence as Conditional,
            FunctionFragmentConditionalBranchPredicate as Predicate,
        };
        use selected_instructions::MachineEncodedEffects;

        let cmp_x0_10 = 0xf100_281fu32; // cmp x0, #10
        let b_eq = 0x5400_0000u32; // b.eq #0
        let make_guard_block = |id: u32, taken: u32, fall: u32, branch_barrier: bool| {
            let mut branch_row =
                make_row(id * 2 + 1, 4, b_eq.to_le_bytes().to_vec(), Control::None);
            if branch_barrier {
                branch_row.alternative = MachineAlternativeKey {
                    family: MachineAlternativeFamily::HostedWriteByteI32,
                    variant: 0,
                };
            }
            branch_row.branch = Some(std::sync::Arc::new(Branch::Conditional(Conditional {
                predicate: Predicate::ZeroV1,
                source_block: SelectedBlockId(id),
                when_taken_edge: EdgeId::new(1),
                when_taken_block: SelectedBlockId(taken),
                when_taken_offset: 0,
                when_fallthrough_edge: EdgeId::new(2),
                when_fallthrough_block: SelectedBlockId(fall),
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(MachineEncodedEffects::fallthrough_v1(
                    Vec::new(),
                    Vec::new(),
                )),
            })));
            Block {
                block: SelectedBlockId(id),
                offset: 0,
                byte_count: 8,
                instructions: vec![
                    make_row(id * 2, 0, cmp_x0_10.to_le_bytes().to_vec(), Control::None),
                    branch_row,
                ],
            }
        };

        // Branch carrying an external-effect barrier must be rejected by `guard`.
        assert!(guard(&make_guard_block(0, 1, 1, false)).is_some());
        assert!(guard(&make_guard_block(0, 1, 1, true)).is_none());

        // Self-loop guard (`B0 -> B0` on taken) must not report a no-op redirect.
        let mut self_loop = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 0,
            bytes: Vec::new(),
            blocks: vec![
                make_guard_block(0, 0, 1, false),
                Block {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 4,
                    instructions: vec![make_row(
                        10,
                        0,
                        0xd65f_03c0u32.to_le_bytes().to_vec(),
                        Control::Return {
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    )],
                },
            ],
        };
        let succ = build_successors(&self_loop).unwrap();
        assert!(!thread_repeated_tests(&mut self_loop.blocks, &succ));

        // Threading into a self-loop target (`B0 -> B1`, `B1 -> B1`) must not report a no-op redirect.
        let mut into_self_loop = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 0,
            bytes: Vec::new(),
            blocks: vec![
                make_guard_block(0, 1, 2, false),
                make_guard_block(1, 1, 2, false),
                Block {
                    block: SelectedBlockId(2),
                    offset: 0,
                    byte_count: 4,
                    instructions: vec![make_row(
                        10,
                        0,
                        0xd65f_03c0u32.to_le_bytes().to_vec(),
                        Control::Return {
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    )],
                },
            ],
        };
        let succ = build_successors(&into_self_loop).unwrap();
        assert!(!thread_repeated_tests(&mut into_self_loop.blocks, &succ));
    }
}

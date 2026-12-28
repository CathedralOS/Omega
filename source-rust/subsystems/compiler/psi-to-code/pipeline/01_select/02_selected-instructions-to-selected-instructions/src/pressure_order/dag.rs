// Bounded scheduling for scalar and packed integer DAGs.
use super::{
    Kind, RegisterOperandAccess, SelectedFunction, SelectedInstruction, VirtualRegisterId,
    renumber_function,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::FunctionMachineContext;
use selected_instructions::{SelectedBlockId, SelectedProgramContracts, VectorWidthBits};
use selected_instructions::{
    compaction::{EdgeRegister, successor_registers},
    scratch::{StampMap, StampSet},
    terminator_instruction, terminator_successors,
};
use std::cmp::Reverse;

const WIDTH: usize = 256;

#[derive(Clone, PartialEq, Eq)]
struct Registers(Box<[u64]>);

impl Registers {
    fn empty(words: usize) -> Self {
        Self(vec![0; words].into_boxed_slice())
    }

    fn contains(&self, value: VirtualRegisterId) -> bool {
        self.0[value.0 as usize / 64] & (1 << (value.0 % 64)) != 0
    }

    fn insert(&mut self, value: VirtualRegisterId) {
        self.0[value.0 as usize / 64] |= 1 << (value.0 % 64);
    }

    fn extend_except(&mut self, other: &Self, excluded: &Self) {
        for (index, word) in self.0.iter_mut().enumerate() {
            *word |= other.0[index] & !excluded.0[index];
        }
    }

    fn before(&mut self, row: &SelectedInstruction) {
        for value in row.vreg_defs() {
            self.0[value.0 as usize / 64] &= !(1 << (value.0 % 64));
        }
        for value in row.vreg_uses() {
            self.insert(value);
        }
    }
}

pub(crate) struct Capacity {
    vectors: Registers,
    gpr: u16,
    machine: Option<FunctionMachineContext>,
}

impl Capacity {
    #[cfg(test)]
    pub(super) fn scalar(gpr: u16) -> Self {
        Self {
            vectors: Registers::empty(0),
            gpr,
            machine: None,
        }
    }

    pub(crate) fn new(
        function: &SelectedFunction,
        contracts: &SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        let (scalar_limit, vector_limit) = super::scheduling_limits(environment.target());
        if scalar_limit == 0 || !function.ids_are_positions() {
            return None;
        }
        let keys = environment.selected_keys();
        let gpr = environment
            .constraint(keys.materialize_i64)?
            .operands
            .first()?
            .class;
        let classes = [
            keys.packed_load_128,
            keys.packed_load_256,
            keys.packed_load_512,
        ]
        .map(|key| Some(environment.constraint(key?)?.operands.get(1)?.class));
        let mut vectors = Registers::empty(function.virtual_registers.len().div_ceil(64));
        let mut count = 0;
        for register in &function.virtual_registers {
            if classes.contains(&Some(register.class)) {
                vectors.insert(register.id);
                count += 1;
            } else if register.class != gpr {
                return None;
            }
        }
        let machine = FunctionMachineContext::new(function, contracts, environment)?;
        let gpr = scalar_limit.min(machine.gpr_capacity());
        if function.virtual_registers.len() - count <= usize::from(gpr)
            && count <= usize::from(vector_limit.min(machine.baseline_vector_capacity()))
        {
            return None;
        }
        Some(Self {
            vectors,
            gpr,
            machine: (count != 0).then_some(machine),
        })
    }

    fn vector_limit(&self, block: SelectedBlockId, window: &[SelectedInstruction]) -> u16 {
        let Some(machine) = &self.machine else {
            return 0;
        };
        let features = machine.x86_features_at_block(block);
        let mut supports_vl = true;
        for row in window {
            if let Some(metadata) = row.kind.vector_metadata() {
                if metadata.width_bits == VectorWidthBits::Bits512 {
                    return machine.vector_capacity_at_block(block, false, true);
                }
                supports_vl &= row
                    .kind
                    .evex_vl_requirement()
                    .is_some_and(|feature| features.contains(feature));
            }
        }
        let units = machine.vector_capacity_at_block(block, supports_vl, false);
        if units > machine.baseline_vector_capacity() {
            units
        } else {
            units.min(super::scheduling_limits(machine.target()).1)
        }
    }
}

// Edge arguments are read here. Parameters are defined on entry to the
// successor and must not propagate backwards through the back edge.
fn exits(function: &SelectedFunction, visits: &mut u64) -> Option<Vec<Registers>> {
    // Charge bitset storage before allocation and every fixed-point round
    // by its word count. Large but sparse CFGs pay for their actual sizes.
    let words = function.virtual_registers.len().div_ceil(64);
    let mut transfers = Vec::with_capacity(function.blocks.len());
    for block in &function.blocks {
        *visits = visits.checked_sub(5 * words as u64)?;
        let mut used = Registers::empty(words);
        let mut killed = Registers::empty(words);
        let mut edges = Vec::new();
        for edge in terminator_successors(&block.terminator) {
            *visits = visits.checked_sub(words as u64)?;
            let mut parameters = Registers::empty(words);
            successor_registers(edge, |role, value| match role {
                EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                    used.insert(value)
                }
                EdgeRegister::Parameter | EdgeRegister::CaseParameter => parameters.insert(value),
            });
            edges.push((edge.block.0 as usize, parameters));
        }
        let terminal = terminator_instruction(&block.terminator);
        let exit_uses = used.clone();
        for row in std::iter::once(terminal).chain(block.instructions.iter().rev()) {
            used.before(row);
            for value in row.vreg_defs() {
                killed.insert(value);
            }
        }
        transfers.push((used, killed, edges, exit_uses));
    }
    let mut incoming = vec![Registers::empty(words); transfers.len()];
    let mut outgoing = incoming.clone();
    let mut entry = Registers::empty(words);
    loop {
        let mut changed = false;
        for (index, (used, killed, edges, exit_uses)) in transfers.iter().enumerate().rev() {
            *visits = visits.checked_sub((1 + edges.len() as u64) * words as u64)?;
            let live = &mut outgoing[index];
            live.0.fill(0);
            for (target, parameters) in edges {
                live.extend_except(incoming.get(*target)?, parameters);
            }
            entry.0.copy_from_slice(&used.0);
            entry.extend_except(live, killed);
            for (word, &arguments) in live.0.iter_mut().zip(&exit_uses.0) {
                *word |= arguments;
            }
            changed |= incoming[index] != entry;
            std::mem::swap(&mut incoming[index], &mut entry);
        }
        if !changed {
            return Some(outgoing);
        }
    }
}

pub(super) fn load(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Load64 { .. }
            | Kind::Load32 { .. }
            | Kind::Load16 { .. }
            | Kind::Load8 { .. }
            | Kind::PackedLoad128 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedLoad512 { .. }
            | Kind::PackedLoad128Indexed { .. }
            | Kind::PackedLoad256Indexed { .. }
            | Kind::PackedLoad128Frame { .. }
            | Kind::PackedLoad256Frame { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedLoadInteger512 { .. }
    )
}

fn copy(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::CopyI64 | Kind::PackedCopy128Reg | Kind::PackedCopy256Reg | Kind::PackedCopy512Reg
    )
}

// Admit only register forms. Some packed arithmetic has implicit memory
// operands, and floating operations can observe or update FP state.
fn packed(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedBroadcastGpr256 { .. }
            | Kind::PackedBroadcastGpr { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedMaterializeZero256
            | Kind::PackedMaterializeZero512
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedBitAndU32x4Reg
            | Kind::PackedBitOrU32x4Reg
            | Kind::PackedAddU64x2Reg
            | Kind::PackedSubU64x2Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedWidenU8x16ToI16x16Reg
            | Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedMaxI16x8Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedSubU8x16Reg
            | Kind::PackedBitAndU8x16Reg
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedAddU32x4Reg
            | Kind::PackedBitXorU32x4Reg
            | Kind::PackedAddI16x16Reg
            | Kind::PackedSubI16x16Reg
            | Kind::PackedMulI16x16Reg
            | Kind::PackedMinI16x16Reg
            | Kind::PackedMaxI16x16Reg
            | Kind::PackedAbsI16x16Reg
            | Kind::PackedCmpGtI16x16Reg
            | Kind::PackedCmpEqI16x16Reg
            | Kind::PackedSraI16x16Reg { .. }
            | Kind::PackedAddI32x8Reg
            | Kind::PackedSubI32x8Reg
            | Kind::PackedMulI32x8Reg
            | Kind::PackedAddU8x32Reg
            | Kind::PackedSubU8x32Reg
            | Kind::PackedAndU8x32Reg
            | Kind::PackedOrU8x32Reg
            | Kind::PackedXorU8x32Reg
            | Kind::PackedAndNotU8x32Reg
    )
}

pub(super) fn movable(row: &SelectedInstruction) -> bool {
    let Some((output, inputs)) = row.operands.split_last() else {
        return false;
    };
    (super::reduction(row)
        || load(row.kind)
        || copy(row.kind)
        || packed(row.kind)
        || matches!(
            row.kind,
            Kind::BitwiseXorI64Immediate { .. }
                | Kind::BitwiseOrI64Immediate { .. }
                | Kind::BitwiseAndI64Immediate { .. }
                | Kind::MaterializeI64 { .. }
                | Kind::WrappingMultiplyI64Immediate { .. }
                | Kind::WrappingAddI64Immediate { .. }
        ))
        && inputs.len() <= 2
        && output.access == RegisterOperandAccess::Def
        && inputs
            .iter()
            .all(|input| input.access == RegisterOperandAccess::Use)
        && row.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
        && row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.provenance.edges.is_empty()
        && !row.provenance.has_any_obligations()
        && row.provenance.work_settles_only_claimed_sites()
}

// A copy with a surviving source cannot share its home with the result.
// Count these pair costs before committing to the new interference graph.
#[derive(Default)]
struct Cost {
    gpr: u32,
    vector: u32,
    broken: usize,
}

impl Cost {
    fn improves(&self, old: &Self, prioritize_vectors: bool) -> bool {
        self.broken <= old.broken
            && if prioritize_vectors {
                self.vector < old.vector && self.gpr <= old.gpr
            } else {
                self.gpr < old.gpr && self.vector <= old.vector
            }
    }
}

fn cost<'a>(
    reverse: impl Iterator<Item = &'a SelectedInstruction>,
    live_out: &Registers,
    capacity: &Capacity,
) -> Cost {
    let mut live = live_out.clone();
    let mut result = Cost::default();
    let mut measure = |set: &Registers| {
        let mut gpr = 0;
        let mut vector = 0;
        for (index, &word) in set.0.iter().enumerate() {
            let mask = capacity.vectors.0.get(index).copied().unwrap_or(0);
            vector += (word & mask).count_ones();
            gpr += (word & !mask).count_ones();
        }
        result.gpr = result.gpr.max(gpr);
        result.vector = result.vector.max(vector);
    };
    measure(&live);
    for row in reverse {
        if copy(row.kind) && row.vreg_uses().any(|value| live.contains(value)) {
            result.broken += 1;
        }
        live.before(row);
        measure(&live);
    }
    result
}

#[derive(Default)]
struct WindowScratch {
    producer: StampMap<usize>,
    readers: StampMap<usize>,
    seen: StampSet,
}

// Sethi-Ullman order is a tie-breaker, since shared operands and ordered
// loads can invalidate a tree's optimal order. Visit each producer once.
fn demand_order(
    rows: &[SelectedInstruction],
    inputs: &mut [[Option<usize>; 2]],
    producer: &mut StampMap<usize>,
) -> Vec<usize> {
    producer.clear();
    let mut demand = [1u8; WIDTH];
    let mut roots = vec![true; rows.len()];
    for (index, row) in rows.iter().enumerate() {
        for (slot, value) in row.vreg_uses().enumerate() {
            if let Some(&parent) = producer.get(value.0) {
                inputs[index][slot] = Some(parent);
                roots[parent] = false;
            }
        }
        inputs[index].sort_by_key(|input| Reverse(input.map(|parent| demand[parent])));
        if let [Some(first), second] = inputs[index] {
            demand[index] = demand[first]
                + u8::from(
                    second.is_some_and(|other| other != first && demand[other] == demand[first]),
                );
        }
        producer.insert(row.vreg_defs().next().unwrap().0, index);
    }
    let mut rank = vec![usize::MAX; rows.len()];
    let mut stack = Vec::new();
    let mut next = 0;
    for (root, is_root) in roots.into_iter().enumerate() {
        if !is_root {
            continue;
        }
        stack.push((root, false));
        while let Some((index, expanded)) = stack.pop() {
            if rank[index] != usize::MAX {
                continue;
            }
            if expanded {
                rank[index] = next;
                next += 1;
            } else {
                stack.push((index, true));
                stack.extend(
                    inputs[index]
                        .iter()
                        .rev()
                        .flatten()
                        .map(|&parent| (parent, false)),
                );
            }
        }
    }
    rank
}

fn plan(
    rows: &[SelectedInstruction],
    live_out: &Registers,
    in_bank: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut WindowScratch,
) -> Option<Vec<usize>> {
    let mut inputs = vec![[None; 2]; rows.len()];
    let rank = demand_order(rows, &mut inputs, &mut scratch.producer);
    let readers = &mut scratch.readers;
    let seen = &mut scratch.seen;
    readers.clear();
    seen.clear();
    // One bit per instruction, independent of the number of vregs.
    let mut required = vec![[0u64; WIDTH / 64]; rows.len()];
    let mut depend = |child: usize, parent: usize| {
        required[child][parent / 64] |= 1 << (parent % 64);
    };
    let mut previous_load = None;
    for (index, row) in rows.iter().enumerate() {
        for &parent in inputs[index].iter().flatten() {
            depend(index, parent);
        }
        for value in row.vreg_uses() {
            seen.insert(value.0);
            readers.insert(value.0, readers.get(value.0).copied().unwrap_or(0) + 1);
        }
        let result = row.vreg_defs().next()?;
        // Reject anti/output dependencies and destructive updates.
        if !seen.insert(result.0) {
            return None;
        }
        if load(row.kind)
            && let Some(parent) = previous_load.replace(index)
        {
            depend(index, parent);
        }
        // Preserve the last writer of every architectural unit.
        for unit in &row.clobbers {
            let last = rows
                .iter()
                .rposition(|other| other.clobbers.contains(unit))?;
            if last != index {
                depend(last, index);
            }
        }
    }
    let mut pending: Vec<_> = (0..rows.len()).collect();
    let mut issued = [0u64; WIDTH / 64];
    let mut order = Vec::with_capacity(rows.len());
    while !pending.is_empty() {
        let (slot, &chosen) = pending
            .iter()
            .enumerate()
            .filter(|&(_, &index)| {
                required[index]
                    .iter()
                    .zip(&issued)
                    .all(|(parents, done)| parents & !done == 0)
            })
            .min_by_key(|&(_, &index)| {
                let row = &rows[index];
                let mut killed = 0;
                let mut previous = None;
                for value in row.vreg_uses() {
                    if previous != Some(value)
                        && in_bank(value)
                        && !live_out.contains(value)
                        && readers.get(value.0).copied()
                            == Some(row.vreg_uses().filter(|&input| input == value).count())
                    {
                        killed += 1;
                    }
                    previous = Some(value);
                }
                let produced = row.vreg_defs().any(|value| {
                    in_bank(value)
                        && (live_out.contains(value)
                            || readers.get(value.0).is_some_and(|&count| count != 0))
                });
                (
                    i32::from(produced) - killed,
                    copy(row.kind) && killed == 0,
                    rank[index],
                    index,
                )
            })?;
        for value in rows[chosen].vreg_uses() {
            *readers.get_mut(value.0)? -= 1;
        }
        issued[chosen / 64] |= 1 << (chosen % 64);
        pending.swap_remove(slot);
        order.push(chosen);
    }
    Some(order)
}

pub(super) fn schedule(
    function: &mut SelectedFunction,
    capacity: &Capacity,
    visits: &mut u64,
    checks: &mut u64,
    candidates: &mut u64,
) -> bool {
    if capacity.gpr == 0 || !function.ids_are_positions() {
        return false;
    }
    let Some(outgoing) = exits(function, visits) else {
        return false;
    };
    // Stage 07 assigns every edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if any two members
    // interfere (`UnsupportedEdgeTransfer`). Treat definitions of edge-transfer
    // arguments as window barriers so scheduling never moves an argument
    // definition ahead of a use of its target parameter (or vice versa).
    let mut edge_transfer_arguments = StampSet::new();
    for block in &function.blocks {
        for edge in terminator_successors(&block.terminator) {
            successor_registers(edge, |role, value| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Case) {
                    edge_transfer_arguments.insert(value.0);
                }
            });
        }
    }
    let mut scratch = WindowScratch::default();
    // Inspect shared block storage without detaching it. Reordering within
    // a certified window preserves the live set at both boundaries.
    let mut accepted = Vec::new();
    for (block, mut live) in function.blocks.iter().zip(outgoing) {
        live.before(terminator_instruction(&block.terminator));
        let rows = &block.instructions;
        let mut end = rows.len();
        while end > 0 && *candidates > 0 {
            let mut start = end;
            while start > 0
                && end - start < WIDTH
                && movable(&rows[start - 1])
                && !rows[start - 1]
                    .vreg_defs()
                    .any(|value| edge_transfer_arguments.contains(value.0))
            {
                start -= 1;
            }
            if start == end {
                end -= 1;
                live.before(&rows[end]);
                continue;
            }
            let window = &rows[start..end];
            // Each issue removes one candidate from the remaining scan.
            // Charge measurement of both the original and candidate cuts.
            let measure = ((window.len() + 1) * live.0.len()) as u64;
            let work = (window.len() * (window.len() + 1) / 2) as u64 + measure;
            if window.len() >= 3 && measure + work <= *visits && work <= *checks {
                *visits -= measure;
                let old = cost(window.iter().rev(), &live, capacity);
                let scalar_excess = old.gpr.saturating_sub(capacity.gpr.into());
                let vector_excess = old
                    .vector
                    .saturating_sub(capacity.vector_limit(block.id, window).into());
                let vectors_first = vector_excess >= scalar_excess;
                for prioritize_vectors in [vectors_first, !vectors_first] {
                    let excess = if prioritize_vectors {
                        vector_excess
                    } else {
                        scalar_excess
                    };
                    if excess == 0 || work > *visits || work > *checks || *candidates == 0 {
                        break;
                    }
                    *visits -= work;
                    *checks -= work;
                    *candidates -= 1;
                    let in_bank = |value: VirtualRegisterId| {
                        let vector = capacity.machine.is_some() && capacity.vectors.contains(value);
                        vector == prioritize_vectors
                    };
                    let Some(order) = plan(window, &live, in_bank, &mut scratch) else {
                        continue;
                    };
                    if !super::certificate::valid_window(window, &order, &edge_transfer_arguments) {
                        continue;
                    }
                    let new = cost(
                        order.iter().rev().map(|&index| &window[index]),
                        &live,
                        capacity,
                    );
                    if !new.improves(&old, prioritize_vectors) {
                        continue;
                    }
                    accepted.push((block.id.0 as usize, start, order));
                    break;
                }
            }
            for row in window.iter().rev() {
                live.before(row);
            }
            end = start;
        }
    }
    if accepted.is_empty() {
        return false;
    }
    for (block, start, order) in accepted {
        // Instruction IDs can contain gaps. Permute by position.
        let window = &mut function.blocks[block].instructions[start..start + order.len()];
        let mut originals: [usize; WIDTH] = std::array::from_fn(|index| index);
        for (rank, original) in order.into_iter().enumerate() {
            let source = rank
                + originals[rank..window.len()]
                    .iter()
                    .position(|&entry| entry == original)
                    .unwrap();
            originals.swap(rank, source);
            window.swap(rank, source);
        }
    }
    renumber_function(function);
    true
}

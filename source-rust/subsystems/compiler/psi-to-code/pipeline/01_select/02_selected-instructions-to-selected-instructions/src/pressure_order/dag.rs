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
    terminator_instruction, terminator_successors,
};
use std::cmp::Reverse;

const WIDTH: usize = 256;
pub(super) const MAX_REGISTERS: usize = 1024;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Registers([u64; MAX_REGISTERS / 64]);

impl Registers {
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
            vectors: Registers::default(),
            gpr,
            machine: None,
        }
    }

    pub(crate) fn new(
        function: &SelectedFunction,
        contracts: &SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        if function.virtual_registers.len() > MAX_REGISTERS || !function.ids_are_positions() {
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
        let mut vectors = Registers::default();
        let mut count = 0;
        for register in &function.virtual_registers {
            if classes.contains(&Some(register.class)) {
                vectors.insert(register.id);
                count += 1;
            } else if register.class != gpr {
                return None;
            }
        }
        let scalar = count == 0;
        if scalar
            && (environment.target().architecture != target::Architecture::X86_64
                || function.virtual_registers.len() > 128
                || function.blocks.len() > 32)
        {
            return None;
        }
        let machine = FunctionMachineContext::new(function, contracts, environment)?;
        if (scalar && function.virtual_registers.len() <= usize::from(machine.gpr_capacity()))
            || (!scalar && count <= usize::from(machine.baseline_vector_capacity()))
        {
            return None;
        }
        Some(Self {
            vectors,
            gpr: machine.gpr_capacity(),
            machine: (!scalar).then_some(machine),
        })
    }

    fn limit(&self, block: SelectedBlockId, window: &[SelectedInstruction]) -> u16 {
        let Some(machine) = &self.machine else {
            return self.gpr;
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
        machine.vector_capacity_at_block(block, supports_vl, false)
    }
}

// Edge arguments are read here. Parameters are defined on entry to the
// successor and must not propagate backwards through the back edge.
fn exits(function: &SelectedFunction, visits: &mut u64) -> Option<Vec<Registers>> {
    let mut transfers = Vec::new();
    for block in &function.blocks {
        let mut used = Registers::default();
        let mut killed = Registers::default();
        let mut edges = Vec::new();
        for edge in terminator_successors(&block.terminator) {
            let mut parameters = Registers::default();
            successor_registers(edge, |role, value| match role {
                EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                    used.insert(value)
                }
                EdgeRegister::Parameter | EdgeRegister::CaseParameter => parameters.insert(value),
            });
            edges.push((edge.block.0 as usize, parameters));
        }
        let terminal = terminator_instruction(&block.terminator);
        let exit_uses = used;
        for row in std::iter::once(terminal).chain(block.instructions.iter().rev()) {
            used.before(row);
            for value in row.vreg_defs() {
                killed.insert(value);
            }
        }
        transfers.push((used, killed, edges, exit_uses));
    }
    let mut incoming = vec![Registers::default(); transfers.len()];
    let mut outgoing = incoming.clone();
    loop {
        let mut changed = false;
        for (index, (used, killed, edges, exit_uses)) in transfers.iter().enumerate().rev() {
            *visits = visits.checked_sub(1 + edges.len() as u64)?;
            let mut live = Registers::default();
            for &(target, parameters) in edges {
                live.extend_except(&incoming[target], &parameters);
            }
            let mut entry = *used;
            entry.extend_except(&live, killed);
            live.extend_except(exit_uses, &Registers::default());
            outgoing[index] = live;
            changed |= incoming[index] != entry;
            incoming[index] = entry;
        }
        if !changed {
            return Some(outgoing);
        }
    }
}

fn load(kind: Kind) -> bool {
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

fn movable(row: &SelectedInstruction) -> bool {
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
    peak: u32,
    other_peak: u32,
    broken: usize,
}

fn cost<'a>(
    reverse: impl Iterator<Item = &'a SelectedInstruction>,
    mut live: Registers,
    bank: &Registers,
) -> Cost {
    let mut result = Cost::default();
    let mut measure = |set: &Registers| {
        let mut primary = 0;
        let mut other = 0;
        for (&word, &mask) in set.0.iter().zip(&bank.0) {
            primary += (word & mask).count_ones();
            other += (word & !mask).count_ones();
        }
        result.peak = result.peak.max(primary);
        result.other_peak = result.other_peak.max(other);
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

// Sethi-Ullman order is a tie-breaker, since shared operands and ordered
// loads can invalidate a tree's optimal order. Visit each producer once.
fn demand_order(rows: &[SelectedInstruction], inputs: &mut [[Option<usize>; 2]]) -> Vec<usize> {
    let mut producer = [None::<usize>; MAX_REGISTERS];
    let mut demand = [1u8; WIDTH];
    let mut roots = vec![true; rows.len()];
    for (index, row) in rows.iter().enumerate() {
        for (slot, value) in row.vreg_uses().enumerate() {
            if let Some(parent) = producer[value.0 as usize] {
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
        producer[row.vreg_defs().next().unwrap().0 as usize] = Some(index);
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
    live_out: Registers,
    bank: &Registers,
    old: Cost,
) -> Option<Vec<usize>> {
    let mut inputs = vec![[None; 2]; rows.len()];
    let rank = demand_order(rows, &mut inputs);
    let mut readers = [0u16; MAX_REGISTERS];
    let mut seen = Registers::default();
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
            seen.insert(value);
            readers[value.0 as usize] += 1;
        }
        let result = row.vreg_defs().next()?;
        // Reject anti/output dependencies and destructive updates.
        if seen.contains(result) {
            return None;
        }
        seen.insert(result);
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
                        && bank.contains(value)
                        && !live_out.contains(value)
                        && usize::from(readers[value.0 as usize])
                            == row.vreg_uses().filter(|&input| input == value).count()
                    {
                        killed += 1;
                    }
                    previous = Some(value);
                }
                let produced = row.vreg_defs().any(|value| {
                    bank.contains(value)
                        && (live_out.contains(value) || readers[value.0 as usize] != 0)
                });
                (
                    i32::from(produced) - killed,
                    copy(row.kind) && killed == 0,
                    rank[index],
                    index,
                )
            })?;
        for value in rows[chosen].vreg_uses() {
            readers[value.0 as usize] -= 1;
        }
        issued[chosen / 64] |= 1 << (chosen % 64);
        pending.swap_remove(slot);
        order.push(chosen);
    }
    let new = cost(
        order.iter().rev().map(|&index| &rows[index]),
        live_out,
        bank,
    );
    (new.peak < old.peak && new.other_peak <= old.other_peak && new.broken <= old.broken)
        .then_some(order)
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
    let mut edge_transfer_arguments = Registers::default();
    for block in &function.blocks {
        for edge in terminator_successors(&block.terminator) {
            successor_registers(edge, |role, value| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Case) {
                    edge_transfer_arguments.insert(value);
                }
            });
        }
    }
    let width = if capacity.machine.is_some() {
        WIDTH
    } else {
        64
    };
    let bank = if capacity.machine.is_some() {
        capacity.vectors
    } else {
        Registers([u64::MAX; MAX_REGISTERS / 64])
    };
    let mut changed = false;
    for (block, mut live) in function.blocks.iter_mut().zip(outgoing) {
        live.before(terminator_instruction(&block.terminator));
        let rows = &mut block.instructions;
        let mut end = rows.len();
        while end > 0 && *candidates > 0 {
            let mut start = end;
            while start > 0
                && end - start < width
                && movable(&rows[start - 1])
                && !rows[start - 1]
                    .vreg_defs()
                    .any(|value| edge_transfer_arguments.contains(value))
            {
                start -= 1;
            }
            if start == end {
                end -= 1;
                live.before(&rows[end]);
                continue;
            }
            let window = &mut rows[start..end];
            // Each issue removes one candidate from the remaining scan.
            let work = (window.len() * (window.len() + 1) / 2) as u64;
            let old = cost(window.iter().rev(), live, &bank);
            let limit = capacity.limit(block.id, window);
            if window.len() >= 3
                && work <= *visits
                && work <= *checks
                && limit != 0
                && old.peak > limit.into()
            {
                *visits -= work;
                *checks -= work;
                *candidates -= 1;
                if let Some(order) = plan(window, live, &bank, old) {
                    // Instruction IDs can contain gaps. Permute by position.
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
                    changed = true;
                }
            }
            for row in window.iter().rev() {
                live.before(row);
            }
            end = start;
        }
    }
    if changed {
        renumber_function(function);
    }
    changed
}

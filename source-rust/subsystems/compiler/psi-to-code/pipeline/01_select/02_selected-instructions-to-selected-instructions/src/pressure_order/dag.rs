// Bounded scheduling for scalar and packed integer DAGs.
use super::{
    Kind, RegisterOperandAccess, SelectedFunction, SelectedInstruction, VirtualRegisterId,
    renumber_function,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::{
    BlockHotness, FunctionMachineContext,
    simd_cost::{ExecutionPortMask, MicroarchModel, PORT_COUNT, PortPressure, ScheduleEntry},
};
use selected_instructions::{
    InstructionSchedulingClass, MemoryEffect, SelectedBlockId, SelectedProgramContracts,
    VectorWidthBits,
    compaction::{EdgeRegister, successor_registers},
    scratch::{StampMap, StampSet},
    terminator_instruction, terminator_successors,
};
use std::cmp::Reverse;

const WIDTH: usize = 256;
const MAX_INPUTS: usize = 3;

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
    hotness: Option<BlockHotness>,
    microarch: Option<&'static MicroarchModel>,
}

impl Capacity {
    #[cfg(test)]
    pub(super) fn scalar(gpr: u16) -> Self {
        Self {
            vectors: Registers::empty(0),
            gpr,
            machine: None,
            hotness: None,
            microarch: None,
        }
    }

    #[cfg(test)]
    pub(super) fn scalar_for_model(
        gpr: u16,
        model: &'static MicroarchModel,
        hotness: BlockHotness,
    ) -> Self {
        Self {
            vectors: Registers::empty(0),
            gpr,
            machine: None,
            hotness: Some(hotness),
            microarch: Some(model),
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
        let microarch = machine.microarch_model();
        let hotness = machine.block_hotness(function);
        let has_hot_blocks = (0..function.blocks.len()).any(|index| hotness.is_hot(index));
        if function.virtual_registers.len() - count <= usize::from(gpr)
            && count <= usize::from(vector_limit.min(machine.baseline_vector_capacity()))
            && !has_hot_blocks
        {
            return None;
        }
        Some(Self {
            vectors,
            gpr,
            machine: (count != 0).then_some(machine),
            hotness: has_hot_blocks.then_some(hotness),
            microarch: Some(microarch),
        })
    }

    fn is_hot_block(&self, block_index: usize) -> bool {
        self.hotness
            .as_ref()
            .is_some_and(|hotness| hotness.is_hot(block_index))
    }

    fn is_vector(&self, value: VirtualRegisterId) -> bool {
        self.machine.is_some() && self.vectors.contains(value)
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
            | Kind::Load64Frame { .. }
            | Kind::Load32Frame { .. }
            | Kind::Load16Frame { .. }
            | Kind::Load8Frame { .. }
            | Kind::Load64Indexed
            | Kind::Load32Indexed
            | Kind::Load16Indexed
            | Kind::Load8Indexed
            | Kind::LoadIndexed { .. }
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

// Admit pure register-only scalar and packed integer forms via the exhaustive
// instruction effect and scheduling-class tables. Floating-point instructions
// stay excluded because they can observe or update FP control/status state,
// and address anchors (`ImageAddress`, `FrameAddress`) stay pinned.
fn pure_register_op(kind: Kind) -> bool {
    let effect = kind.effect();
    if effect.memory != MemoryEffect::None
        || effect.may_trap
        || effect.call_or_barrier
        || effect.control_flow
        || (!effect.pure_scalar_dce && !effect.pure_packed_dce)
    {
        return false;
    }
    if matches!(kind, Kind::ImageAddress { .. } | Kind::FrameAddress { .. }) {
        return false;
    }
    match kind.scheduling_class() {
        InstructionSchedulingClass::ZeroIdiom
        | InstructionSchedulingClass::ScalarMove
        | InstructionSchedulingClass::ScalarAlu
        | InstructionSchedulingClass::ScalarLea
        | InstructionSchedulingClass::ScalarShift
        | InstructionSchedulingClass::ScalarShiftedAlu
        | InstructionSchedulingClass::ScalarMul
        | InstructionSchedulingClass::ScalarMadd
        | InstructionSchedulingClass::VecZero
        | InstructionSchedulingClass::VecCopy
        | InstructionSchedulingClass::VecIntAlu
        | InstructionSchedulingClass::VecSatAlu
        | InstructionSchedulingClass::VecShift
        | InstructionSchedulingClass::VecMulI16
        | InstructionSchedulingClass::VecMulI32
        | InstructionSchedulingClass::VecMlaI16
        | InstructionSchedulingClass::VecMlaI32
        | InstructionSchedulingClass::VecNarrow
        | InstructionSchedulingClass::VecWiden
        | InstructionSchedulingClass::VecWidenHigh
        | InstructionSchedulingClass::VecShuffleInLane
        | InstructionSchedulingClass::VecPermuteCrossLane
        | InstructionSchedulingClass::VecLaneInsertReg
        | InstructionSchedulingClass::VecLaneExtractReg
        | InstructionSchedulingClass::VecTernlog
        | InstructionSchedulingClass::VecCrypto
        | InstructionSchedulingClass::VecGprTransfer
        | InstructionSchedulingClass::VecReduce => true,
        InstructionSchedulingClass::ScalarSelect
        | InstructionSchedulingClass::ScalarDiv
        | InstructionSchedulingClass::ScalarLoad
        | InstructionSchedulingClass::ScalarStore
        | InstructionSchedulingClass::ScalarFpMove
        | InstructionSchedulingClass::ScalarFpAlu
        | InstructionSchedulingClass::ScalarFpMul
        | InstructionSchedulingClass::ScalarFpFma
        | InstructionSchedulingClass::ScalarFpDiv
        | InstructionSchedulingClass::VecF32Alu
        | InstructionSchedulingClass::VecF64Alu
        | InstructionSchedulingClass::VecF32Mul
        | InstructionSchedulingClass::VecF64Mul
        | InstructionSchedulingClass::VecFpFma
        | InstructionSchedulingClass::VecFpDiv
        | InstructionSchedulingClass::VecConvert
        | InstructionSchedulingClass::VecLaneInsertMem
        | InstructionSchedulingClass::VecLaneExtractMem
        | InstructionSchedulingClass::VecLoad
        | InstructionSchedulingClass::VecStore
        | InstructionSchedulingClass::Branch
        | InstructionSchedulingClass::CallOrBarrier
        | InstructionSchedulingClass::ScalarAluMem
        | InstructionSchedulingClass::ScalarMulMem
        | InstructionSchedulingClass::ScalarRmwMem
        | InstructionSchedulingClass::VecIntAluMem
        | InstructionSchedulingClass::VecSatAluMem
        | InstructionSchedulingClass::VecShiftMem
        | InstructionSchedulingClass::VecMulI16Mem
        | InstructionSchedulingClass::VecMulI32Mem
        | InstructionSchedulingClass::VecMlaI16Mem
        | InstructionSchedulingClass::VecF32AluMem
        | InstructionSchedulingClass::VecF64AluMem
        | InstructionSchedulingClass::VecF32MulMem
        | InstructionSchedulingClass::VecF64MulMem
        | InstructionSchedulingClass::VecFpFmaMem
        | InstructionSchedulingClass::VecFpDivMem
        | InstructionSchedulingClass::VecConvertMem
        | InstructionSchedulingClass::VecNarrowMem
        | InstructionSchedulingClass::VecWidenMem
        | InstructionSchedulingClass::VecShuffleInLaneMem
        | InstructionSchedulingClass::VecPermuteCrossLaneMem
        | InstructionSchedulingClass::VecBroadcastMem => false,
    }
}

pub(super) fn movable(row: &SelectedInstruction) -> bool {
    let Some((output, inputs)) = row.operands.split_last() else {
        return false;
    };
    (load(row.kind) || copy(row.kind) || pure_register_op(row.kind))
        && inputs.len() <= MAX_INPUTS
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

fn bank_counts(set: &Registers, capacity: &Capacity) -> (u32, u32) {
    let mut gpr = 0;
    let mut vector = 0;
    for (index, &word) in set.0.iter().enumerate() {
        let mask = capacity.vectors.0.get(index).copied().unwrap_or(0);
        vector += (word & mask).count_ones();
        gpr += (word & !mask).count_ones();
    }
    (gpr, vector)
}

fn cost<'a>(
    reverse: impl Iterator<Item = &'a SelectedInstruction>,
    live_out: &Registers,
    capacity: &Capacity,
) -> Cost {
    let mut live = live_out.clone();
    let mut result = Cost::default();
    let mut measure = |set: &Registers| {
        let (gpr, vector) = bank_counts(set, capacity);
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
    inputs: &mut [[Option<usize>; MAX_INPUTS]],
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
        inputs[index].sort_by_key(|input| (Reverse(input.map(|parent| demand[parent])), *input));
        let mut node_demand = 1u8;
        let mut previous_parent = None;
        let mut distinct_parents = 0u8;
        for parent in inputs[index].into_iter().flatten() {
            if previous_parent == Some(parent) {
                continue;
            }
            previous_parent = Some(parent);
            node_demand = node_demand.max(demand[parent].saturating_add(distinct_parents));
            distinct_parents = distinct_parents.saturating_add(1);
        }
        demand[index] = node_demand;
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

type WindowDag = (
    Vec<[Option<usize>; MAX_INPUTS]>,
    Vec<usize>,
    Vec<[u64; WIDTH / 64]>,
);

fn build_window_dag(
    rows: &[SelectedInstruction],
    scratch: &mut WindowScratch,
) -> Option<WindowDag> {
    let mut inputs = vec![[None; MAX_INPUTS]; rows.len()];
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
    Some((inputs, rank, required))
}

fn plan(
    rows: &[SelectedInstruction],
    live_out: &Registers,
    in_bank: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut WindowScratch,
) -> Option<Vec<usize>> {
    let (_inputs, rank, required) = build_window_dag(rows, scratch)?;
    let readers = &mut scratch.readers;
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
                let mut counted = [None::<VirtualRegisterId>; MAX_INPUTS];
                let mut counted_len = 0usize;
                for value in row.vreg_uses() {
                    if !counted[..counted_len].contains(&Some(value))
                        && in_bank(value)
                        && !live_out.contains(value)
                        && readers.get(value.0).copied()
                            == Some(row.vreg_uses().filter(|&input| input == value).count())
                    {
                        killed += 1;
                    }
                    if counted_len < MAX_INPUTS {
                        counted[counted_len] = Some(value);
                        counted_len += 1;
                    }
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

#[inline]
fn port_busy_cycles(entry: ScheduleEntry) -> u32 {
    let ports = entry.execution_port_mask.port_count();
    if ports == 0 {
        return 0;
    }
    let scaled_cycles = u32::from(entry.cycles_per_issue_quarter_cycles).saturating_mul(ports) / 4;
    scaled_cycles.max(u32::from(entry.uops)).max(1)
}

#[inline]
fn earliest_free_port(
    mask: ExecutionPortMask,
    port_free: &[u32; PORT_COUNT],
) -> Option<(usize, u32)> {
    let mut bits = mask.0;
    let mut best_port = usize::MAX;
    let mut best_cycle = u32::MAX;
    while bits != 0 {
        let port = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        if port < PORT_COUNT && port_free[port] < best_cycle {
            best_cycle = port_free[port];
            best_port = port;
        }
    }
    (best_port != usize::MAX).then_some((best_port, best_cycle))
}

/// Out-of-order frontend dispatch + execution-port + data-dependency cycle
/// simulator for a candidate schedule `order` over `rows`.
///
/// Frontend dispatches in program order up to `model.frontend.issue_width`
/// micro-ops per cycle; each instruction executes as soon as it is dispatched,
/// all RAW data producers have completed, and one eligible execution port from
/// `model.instruction_entry(kind).execution_port_mask` is free.
fn simulate_window_ooo(
    rows: &[SelectedInstruction],
    order: &[usize],
    data_inputs: &[[Option<usize>; MAX_INPUTS]],
    model: &MicroarchModel,
) -> u32 {
    let issue_width = model.frontend.issue_width.max(1);
    let mut finish = [0u32; WIDTH];
    let mut port_free = [0u32; PORT_COUNT];
    let mut dispatch_cycle = 0u32;
    let mut dispatch_uops = 0u32;
    let mut makespan = 0u32;

    for &original_index in order {
        let entry = model.instruction_entry(rows[original_index].kind);
        let uops = u32::from(entry.uops).max(1);
        if dispatch_uops > 0 && dispatch_uops + uops > issue_width {
            dispatch_cycle += 1;
            dispatch_uops = 0;
        }
        dispatch_uops += uops;

        let mut data_ready = 0u32;
        for &parent in data_inputs[original_index].iter().flatten() {
            data_ready = data_ready.max(finish[parent]);
        }
        let earliest_start = dispatch_cycle.max(data_ready);
        let exec_cycle = if let Some((port, free_at)) =
            earliest_free_port(entry.execution_port_mask, &port_free)
        {
            let start = earliest_start.max(free_at);
            port_free[port] = start + port_busy_cycles(entry);
            start
        } else {
            earliest_start
        };
        let done_cycle = exec_cycle + u32::from(entry.latency_cycles);
        finish[original_index] = done_cycle;
        makespan = makespan.max(done_cycle);
    }
    makespan
}

/// Pressure-bounded critical-path and execution-port list scheduler for hot
/// blocks that already fit within both scalar and vector register budgets.
fn plan_latency(
    rows: &[SelectedInstruction],
    live_out: &Registers,
    capacity: &Capacity,
    vector_limit: u16,
    model: &MicroarchModel,
    scratch: &mut WindowScratch,
) -> Option<(Vec<usize>, Vec<[Option<usize>; MAX_INPUTS]>)> {
    let (inputs, _rank, required) = build_window_dag(rows, scratch)?;
    let readers = &mut scratch.readers;
    let count = rows.len();

    let mut entries = [ScheduleEntry::ZERO; WIDTH];
    let mut remaining_pressure = PortPressure::new();
    for (index, row) in rows.iter().enumerate() {
        let entry = model.instruction_entry(row.kind);
        entries[index] = entry;
        remaining_pressure.add_entry(entry);
    }

    // Critical-path height from each instruction to window exit: RAW edges
    // contribute producer latency while pure ordering edges (load-load or
    // clobber preservation) contribute zero latency.
    let mut height = [0u32; WIDTH];
    for index in (0..count).rev() {
        let latency = u32::from(entries[index].latency_cycles);
        let mut node_height = latency.max(1);
        for child in (index + 1)..count {
            if (required[child][index / 64] & (1u64 << (index % 64))) == 0 {
                continue;
            }
            let edge_latency = if inputs[child].contains(&Some(index)) {
                latency
            } else {
                0
            };
            node_height = node_height.max(edge_latency + height[child]);
        }
        height[index] = node_height;
    }

    // Compute exact live GPR/vector counts at window entry so we enforce the
    // register budget dynamically at every scheduling step.
    let mut live_entry = live_out.clone();
    for row in rows.iter().rev() {
        live_entry.before(row);
    }
    let (mut live_gpr, mut live_vec) = bank_counts(&live_entry, capacity);
    let gpr_limit = u32::from(capacity.gpr);
    let vec_limit = u32::from(vector_limit);

    let issue_width = model.frontend.issue_width.max(1);
    let mut finish = [0u32; WIDTH];
    let mut port_free = [0u32; PORT_COUNT];
    let mut issued_pressure = PortPressure::new();
    let mut dispatch_cycle = 0u32;
    let mut dispatch_uops = 0u32;

    let mut pending: Vec<usize> = (0..count).collect();
    let mut issued = [0u64; WIDTH / 64];
    let mut order = Vec::with_capacity(count);

    let live_deltas = |row: &SelectedInstruction, readers: &StampMap<usize>| -> (i32, i32) {
        let mut delta_gpr = 0i32;
        let mut delta_vec = 0i32;
        let mut counted = [None::<VirtualRegisterId>; MAX_INPUTS];
        let mut counted_len = 0usize;
        for value in row.vreg_uses() {
            if !counted[..counted_len].contains(&Some(value))
                && !live_out.contains(value)
                && readers.get(value.0).copied()
                    == Some(row.vreg_uses().filter(|&input| input == value).count())
            {
                if capacity.is_vector(value) {
                    delta_vec -= 1;
                } else {
                    delta_gpr -= 1;
                }
            }
            if counted_len < MAX_INPUTS {
                counted[counted_len] = Some(value);
                counted_len += 1;
            }
        }
        for value in row.vreg_defs() {
            if live_out.contains(value) || readers.get(value.0).is_some_and(|&count| count != 0) {
                if capacity.is_vector(value) {
                    delta_vec += 1;
                } else {
                    delta_gpr += 1;
                }
            }
        }
        (delta_gpr, delta_vec)
    };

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
                let entry = entries[index];
                let uops = u32::from(entry.uops).max(1);
                let cand_dispatch = if dispatch_uops > 0 && dispatch_uops + uops > issue_width {
                    dispatch_cycle + 1
                } else {
                    dispatch_cycle
                };
                let mut data_ready = 0u32;
                for &parent in inputs[index].iter().flatten() {
                    data_ready = data_ready.max(finish[parent]);
                }
                let port_ready = earliest_free_port(entry.execution_port_mask, &port_free)
                    .map_or(0, |(_, free_at)| free_at);
                let effective_ready = cand_dispatch.max(data_ready).max(port_ready);
                let stall = effective_ready.saturating_sub(cand_dispatch);

                let (delta_gpr, delta_vec) = live_deltas(&rows[index], readers);
                let next_gpr = (live_gpr as i32 + delta_gpr).max(0) as u32;
                let next_vec = (live_vec as i32 + delta_vec).max(0) as u32;
                let exceeds_budget = next_gpr > gpr_limit || next_vec > vec_limit;

                (
                    exceeds_budget,
                    stall,
                    Reverse(height[index]),
                    issued_pressure.min_port_for_entry_twelfth_cycles(entry),
                    Reverse(remaining_pressure.max_port_for_entry_twelfth_cycles(entry)),
                    delta_gpr + delta_vec,
                    index,
                )
            })?;

        let (delta_gpr, delta_vec) = live_deltas(&rows[chosen], readers);
        live_gpr = (live_gpr as i32 + delta_gpr).max(0) as u32;
        live_vec = (live_vec as i32 + delta_vec).max(0) as u32;

        let entry = entries[chosen];
        let uops = u32::from(entry.uops).max(1);
        if dispatch_uops > 0 && dispatch_uops + uops > issue_width {
            dispatch_cycle += 1;
            dispatch_uops = 0;
        }
        dispatch_uops += uops;

        let mut data_ready = 0u32;
        for &parent in inputs[chosen].iter().flatten() {
            data_ready = data_ready.max(finish[parent]);
        }
        let earliest_start = dispatch_cycle.max(data_ready);
        let exec_cycle = if let Some((port, free_at)) =
            earliest_free_port(entry.execution_port_mask, &port_free)
        {
            let start = earliest_start.max(free_at);
            port_free[port] = start + port_busy_cycles(entry);
            start
        } else {
            earliest_start
        };
        finish[chosen] = exec_cycle + u32::from(entry.latency_cycles);
        issued_pressure.add_entry(entry);
        remaining_pressure.sub_entry(entry);

        for value in rows[chosen].vreg_uses() {
            *readers.get_mut(value.0)? -= 1;
        }
        issued[chosen / 64] |= 1 << (chosen % 64);
        pending.swap_remove(slot);
        order.push(chosen);
    }

    if order.iter().enumerate().all(|(pos, &orig)| pos == orig) {
        return None;
    }
    Some((order, inputs))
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
    for (block_index, (block, mut live)) in function.blocks.iter().zip(outgoing).enumerate() {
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
                let vector_limit = capacity.vector_limit(block.id, window);
                let scalar_excess = old.gpr.saturating_sub(capacity.gpr.into());
                let vector_excess = old.vector.saturating_sub(vector_limit.into());
                if scalar_excess > 0 || vector_excess > 0 {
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
                            capacity.is_vector(value) == prioritize_vectors
                        };
                        let Some(order) = plan(window, &live, in_bank, &mut scratch) else {
                            continue;
                        };
                        if !super::certificate::valid_window(
                            window,
                            &order,
                            &edge_transfer_arguments,
                        ) {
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
                } else if capacity.is_hot_block(block_index)
                    && let Some(model) = capacity.microarch
                    && work <= *visits
                    && work <= *checks
                    && *candidates > 0
                {
                    *visits -= work;
                    *checks -= work;
                    *candidates -= 1;
                    if let Some((order, data_inputs)) =
                        plan_latency(window, &live, capacity, vector_limit, model, &mut scratch)
                        && super::certificate::valid_window(
                            window,
                            &order,
                            &edge_transfer_arguments,
                        )
                    {
                        let new = cost(
                            order.iter().rev().map(|&index| &window[index]),
                            &live,
                            capacity,
                        );
                        if new.gpr <= u32::from(capacity.gpr)
                            && new.vector <= u32::from(vector_limit)
                            && new.broken <= old.broken
                        {
                            let identity: [usize; WIDTH] = std::array::from_fn(|index| index);
                            let old_cycles = simulate_window_ooo(
                                window,
                                &identity[..window.len()],
                                &data_inputs,
                                model,
                            );
                            let new_cycles =
                                simulate_window_ooo(window, &order, &data_inputs, model);
                            if new_cycles < old_cycles {
                                accepted.push((block.id.0 as usize, start, order));
                            }
                        }
                    }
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

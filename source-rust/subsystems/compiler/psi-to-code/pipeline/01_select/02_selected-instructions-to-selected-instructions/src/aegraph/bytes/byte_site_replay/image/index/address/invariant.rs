// Support for `image::index::address`: runs fixed-point forward dataflow over
// decoded x86-64 instructions to compute loop-header invariants and masked
// store operand facts.
use super::{Code, Flow, FlowControl, Instruction, OpKind, Register, State, Value, stack_slot};
use iced_x86::{InstructionInfoFactory, OpAccess};

pub(super) struct Paths {
    pub(super) reachable: Vec<bool>, // Instructions reachable from `start`
    pub(super) edges: Vec<(usize, usize)>, // Sorted `(target, source)` CFG edges
    start: usize,
}
impl State {
    fn values(&mut self) -> impl Iterator<Item = &mut Value> {
        self.registers.iter_mut().chain(&mut self.slots)
    }

    fn intersect(&mut self, other: &mut Self) -> bool {
        let mut changed = false;
        for (prior, incoming) in self.values().zip(other.values()) {
            if *prior != Value::Unknown && prior != incoming {
                *prior = Value::Unknown;
                changed = true;
            }
        }
        changed
    }

    // Express the previous iteration's facts relative to the new cursor.
    fn advance(&mut self) {
        for value in self.values() {
            if let Value::Sum(terms, offset) = *value
                && terms & (1 << 4) != 0
            {
                *value = if offset == 1 {
                    Value::Sum(terms, 0)
                } else {
                    Value::Unknown
                };
            }
        }
    }

    fn transfer(&mut self, row: Instruction, factory: &mut InstructionInfoFactory) {
        if row.flow_control() == FlowControl::Call {
            for register in [
                Register::RAX,
                Register::RCX,
                Register::RDX,
                Register::RSI,
                Register::RDI,
                Register::R8,
                Register::R9,
                Register::R10,
                Register::R11,
            ] {
                self.registers[register.number()] = Value::Unknown;
            }
            return;
        }
        if row.code() == Code::Mov_rm64_r64
            && row.op0_kind() == OpKind::Memory
            && row.memory_base() == Register::RSP
        {
            assert!(!row.has_segment_prefix());
            let slot = stack_slot(row, row.code()) as usize / 8;
            self.slots[slot] = self.read(row.op1_register());
            return;
        }
        if (matches!(row.code(), Code::Mov_rm64_r64 | Code::Mov_r64_rm64)
            && row.op0_kind() == OpKind::Register
            && (row.op1_kind() == OpKind::Register || row.memory_base() == Register::RSP))
            || (row.code() == Code::Lea_r64_m
                && row.memory_base().is_gpr64()
                && row.memory_index() == Register::None
                && row.memory_displacement64() == 1)
        {
            self.apply(row);
            return;
        }
        // Unmodelled writes kill the whole register, including aliases.
        let info = factory.info(&row);
        let writes = |access| {
            !matches!(
                access,
                OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
            )
        };
        for access in info.used_memory() {
            if writes(access.access()) {
                assert_ne!(
                    access.base().full_register(),
                    Register::RSP,
                    "unsupported stack write in loop"
                );
                assert_ne!(access.index().full_register(), Register::RSP);
            }
        }
        for access in info.used_registers() {
            let register = access.register().full_register();
            if writes(access.access()) && register.is_gpr64() {
                assert_ne!(register, Register::RSP, "stack change in loop");
                self.registers[register.number()] = Value::Unknown;
            }
        }
    }
}

impl Flow<'_> {
    fn successors(&self, position: usize, mut send: impl FnMut(usize)) {
        let row = self.rows[position];
        let flow = row.flow_control();
        if flow == FlowControl::Return {
            return;
        }
        assert!(
            matches!(
                flow,
                FlowControl::ConditionalBranch
                    | FlowControl::UnconditionalBranch
                    | FlowControl::Next
                    | FlowControl::Call
            ),
            "unsupported loop flow"
        );
        if matches!(
            flow,
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        ) {
            send(
                self.rows
                    .binary_search_by_key(&row.near_branch_target(), Instruction::ip)
                    .expect("loop branch outside decoded instructions"),
            );
        }
        if flow != FlowControl::UnconditionalBranch {
            send(position + 1)
        }
    }
    // Discover all direct successors first. An unknown exit could
    // re-enter the loop, so refuse it before excluding exit-only paths.
    pub(super) fn discover(&self, entry: usize, start: usize) -> Paths {
        let mut reached = vec![false; self.rows.len()];
        let mut pending = vec![start];
        let mut predecessors = Vec::new();
        while let Some(position) = pending.pop() {
            assert!(position > entry, "loop re-enters prologue");
            if std::mem::replace(&mut reached[position], true) {
                continue;
            }
            self.successors(position, |next| {
                pending.push(next);
                predecessors.push((next, position));
            });
        }
        predecessors.sort_unstable();
        Paths {
            reachable: reached,
            edges: predecessors,
            start,
        }
    }
    fn reaching(&self, paths: &Paths, targets: &[usize]) -> Vec<bool> {
        let predecessors = &paths.edges;
        let mut pending = targets.to_vec();
        assert!(
            targets.iter().all(|&target| paths.reachable[target]),
            "unreachable address"
        );
        let mut reached = vec![false; self.rows.len()];
        while let Some(position) = pending.pop() {
            if std::mem::replace(&mut reached[position], true) {
                continue;
            }
            let start = predecessors.partition_point(|edge| edge.0 < position);
            let stop = predecessors.partition_point(|edge| edge.0 <= position);
            pending.extend(predecessors[start..stop].iter().map(|edge| edge.1));
        }
        reached
    }

    pub(super) fn invariant(&mut self, entry: usize, header: usize, initial: &State) -> State {
        if let Some((_, seed, stable)) = self
            .invariants
            .iter()
            .find(|(start, _, _)| *start == header)
        {
            assert_eq!(initial, seed, "inconsistent ABI inputs for loop");
            return stable.clone();
        }
        let [stable] = self.propagate(&self.discover(entry, header), [header], initial, None);
        self.invariants
            .push((header, initial.clone(), stable.clone()));
        stable
    }
    pub(super) fn propagate<const COUNT: usize>(
        &self,
        paths: &Paths,
        targets: [usize; COUNT],
        initial: &State,
        masked_update: Option<(usize, usize)>,
    ) -> [State; COUNT] {
        let start = paths.start;
        let advance = masked_update.is_none();
        let reaches = self.reaching(paths, &targets);
        let mut states = vec![None; self.rows.len()];
        states[start] = Some(Box::new(initial.clone()));
        let mut pending = vec![start];
        let mut returned = false;
        let mut factory = InstructionInfoFactory::new();
        while let Some(position) = pending.pop() {
            let mut state = states[position].as_deref().unwrap().clone();
            let row = self.rows[position];
            state.transfer(row, &mut factory);
            if let Some((writer, store)) = masked_update {
                if position == writer || position == store {
                    // A previously copied mask cannot certify a different read or a second update.
                    for value in state.values() {
                        if *value == Value::Masked {
                            *value = Value::Unknown;
                        }
                    }
                }
                if position == writer {
                    state.registers[row.op0_register().number()] = Value::Masked;
                }
            }
            let send = |next: usize| {
                if !reaches[next] {
                    return;
                }
                let mut incoming = state.clone();
                if advance && next == start {
                    returned = true;
                    incoming.advance();
                }
                if let Some(existing) = &mut states[next] {
                    if !existing.intersect(&mut incoming) {
                        return;
                    }
                } else {
                    states[next] = Some(Box::new(incoming));
                }
                pending.push(next);
            };
            self.successors(position, send);
        }
        assert!(!advance || returned, "no reachable back edge");
        targets.map(|target| states[target].as_deref().unwrap().clone())
    }
}

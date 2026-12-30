//! Store-rooted SLP. Replace only closed intervals consisting entirely of
//! the matched trees. All addresses share a stable base, so byte intervals
//! prove independence even for lane-by-lane load/compute/store schedules.
use super::*;
use selected_instruction_analyses::{
    auto_vectorize::{LoopIsa, StraightLinePack},
    simd_cost::SimdProfile,
};
use selected_instructions::{
    SelectedConstraintKeys, SelectedInstructionKind as Kind, compaction::OriginInstructionIndex,
    scratch::StampMap,
};

struct Facts<'input> {
    environment: &'input ValidatedTargetRegisterEnvironment,
    uses: StampMap<usize>,
    multiple: VregSet,
    origins: OriginInstructionIndex,
    definitions: StampMap<usize>,
    costs: &'static SimdProfile,
}

#[derive(Default)]
struct Plan {
    instructions: Vec<SelectedInstruction>,
    registers: Vec<VirtualRegister>,
    remap: Vec<(SelectedInstructionId, SelectedInstructionId)>,
    scalar_cost: u32,
    packed_cost: u32,
    loads: usize,
}

struct Tree<'input> {
    facts: &'input Facts<'input>,
    rows: &'input [SelectedInstruction],
    forms: StraightLinePack<'input>,
    base: VirtualRegisterId,
    destination: u32,
    lane: u8,
    bytes: u8,
    first_register: usize,
    next_instruction: u32,
    first: usize,
    plan: Plan,
}

impl Tree<'_> {
    fn contiguous(&self, positions: &[usize], offset: u32, store: bool) -> Option<()> {
        for (lane_index, &position) in positions.iter().enumerate() {
            let row = &self.rows[position];
            let byte_offset = offset.checked_add(lane_index as u32 * u32::from(self.lane))?;
            let expected = match (store, self.lane) {
                (true, byte_size) => Kind::Store {
                    byte_offset,
                    byte_size,
                },
                (false, 1) => Kind::Load8 { byte_offset },
                (false, 2) => Kind::Load16 { byte_offset },
                (false, 4) => Kind::Load32 { byte_offset },
                _ => return None,
            };
            if row.kind != expected || row.operands.first()?.virtual_register != self.base {
                return None;
            }
        }
        offset.checked_add(u32::from(self.bytes))?;
        Some(())
    }

    fn emit(
        &mut self,
        positions: &[usize],
        form: (Kind, RegisterConstraintKey),
        inputs: &[VirtualRegisterId],
        store: bool,
        cost: u16,
    ) -> Option<VirtualRegisterId> {
        let (kind, constraint) = form;
        let row = self.facts.environment.constraint(constraint)?;
        if row.operands.len() != inputs.len() + usize::from(!store) {
            return None;
        }
        let id = if let Some(&position) = positions.first() {
            self.rows[position].id
        } else {
            self.next_instruction = self.next_instruction.checked_add(1)?;
            SelectedInstructionId(self.next_instruction)
        };
        let mut provenance = positions
            .first()
            .map(|&position| self.rows[position].provenance.clone())
            .unwrap_or_default();
        for &position in positions {
            let scalar = &self.rows[position];
            if scalar.provenance.inlined_machine() != provenance.inlined_machine()
                || scalar.provenance.inlined_call_chain() != provenance.inlined_call_chain()
            {
                return None;
            }
            self.first = self.first.min(position);
            self.plan.remap.push((scalar.id, id));
        }
        if let Some((_, others)) = positions.split_first() {
            cleanup::merge_transfers(
                &mut provenance,
                others
                    .iter()
                    .map(|&position| self.rows[position].provenance.clone()),
            );
            for &position in others {
                provenance.extend_values(
                    self.rows[position]
                        .provenance
                        .values_slice()
                        .iter()
                        .copied(),
                );
            }
            provenance.canonicalize_values();
        }
        let mut registers = inputs.to_vec();
        if !store {
            let register = VirtualRegisterId(
                u32::try_from(self.first_register + self.plan.registers.len()).ok()?,
            );
            self.plan.registers.push(VirtualRegister {
                id: register,
                class: row.operands.last()?.class,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, u16::from(self.bytes) * 8).ok()?,
                ),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: id,
                    operand: inputs.len() as u16,
                },
                entry_fixed_view: None,
                definition_site: None,
            });
            registers.push(register);
        }
        self.plan.instructions.push(SelectedInstruction {
            id,
            kind,
            constraint,
            operands: (cleanup::make_operands(row, &registers)).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance,
        });
        // Compare independent issue demand in quarter cycles. Charge at
        // least one scalar issue slot per lane and every broadcast shuffle.
        self.plan.scalar_cost += positions.len() as u32
            * if store {
                4
            } else if inputs.len() == 1 {
                2
            } else {
                1
            };
        self.plan.packed_cost += u32::from(cost);
        registers.last().copied()
    }

    fn input(
        &mut self,
        consumers: &[usize],
        operand: usize,
        depth: usize,
    ) -> Option<VirtualRegisterId> {
        if depth > 8 || self.plan.instructions.len() >= 24 {
            return None;
        }
        let register = |position: usize| {
            self.rows[position]
                .operands
                .get(operand)
                .map(|input| input.virtual_register)
        };
        let first = register(consumers[0])?;
        if consumers
            .iter()
            .all(|&position| register(position) == Some(first))
        {
            if self.facts.multiple.contains(&first) {
                return None;
            }
            let form = self.forms.broadcast()?;
            if self
                .facts
                .environment
                .constraint(form.1)?
                .operands
                .first()?
                .class
                != self.rows[consumers[0]].operands[operand].class
            {
                return None;
            }
            let cost = self
                .facts
                .costs
                .lane_insert_reg
                .cycles_per_issue_quarter_cycles
                + self
                    .facts
                    .costs
                    .shuffle_in_lane
                    .cycles_per_issue_quarter_cycles;
            return self.emit(&[], form, &[first], false, cost);
        }
        let mut positions = Vec::with_capacity(consumers.len());
        for &consumer in consumers {
            let value = register(consumer)?;
            let &position = self.facts.definitions.get(value.0)?;
            let producer = &self.rows[position];
            if position >= consumer
                || self.facts.multiple.contains(&value)
                || self.facts.uses.get(value.0) != Some(&1)
                || self.facts.origins.has_other(producer.id, value)
                || producer.operands.last()?.virtual_register != value
            {
                return None;
            }
            positions.push(position);
        }
        let scalar = self.rows[positions[0]].kind;
        if let Kind::Load8 { byte_offset }
        | Kind::Load16 { byte_offset }
        | Kind::Load32 { byte_offset } = scalar
        {
            if byte_offset.abs_diff(self.destination) < u32::from(self.bytes) {
                return None;
            }
            self.contiguous(&positions, byte_offset, false)?;
            self.plan.loads += 1;
            return self.emit(
                &positions,
                self.forms.transfer(byte_offset, false)?,
                &[self.base],
                false,
                2,
            );
        }
        let form = self.forms.binary(scalar)?;
        if !positions
            .iter()
            .all(|&position| self.rows[position].kind == scalar)
        {
            return None;
        }
        let left = self.input(&positions, 0, depth + 1)?;
        let right = self.input(&positions, 1, depth + 1)?;
        let costs = self.facts.costs;
        let cost = if scalar == Kind::WrappingMultiplyI64 {
            if self.lane == 2 {
                costs.mul_i16
            } else {
                costs.mul_i32
            }
        } else if let Kind::NearestIeeeFloatArithmetic { form }
        | Kind::ScalarFloatBinaryReg { form } = scalar
        {
            if form.operation == selected_instructions::IeeeFloatArithmeticOperation::Multiply {
                costs.f32_mul
            } else {
                costs.f32_alu
            }
        } else {
            costs.int_alu
        };
        self.emit(
            &positions,
            form,
            &[left, right],
            false,
            cost.cycles_per_issue_quarter_cycles,
        )
    }

    fn finish(mut self, stores: &[usize]) -> Option<(usize, Plan, u32)> {
        self.contiguous(stores, self.destination, true)?;
        let result = self.input(stores, 1, 0)?;
        if self.plan.loads == 0 || self.plan.instructions.len() < 3 {
            return None;
        }
        self.emit(
            stores,
            self.forms.transfer(self.destination, true)?,
            &[self.base, result],
            true,
            4,
        )?;
        let span = &self.rows[self.first..=*stores.last()?];
        // Every producer has a unique definition and one use, hence the
        // visited positions are distinct. Equality excludes every barrier.
        if self.plan.remap.len() != span.len() || self.plan.packed_cost >= self.plan.scalar_cost {
            return None;
        }
        for row in span {
            // Nearest f32 arithmetic reads MXCSR or FPCR. No instruction
            // in a closed tree may change the floating-point environment.
            let implicit_reads = if matches!(
                row.kind,
                Kind::NearestIeeeFloatArithmetic { .. } | Kind::ScalarFloatBinaryReg { .. }
            ) {
                self.facts
                    .environment
                    .constraint(row.constraint)?
                    .implicit_uses
                    .as_slice()
            } else {
                &[]
            };
            let store = matches!(row.kind, Kind::Store { .. });
            if row.provenance.has_any_obligations()
                || !row.provenance.work_slice().is_empty()
                || !row.provenance.edges_slice().is_empty()
                || row.implicit_uses != implicit_reads
                || !row.implicit_defs.is_empty()
                || (store && self.facts.origins.has_any(row.id))
                || row.operands.iter().enumerate().any(|(index, operand)| {
                    let definition = !store && index + 1 == row.operands.len();
                    operand.access
                        != if definition {
                            RegisterOperandAccess::Def
                        } else {
                            RegisterOperandAccess::Use
                        }
                        || operand.fixed_view.is_some()
                        || operand.early_clobber
                })
            {
                return None;
            }
        }
        Some((self.first, self.plan, self.next_instruction))
    }
}

fn is_store(row: &&SelectedInstruction) -> bool {
    matches!(
        row.kind,
        Kind::Store {
            byte_size: 1 | 2 | 4,
            ..
        }
    )
}

pub(super) fn has_candidates(function: &SelectedFunction) -> bool {
    function
        .blocks
        .iter()
        .any(|block| block.instructions.iter().filter(is_store).nth(3).is_some())
}

pub(super) fn pack(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    constraints: &SelectedConstraintKeys,
    machine: &FunctionMachineContext,
    profile: Option<target::TargetProfile>,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) {
    let mut facts = Facts {
        environment,
        uses: cleanup::collect_vreg_use_counts(function),
        multiple: collect_multi_def_vregs(function),
        origins: OriginInstructionIndex::from_function(function),
        definitions: StampMap::new(),
        costs: machine.microarch_model(),
    };
    let (_, settled) = cleanup::collect_settled_blocks(function);
    let mut remap = StampMap::new();
    let mut next_instruction = function
        .instructions_and_terminators()
        .map(|row| row.id.0)
        .max()
        .unwrap_or_default();
    let mut registers = Vec::new();
    let first_register = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or_default();
    for block in function.blocks.iter_mut() {
        if settled.contains(block.id.0) {
            continue;
        }
        let isa = LoopIsa::for_target(profile, machine.x86_features_at_block(block.id));
        let rows = &block.instructions;
        let stores: Vec<_> = rows
            .iter()
            .enumerate()
            .filter_map(|(position, row)| is_store(&row).then_some(position))
            .collect();
        if stores.len() < 4 {
            continue;
        }
        facts.definitions.clear();
        for (position, row) in rows.iter().enumerate() {
            for register in row.vreg_defs() {
                facts.definitions.insert(register.0, position);
            }
        }
        let mut rewritten = Vec::new();
        let mut cursor = 0;
        let mut seed = 0;
        while seed < stores.len() {
            let position = stores[seed];
            let Kind::Store {
                byte_size: lane,
                byte_offset: destination,
            } = rows[position].kind
            else {
                break;
            };
            let Some(address) = rows[position].operands.first() else {
                break;
            };
            let base = address.virtual_register;
            let candidate = [64, 32, 16].into_iter().find_map(|bytes| {
                let count = usize::from(bytes / lane);
                let group = stores.get(seed..seed + count)?;
                if facts.multiple.contains(&base) {
                    return None;
                }
                let forms = StraightLinePack::new(isa, bytes, lane, constraints, facts.costs)?;
                let tree = Tree {
                    facts: &facts,
                    rows,
                    forms,
                    base,
                    destination,
                    lane,
                    bytes,
                    first_register: first_register + registers.len(),
                    next_instruction,
                    first: position,
                    plan: Plan::default(),
                };
                let (start, plan, next) = tree.finish(group)?;
                (start >= cursor
                    && plan.registers.len()
                        <= usize::from(machine.vector_capacity_at_block(
                            block.id,
                            false,
                            bytes == 64,
                        )))
                .then_some((start, plan, next, count))
            });
            if let Some((start, plan, next, count)) = candidate {
                rewritten.extend_from_slice(&rows[cursor..start]);
                rewritten.extend(plan.instructions);
                registers.extend(plan.registers);
                for (old, new) in plan.remap {
                    remap.insert(old.0, new);
                }
                next_instruction = next;
                seed += count;
                cursor = stores[seed - 1] + 1;
            } else {
                seed += 1;
            }
        }
        if cursor != 0 {
            rewritten.extend_from_slice(&rows[cursor..]);
            block.instructions = rewritten;
        }
    }
    if !registers.is_empty() {
        function.virtual_registers.extend(registers);
        for access in &mut function.memory_accesses {
            if let Some(&instruction) = remap.get(access.instruction.0) {
                access.instruction = instruction;
            }
        }
        selected_instructions::compaction::compact_with_ranges(
            function,
            ranges.as_mut().map(Arc::make_mut),
        );
    }
}

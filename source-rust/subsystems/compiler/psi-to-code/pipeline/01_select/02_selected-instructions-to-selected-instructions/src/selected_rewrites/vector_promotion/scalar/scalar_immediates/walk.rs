//! Scalar state shared by the selected-function and columnar drivers.
//! Walk indices in reverse postorder without moving blocks or renumbering IDs.
use super::*;
use selected_instructions::{SelSlab, SelectedFunctionContracts};

/// Worker-owned storage. The caller retains the contracts and entry passed to
/// SelSlab::begin. They are needed for entry definitions and memory evidence.
pub struct OptScratch<'a> {
    pub environment: &'a ValidatedTargetRegisterEnvironment,
    pub contracts: &'a SelectedFunctionContracts,
    pub entry: SelectedBlockId,
    scalar: ScalarImmScratch,
    defined: StampSet,
    multiple: StampSet,
    parameters: StampSet,
}

impl<'a> OptScratch<'a> {
    pub fn new(
        environment: &'a ValidatedTargetRegisterEnvironment,
        contracts: &'a SelectedFunctionContracts,
        entry: SelectedBlockId,
    ) -> Self {
        Self {
            environment,
            contracts,
            entry,
            scalar: ScalarImmScratch::default(),
            defined: StampSet::new(),
            multiple: StampSet::new(),
            parameters: StampSet::new(),
        }
    }
}

/// Fold scalar rows in place. Retain instruction IDs, register definitions,
/// control transfers and evidence so the caller can publish the same header.
pub fn promote_selected_slab(slab: &mut SelSlab, scratch: &mut OptScratch<'_>) -> bool {
    let OptScratch {
        environment,
        contracts,
        entry,
        scalar,
        defined,
        multiple,
        parameters,
    } = scratch;
    defined.clear();
    multiple.clear();
    parameters.clear();
    let mut record = |register: VirtualRegisterId| {
        if !defined.insert(register.0) {
            multiple.insert(register.0);
        }
    };
    for register in &contracts.virtual_registers {
        if register.origin.is_entry_defined()
            || register.entry_fixed_view.is_some()
            || (matches!(
                register.origin,
                VirtualRegisterOrigin::BlockParameter { .. }
            ) && parameters.insert(register.id.0))
        {
            record(register.id);
        }
    }
    for successor in &slab.successors {
        successor_registers(&slab.successor(successor), |role, register| {
            if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                && parameters.insert(register.0)
            {
                record(register);
            }
        });
    }
    for row in &slab.instructions {
        for &encoded in slab.operands_of(row) {
            let operand = slab.operand(encoded);
            if matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                record(operand.virtual_register);
            }
        }
    }
    fold::fold_rows(
        Rows::Slab(slab, contracts, *entry),
        environment,
        environment.selected_keys_ref(),
        |register| multiple.contains(register.0),
        scalar,
    )
}

pub(super) enum Rows<'a> {
    Function(&'a mut SelectedFunction),
    Slab(
        &'a mut SelSlab,
        &'a SelectedFunctionContracts,
        SelectedBlockId,
    ),
}

impl Rows<'_> {
    pub(super) fn contracts(&self) -> &SelectedFunctionContracts {
        match self {
            Self::Function(function) => &function.contracts,
            Self::Slab(_, contracts, _) => contracts,
        }
    }

    pub(super) fn visit(
        &mut self,
        index: usize,
        use_count: &mut StampMap<usize>,
        mut apply: impl FnMut(usize, &mut SelectedInstruction, &mut bool, &SelectedFunctionContracts),
    ) -> bool {
        let mut changed = false;
        match self {
            Self::Function(function) => {
                for (position, instruction) in
                    function.blocks[index].instructions.iter_mut().enumerate()
                {
                    apply(position, instruction, &mut changed, &function.contracts);
                    for operand in &instruction.operands {
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            *use_count.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
                        }
                    }
                }
            }
            Self::Slab(slab, contracts, _) => {
                let block = slab.blocks[index];
                for position in 0..block.inst_len as usize {
                    let slot = block.inst_start as usize + position;
                    let mut instruction = slab.instruction(&slab.instructions[slot]);
                    let mut rewritten = false;
                    apply(position, &mut instruction, &mut rewritten, contracts);
                    if rewritten {
                        // Append only the replacement's side columns. Keep the
                        // row at its existing offset and reuse its provenance.
                        let original = slab.instructions[slot];
                        slab.push_instruction(&instruction);
                        let mut replacement = slab.instructions.pop().expect("encoded scalar row");
                        slab.provenances.pop();
                        replacement.prov_id = original.prov_id;
                        slab.instructions[slot] = replacement;
                        changed = true;
                    }
                }
            }
        }
        changed
    }
}

#[derive(Default)]
pub(super) struct Order {
    positions: StampMap<usize>,
    visited: StampSet,
    stack: ScratchArena<(usize, bool)>,
    indices: ScratchArena<usize>,
}

impl Order {
    pub(super) fn compute(&mut self, rows: &Rows<'_>) -> &[usize] {
        let (count, entry) = match rows {
            Rows::Function(function) => (function.blocks.len(), function.entry_block),
            Rows::Slab(slab, _, entry) => (slab.blocks.len(), *entry),
        };
        if count == 0 {
            return &[];
        }
        if count == 1 {
            return &[0];
        }
        let indices = self.indices.reset();
        self.positions.clear();
        self.visited.clear();
        for index in 0..count {
            let id = match rows {
                Rows::Function(function) => function.blocks[index].id.0,
                Rows::Slab(slab, ..) => slab.blocks[index].id,
            };
            self.positions.insert(id, index);
        }
        let start = *self.positions.get(entry.0).expect("selected entry block");
        let stack = self.stack.reset();
        // Keep disconnected components after the reachable component.
        for root in std::iter::once(start).chain(0..count) {
            if self.visited.contains(root as u32) {
                continue;
            }
            let first = indices.len();
            stack.push((root, false));
            while let Some((index, finish)) = stack.pop() {
                if finish {
                    indices.push(index);
                } else if self.visited.insert(index as u32) {
                    stack.push((index, true));
                    let mut push = |target| {
                        let successor = *self.positions.get(target).expect("selected successor");
                        stack.push((successor, false));
                    };
                    match rows {
                        Rows::Function(function) => {
                            for edge in terminator_successors(&function.blocks[index].terminator) {
                                push(edge.block.0);
                            }
                        }
                        Rows::Slab(slab, ..) => {
                            let block = slab.blocks[index];
                            let begin = block.succ_start as usize;
                            for edge in &slab.successors[begin..begin + usize::from(block.succ_len)]
                            {
                                push(edge.target_block);
                            }
                        }
                    }
                }
            }
            indices[first..].reverse();
        }
        indices
    }
}

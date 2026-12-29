//! Scalar state shared by the selected-function and columnar drivers.
//! Walk indices in reverse postorder without moving blocks or renumbering IDs.
use super::*;
use selected_instructions::{SelSlab, SelectedFunctionContracts};

/// Fold the compact columns using the definition counts collected by the
/// promotion driver. Publish changed rows into the existing block storage
/// for structural rewrites without reconstructing untouched instructions.
pub fn promote_selected_slab(
    slab: &mut SelSlab,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    slab.fill(function);
    let changed = fold::fold_rows(
        Rows::Slab(slab, function),
        environment,
        environment.selected_keys_ref(),
        is_multi_def,
        scratch,
    );
    slab.clear_retain_capacity();
    changed
}

/// The scalar walk borrows evidence, and only issues a constraint change
/// when replacing the operation. No instruction or provenance is cloned.
pub(super) struct ScalarRow<'a> {
    pub id: selected_instructions::SelectedInstructionId,
    pub kind: SelectedInstructionKind,
    pub constraint: Option<RegisterConstraintKey>,
    pub operands: &'a mut selected_instructions::SelectedOperands,
    pub implicit_uses: selected_instructions::RegisterUnitList,
    pub implicit_defs: selected_instructions::RegisterUnitList,
    pub clobbers: selected_instructions::RegisterUnitList,
    pub provenance: &'a selected_instructions::SelectedInstructionProvenance,
}

pub(super) enum Rows<'a> {
    Function(&'a mut SelectedFunction),
    Slab(&'a mut SelSlab, &'a mut SelectedFunction),
}

impl Rows<'_> {
    pub(super) fn contracts(&self) -> &SelectedFunctionContracts {
        match self {
            Self::Function(function) | Self::Slab(_, function) => &function.contracts,
        }
    }

    pub(super) fn function_mut(&mut self) -> &mut SelectedFunction {
        match self {
            Self::Function(function) | Self::Slab(_, function) => function,
        }
    }

    pub(super) fn visit(
        &mut self,
        index: usize,
        use_count: &mut StampMap<usize>,
        mut apply: impl FnMut(usize, &mut ScalarRow<'_>, &mut bool, &SelectedFunctionContracts),
    ) -> bool {
        let mut changed = false;
        match self {
            Self::Function(function) => {
                for (position, instruction) in
                    function.blocks[index].instructions.iter_mut().enumerate()
                {
                    let mut row = ScalarRow {
                        id: instruction.id,
                        kind: instruction.kind,
                        constraint: None,
                        operands: &mut instruction.operands,
                        implicit_uses: instruction.implicit_uses,
                        implicit_defs: instruction.implicit_defs,
                        clobbers: instruction.clobbers,
                        provenance: &instruction.provenance,
                    };
                    let mut rewritten = false;
                    apply(position, &mut row, &mut rewritten, &function.contracts);
                    if rewritten {
                        instruction.kind = row.kind;
                        if let Some(key) = row.constraint {
                            instruction.constraint = key;
                        }
                        instruction.implicit_uses = row.implicit_uses;
                        instruction.implicit_defs = row.implicit_defs;
                        instruction.clobbers = row.clobbers;
                        changed = true;
                    }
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
            Self::Slab(slab, function) => {
                let block = slab.blocks[index];
                for position in 0..block.inst_len as usize {
                    let slot = block.inst_start as usize + position;
                    let encoded = slab.instructions[slot];
                    let [implicit_uses, implicit_defs, clobbers] =
                        slab.unit_triples[encoded.unit_triple_id as usize];
                    let mut operands = slab
                        .operands_of(&encoded)
                        .iter()
                        .map(|&operand| slab.operand(operand))
                        .collect();
                    let mut row = ScalarRow {
                        id: selected_instructions::SelectedInstructionId(encoded.id),
                        kind: slab.kind(&encoded),
                        constraint: None,
                        operands: &mut operands,
                        implicit_uses,
                        implicit_defs,
                        clobbers,
                        provenance: &slab.provenances[encoded.prov_id as usize],
                    };
                    let mut rewritten = false;
                    apply(position, &mut row, &mut rewritten, &function.contracts);
                    for operand in row.operands.iter().filter(|operand| operand.access.reads()) {
                        *use_count.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
                    }
                    if rewritten {
                        let constraint = row.constraint;
                        let kind = row.kind;
                        let units = [row.implicit_uses, row.implicit_defs, row.clobbers];
                        slab.rewrite_scalar(slot, kind, constraint, operands.as_slice(), units);
                        let output = &mut function.blocks[index].instructions[position];
                        let encoded = slab.instructions[slot];
                        output.kind = slab.kind(&encoded);
                        output.operands = operands;
                        if let Some(key) = constraint {
                            output.constraint = key;
                        }
                        [output.implicit_uses, output.implicit_defs, output.clobbers] =
                            slab.unit_triples[encoded.unit_triple_id as usize];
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
            Rows::Slab(slab, function) => (slab.blocks.len(), function.entry_block),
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

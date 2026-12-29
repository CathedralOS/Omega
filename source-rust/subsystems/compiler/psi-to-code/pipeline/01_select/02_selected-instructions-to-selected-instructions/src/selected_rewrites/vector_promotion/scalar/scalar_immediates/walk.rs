//! Columnar `SelSlab` driver for intra-block scalar immediate folding.
//! Walks block indices in reverse postorder without moving blocks or renumbering IDs.
use super::*;
use selected_instructions::{SelSlab, SelectedFunctionContracts};

/// Fold the compact `SelSlab` columns using the definition counts collected by
/// the promotion driver. Publishes rewritten rows into the existing block storage
/// for downstream structural passes without reconstructing untouched instructions.
pub fn promote_selected_slab(
    slab: &mut SelSlab,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    non_escaping: impl Fn(LocalStorageSlotId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    if slab.blocks.is_empty() {
        slab.fill(function);
    }
    let changed = fold::fold_rows(
        SlabRows { slab, function },
        environment,
        environment.selected_keys_ref(),
        is_multi_def,
        non_escaping,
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

pub(super) struct SlabRows<'a> {
    slab: &'a mut SelSlab,
    function: &'a mut SelectedFunction,
}

impl SlabRows<'_> {
    pub(super) fn contracts(&self) -> &SelectedFunctionContracts {
        &self.function.contracts
    }

    pub(super) fn function_mut(&mut self) -> &mut SelectedFunction {
        self.function
    }

    pub(super) fn visit(
        &mut self,
        index: usize,
        use_count: &mut StampMap<usize>,
        mut apply: impl FnMut(usize, &mut ScalarRow<'_>, &mut bool, &SelectedFunctionContracts),
    ) -> bool {
        let mut changed = false;
        let block = self.slab.blocks[index];
        for position in 0..block.inst_len as usize {
            let slot = block.inst_start as usize + position;
            let encoded = self.slab.instructions[slot];
            let [implicit_uses, implicit_defs, clobbers] =
                self.slab.unit_triples[encoded.unit_triple_id as usize];
            let output = &mut self.function.blocks[index].instructions[position];
            let mut row = ScalarRow {
                id: selected_instructions::SelectedInstructionId(encoded.id),
                kind: self.slab.kind(&encoded),
                constraint: None,
                operands: &mut output.operands,
                implicit_uses,
                implicit_defs,
                clobbers,
                provenance: &self.slab.provenances[encoded.prov_id as usize],
            };
            let mut rewritten = false;
            apply(position, &mut row, &mut rewritten, &self.function.contracts);
            for operand in row.operands.iter().filter(|operand| operand.access.reads()) {
                *use_count.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
            }
            if rewritten {
                let constraint = row.constraint;
                let kind = row.kind;
                let units = [row.implicit_uses, row.implicit_defs, row.clobbers];
                self.slab
                    .rewrite_scalar(slot, kind, constraint, output.operands.as_slice(), units);
                output.kind = kind;
                if let Some(key) = constraint {
                    output.constraint = key;
                }
                [output.implicit_uses, output.implicit_defs, output.clobbers] = units;
                changed = true;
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
    pub(super) fn compute(&mut self, rows: &SlabRows<'_>) -> &[usize] {
        let count = rows.slab.blocks.len();
        let entry = rows.function.entry_block;
        if count == 0 {
            return &[];
        }
        if count == 1 {
            return &[0];
        }
        let indices = self.indices.reset();
        self.positions.clear();
        self.visited.clear();
        for (index, block) in rows.slab.blocks.iter().enumerate() {
            self.positions.insert(block.id, index);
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
                    let block = rows.slab.blocks[index];
                    let begin = block.succ_start as usize;
                    for edge in &rows.slab.successors[begin..begin + usize::from(block.succ_len)] {
                        let successor = *self
                            .positions
                            .get(edge.target_block)
                            .expect("selected successor");
                        stack.push((successor, false));
                    }
                }
            }
            indices[first..].reverse();
        }
        indices
    }
}

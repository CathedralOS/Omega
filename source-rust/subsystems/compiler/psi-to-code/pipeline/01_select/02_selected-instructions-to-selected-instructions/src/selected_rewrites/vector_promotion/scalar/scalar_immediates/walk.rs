//! Columnar `SelSlab` driver for intra-block scalar immediate folding.
//! Walks block indices in reverse postorder without moving blocks or renumbering IDs.
use super::*;
use selected_instructions::{SelSlab, SelectedFunctionContracts};

/// Fold scalar immediates in place using the definition counts collected by the
/// promotion driver. Clears `slab` before returning without filling or dual-writing
/// a transient copy of the already-materialized `SelectedFunction`.
pub fn promote_selected_slab(
    slab: &mut SelSlab,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    non_escaping: impl Fn(LocalStorageSlotId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    slab.clear_retain_capacity();
    promote_rows(function, environment, is_multi_def, non_escaping, scratch)
}

pub(crate) fn promote_rows(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    non_escaping: impl Fn(LocalStorageSlotId) -> bool,
    scratch: &mut ScalarImmScratch,
) -> bool {
    fold::fold_rows(
        SlabRows { function },
        environment,
        environment.selected_keys_ref(),
        is_multi_def,
        non_escaping,
        scratch,
    )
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
        let contracts = &self.function.contracts;
        let block = &mut self.function.blocks[index];
        for (position, output) in block.instructions.iter_mut().enumerate() {
            let mut row = ScalarRow {
                id: output.id,
                kind: output.kind,
                constraint: None,
                operands: &mut output.operands,
                implicit_uses: output.implicit_uses,
                implicit_defs: output.implicit_defs,
                clobbers: output.clobbers,
                provenance: &output.provenance,
            };
            let mut rewritten = false;
            apply(position, &mut row, &mut rewritten, contracts);
            for operand in row.operands.iter().filter(|operand| operand.access.reads()) {
                *use_count.get_or_insert_with(operand.virtual_register.0, || 0) += 1;
            }
            if rewritten {
                output.kind = row.kind;
                if let Some(key) = row.constraint {
                    output.constraint = key;
                }
                output.implicit_uses = row.implicit_uses;
                output.implicit_defs = row.implicit_defs;
                output.clobbers = row.clobbers;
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
        let count = rows.function.blocks.len();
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
        for (index, block) in rows.function.blocks.iter().enumerate() {
            self.positions.insert(block.id.0, index);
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
                    let block = &rows.function.blocks[index];
                    for edge in &*selected_instructions::terminator_successors(&block.terminator) {
                        let successor = *self
                            .positions
                            .get(edge.block.0)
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

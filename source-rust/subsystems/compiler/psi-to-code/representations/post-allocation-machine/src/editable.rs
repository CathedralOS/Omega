// Owned, editable copies of machine rows for tests that build a malformed or
// hand-written plan. Production code only appends rows through
// `MachineRowsBuilder`.

use std::sync::Arc;

use register_model::RegisterUnitList;
use selected_instructions::{
    MachineAlternative, SelectedBlockId, SelectedInstructionId, SelectedLocalStorageSlot,
    SelectedOutgoingArgumentSlot,
};
use semantic_vocabulary::MachineId;

use crate::rows::{InstructionUnitEffects, MachineRows, MachineRowsBuilder, NewMachineInstruction};
use crate::{PhysicalAddressOperation, PhysicalOperandFootprint, PostAllocationMachineInstruction};

#[derive(Debug, Clone)]
pub struct EditableFunction {
    pub machine: MachineId,
    pub local_storage_slots: Vec<SelectedLocalStorageSlot>,
    pub outgoing_arguments: Vec<SelectedOutgoingArgumentSlot>,
    pub blocks: Vec<EditableBlock>,
}

#[derive(Debug, Clone)]
pub struct EditableBlock {
    pub block: SelectedBlockId,
    pub instructions: Vec<EditableInstruction>,
}

#[derive(Debug, Clone)]
pub struct EditableInstruction {
    pub instruction: SelectedInstructionId,
    pub alternative: Arc<MachineAlternative>,
    pub operands: Vec<PhysicalOperandFootprint>,
    pub address: Option<PhysicalAddressOperation>,
    pub implicit_unit_uses: RegisterUnitList,
    pub implicit_unit_defs: RegisterUnitList,
    pub implicit_unit_clobbers: RegisterUnitList,
    pub unit_uses: RegisterUnitList,
    pub unit_defs: RegisterUnitList,
    pub unit_clobbers: RegisterUnitList,
}

impl EditableInstruction {
    pub fn view(&self) -> PostAllocationMachineInstruction<'_> {
        PostAllocationMachineInstruction {
            instruction: self.instruction,
            alternative: &self.alternative,
            operands: &self.operands,
            address: self.address.as_ref(),
            implicit_unit_uses: self.implicit_unit_uses,
            implicit_unit_defs: self.implicit_unit_defs,
            implicit_unit_clobbers: self.implicit_unit_clobbers,
            unit_uses: self.unit_uses,
            unit_defs: self.unit_defs,
            unit_clobbers: self.unit_clobbers,
        }
    }
}

impl From<PostAllocationMachineInstruction<'_>> for EditableInstruction {
    fn from(view: PostAllocationMachineInstruction<'_>) -> Self {
        Self {
            instruction: view.instruction,
            alternative: Arc::clone(view.alternative),
            operands: view.operands.to_vec(),
            address: view.address(),
            implicit_unit_uses: view.implicit_unit_uses,
            implicit_unit_defs: view.implicit_unit_defs,
            implicit_unit_clobbers: view.implicit_unit_clobbers,
            unit_uses: view.unit_uses,
            unit_defs: view.unit_defs,
            unit_clobbers: view.unit_clobbers,
        }
    }
}

impl MachineRowsBuilder {
    /// The last function stays open for rewrites.
    pub fn from_editable(functions: &[EditableFunction]) -> Self {
        let mut builder = MachineRowsBuilder::default();
        for function in functions {
            builder
                .begin_function(
                    function.machine,
                    &function.local_storage_slots,
                    &function.outgoing_arguments,
                )
                .expect("test plan fits its tables");
            for block in &function.blocks {
                builder
                    .begin_block(block.block)
                    .expect("test plan fits its tables");
                for instruction in &block.instructions {
                    for operand in &instruction.operands {
                        builder.push_operand(*operand);
                    }
                    builder
                        .push_instruction(NewMachineInstruction {
                            instruction: instruction.instruction,
                            alternative: &instruction.alternative,
                            address: instruction.address,
                            units: InstructionUnitEffects {
                                implicit_uses: instruction.implicit_unit_uses,
                                implicit_defs: instruction.implicit_unit_defs,
                                implicit_clobbers: instruction.implicit_unit_clobbers,
                                uses: instruction.unit_uses,
                                defs: instruction.unit_defs,
                                clobbers: instruction.unit_clobbers,
                            },
                        })
                        .expect("test plan fits its tables");
                }
            }
        }
        builder
    }
}

impl MachineRows {
    pub fn from_editable(functions: &[EditableFunction]) -> Self {
        MachineRowsBuilder::from_editable(functions).finish()
    }

    pub fn to_editable(&self) -> Vec<EditableFunction> {
        self.functions()
            .iter()
            .map(|function| EditableFunction {
                machine: function.machine,
                local_storage_slots: function.local_storage_slots.to_vec(),
                outgoing_arguments: function.outgoing_arguments.to_vec(),
                blocks: function
                    .blocks
                    .iter()
                    .map(|block| EditableBlock {
                        block: block.block,
                        instructions: block
                            .instructions
                            .iter()
                            .map(EditableInstruction::from)
                            .collect(),
                    })
                    .collect(),
            })
            .collect()
    }

    /// Rebuilds the rows after `change` edits an owned copy of them.
    pub fn edit<Output>(
        &mut self,
        change: impl FnOnce(&mut Vec<EditableFunction>) -> Output,
    ) -> Output {
        let mut functions = self.to_editable();
        let output = change(&mut functions);
        *self = Self::from_editable(&functions);
        output
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterOperandAccess, RegisterUnitId, RegisterViewId};
    use selected_instructions::{
        LocalStorageSlotId, MachineAlternativeApplicability, MachineAlternativeFamily,
        MachineAlternativeKey, MachineEncodedEffects, MachineLatencyKnowledge,
        MachineSizeKnowledge, VirtualRegisterId,
    };
    use semantic_vocabulary::PlaceId;

    fn alternative(variant: u32) -> Arc<MachineAlternative> {
        Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::MaterializeI64,
                variant,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(3),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![0]),
        })
    }

    fn instruction(
        id: u32,
        alternative: &Arc<MachineAlternative>,
        operands: u16,
        address: Option<PhysicalAddressOperation>,
    ) -> EditableInstruction {
        let unit = RegisterUnitList::from([RegisterUnitId(7)]);
        EditableInstruction {
            instruction: SelectedInstructionId(id),
            alternative: Arc::clone(alternative),
            operands: (0..operands)
                .map(|operand| PhysicalOperandFootprint {
                    operand,
                    virtual_register: VirtualRegisterId(id * 10 + u32::from(operand)),
                    class: RegisterClassId(0),
                    view: RegisterViewId(operand),
                    access: RegisterOperandAccess::Def,
                    storage_units: unit,
                    read_units: RegisterUnitList::new(),
                    write_units: unit,
                    write_semantics: None,
                })
                .collect(),
            address,
            implicit_unit_uses: RegisterUnitList::new(),
            implicit_unit_defs: RegisterUnitList::new(),
            implicit_unit_clobbers: RegisterUnitList::new(),
            unit_uses: RegisterUnitList::new(),
            unit_defs: unit,
            unit_clobbers: RegisterUnitList::new(),
        }
    }

    fn function(machine: u64, blocks: Vec<Vec<EditableInstruction>>) -> EditableFunction {
        EditableFunction {
            machine: MachineId::new(machine).unwrap(),
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            blocks: blocks
                .into_iter()
                .enumerate()
                .map(|(block, instructions)| EditableBlock {
                    block: SelectedBlockId(block as u32),
                    instructions,
                })
                .collect(),
        }
    }

    fn save(slot: u64) -> PhysicalAddressOperation {
        PhysicalAddressOperation::SaveFloatingControl {
            slot: LocalStorageSlotId::StructuralParameter {
                place: PlaceId::new(slot).unwrap(),
            },
        }
    }

    #[test]
    fn rows_keep_each_instructions_own_operands_address_and_alternative() {
        let (shared, other) = (alternative(0), alternative(1));
        let functions = vec![
            function(
                1,
                vec![
                    vec![
                        instruction(1, &shared, 2, None),
                        instruction(2, &other, 0, Some(save(4))),
                    ],
                    vec![],
                    vec![instruction(3, &shared, 1, Some(save(5)))],
                ],
            ),
            function(2, vec![]),
            function(3, vec![vec![instruction(4, &shared, 3, None)]]),
        ];
        let rows = MachineRows::from_editable(&functions);
        assert_eq!(rows.alternatives.len(), 2);
        assert_eq!(rows.instruction_count(), 4);
        for (function, source) in rows.functions().iter().zip(&functions) {
            assert_eq!(function.machine, source.machine);
            assert_eq!(function.blocks.len(), source.blocks.len());
            for (block, source) in function.blocks.iter().zip(&source.blocks) {
                assert_eq!(block.block, source.block);
                assert_eq!(block.instructions.len(), source.instructions.len());
                for (row, source) in block.instructions.iter().zip(&source.instructions) {
                    assert_eq!(row, source.view());
                }
            }
            assert!(
                function.instructions().eq(source
                    .blocks
                    .iter()
                    .flat_map(|block| &block.instructions)
                    .map(EditableInstruction::view))
            );
        }
        assert_eq!(rows.functions().at(1).instructions().len(), 0);
    }

    #[test]
    fn joining_ranges_rebases_operands_and_addresses_and_interns_shared_forms() {
        let shared = alternative(4);
        let second = alternative(5);
        let functions = [
            function(1, vec![vec![instruction(1, &shared, 2, Some(save(4)))]]),
            function(2, vec![]),
            function(
                3,
                vec![
                    vec![instruction(2, &second, 1, Some(save(9)))],
                    vec![instruction(3, &shared, 0, None)],
                ],
            ),
        ];
        let expected = MachineRows::from_editable(&functions);
        for width in 1..=functions.len() {
            let parts = functions
                .chunks(width)
                .map(MachineRowsBuilder::from_editable)
                .collect();
            let joined = MachineRowsBuilder::join_ranges(parts).unwrap();
            assert_eq!(joined, expected);
            assert_eq!(joined.alternatives.len(), 2);
        }
    }

    #[test]
    fn equality_follows_content_and_not_table_positions() {
        let shared = alternative(0);
        let original = MachineRows::from_editable(&[function(
            1,
            vec![vec![
                instruction(1, &shared, 1, None),
                instruction(2, &shared, 1, None),
            ]],
        )]);
        let mut unshared = original.clone();
        unshared.edit(|functions| {
            functions[0].blocks[0].instructions[1].alternative = alternative(0);
        });
        assert_eq!(unshared.alternatives.len(), 2);
        assert_eq!(unshared, original);
        for change in [
            |row: &mut EditableInstruction| row.alternative = alternative(9),
            |row: &mut EditableInstruction| row.operands[0].view = RegisterViewId(9),
            |row: &mut EditableInstruction| row.address = Some(save(1)),
            |row: &mut EditableInstruction| row.unit_clobbers = row.unit_defs,
            |row: &mut EditableInstruction| row.implicit_unit_uses = row.unit_defs,
        ] {
            let mut changed = original.clone();
            changed.edit(|functions| change(&mut functions[0].blocks[0].instructions[1]));
            assert_ne!(changed, original);
        }
        // Moving a block boundary keeps the instructions but not the program.
        let mut moved = original.clone();
        moved.edit(|functions| {
            let last = functions[0].blocks[0].instructions.pop().unwrap();
            functions[0].blocks.push(EditableBlock {
                block: SelectedBlockId(1),
                instructions: vec![last],
            });
        });
        assert_ne!(moved, original);
    }
}

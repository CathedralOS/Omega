// Flat storage for a post-allocation machine plan: one `Copy` row per function,
// block and instruction, with operands, addresses and chosen alternatives in
// their own tables.
//
// Rows name each other by `u32` position. Functions own consecutive blocks and
// blocks own consecutive instructions, so a function's instructions are one
// slice. Releasing a plan frees these tables without visiting a row; only the
// deduplicated alternatives hold reference counts.
//
// Readers use the borrowed views in `control_flow.rs` and `instructions.rs`.
// Positions are private to this crate, so a view can only come from the tables
// its rows index.

use std::sync::Arc;

use arena::DirectProbeTable;
use register_model::RegisterUnitList;
use selected_instructions::{
    MachineAlternative, SelectedBlockId, SelectedInstructionId, SelectedLocalStorageSlot,
    SelectedOutgoingArgumentSlot,
};
use semantic_vocabulary::MachineId;

use crate::{
    MachineFunctions, PhysicalAddressOperation, PhysicalOperandFootprint,
    PostAllocationMachineFunction, PostAllocationMachineInstruction,
};

pub(crate) const NO_ADDRESS: u32 = u32::MAX;

/// Consecutive rows of another table.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct RowRange {
    start: u32,
    end: u32,
}

impl RowRange {
    pub(crate) fn of<Row>(self, rows: &[Row]) -> &[Row] {
        &rows[self.start as usize..self.end as usize]
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct FunctionRow {
    pub(crate) machine: MachineId,
    pub(crate) blocks: RowRange,
    pub(crate) instructions: RowRange, // Every instruction of `blocks`, in block order.
    pub(crate) local_storage_slots: RowRange,
    pub(crate) outgoing_arguments: RowRange,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct BlockRow {
    pub(crate) block: SelectedBlockId,
    pub(crate) instructions: RowRange,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct InstructionRow {
    pub(crate) instruction: SelectedInstructionId,
    pub(crate) alternative: u32,
    pub(crate) operands: RowRange,
    pub(crate) address: u32, // `NO_ADDRESS` when the instruction has no symbolic address.
    pub(crate) units: InstructionUnitEffects,
}

const _: () = assert!(std::mem::size_of::<InstructionRow>() == 44);

/// Register units one instruction reads, writes and clobbers.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InstructionUnitEffects {
    // Declared by the chosen `MachineAlternative` alone.
    pub implicit_uses: RegisterUnitList,
    pub implicit_defs: RegisterUnitList,
    pub implicit_clobbers: RegisterUnitList,
    // The implicit sets joined with the explicit operand footprints.
    pub uses: RegisterUnitList,
    pub defs: RegisterUnitList,
    pub clobbers: RegisterUnitList,
}

/// A table outgrew its `u32` positions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TooManyMachineRows;

/// Every function of one plan. Built through [`MachineRowsBuilder`].
#[derive(Debug, Clone, Default)]
pub struct MachineRows {
    pub(crate) functions: Vec<FunctionRow>,
    pub(crate) blocks: Vec<BlockRow>,
    pub(crate) instructions: Vec<InstructionRow>,
    pub(crate) operands: Vec<PhysicalOperandFootprint>,
    pub(crate) addresses: Vec<PhysicalAddressOperation>,
    pub(crate) alternatives: Vec<Arc<MachineAlternative>>, // One entry per distinct shared alternative.
    pub(crate) local_storage_slots: Vec<SelectedLocalStorageSlot>,
    pub(crate) outgoing_arguments: Vec<SelectedOutgoingArgumentSlot>,
}

impl MachineRows {
    #[inline]
    pub fn functions(&self) -> MachineFunctions<'_> {
        MachineFunctions::new(self, &self.functions)
    }

    #[inline]
    pub fn instruction_count(&self) -> usize {
        self.instructions.len()
    }

    pub fn instructions(
        &self,
    ) -> impl ExactSizeIterator<Item = PostAllocationMachineInstruction<'_>> + '_ {
        self.instructions
            .iter()
            .map(|row| PostAllocationMachineInstruction::of(self, row))
    }
}

/// Compares what the rows say. Two plans that deduplicated their alternatives
/// differently are still equal.
impl PartialEq for MachineRows {
    fn eq(&self, other: &Self) -> bool {
        self.functions.len() == other.functions.len()
            && self.blocks.len() == other.blocks.len()
            && self.instructions.len() == other.instructions.len()
            && self.functions() == other.functions()
    }
}

impl Eq for MachineRows {}

/// Appends functions, blocks and instructions in roster order.
#[derive(Debug, Default)]
pub struct MachineRowsBuilder {
    rows: MachineRows,
    // Keyed by allocation address. `rows.alternatives` keeps each keyed
    // allocation alive, so no address can be reused while the table lives.
    alternative_positions: DirectProbeTable<usize, u32>,
}

/// One instruction before it is appended. Its operands are the footprints
/// pushed since the previous instruction.
#[derive(Debug, Clone, Copy)]
pub struct NewMachineInstruction<'source> {
    pub instruction: SelectedInstructionId,
    pub alternative: &'source Arc<MachineAlternative>,
    pub address: Option<PhysicalAddressOperation>,
    pub units: InstructionUnitEffects,
}

fn position(length: usize) -> Result<u32, TooManyMachineRows> {
    // `u32::MAX` stays free for `NO_ADDRESS`.
    u32::try_from(length)
        .ok()
        .filter(|position| *position != NO_ADDRESS)
        .ok_or(TooManyMachineRows)
}

impl MachineRowsBuilder {
    pub fn with_capacity(functions: usize, blocks: usize, instructions: usize) -> Self {
        Self {
            rows: MachineRows {
                functions: Vec::with_capacity(functions),
                blocks: Vec::with_capacity(blocks),
                instructions: Vec::with_capacity(instructions),
                operands: Vec::with_capacity(instructions.saturating_mul(2)),
                ..MachineRows::default()
            },
            alternative_positions: DirectProbeTable::new(),
        }
    }

    pub fn begin_function(
        &mut self,
        machine: MachineId,
        local_storage_slots: &[SelectedLocalStorageSlot],
        outgoing_arguments: &[SelectedOutgoingArgumentSlot],
    ) -> Result<(), TooManyMachineRows> {
        let rows = &mut self.rows;
        let slot_start = position(rows.local_storage_slots.len())?;
        let argument_start = position(rows.outgoing_arguments.len())?;
        rows.local_storage_slots
            .extend_from_slice(local_storage_slots);
        rows.outgoing_arguments
            .extend_from_slice(outgoing_arguments);
        let block_start = position(rows.blocks.len())?;
        let instruction_start = position(rows.instructions.len())?;
        rows.functions.push(FunctionRow {
            machine,
            blocks: RowRange {
                start: block_start,
                end: block_start,
            },
            instructions: RowRange {
                start: instruction_start,
                end: instruction_start,
            },
            local_storage_slots: RowRange {
                start: slot_start,
                end: position(rows.local_storage_slots.len())?,
            },
            outgoing_arguments: RowRange {
                start: argument_start,
                end: position(rows.outgoing_arguments.len())?,
            },
        });
        Ok(())
    }

    /// Opens the next block of the current function.
    pub fn begin_block(&mut self, block: SelectedBlockId) -> Result<(), TooManyMachineRows> {
        let start = position(self.rows.instructions.len())?;
        self.rows.blocks.push(BlockRow {
            block,
            instructions: RowRange { start, end: start },
        });
        let end = position(self.rows.blocks.len())?;
        self.rows
            .functions
            .last_mut()
            .expect("a block belongs to a function")
            .blocks
            .end = end;
        Ok(())
    }

    #[inline]
    pub fn push_operand(&mut self, operand: PhysicalOperandFootprint) {
        self.rows.operands.push(operand);
    }

    /// Footprints pushed since the previous instruction.
    #[inline]
    pub fn open_operands(&self) -> &[PhysicalOperandFootprint] {
        &self.rows.operands[self.closed_operands()..]
    }

    #[inline]
    fn closed_operands(&self) -> usize {
        self.rows
            .instructions
            .last()
            .map_or(0, |row| row.operands.end as usize)
    }

    pub fn push_instruction(
        &mut self,
        instruction: NewMachineInstruction<'_>,
    ) -> Result<(), TooManyMachineRows> {
        let operands = RowRange {
            start: position(self.closed_operands())?,
            end: position(self.rows.operands.len())?,
        };
        let address = match instruction.address {
            None => NO_ADDRESS,
            Some(address) => {
                let address_position = position(self.rows.addresses.len())?;
                self.rows.addresses.push(address);
                address_position
            }
        };
        let alternative = self.alternative_position(instruction.alternative)?;
        self.rows.instructions.push(InstructionRow {
            instruction: instruction.instruction,
            alternative,
            operands,
            address,
            units: instruction.units,
        });
        let end = position(self.rows.instructions.len())?;
        self.rows
            .blocks
            .last_mut()
            .expect("an instruction belongs to a block")
            .instructions
            .end = end;
        self.rows
            .functions
            .last_mut()
            .expect("an instruction belongs to a function")
            .instructions
            .end = end;
        Ok(())
    }

    fn alternative_position(
        &mut self,
        alternative: &Arc<MachineAlternative>,
    ) -> Result<u32, TooManyMachineRows> {
        let allocation = Arc::as_ptr(alternative) as usize;
        if let Some(known) = self.alternative_positions.get(allocation) {
            return Ok(known);
        }
        let next = position(self.rows.alternatives.len())?;
        self.rows.alternatives.push(Arc::clone(alternative));
        self.alternative_positions.insert(allocation, next);
        Ok(next)
    }

    /// The function being appended.
    pub fn current_function(&self) -> PostAllocationMachineFunction<'_> {
        let row = self
            .rows
            .functions
            .last()
            .expect("a function has been opened");
        PostAllocationMachineFunction::of(&self.rows, row)
    }

    /// Gives an instruction of the current function another declared form.
    /// Its operands and address stay as they are.
    pub fn rewrite_form(
        &mut self,
        block: usize,
        instruction: usize,
        alternative: &Arc<MachineAlternative>,
        units: InstructionUnitEffects,
    ) -> Result<(), TooManyMachineRows> {
        let alternative = self.alternative_position(alternative)?;
        let function = self
            .rows
            .functions
            .last()
            .expect("a function has been opened");
        let range = function.blocks.of(&self.rows.blocks)[block].instructions;
        let row =
            &mut self.rows.instructions[range.start as usize..range.end as usize][instruction];
        row.alternative = alternative;
        row.units = units;
        Ok(())
    }

    /// Concatenate adjacent function ranges. Every reference in a worker's
    /// tables is local to that range. Intern its distinct alternatives once
    /// in first-use order, then relocate only dense row positions.
    pub fn join_ranges(mut parts: Vec<Self>) -> Result<MachineRows, TooManyMachineRows> {
        if parts.len() == 1 {
            return Ok(parts.pop().expect("one range").finish());
        }
        let mut joined = Self::default();
        macro_rules! reserve_table {
            ($table:ident) => {
                position(parts.iter().map(|part| part.rows.$table.len()).sum()).map(|count| {
                    joined.rows.$table.reserve_exact(count as usize);
                })?
            };
        }
        reserve_table!(functions);
        reserve_table!(blocks);
        reserve_table!(instructions);
        reserve_table!(operands);
        reserve_table!(addresses);
        reserve_table!(local_storage_slots);
        reserve_table!(outgoing_arguments);
        let mut alternatives = Vec::new();
        for part in parts {
            let rows = part.rows;
            alternatives.clear();
            for alternative in &rows.alternatives {
                alternatives.push(joined.alternative_position(alternative)?);
            }
            // Totals were checked above. Every local span ends within its
            // own table, so adding the preceding lengths stays below u32::MAX.
            let shift = |range: &mut RowRange, base: usize| {
                range.start += base as u32;
                range.end += base as u32;
            };
            for mut function in rows.functions {
                shift(&mut function.blocks, joined.rows.blocks.len());
                shift(&mut function.instructions, joined.rows.instructions.len());
                shift(
                    &mut function.local_storage_slots,
                    joined.rows.local_storage_slots.len(),
                );
                shift(
                    &mut function.outgoing_arguments,
                    joined.rows.outgoing_arguments.len(),
                );
                joined.rows.functions.push(function);
            }
            for mut block in rows.blocks {
                shift(&mut block.instructions, joined.rows.instructions.len());
                joined.rows.blocks.push(block);
            }
            for mut instruction in rows.instructions {
                shift(&mut instruction.operands, joined.rows.operands.len());
                if instruction.address != NO_ADDRESS {
                    instruction.address += joined.rows.addresses.len() as u32;
                }
                instruction.alternative = alternatives[instruction.alternative as usize];
                joined.rows.instructions.push(instruction);
            }
            joined.rows.operands.extend(rows.operands);
            joined.rows.addresses.extend(rows.addresses);
            joined
                .rows
                .local_storage_slots
                .extend(rows.local_storage_slots);
            joined
                .rows
                .outgoing_arguments
                .extend(rows.outgoing_arguments);
        }
        Ok(joined.finish())
    }

    pub fn finish(self) -> MachineRows {
        self.rows
    }
}

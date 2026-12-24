// Borrowed views of post-allocation machine functions and basic blocks. A view
// pairs a row with the tables it indexes and is as cheap to copy as a slice.

use crate::PostAllocationMachineInstruction;
use crate::rows::{BlockRow, FunctionRow, InstructionRow, MachineRows};
use selected_instructions::{
    SelectedBlockId, SelectedLocalStorageSlot, SelectedOutgoingArgumentSlot,
};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostAllocationMachineFunction<'rows> {
    pub machine: MachineId,
    pub local_storage_slots: &'rows [SelectedLocalStorageSlot],
    pub outgoing_arguments: &'rows [SelectedOutgoingArgumentSlot],
    pub blocks: MachineBlocks<'rows>,
    instructions: MachineInstructions<'rows>,
}

impl<'rows> PostAllocationMachineFunction<'rows> {
    #[inline]
    pub(crate) fn of(rows: &'rows MachineRows, row: &'rows FunctionRow) -> Self {
        Self {
            machine: row.machine,
            local_storage_slots: row.local_storage_slots.of(&rows.local_storage_slots),
            outgoing_arguments: row.outgoing_arguments.of(&rows.outgoing_arguments),
            blocks: MachineBlocks::new(rows, row.blocks.of(&rows.blocks)),
            instructions: MachineInstructions::new(rows, row.instructions.of(&rows.instructions)),
        }
    }

    /// Every instruction, block by block.
    #[inline]
    pub fn instructions(&self) -> MachineInstructionIter<'rows> {
        self.instructions.iter()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostAllocationMachineBlock<'rows> {
    pub block: SelectedBlockId,
    pub instructions: MachineInstructions<'rows>, // Ordinary selected instructions followed by the selected terminator.
}

impl<'rows> PostAllocationMachineBlock<'rows> {
    #[inline]
    fn of(rows: &'rows MachineRows, row: &'rows BlockRow) -> Self {
        Self {
            block: row.block,
            instructions: MachineInstructions::new(rows, row.instructions.of(&rows.instructions)),
        }
    }
}

macro_rules! row_views {
    ($($(#[$meta:meta])* $views:ident, $iterator:ident: $row:ident => $view:ident;)*) => {$(
        $(#[$meta])*
        #[derive(Clone, Copy)]
        pub struct $views<'rows> {
            tables: &'rows MachineRows,
            rows: &'rows [$row],
        }

        impl<'rows> $views<'rows> {
            #[inline]
            pub(crate) fn new(tables: &'rows MachineRows, rows: &'rows [$row]) -> Self {
                Self { tables, rows }
            }

            #[inline]
            pub fn len(&self) -> usize {
                self.rows.len()
            }

            #[inline]
            pub fn is_empty(&self) -> bool {
                self.rows.is_empty()
            }

            #[inline]
            pub fn get(&self, index: usize) -> Option<$view<'rows>> {
                self.rows.get(index).map(|row| $view::of(self.tables, row))
            }

            /// Panics when `index` is out of range, like slice indexing.
            #[inline]
            pub fn at(&self, index: usize) -> $view<'rows> {
                $view::of(self.tables, &self.rows[index])
            }

            #[inline]
            pub fn first(&self) -> Option<$view<'rows>> {
                self.get(0)
            }

            #[inline]
            pub fn last(&self) -> Option<$view<'rows>> {
                self.rows.last().map(|row| $view::of(self.tables, row))
            }

            /// The rows from `start` on. Panics when `start` is past the end.
            #[inline]
            pub fn from(&self, start: usize) -> Self {
                Self::new(self.tables, &self.rows[start..])
            }

            #[inline]
            pub fn iter(&self) -> $iterator<'rows> {
                $iterator {
                    tables: self.tables,
                    rows: self.rows.iter(),
                }
            }
        }

        impl PartialEq for $views<'_> {
            fn eq(&self, other: &Self) -> bool {
                self.len() == other.len()
                    && (std::ptr::eq(self.rows, other.rows) || self.iter().eq(other.iter()))
            }
        }

        impl Eq for $views<'_> {}

        impl std::fmt::Debug for $views<'_> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.debug_list().entries(self.iter()).finish()
            }
        }

        impl<'rows> IntoIterator for $views<'rows> {
            type Item = $view<'rows>;
            type IntoIter = $iterator<'rows>;

            #[inline]
            fn into_iter(self) -> Self::IntoIter {
                self.iter()
            }
        }

        impl<'rows> IntoIterator for &$views<'rows> {
            type Item = $view<'rows>;
            type IntoIter = $iterator<'rows>;

            #[inline]
            fn into_iter(self) -> Self::IntoIter {
                self.iter()
            }
        }

        #[derive(Clone)]
        pub struct $iterator<'rows> {
            tables: &'rows MachineRows,
            rows: std::slice::Iter<'rows, $row>,
        }

        impl<'rows> Iterator for $iterator<'rows> {
            type Item = $view<'rows>;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                self.rows.next().map(|row| $view::of(self.tables, row))
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.rows.size_hint()
            }

            #[inline]
            fn nth(&mut self, skipped: usize) -> Option<Self::Item> {
                self.rows.nth(skipped).map(|row| $view::of(self.tables, row))
            }
        }

        impl DoubleEndedIterator for $iterator<'_> {
            #[inline]
            fn next_back(&mut self) -> Option<Self::Item> {
                self.rows.next_back().map(|row| $view::of(self.tables, row))
            }
        }

        impl ExactSizeIterator for $iterator<'_> {}
    )*};
}

row_views! {
    /// A plan's functions in roster order.
    MachineFunctions, MachineFunctionIter: FunctionRow => PostAllocationMachineFunction;
    /// A function's blocks in roster order.
    MachineBlocks, MachineBlockIter: BlockRow => PostAllocationMachineBlock;
    /// Consecutive instructions of one block or function.
    MachineInstructions, MachineInstructionIter: InstructionRow => PostAllocationMachineInstruction;
}

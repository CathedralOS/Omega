// Walks selected functions and assigned register homes to collect sorted callee-saved modification witnesses and traversal counts.

use register_model::{
    RegisterMask, RegisterOperandAccess, RegisterUnitId, UnitBitSet, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{SelectedBlockId, SelectedInstruction, terminator_instruction};

use super::{
    AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedUnitRequirement,
    CalleeSavedModificationWitness, FunctionAllocatedCalleeSavedRequirements,
};

pub(crate) struct HomeIndex<'homes> {
    sorted: Vec<&'homes register_homes::VirtualRegisterHome>, // Sorted by `virtual_register` with duplicates rejected at construction.
}

impl<'homes> HomeIndex<'homes> {
    pub(crate) fn new(
        homes: &'homes register_homes::FunctionRegisterHomes,
    ) -> Result<Self, AllocatedCalleeSavedRequirementError> {
        let mut sorted = homes.assignments.iter().collect::<Vec<_>>();
        if sorted.len() > 1 {
            sorted.sort_unstable_by_key(|home| home.virtual_register);
            if let Some(repeated) = sorted
                .windows(2)
                .find(|pair| pair[0].virtual_register == pair[1].virtual_register)
            {
                return Err(AllocatedCalleeSavedRequirementError::DuplicateHome {
                    function: homes.machine,
                    virtual_register: repeated[0].virtual_register,
                });
            }
        }
        Ok(Self { sorted })
    }

    fn unique(
        &self,
        machine: semantic_vocabulary::MachineId,
        register: selected_instructions::VirtualRegisterId,
    ) -> Result<&'homes register_homes::VirtualRegisterHome, AllocatedCalleeSavedRequirementError>
    {
        // Most functions have dense virtual-register IDs `0..N`, so check the
        // direct slot first to avoid binary search on the common path.
        let dense_index = register.0 as usize;
        if let Some(home) = self.sorted.get(dense_index)
            && home.virtual_register == register
        {
            return Ok(home);
        }
        let start = self
            .sorted
            .partition_point(|home| home.virtual_register < register);
        match self.sorted.get(start) {
            Some(home) if home.virtual_register == register => Ok(home),
            _ => Err(AllocatedCalleeSavedRequirementError::MissingHome {
                function: machine,
                virtual_register: register,
            }),
        }
    }
}

/// Accumulates callee-saved modification witnesses keyed by `RegisterUnitId`
/// using a stack-resident O(1) dense lookup table for units `< RegisterMask::CAPACITY` and a
/// single sort at finalization instead of per-unit sorted-vector shifts.
pub(crate) struct ModifiedUnitWitnesses {
    dense_slots: [u16; RegisterMask::CAPACITY], // Maps `unit.0 < RegisterMask::CAPACITY` to its index in `units`; `u16::MAX` means not yet seen.
    units: Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)>, // Appended in first-seen order, sorted once by `RegisterUnitId` in `into_sorted_units`.
}

impl ModifiedUnitWitnesses {
    fn new() -> Self {
        Self {
            dense_slots: [u16::MAX; RegisterMask::CAPACITY],
            units: Vec::new(),
        }
    }

    fn push(&mut self, unit: RegisterUnitId, witness: CalleeSavedModificationWitness) {
        let raw = unit.0 as usize;
        if raw < self.dense_slots.len() {
            let slot = self.dense_slots[raw];
            if slot != u16::MAX {
                self.units[slot as usize].1.push(witness);
                return;
            }
            if let Ok(new_slot) = u16::try_from(self.units.len())
                && new_slot != u16::MAX
            {
                self.dense_slots[raw] = new_slot;
                self.units.push((unit, vec![witness]));
                return;
            }
        }
        if let Some((_, witnesses)) = self
            .units
            .iter_mut()
            .find(|(existing_unit, _)| *existing_unit == unit)
        {
            witnesses.push(witness);
        } else {
            self.units.push((unit, vec![witness]));
        }
    }

    fn into_sorted_units(mut self) -> Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)> {
        if self.units.len() > 1 && !self.units.is_sorted_by_key(|(unit, _)| *unit) {
            self.units.sort_unstable_by_key(|(unit, _)| *unit);
        }
        self.units
    }
}

pub struct FunctionWriteWalk {
    pub(crate) requirements: FunctionAllocatedCalleeSavedRequirements,
    pub(crate) function_count: u64,
    pub(crate) block_count: u64,
    pub(crate) instruction_count: u64,
    pub(crate) operand_count: u64,
    pub(crate) write_count: u64,
    pub(crate) witness_count: u64,
}

impl FunctionWriteWalk {
    pub fn requirements(&self) -> &FunctionAllocatedCalleeSavedRequirements {
        &self.requirements
    }
}

/// Incremental single-function callee-saved write walker driven by a fused
/// post-allocation sweep over `(block, instruction)` pairs, reusing a caller's
/// dense `home_of` lookup and precomputed `UnitBitSet`.
pub struct StreamedWriteWalk<'model> {
    physical: &'model ValidatedPhysicalRegisterModel,
    callee_saved: &'model UnitBitSet,
    machine: semantic_vocabulary::MachineId,
    hardware_entry: bool,
    units: ModifiedUnitWitnesses,
    block_count: u64,
    instruction_count: u64,
    operand_count: u64,
    write_count: u64,
    witness_count: u64,
}

impl<'model> StreamedWriteWalk<'model> {
    pub fn begin(
        physical: &'model ValidatedPhysicalRegisterModel,
        callee_saved: &'model UnitBitSet,
        machine: semantic_vocabulary::MachineId,
        hardware_entry: bool,
    ) -> Self {
        Self {
            physical,
            callee_saved,
            machine,
            hardware_entry,
            units: ModifiedUnitWitnesses::new(),
            block_count: 0,
            instruction_count: 0,
            operand_count: 0,
            write_count: 0,
            witness_count: 0,
        }
    }

    #[inline]
    pub fn begin_block(&mut self) -> Result<(), AllocatedCalleeSavedRequirementError> {
        if self.hardware_entry {
            return Ok(());
        }
        self.block_count = add(self.block_count, 1)?;
        Ok(())
    }

    #[inline]
    pub fn visit_instruction(
        &mut self,
        block: SelectedBlockId,
        instruction: &SelectedInstruction,
        home_of: &[Option<(
            register_model::RegisterClassId,
            register_model::RegisterViewId,
        )>],
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        if self.hardware_entry {
            return Ok(());
        }
        self.instruction_count = add(self.instruction_count, 1)?;
        let model = self.physical.model();
        for operand in &instruction.operands {
            self.operand_count = add(self.operand_count, 1)?;
            if !matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                continue;
            }
            let Some((home_class, home_view)) = home_of
                .get(operand.virtual_register.0 as usize)
                .copied()
                .flatten()
            else {
                return Err(AllocatedCalleeSavedRequirementError::MissingHome {
                    function: self.machine,
                    virtual_register: operand.virtual_register,
                });
            };
            let view = if home_class == operand.class
                && operand.fixed_view.is_none_or(|fixed| fixed == home_view)
            {
                model
                    .view(home_view)
                    .filter(|view| view.class == operand.class)
            } else {
                None
            }
            .ok_or(
                AllocatedCalleeSavedRequirementError::UnknownOrIncompatibleView {
                    function: self.machine,
                    virtual_register: operand.virtual_register,
                    view: home_view,
                },
            )?;
            let witness = CalleeSavedModificationWitness::OperandDefinition {
                block,
                instruction: instruction.id,
                operand: operand.operand,
                virtual_register: operand.virtual_register,
                home_view,
                write_semantics: view.write_semantics,
            };
            self.scan_units(&view.write_units, witness)?;
        }
        self.scan_units(
            &instruction.implicit_defs,
            CalleeSavedModificationWitness::ImplicitDefinition {
                block,
                instruction: instruction.id,
            },
        )?;
        self.scan_units(
            &instruction.clobbers,
            CalleeSavedModificationWitness::ImplicitClobber {
                block,
                instruction: instruction.id,
            },
        )
    }

    #[inline]
    fn scan_units(
        &mut self,
        writes: &[RegisterUnitId],
        witness: CalleeSavedModificationWitness,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        for &unit in writes {
            self.write_count = add(self.write_count, 1)?;
            if self.callee_saved.contains(unit) {
                self.witness_count = add(self.witness_count, 1)?;
                self.units.push(unit, witness);
            }
        }
        Ok(())
    }

    pub fn finish(self) -> FunctionWriteWalk {
        let sorted = self.units.into_sorted_units();
        FunctionWriteWalk {
            requirements: FunctionAllocatedCalleeSavedRequirements {
                machine: self.machine,
                modified_units: sorted
                    .into_iter()
                    .map(|(unit, witnesses)| AllocatedCalleeSavedUnitRequirement {
                        unit,
                        witnesses,
                    })
                    .collect(),
            },
            function_count: 1,
            block_count: self.block_count,
            instruction_count: self.instruction_count,
            operand_count: self.operand_count,
            write_count: self.write_count,
            witness_count: self.witness_count,
        }
    }
}

pub struct DirectTraversal<'model> {
    // Target model and callee-saved membership filter.
    pub(crate) physical: &'model ValidatedPhysicalRegisterModel,
    native_saved: &'model [RegisterUnitId],
    private_windows_x64: bool,
    callee_saved: UnitBitSet,

    // Accumulated outputs and checked work-accounting counters.
    pub(crate) functions: Vec<FunctionAllocatedCalleeSavedRequirements>,
    pub(crate) function_count: u64,
    pub(crate) block_count: u64,
    pub(crate) instruction_count: u64,
    pub(crate) operand_count: u64,
    pub(crate) write_count: u64,
    pub(crate) witness_count: u64,
}

impl<'model> DirectTraversal<'model> {
    pub fn new(
        physical: &'model ValidatedPhysicalRegisterModel,
        callee_saved: &'model [RegisterUnitId],
    ) -> Self {
        let mut traversal = Self {
            physical,
            native_saved: callee_saved,
            private_windows_x64: false,
            callee_saved: UnitBitSet::default(),
            functions: Vec::new(),
            function_count: 0,
            block_count: 0,
            instruction_count: 0,
            operand_count: 0,
            write_count: 0,
            witness_count: 0,
        };
        traversal.set_preserved_units(callee_saved);
        traversal
    }

    fn set_preserved_units(&mut self, callee_saved: &[RegisterUnitId]) {
        self.callee_saved = UnitBitSet::from_units(callee_saved);
    }

    #[inline]
    fn is_callee_saved(&self, unit: RegisterUnitId) -> bool {
        self.callee_saved.contains(unit)
    }

    pub fn into_functions(self) -> Vec<FunctionAllocatedCalleeSavedRequirements> {
        self.functions
    }

    pub fn reserve_functions(&mut self, additional: usize) {
        self.functions.reserve(additional);
    }

    pub fn physical(&self) -> &'model ValidatedPhysicalRegisterModel {
        self.physical
    }

    pub fn native_saved(&self) -> &'model [RegisterUnitId] {
        self.native_saved
    }

    /// Walk one function in isolation (for parallel per-function traversal) and
    /// return its requirements and exact work counters for deterministic merging.
    pub fn walk_function_isolated(
        physical: &'model ValidatedPhysicalRegisterModel,
        native_saved: &'model [RegisterUnitId],
        function: &selected_instructions::SelectedFunction,
        homes: &register_homes::FunctionRegisterHomes,
        hardware_entry: bool,
        private_windows_x64: bool,
    ) -> Result<FunctionWriteWalk, AllocatedCalleeSavedRequirementError> {
        let mut local = Self::new(physical, native_saved);
        if hardware_entry {
            local.walk_hardware_entry_function(function, homes)?;
        } else {
            local.walk_function(function, homes, private_windows_x64)?;
        }
        let requirements = local
            .functions
            .pop()
            .expect("single-function walk produces one requirement row");
        Ok(FunctionWriteWalk {
            requirements,
            function_count: local.function_count,
            block_count: local.block_count,
            instruction_count: local.instruction_count,
            operand_count: local.operand_count,
            write_count: local.write_count,
            witness_count: local.witness_count,
        })
    }

    /// Merge one isolated function walk in exact function order with checked
    /// work-accounting arithmetic.
    pub fn merge_walk(
        &mut self,
        walk: FunctionWriteWalk,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        self.function_count = add(self.function_count, walk.function_count)?;
        self.block_count = add(self.block_count, walk.block_count)?;
        self.instruction_count = add(self.instruction_count, walk.instruction_count)?;
        self.operand_count = add(self.operand_count, walk.operand_count)?;
        self.write_count = add(self.write_count, walk.write_count)?;
        self.witness_count = add(self.witness_count, walk.witness_count)?;
        self.functions.push(walk.requirements);
        Ok(())
    }

    fn finish(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        units: Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)>,
    ) {
        debug_assert!(units.is_sorted_by_key(|(unit, _)| *unit));
        self.functions
            .push(FunctionAllocatedCalleeSavedRequirements {
                machine,
                modified_units: units
                    .into_iter()
                    .map(|(unit, witnesses)| AllocatedCalleeSavedUnitRequirement {
                        unit,
                        witnesses,
                    })
                    .collect(),
            });
    }

    /// Exact-control hardware-entry `asm machine`s have no caller ABI and never
    /// execute an ordinary return, so they incur zero compiler-inserted callee-save
    /// preservation slots.
    pub fn walk_hardware_entry_function(
        &mut self,
        function: &selected_instructions::SelectedFunction,
        homes: &register_homes::FunctionRegisterHomes,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        if function.machine != homes.machine {
            return Err(AllocatedCalleeSavedRequirementError::HomeRosterMismatch);
        }
        let _ = HomeIndex::new(homes)?;
        self.function_count = add(self.function_count, 1)?;
        self.finish(function.machine, Vec::new());
        Ok(())
    }

    pub fn walk_function(
        &mut self,
        function: &selected_instructions::SelectedFunction,
        homes: &register_homes::FunctionRegisterHomes,
        private_windows_x64: bool,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        if private_windows_x64 != self.private_windows_x64 {
            let saved = if private_windows_x64 {
                register_environment::private_x64_saved_units(self.physical)
                    .ok_or(AllocatedCalleeSavedRequirementError::UnsupportedTargetConvention)?
            } else {
                self.native_saved
            };
            self.set_preserved_units(saved);
            self.private_windows_x64 = private_windows_x64;
        }
        if function.machine != homes.machine {
            return Err(AllocatedCalleeSavedRequirementError::HomeRosterMismatch);
        }
        let homes = HomeIndex::new(homes)?;
        self.function_count = add(self.function_count, 1)?;
        let mut units = ModifiedUnitWitnesses::new();
        for block in &function.blocks {
            self.block_count = add(self.block_count, 1)?;
            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                self.scan_instruction(function.machine, block.id, instruction, &homes, &mut units)?;
            }
        }
        self.finish(function.machine, units.into_sorted_units());
        Ok(())
    }

    fn scan_instruction(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        block: SelectedBlockId,
        instruction: &SelectedInstruction,
        homes: &HomeIndex<'_>,
        units: &mut ModifiedUnitWitnesses,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        self.instruction_count = add(self.instruction_count, 1)?;
        for operand in &instruction.operands {
            self.operand_count = add(self.operand_count, 1)?;
            if !matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                continue;
            }
            let home = homes.unique(machine, operand.virtual_register)?;
            let view = if home.class == operand.class
                && operand.fixed_view.is_none_or(|fixed| fixed == home.view)
            {
                self.physical
                    .model()
                    .view(home.view)
                    .filter(|view| view.class == operand.class)
            } else {
                None
            }
            .ok_or(
                AllocatedCalleeSavedRequirementError::UnknownOrIncompatibleView {
                    function: machine,
                    virtual_register: operand.virtual_register,
                    view: home.view,
                },
            )?;
            let witness = CalleeSavedModificationWitness::OperandDefinition {
                block,
                instruction: instruction.id,
                operand: operand.operand,
                virtual_register: operand.virtual_register,
                home_view: home.view,
                write_semantics: view.write_semantics,
            };
            self.scan_units(&view.write_units, witness, units)?;
        }
        self.scan_implicit(
            block,
            instruction.id,
            &instruction.implicit_defs,
            &instruction.clobbers,
            units,
        )
    }

    pub(crate) fn scan_implicit(
        &mut self,
        block: SelectedBlockId,
        instruction: selected_instructions::SelectedInstructionId,
        definitions: &[RegisterUnitId],
        clobbers: &[RegisterUnitId],
        units: &mut ModifiedUnitWitnesses,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        self.scan_units(
            definitions,
            CalleeSavedModificationWitness::ImplicitDefinition { block, instruction },
            units,
        )?;
        self.scan_units(
            clobbers,
            CalleeSavedModificationWitness::ImplicitClobber { block, instruction },
            units,
        )
    }

    pub(crate) fn scan_units(
        &mut self,
        writes: &[RegisterUnitId],
        witness: CalleeSavedModificationWitness,
        units: &mut ModifiedUnitWitnesses,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        for &unit in writes {
            self.write_count = add(self.write_count, 1)?;
            if self.is_callee_saved(unit) {
                self.witness_count = add(self.witness_count, 1)?;
                units.push(unit, witness);
            }
        }
        Ok(())
    }
}

pub(crate) fn add(value: u64, increment: u64) -> Result<u64, AllocatedCalleeSavedRequirementError> {
    value
        .checked_add(increment)
        .ok_or(AllocatedCalleeSavedRequirementError::WorkOverflow)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modified_unit_witnesses_indexes_dense_and_high_units_in_sorted_order() {
        let mut witnesses = ModifiedUnitWitnesses::new();
        let make_witness = |id: u32| CalleeSavedModificationWitness::ImplicitClobber {
            block: SelectedBlockId(0),
            instruction: selected_instructions::SelectedInstructionId(id),
        };
        witnesses.push(RegisterUnitId(200), make_witness(1));
        witnesses.push(RegisterUnitId(12), make_witness(2));
        witnesses.push(RegisterUnitId(4), make_witness(3));
        witnesses.push(RegisterUnitId(12), make_witness(4));
        witnesses.push(RegisterUnitId(200), make_witness(5));
        let sorted = witnesses.into_sorted_units();
        assert_eq!(sorted.len(), 3);
        assert_eq!(sorted[0].0, RegisterUnitId(4));
        assert_eq!(sorted[0].1.len(), 1);
        assert_eq!(sorted[1].0, RegisterUnitId(12));
        assert_eq!(sorted[1].1.len(), 2);
        assert_eq!(sorted[2].0, RegisterUnitId(200));
        assert_eq!(sorted[2].1.len(), 2);
    }
}

use register_model::{RegisterOperandAccess, RegisterUnitId, ValidatedPhysicalRegisterModel};
use selected_instructions::{SelectedBlockId, SelectedInstruction, terminator_instruction};

use super::{
    AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedUnitRequirement,
    CalleeSavedModificationWitness, FunctionAllocatedCalleeSavedRequirements,
};

pub(crate) struct HomeIndex<'homes> {
    sorted: Vec<&'homes register_homes::VirtualRegisterHome>,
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

pub struct DirectTraversal<'model> {
    pub(crate) physical: &'model ValidatedPhysicalRegisterModel,
    callee_saved_mask: u128,
    callee_saved_high: Vec<RegisterUnitId>,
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
        callee_saved: &[RegisterUnitId],
    ) -> Self {
        let mut callee_saved_mask = 0u128;
        let mut callee_saved_high = Vec::new();
        for &unit in callee_saved {
            if (unit.0 as usize) < 128 {
                callee_saved_mask |= 1u128 << unit.0;
            } else {
                callee_saved_high.push(unit);
            }
        }
        if callee_saved_high.len() > 1 {
            callee_saved_high.sort_unstable();
            callee_saved_high.dedup();
        }
        Self {
            physical,
            callee_saved_mask,
            callee_saved_high,
            functions: Vec::new(),
            function_count: 0,
            block_count: 0,
            instruction_count: 0,
            operand_count: 0,
            write_count: 0,
            witness_count: 0,
        }
    }

    #[inline]
    fn is_callee_saved(&self, unit: RegisterUnitId) -> bool {
        if (unit.0 as usize) < 128 {
            (self.callee_saved_mask & (1u128 << unit.0)) != 0
        } else {
            !self.callee_saved_high.is_empty()
                && self.callee_saved_high.binary_search(&unit).is_ok()
        }
    }

    pub fn into_functions(self) -> Vec<FunctionAllocatedCalleeSavedRequirements> {
        self.functions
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
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        if function.machine != homes.machine {
            return Err(AllocatedCalleeSavedRequirementError::HomeRosterMismatch);
        }
        let homes = HomeIndex::new(homes)?;
        self.function_count = add(self.function_count, 1)?;
        let mut units = Vec::new();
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
        self.finish(function.machine, units);
        Ok(())
    }

    fn scan_instruction(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        block: SelectedBlockId,
        instruction: &SelectedInstruction,
        homes: &HomeIndex<'_>,
        units: &mut Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)>,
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
        units: &mut Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)>,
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
        units: &mut Vec<(RegisterUnitId, Vec<CalleeSavedModificationWitness>)>,
    ) -> Result<(), AllocatedCalleeSavedRequirementError> {
        for &unit in writes {
            self.write_count = add(self.write_count, 1)?;
            if self.is_callee_saved(unit) {
                self.witness_count = add(self.witness_count, 1)?;
                if let Some((last_unit, witnesses)) = units.last_mut()
                    && *last_unit == unit
                {
                    witnesses.push(witness);
                } else if units.last().is_none_or(|(last_unit, _)| *last_unit < unit) {
                    units.push((unit, vec![witness]));
                } else {
                    match units.binary_search_by_key(&unit, |(existing_unit, _)| *existing_unit) {
                        Ok(unit_index) => units[unit_index].1.push(witness),
                        Err(insert_index) => units.insert(insert_index, (unit, vec![witness])),
                    }
                }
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

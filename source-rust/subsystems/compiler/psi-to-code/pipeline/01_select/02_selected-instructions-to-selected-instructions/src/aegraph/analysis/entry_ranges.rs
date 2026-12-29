// Gate proved parameter `ValueRange` facts on entry integer normalization and remap entry-parameter ranges across register compaction.

use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind as Kind, SelectedProgramContracts,
    SelectedValueRanges, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, MachineId, ScalarType};

#[derive(Clone, Copy)]
pub(crate) struct EntryRanges<'a> {
    pub(crate) checked: Option<&'a MachineValueRanges>, // `ValueId`-keyed proofs from Stage 02; survive register renumbering.
    selected: Option<&'a SelectedValueRanges>, // `VirtualRegisterId`-keyed ranges from Stage 05; invalidated on renumber.
    pub(super) normalize: bool, // True when sub-64-bit entry parameters carry unextended upper bits until an explicit extend.
}

impl<'a> EntryRanges<'a> {
    #[cfg(test)]
    pub(crate) fn for_machine(
        contracts: &'a SelectedProgramContracts,
        machine: MachineId,
    ) -> Option<Self> {
        Self::for_streamed_machine(contracts, machine, contracts.selected_value_ranges(machine))
    }

    pub(crate) fn for_streamed_machine(
        contracts: &'a SelectedProgramContracts,
        machine: MachineId,
        selected: Option<&'a SelectedValueRanges>,
    ) -> Option<Self> {
        let checked = contracts.proved_value_ranges().machine(machine);
        if checked.is_none() && selected.is_none() {
            return None;
        }
        Some(Self {
            checked,
            selected,
            normalize: contracts.requires_entry_integer_normalization(machine),
        })
    }

    pub(crate) fn selected(self) -> Option<&'a SelectedValueRanges> {
        self.selected
    }

    /// Snapshot only `EntryParameter` descriptors so callers never bump the
    /// `Arc` strong count of `function.contracts` (which would force CoW clones
    /// of the entire contract chunk on every mutation).
    pub(crate) fn snapshot_parameters(
        function: &SelectedFunction,
    ) -> (MachineId, Vec<VirtualRegister>) {
        let parameters = function
            .virtual_registers
            .iter()
            .filter(|register| {
                matches!(
                    register.origin,
                    VirtualRegisterOrigin::EntryParameter { .. }
                )
            })
            .cloned()
            .collect();
        (function.machine, parameters)
    }

    /// Compaction retains entry parameters in order, but may change their IDs.
    /// Keep only the same ABI word with the same typed source and definition.
    /// Graph construction independently excludes multiply defined registers.
    pub(crate) fn remap_parameters_from_snapshot(
        self,
        before_machine: MachineId,
        before_parameters: &[VirtualRegister],
        after: &SelectedFunction,
    ) -> Option<SelectedValueRanges> {
        let selected = self.selected?;
        if before_machine != after.machine || selected.register_ranges.is_empty() {
            return None;
        }
        let parameter = |register: &&VirtualRegister| {
            matches!(
                register.origin,
                VirtualRegisterOrigin::EntryParameter { .. }
            )
        };
        let mut retained = Vec::new();
        for (original, current) in before_parameters
            .iter()
            .zip(after.virtual_registers.iter().filter(parameter))
        {
            if let Some(range) = selected.register_range(original.id) {
                let mut expected = original.clone();
                expected.id = current.id;
                if expected == *current {
                    retained.push((current.id, range));
                }
            }
        }
        // Block-local refinements and results have no such identity guarantee.
        (!retained.is_empty()).then(|| SelectedValueRanges {
            register_ranges: retained.into(),
            block_offsets: std::sync::Arc::from([]),
            block_entries: std::sync::Arc::from([]),
        })
    }

    #[cfg(test)]
    pub(crate) fn remap_parameters(
        self,
        before: &selected_instructions::SelectedFunctionContracts,
        after: &SelectedFunction,
    ) -> Option<SelectedValueRanges> {
        let parameters: Vec<VirtualRegister> = before
            .virtual_registers
            .iter()
            .filter(|register| {
                matches!(
                    register.origin,
                    VirtualRegisterOrigin::EntryParameter { .. }
                )
            })
            .cloned()
            .collect();
        self.remap_parameters_from_snapshot(before.machine, &parameters, after)
    }

    pub(crate) fn with_remapped_parameters(
        self,
        selected: Option<&'a SelectedValueRanges>,
    ) -> Option<Self> {
        match selected {
            Some(_) => Some(Self { selected, ..self }),
            None => self.without_selected(),
        }
    }

    /// Drops `VirtualRegisterId`-keyed `SelectedValueRanges` after a structural
    /// rewrite or `renumber_function` invalidates Stage 05 register IDs, while
    /// keeping `ValueId`-keyed `MachineValueRanges`.
    pub(crate) fn without_selected(self) -> Option<Self> {
        self.checked.map(|checked| Self {
            checked: Some(checked),
            selected: None,
            normalize: self.normalize,
        })
    }

    #[cfg(test)]
    pub(crate) fn external(checked: &'a MachineValueRanges) -> Self {
        Self {
            checked: Some(checked),
            selected: None,
            normalize: true,
        }
    }

    #[cfg(test)]
    pub(crate) fn with_selected(selected: &'a SelectedValueRanges) -> Self {
        Self {
            checked: None,
            selected: Some(selected),
            normalize: false,
        }
    }

    #[cfg(test)]
    pub(super) fn direct(checked: &'a MachineValueRanges) -> Self {
        Self {
            checked: Some(checked),
            selected: None,
            normalize: false,
        }
    }

    pub(crate) fn incoming(self, register: &VirtualRegister) -> Option<ValueRange> {
        let checked = self.checked?;
        let VirtualRegisterOrigin::EntryParameter { source_value, .. } = register.origin else {
            return None;
        };
        let ScalarType::Integer(integer) = register.scalar_type else {
            return None;
        };
        let bits = integer.bits()?;
        if bits > 64 || (self.normalize && bits < 64) {
            return None;
        }
        checked.parameter(source_value)
    }

    /// A copy cannot normalize a raw register. Bind the proof to the exact
    /// conversion of that parameter before either consumer propagates it.
    pub(crate) fn normalized(
        self,
        function: &SelectedFunction,
        mut record: impl FnMut(VirtualRegisterId, VirtualRegisterId, ValueRange),
    ) {
        let Some(checked) = self.checked else {
            return;
        };
        if !self.normalize || checked.parameters.is_empty() {
            return;
        }
        let Some(entry) = function.block(function.entry_block) else {
            return;
        };
        for instruction in &entry.instructions {
            let [read, write] = &instruction.operands[..] else {
                continue;
            };
            let Some(source) = function.virtual_register(read.virtual_register) else {
                continue;
            };
            let VirtualRegisterOrigin::EntryParameter { source_value, .. } = source.origin else {
                continue;
            };
            let Some(destination) = function.virtual_register(write.virtual_register) else {
                continue;
            };
            if destination.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: instruction.id,
                    source_value,
                })
                || source.scalar_type != destination.scalar_type
                || source.class != destination.class
                || !read.access.reads()
                || read.access.writes()
                || !write.access.writes()
                || write.access.reads()
            {
                continue;
            }
            let ScalarType::Integer(integer) = source.scalar_type else {
                continue;
            };
            let matches_type = match (integer.sign(), integer.bits(), &instruction.kind) {
                (IntegerSign::Signed, Some(8), Kind::SignExtendI8)
                | (IntegerSign::Signed, Some(16), Kind::SignExtendI16)
                | (IntegerSign::Signed, Some(32), Kind::SignExtendI32)
                | (IntegerSign::Unsigned, Some(8), Kind::ZeroExtendU8)
                | (IntegerSign::Unsigned, Some(16), Kind::ZeroExtendU16)
                | (IntegerSign::Unsigned, Some(32), Kind::ZeroExtendU32) => true,
                (sign, Some(bits), Kind::ExtendIntegerWord(extension)) => {
                    extension.is_signed() == (sign == IntegerSign::Signed)
                        && u16::from(extension.bits()) == bits
                }
                _ => false,
            };
            if matches_type && let Some(range) = checked.parameter(source_value) {
                record(source.id, destination.id, range)
            }
        }
    }
}

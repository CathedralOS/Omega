//! A parameter proof describes a value. Use it on a machine word only
//! where instruction selection's entry convention has established that value.
use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind as Kind, SelectedProgramContracts, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, MachineId, ScalarType};

#[derive(Clone, Copy)]
pub(crate) struct EntryRanges<'a> {
    pub(crate) checked: &'a MachineValueRanges,
    normalize: bool,
}

impl<'a> EntryRanges<'a> {
    pub(crate) fn for_machine(
        contracts: &'a SelectedProgramContracts,
        machine: MachineId,
    ) -> Option<Self> {
        Some(Self {
            checked: contracts.proved_value_ranges().machine(machine)?,
            normalize: contracts.requires_entry_integer_normalization(machine),
        })
    }

    #[cfg(test)]
    pub(crate) fn external(checked: &'a MachineValueRanges) -> Self {
        Self {
            checked,
            normalize: true,
        }
    }

    #[cfg(test)]
    pub(super) fn direct(checked: &'a MachineValueRanges) -> Self {
        Self {
            checked,
            normalize: false,
        }
    }

    pub(crate) fn incoming(self, register: &VirtualRegister) -> Option<ValueRange> {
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
        self.checked.parameter(source_value)
    }

    /// A copy cannot normalize a raw register. Bind the proof to the exact
    /// conversion of that parameter before either consumer propagates it.
    pub(crate) fn normalized(
        self,
        function: &SelectedFunction,
        mut record: impl FnMut(VirtualRegisterId, VirtualRegisterId, ValueRange),
    ) {
        if !self.normalize || self.checked.parameters.is_empty() {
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
            if matches_type && let Some(range) = self.checked.parameter(source_value) {
                record(source.id, destination.id, range)
            }
        }
    }
}

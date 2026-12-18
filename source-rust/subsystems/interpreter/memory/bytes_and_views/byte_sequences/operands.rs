// Resolves `ByteSequenceOperand` whole and field references into length-checked `ByteSequenceView` snapshots.

use super::storage::ByteSequenceStorage;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte;
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::ByteSequenceView;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
use terminal_psi::control_flow::ByteSequenceOperand;
use terminal_psi::{StructuralAccess, StructuralTypeShape};

impl TerminalExecution<'_> {
    pub(crate) fn fixed_byte_array_observation(
        &self,
        source: &terminal_psi::StructuralArgument,
    ) -> Result<Option<ByteSequenceView>, TerminalInterpretError> {
        let root = self.live_structural_type(source.place)?;
        let types = self.structural_types();
        let selected = terminal_semantics::runtime_structural_path_tip(types, root, &source.path)
            .ok_or(malformed())?;
        if !matches!(selected.shape, StructuralTypeShape::FixedArray { .. })
            || terminal_semantics::fixed_byte_extent(types, selected.id).is_none()
        {
            return Ok(None);
        }
        self.validate_descriptor_borrow(source, StructuralAccess::SharedBorrow)?;
        let snapshot = self.scalar_array_snapshot(source, selected.id)?;
        let observed = snapshot.elements();
        let values = observed.iter().map(scalar_byte);
        let bytes =
            ByteSequenceStorage::from_values(snapshot.len(), values, self.account.as_ref())?;
        Ok(Some(ByteSequenceView::new(bytes)))
    }

    /// Read the exact bytes a shared structural argument presents.
    pub(crate) fn observed_byte_sequence(
        &self,
        source: &terminal_psi::StructuralArgument,
    ) -> Result<ByteSequenceView, TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        if let Some(bytes) = self.fixed_byte_array_observation(source)? {
            return Ok(bytes);
        }
        let (selected, binding) = self.readable_byte_descriptor(source)?;
        self.byte_descriptor_length(&binding, &selected)?;
        self.reborrow_byte_sequence_binding(&binding, &selected, StructuralAccess::SharedBorrow)?
            .snapshot(self)
    }

    pub(crate) fn byte_sequence_operand_view(
        &self,
        operand: &ByteSequenceOperand,
    ) -> Result<ByteSequenceView, TerminalInterpretError> {
        let bytes = match operand {
            ByteSequenceOperand::Whole { source, .. } => self.observed_byte_sequence(source)?,
            ByteSequenceOperand::Field { source, field, .. } => {
                let (key, capacity) =
                    self.readable_byte_field(source.place, &source.path, *field)?;
                let bytes = self.byte_field_snapshot(&key)?;
                if capacity.is_some_and(|capacity| bytes.len() as u128 > u128::from(capacity)) {
                    return Err(malformed());
                }
                bytes
            }
        };
        let expected = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
        if !matches!(self.values.get(&operand.length()), Some(TerminalScalarValue::Integer {
    scalar_type, value: IntegerValue::Unsigned(length),
}) if *scalar_type == expected && *length == bytes.len() as u128)
        {
            return Err(malformed());
        }
        Ok(bytes)
    }
}

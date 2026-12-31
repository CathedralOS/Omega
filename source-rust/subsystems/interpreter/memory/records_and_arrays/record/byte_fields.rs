// Validates and stages byte-sequence record field operands (shared views,
// bounded owned buffers, and borrowed descriptors) during record construction.

use super::storage::ConstructorValue;
use crate::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralAffineDiscard, StructuralArgument,
    StructuralFieldDeclaration, StructuralTypeShape,
};
use terminal_semantics::inline_carrier_declaration;

impl TerminalExecution<'_> {
    pub(crate) fn prepare_constructor_byte_field(
        &self,
        declaration: &StructuralFieldDeclaration,
        argument: &StructuralArgument,
        child: &ConstructorValue<'_>,
        frontier: &mut SortedIdSet<StructuralAffineDiscard>,
        consumed: &mut Vec<StructuralArgument>,
    ) -> Result<Option<ByteSequenceBinding>, TerminalInterpretError> {
        let Some(carrier) = declaration.field_type.byte_sequence_carrier() else {
            return Ok(None);
        };
        let ConstructorValue::Access(child) = child else {
            return Err(malformed());
        };
        let binding = self.byte_sequence_values.require(&argument.place)?;
        if argument.access != StructuralAccess::Owned || !argument.path.is_empty() {
            return Err(malformed());
        }
        if carrier.is_shared_readable_view() {
            if !self
                .structural_types()
                .get(&child.structural_type)
                .is_some_and(|row| row.shape.is_shared_readable_byte_view())
            {
                return Err(malformed());
            }
            let bytes = binding.snapshot(self)?;
            if !terminal_semantics::byte_literal_qualifications_hold_in(
                self.program.catalogs.types.structural_domains.iter(),
                child.structural_type,
                &child.qualifications,
                bytes.bytes(),
            ) || !declaration
                .field_type
                .byte_predicates()
                .holds_for(bytes.bytes())
            {
                return Err(malformed());
            }
            self.stage_constructor_operand(argument, frontier, consumed)?;
        } else if let ByteSequenceCarrier::BoundedOwned { capacity } = carrier {
            let bytes = binding.immutable()?;
            if !child.path.is_empty()
                || u64::try_from(bytes.len()).map_or(true, |length| length > capacity)
                || !self
                    .structural_types()
                    .get(&child.structural_type)
                    .is_some_and(|row| row.shape == StructuralTypeShape::ByteSequence(carrier))
                || self.live_affine_discard_at(argument.place).is_some()
            {
                return Err(malformed());
            }
            let predicates = terminal_semantics::byte_qualification_predicates_in(
                self.program.catalogs.types.structural_domains.iter(),
                child.structural_type,
                &child.qualifications,
            )
            .ok_or(malformed())?;
            if !predicates.implies(declaration.field_type.byte_predicates()) {
                return Err(malformed());
            }
        } else if carrier.is_borrowed() {
            let declaration_type = self.structural_types();
            let actual = declaration_type
                .get(&child.structural_type)
                .ok_or(malformed())?;
            let expected = inline_carrier_declaration(declaration_type.values(), declaration)
                .ok_or_else(|| {
                    malformed().in_argument_preparation("byte field has no stored descriptor type")
                })?;
            let (machine, body) = self
                .program
                .verified_machine_with_body(self.current_machine)?;
            let (declared_type, multiplicity) = body
                .structural_parameter(machine, argument.place)
                .map(|parameter| (parameter.structural_type, parameter.multiplicity))
                .or_else(|| {
                    let (operation, structural_type) =
                        body.producing_operation(machine, argument.place)?;
                    let result = operation.result.structural()?;
                    (result.place == argument.place && result.structural_type == structural_type)
                        .then_some((structural_type, result.multiplicity))
                })
                .ok_or_else(|| {
                    malformed().in_argument_preparation("byte operand has no declared custody")
                })?;
            if declared_type != actual.id
                || !terminal_semantics::descriptor_value_transfer_matches(
                    declaration_type.values(),
                    actual.id,
                    expected.id,
                    multiplicity,
                )
            {
                return Err(malformed().in_argument_preparation(
                    "byte field operand changes its descriptor or access",
                ));
            }
            if matches!(
                binding,
                ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_)
            ) || !child.projected_qualifications.is_empty()
                || !terminal_semantics::byte_qualification_predicates_in(
                    self.program.catalogs.types.structural_domains.iter(),
                    child.structural_type,
                    &child.qualifications,
                )
                .ok_or(malformed())?
                .implies(declaration.field_type.byte_predicates())
            {
                return Err(malformed());
            }
            binding.validate_mutable_referent(self, child)?;
            let length = self.byte_descriptor_length(binding, child)?;
            if matches!(carrier, ByteSequenceCarrier::BoundedView { capacity, .. } if length != capacity)
                || !self.stage_constructor_operand(argument, frontier, consumed)?
            {
                return Err(malformed());
            }
        } else {
            return Err(malformed());
        }
        Ok(Some(binding.clone()))
    }
}

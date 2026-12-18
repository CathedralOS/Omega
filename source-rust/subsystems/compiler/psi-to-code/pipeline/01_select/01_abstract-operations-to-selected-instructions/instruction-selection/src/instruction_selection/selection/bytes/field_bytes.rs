// Resolves projected byte-sequence fields on readable structural roots to their
// byte offset, descriptor flag, and indirect pointer slots.

use super::super::established_view_input::{element_view_type, view_access};

pub(crate) struct FieldBytes {
    offset: u32, // Byte offset to either the descriptor or the inline byte payload.
    pub(crate) is_descriptor: bool, // True for a `(pointer, length)` view descriptor; false for inline owned storage.
    pub(crate) pointer_slots: Vec<
        crate::instruction_selection::structural_inputs::structural_reference_input::PointerSlot,
    >, // Intermediate reference hops traversed before reaching `offset`.
}

impl FieldBytes {
    pub(crate) fn resolve(
        function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
        source: &terminal_psi::StructuralArgument,
        field: semantic_vocabulary::StructuralFieldId,
        indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    ) -> Option<Self> {
        let structural_type = root_type(function, source)?;
        function.structural.as_ref()?;
        if source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
            return None;
        }
        let geometry =
            crate::instruction_selection::structural_inputs::structural_reference_input::projected_byte_field(
                structural_type,
                &source.path,
                field,
                function.geometry(),
            )?;
        if !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        ) {
            return None;
        }
        let offset = if let Some(offset) = geometry.descriptor_offset {
            offset
        } else {
            geometry.capacity?;
            // Inline bounded-owned byte storage places its payload bytes
            // immediately after the 8-byte length word.
            geometry.length_offset.checked_add(8)?
        };
        Some(Self {
            offset,
            is_descriptor: geometry.descriptor_offset.is_some(),
            pointer_slots: geometry.pointer_slots,
        })
    }

    pub(crate) const fn offset(&self) -> u32 {
        self.offset
    }
}

pub(crate) fn root_type(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    source: &terminal_psi::StructuralArgument,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};
    if let Some(parameter) =
        super::super::primitive_local_input::read_parameter(function, source.place)
    {
        if !access_covers(parameter.access, source.access)
            || parameter.multiplicity == StructuralMultiplicity::Linear
        {
            return None;
        }
        return Some(parameter.structural_type);
    }
    if let Some(structural_type) = element_view_type(function, source.place) {
        return access_covers(view_access(function, source.place)?, source.access)
            .then_some(structural_type);
    }
    let (_, result) = super::super::aggregate_result_input::home(function, source.place)?;
    (access_covers(StructuralAccess::Owned, source.access)
        && result.multiplicity != StructuralMultiplicity::Linear
        && result.claims.is_empty())
    .then_some(result.structural_type)
}

use terminal_psi::structural_access_covers as access_covers;

#[cfg(test)]
mod tests;

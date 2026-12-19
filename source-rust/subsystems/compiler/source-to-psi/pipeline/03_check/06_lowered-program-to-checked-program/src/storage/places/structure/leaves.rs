// Walks the observable storage leaves beneath a `Lineage` for initialization and open-window checks, skipping erased fields and short-circuiting established inline aggregates.

use super::super::*;

/// Per-walk memoization of `inline_array_element` backed by two inline `u64`
/// bitmasks (zero heap allocation for `<= 64` structural types, transparent
/// growable spill for `> 64`).
struct InlineTypeState {
    visited: InlineBitset, // Set on entry so cyclic inline types immediately observe `inline == 0` and terminate.
    inline: InlineBitset,  // Set only after every relevant field of the type proves inline.
}

impl InlineTypeState {
    const fn new() -> Self {
        Self {
            visited: InlineBitset::new(),
            inline: InlineBitset::new(),
        }
    }
}

impl Storage<'_> {
    /// Does any leaf under this place match? A whole-array proof can cover an
    /// array without visiting its elements. Keep one path while walking; even
    /// after a match or a query error, finish checking that the shape is valid.
    pub(in crate::storage::places) fn any_leaf<S>(
        &self,
        place: &Lineage,
        concerns: Construct,
        state: &mut S,
        mut established_array: impl FnMut(&mut S, &Lineage) -> bool,
        mut matches: impl FnMut(&mut S, &Lineage) -> Checked<bool>,
    ) -> Checked<bool> {
        let mut found = Ok(false);
        let mut visit = |state: &mut S, leaf: &Lineage| {
            if matches!(found, Ok(false)) {
                found = matches(state, leaf);
            }
        };
        let mut at = place.clone();
        let mut known = InlineTypeState::new();
        match self.shape(place, concerns)? {
            Shape::Atomic(_) | Shape::Scalar(_) | Shape::View => visit(state, &at),
            Shape::ArrayWindow {
                element,
                start,
                end,
            } => {
                at.segments.pop();
                self.array_leaves(
                    element,
                    start..end,
                    &mut at,
                    concerns,
                    state,
                    &mut known,
                    &mut established_array,
                    &mut visit,
                )?;
            }
            Shape::Typed(structural_type) => self.leaves_of(
                structural_type,
                &mut at,
                concerns,
                state,
                &mut known,
                &mut established_array,
                &mut visit,
            )?,
            Shape::Payload(case) => self.field_leaves(
                &case.fields,
                &mut at,
                concerns,
                state,
                &mut known,
                &mut established_array,
                &mut visit,
            )?,
        }
        found
    }

    fn field_leaves<S>(
        &self,
        fields: &[StructuralFieldDeclaration],
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut InlineTypeState,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage),
    ) -> Checked<()> {
        for field in fields {
            // An erased field has no storage, so no leaf: it "contributes
            // no runtime field, address, read, or cleanup" (contracts.md).
            if field.relevance.is_erased() {
                continue;
            }
            at.segments.push(Segment::Field(field.id));
            match &field.field_type {
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::Scalar(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_) => visit(state, at),
                StructuralFieldType::Structural(nested) => {
                    self.leaves_of(
                        *nested,
                        at,
                        concerns,
                        state,
                        known,
                        established_array,
                        visit,
                    )?;
                }
                stored if is_stored_view(stored) => visit(state, at),
                StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. } => {
                    return Err(self.foreign(
                        concerns,
                        "a stored byte sequence field must be a shared borrowed view",
                    ));
                }
                StructuralFieldType::Erased { .. } => {
                    return Err(self.foreign(
                        concerns,
                        "a relevant field cannot have an erased field type",
                    ));
                }
            }
            at.segments.pop();
        }
        Ok(())
    }

    /// Whether every leaf of an element shares the array's storage. A
    /// reference, view or independently managed value keeps its own checks.
    /// Permission to retire descriptors does not mean a value contains one.
    /// The field types determine that.
    fn inline_array_element(
        &self,
        element: StructuralTypeId,
        concerns: Construct,
        known: &mut InlineTypeState,
    ) -> Checked<bool> {
        let declaration = self.declaration(element, concerns)?;
        if declaration.owns_linear_claim
            || declaration.nominal_cleanup.is_some()
            || declaration.quotient_carrier.is_some()
        {
            return Ok(false);
        }
        if matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_))
            || is_shared_view(&declaration.shape)
        {
            return Ok(true);
        }
        let slot = index(element.get());
        if !known.visited.insert(slot) {
            return Ok(known.inline.contains(slot));
        }
        // An inline cycle cannot supply a finite element (inline bit stays 0).
        // Shared subtypes reuse the completed answer when another field names them.
        let inline = match &declaration.shape {
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Packed,
                ..
            }
            | terminal_psi::sum_or_mixed_shape_pattern!() => {
                for field in declaration.shape.fields() {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    match &field.field_type {
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_) => {}
                        stored if is_stored_view(stored) => {}
                        StructuralFieldType::Structural(nested)
                            if self.inline_array_element(*nested, concerns, known)? => {}
                        StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Structural(_)
                        | StructuralFieldType::Erased { .. } => return Ok(false),
                    }
                }
                true
            }
            StructuralTypeShape::FixedArray {
                element: nested,
                length: terminal_psi::ArrayExtent::Literal(_),
            } => self.inline_array_element(*nested, concerns, known)?,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        };
        if inline {
            known.inline.insert(slot);
        }
        Ok(inline)
    }

    fn array_leaves<S>(
        &self,
        element: StructuralTypeId,
        range: std::ops::Range<u64>,
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut InlineTypeState,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage),
    ) -> Checked<()> {
        // A whole supply covers every inline field and tag in the selected elements.
        if range.end - range.start > 1
            && self.inline_array_element(element, concerns, known)?
            && established_array(state, at)
        {
            return Ok(());
        }
        for index in range {
            at.segments.push(Segment::FixedIndex(index));
            self.leaves_of(
                element,
                at,
                concerns,
                state,
                known,
                established_array,
                visit,
            )?;
            at.segments.pop();
        }
        Ok(())
    }

    fn leaves_of<S>(
        &self,
        structural_type: StructuralTypeId,
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut InlineTypeState,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage),
    ) -> Checked<()> {
        match &self.declaration(structural_type, concerns)?.shape {
            // References and opaque values each occupy one established
            // place. Neither grants owned access to hidden backing storage.
            StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::Reference { .. } => {
                visit(state, at);
            }
            // Availability concerns the descriptor or bounded byte buffer, not
            // ownership of hidden backing. An exclusive descriptor is readable
            // too; copying it still requires the separate unrestricted-copy
            // judgment.
            StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. } => {
                visit(state, at);
            }
            // A symbolic array can be established whole without enumerating
            // N elements. Every selected read still owes its own index bound.
            StructuralTypeShape::FixedArray {
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                ..
            } => {
                visit(state, at);
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                self.array_leaves(
                    *element,
                    0..*length,
                    at,
                    concerns,
                    state,
                    known,
                    established_array,
                    visit,
                )?;
            }
            StructuralTypeShape::Record { fields, .. } => {
                if self.inline_array_element(structural_type, concerns, known)?
                    && established_array(state, at)
                {
                    return Ok(());
                }
                self.field_leaves(fields, at, concerns, state, known, established_array, visit)?;
            }
            // A sum is established when something was stored into it whole,
            // whatever its case: the sum's own place stands for its
            // discriminator, and the payload leaves of every case lie under
            // it. A sum with no payload has only that one leaf.
            shape @ terminal_psi::sum_or_mixed_shape_pattern!(cases) => {
                if self.inline_array_element(structural_type, concerns, known)?
                    && established_array(state, at)
                {
                    return Ok(());
                }
                visit(state, at);
                if let Some(fields) = shape.direct_fields() {
                    self.field_leaves(
                        fields,
                        at,
                        concerns,
                        state,
                        known,
                        established_array,
                        visit,
                    )?;
                }
                for case in cases {
                    at.segments.push(Segment::Case(case.id));
                    self.field_leaves(
                        &case.fields,
                        at,
                        concerns,
                        state,
                        known,
                        established_array,
                        visit,
                    )?;
                    at.segments.pop();
                }
            }
        }
        Ok(())
    }
}

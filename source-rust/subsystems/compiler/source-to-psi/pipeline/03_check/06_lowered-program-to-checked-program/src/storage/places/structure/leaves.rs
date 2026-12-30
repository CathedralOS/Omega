// Walks the observable storage leaves beneath a `Lineage` for initialization and open-window checks, skipping erased fields and short-circuiting established inline aggregates.

use super::super::*;

/// Keep the first match or query error while validating the remaining
/// shape. Memoize inline storage by type, never availability by type.
struct LeafSearch {
    found: Checked<bool>,
    visited: InlineBitset, // Set on entry so cyclic inline types immediately observe `inline == 0` and terminate.
    inline: InlineBitset,  // Set only after every relevant field of the type proves inline.
    aggregate_visited: InlineBitset, // Set on entry so cyclic aggregates immediately observe `aggregate_valid == 0`.
    aggregate_valid: InlineBitset, // Set only after every relevant field proves structurally valid for whole-place checks.
}

impl LeafSearch {
    const fn new() -> Self {
        Self {
            found: Ok(false),
            visited: InlineBitset::new(),
            inline: InlineBitset::new(),
            aggregate_visited: InlineBitset::new(),
            aggregate_valid: InlineBitset::new(),
        }
    }

    fn finished(&self) -> bool {
        !matches!(self.found, Ok(false))
    }

    fn visit<S>(
        &mut self,
        state: &mut S,
        leaf: &Lineage,
        matches: &mut impl FnMut(&mut S, &Lineage) -> Checked<bool>,
    ) {
        if !self.finished() {
            self.found = matches(state, leaf);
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
        mut visit: impl FnMut(&mut S, &Lineage) -> Checked<bool>,
    ) -> Checked<bool> {
        let mut at = place.clone();
        let mut known = LeafSearch::new();
        match self.shape(place, concerns)? {
            Shape::Atomic(_) | Shape::Scalar(_) | Shape::View => {
                known.visit(state, &at, &mut visit)
            }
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
            Shape::Payload((_, case)) => self.field_leaves(
                &case.fields,
                &mut at,
                concerns,
                state,
                &mut known,
                &mut established_array,
                &mut visit,
            )?,
        }
        known.found
    }

    fn field_leaves<S>(
        &self,
        fields: &[StructuralFieldDeclaration],
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut LeafSearch,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage) -> Checked<bool>,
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
                | StructuralFieldType::IeeeFloat(_) => known.visit(state, at, visit),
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
                stored if is_stored_view(stored) => known.visit(state, at, visit),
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
        known: &mut LeafSearch,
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

    /// Whether every relevant field of `structural_type` has a valid leaf shape
    /// (no relevant byte-sequence or erased field types, no inline cycles, and no
    /// access-view records), allowing a whole-storage initialization proof to
    /// cover the entire packed record or sum without unrolling every leaf.
    fn whole_aggregate_valid(
        &self,
        structural_type: StructuralTypeId,
        concerns: Construct,
        known: &mut LeafSearch,
    ) -> Checked<bool> {
        let declaration = self.declaration(structural_type, concerns)?;
        match &declaration.shape {
            StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray {
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                ..
            } => return Ok(true),
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Packed,
                ..
            }
            | StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(_),
                ..
            }
            | terminal_psi::sum_or_mixed_shape_pattern!() => {}
            StructuralTypeShape::Record { .. } => return Ok(false),
        }
        let slot = index(structural_type.get());
        if !known.aggregate_visited.insert(slot) {
            return Ok(known.aggregate_valid.contains(slot));
        }
        let valid = match &declaration.shape {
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
                            if self.whole_aggregate_valid(*nested, concerns, known)? => {}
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
            } => self.whole_aggregate_valid(*nested, concerns, known)?,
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
        if valid {
            known.aggregate_valid.insert(slot);
        }
        Ok(valid)
    }

    fn array_leaves<S>(
        &self,
        element: StructuralTypeId,
        range: std::ops::Range<u64>,
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut LeafSearch,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage) -> Checked<bool>,
    ) -> Checked<()> {
        let length = range.end - range.start;
        let inline = length > 1 && self.inline_array_element(element, concerns, known)?;
        if inline && (known.finished() || established_array(state, at)) {
            return Ok(());
        }

        // One vacancy defeats a whole-array proof. Try smaller contiguous
        // regions with the same reaching-write rules. Halve a failed probe
        // and grow again past the affected cells. Check runs shorter than
        // eight elements directly to bound failed probes on dense writes.
        // Pop the range before projecting any individual field.
        let mut start = range.start;
        let mut width = if inline { length / 2 } else { length };
        while start < range.end {
            let end = start + width.min(range.end - start);
            if inline && end - start >= 8 {
                at.segments.push(Segment::FixedRange { start, end });
                let established = established_array(state, at);
                at.segments.pop();
                if !established {
                    width = (end - start) / 2;
                    continue;
                }
            } else {
                for index in start..end {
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
                    // Every index has the same shape. Checking the rest of
                    // this element validates even fields after a match.
                    if known.finished() {
                        return Ok(());
                    }
                }
            }
            start = end;
            width = width.saturating_mul(2);
        }
        Ok(())
    }

    fn leaves_of<S>(
        &self,
        structural_type: StructuralTypeId,
        at: &mut Lineage,
        concerns: Construct,
        state: &mut S,
        known: &mut LeafSearch,
        established_array: &mut impl FnMut(&mut S, &Lineage) -> bool,
        visit: &mut impl FnMut(&mut S, &Lineage) -> Checked<bool>,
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
                known.visit(state, at, visit);
            }
            // Availability concerns the descriptor or bounded byte buffer, not
            // ownership of hidden backing. An exclusive descriptor is readable
            // too; copying it still requires the separate unrestricted-copy
            // judgment.
            StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. } => {
                known.visit(state, at, visit);
            }
            // A symbolic array can be established whole without enumerating
            // N elements. Every selected read still owes its own index bound.
            StructuralTypeShape::FixedArray {
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                ..
            } => {
                known.visit(state, at, visit);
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
                if self.whole_aggregate_valid(structural_type, concerns, known)?
                    && (known.finished() || established_array(state, at))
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
                if self.whole_aggregate_valid(structural_type, concerns, known)?
                    && (known.finished() || established_array(state, at))
                {
                    return Ok(());
                }
                known.visit(state, at, visit);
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

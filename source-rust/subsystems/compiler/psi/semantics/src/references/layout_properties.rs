// Precomputes dense per-module `TYF_NO_PADDING`, `TYF_ALL_BITS_VALID`, and `TYF_HAS_BORROWED_STORAGE` bitmasks in one DFS pass with cyclic borrowed-storage fixpoint propagation.

use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use layout_plans::{
    LayoutPropertyFlags, LayoutSummary, StorageGeometry, TYF_ALL_BITS_VALID,
    TYF_HAS_BORROWED_STORAGE, TYF_NO_PADDING,
};
use semantic_vocabulary::{
    AuthoredFieldStorage, ClosedIntegerType, IeeeFloatFormat, ScalarQualificationSetId, ScalarType,
    StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape, TerminalModule,
};

/// Internal bit stored in the raw slot word when `all_bits_valid` encountered
/// an unresolved child `StructuralTypeId`, preserving exact `Err` parity with
/// `all_bit_patterns_are_valid`.
const INTERNAL_MISSING_DECLARATION: u32 = 1 << 31;

/// Dense per-module table of Pass-1 precomputed [`LayoutPropertyFlags`] keyed
/// by declaration slot in `module.types.structural_types`.
#[derive(Debug, Clone)]
pub struct StructuralLayoutProperties {
    /// Raw slot words parallel to `module.types.structural_types`:
    /// lower bits hold [`LayoutPropertyFlags`], bit 31 tracks missing-child
    /// declaration errors during validity computation.
    entries: std::sync::Arc<[u32]>,
}

impl StructuralLayoutProperties {
    /// Precomputes `TYF_NO_PADDING`, `TYF_ALL_BITS_VALID`, and
    /// `TYF_HAS_BORROWED_STORAGE` for every declaration in `module` in one pass.
    pub fn precompute(module: &TerminalModule, types: &StructuralTypeIndex<'_>) -> Self {
        let declarations = types.types();
        let count = declarations.len();
        if count == 0 {
            return Self {
                entries: std::sync::Arc::from([]),
            };
        }

        let mut qualified_fields: Vec<StructuralFieldId> = module
            .types
            .scalar_qualifications
            .fields
            .iter()
            .filter(|row| row.value_type.qualifications != ScalarQualificationSetId::ZERO)
            .map(|row| row.field)
            .collect();
        if qualified_fields.len() > 1 {
            qualified_fields.sort_unstable();
            qualified_fields.dedup();
        }

        let mut qualified_primitives: Vec<StructuralTypeId> = module
            .types
            .scalar_qualifications
            .primitives
            .iter()
            .filter(|row| row.value_type.qualifications != ScalarQualificationSetId::ZERO)
            .map(|row| row.structural_type)
            .collect();
        if qualified_primitives.len() > 1 {
            qualified_primitives.sort_unstable();
            qualified_primitives.dedup();
        }

        let mut builder = PrecomputeState {
            types,
            declarations,
            qualified_fields: &qualified_fields,
            qualified_primitives: &qualified_primitives,
            visit_state: vec![0u8; count],
            entries: vec![0u32; count],
            geometries: vec![None; count],
            saw_borrowed_cycle: false,
        };

        for slot in 0..count {
            if builder.visit_state[slot] == 0 {
                builder.compute_slot(slot);
            }
        }

        // If any cycle was encountered while computing `has_borrowed_storage`,
        // propagate the monotone OR bit to a fixed point so every member of a
        // cyclic component that reaches borrowed storage gets the bit set.
        if builder.saw_borrowed_cycle {
            builder.propagate_borrowed_cycles();
        }

        Self {
            entries: std::sync::Arc::from(builder.entries),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the precomputed [`LayoutPropertyFlags`] for `id` in O(1).
    /// Unknown declarations fail closed to [`LayoutPropertyFlags::EMPTY`].
    #[inline]
    pub fn flags(
        &self,
        types: &StructuralTypeIndex<'_>,
        id: StructuralTypeId,
    ) -> LayoutPropertyFlags {
        let Some(slot) = types.position(id) else {
            return LayoutPropertyFlags::EMPTY;
        };
        LayoutPropertyFlags::from_bits(self.entries[slot])
    }

    /// O(1) check for `TYF_NO_PADDING`. Unknown declarations fail closed to `false`.
    #[inline]
    pub fn has_no_padding(&self, types: &StructuralTypeIndex<'_>, id: StructuralTypeId) -> bool {
        self.flags(types, id).has_no_padding()
    }

    /// O(1) check for `TYF_HAS_BORROWED_STORAGE`.
    #[inline]
    pub fn has_borrowed_storage(
        &self,
        types: &StructuralTypeIndex<'_>,
        id: StructuralTypeId,
    ) -> bool {
        self.flags(types, id).has_borrowed_storage()
    }

    /// O(1) check for `TYF_ALL_BITS_VALID` with exact error parity for missing
    /// declarations (`Err("representation validity lost its declaration")`).
    #[inline]
    pub fn all_bits_valid(
        &self,
        types: &StructuralTypeIndex<'_>,
        id: StructuralTypeId,
    ) -> Result<bool, &'static str> {
        let Some(slot) = types.position(id) else {
            return Err("representation validity lost its declaration");
        };
        let raw = self.entries[slot];
        if (raw & INTERNAL_MISSING_DECLARATION) != 0 {
            return Err("representation validity lost its declaration");
        }
        Ok((raw & TYF_ALL_BITS_VALID) != 0)
    }
}

struct PrecomputeState<'a> {
    types: &'a StructuralTypeIndex<'a>,
    declarations: &'a [StructuralTypeDeclaration],
    qualified_fields: &'a [StructuralFieldId], // Sorted, deduplicated fields with non-zero scalar qualifications.
    qualified_primitives: &'a [StructuralTypeId], // Sorted, deduplicated primitive scalar types with non-zero scalar qualifications.
    /// 0 = unvisited, 1 = visiting (on active DFS stack), 2 = finished.
    visit_state: Vec<u8>,
    entries: Vec<u32>, // Parallel to `declarations`; low bits hold `LayoutPropertyFlags`, bit 31 holds `INTERNAL_MISSING_DECLARATION`.
    geometries: Vec<Option<StorageGeometry>>, // Closed target-independent geometry per slot, or `None` when uncertain/target-dependent.
    saw_borrowed_cycle: bool, // Set on a DFS back-edge during borrowed-storage checks, triggering `propagate_borrowed_cycles`.
}

impl<'a> PrecomputeState<'a> {
    fn is_field_qualified(&self, field_id: StructuralFieldId) -> bool {
        !self.qualified_fields.is_empty() && self.qualified_fields.binary_search(&field_id).is_ok()
    }

    fn is_primitive_qualified(&self, type_id: StructuralTypeId) -> bool {
        !self.qualified_primitives.is_empty()
            && self.qualified_primitives.binary_search(&type_id).is_ok()
    }

    fn compute_slot(&mut self, slot: usize) {
        self.visit_state[slot] = 1;
        let declaration = &self.declarations[slot];

        let has_borrowed = self.compute_borrowed_storage(declaration);
        let all_bits_result = self.compute_all_bits_valid(declaration);
        let (no_padding, geometry) = self.compute_no_padding_and_geometry(declaration);

        let mut raw = 0u32;
        if no_padding {
            raw |= TYF_NO_PADDING;
        }
        match all_bits_result {
            Ok(true) => raw |= TYF_ALL_BITS_VALID,
            Ok(false) => {}
            Err(()) => raw |= INTERNAL_MISSING_DECLARATION,
        }
        if has_borrowed {
            raw |= TYF_HAS_BORROWED_STORAGE;
        }

        self.entries[slot] = raw;
        self.geometries[slot] = geometry;
        self.visit_state[slot] = 2;
    }

    fn visit_child_slot(&mut self, child_id: StructuralTypeId) -> ChildSlotState {
        let Some(child_slot) = self.types.position(child_id) else {
            return ChildSlotState::Missing;
        };
        match self.visit_state[child_slot] {
            0 => {
                self.compute_slot(child_slot);
                ChildSlotState::Ready(child_slot)
            }
            1 => ChildSlotState::Cycle,
            _ => ChildSlotState::Ready(child_slot),
        }
    }

    fn compute_borrowed_storage(&mut self, declaration: &StructuralTypeDeclaration) -> bool {
        if declaration.shape.is_borrowed_descriptor() || declaration.has_erased_lifetimes {
            return true;
        }
        match &declaration.shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                true
            }
            StructuralTypeShape::Record { fields, .. } => self.fields_have_borrowed(fields),
            StructuralTypeShape::Sum { cases } => cases
                .iter()
                .any(|case| self.fields_have_borrowed(&case.fields)),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                self.fields_have_borrowed(fields)
                    || cases
                        .iter()
                        .any(|case| self.fields_have_borrowed(&case.fields))
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if *length == ArrayExtent::Literal(0) {
                    return false;
                }
                self.child_has_borrowed(*element)
            }
            StructuralTypeShape::ElementView { element, .. } => self.child_has_borrowed(*element),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(_) => false,
        }
    }

    fn fields_have_borrowed(&mut self, fields: &[StructuralFieldDeclaration]) -> bool {
        for field in fields {
            if !field.relevance.is_erased()
                && matches!(
                    field.field_type.byte_sequence_carrier(),
                    Some(
                        ByteSequenceCarrier::BorrowedView { .. }
                            | ByteSequenceCarrier::BoundedView { .. }
                    )
                )
            {
                return true;
            }
            if let StructuralFieldType::Structural(child) = field.field_type
                && self.child_has_borrowed(child)
            {
                return true;
            }
        }
        false
    }

    fn child_has_borrowed(&mut self, child_id: StructuralTypeId) -> bool {
        match self.visit_child_slot(child_id) {
            ChildSlotState::Ready(child_slot) => {
                (self.entries[child_slot] & TYF_HAS_BORROWED_STORAGE) != 0
            }
            ChildSlotState::Cycle => {
                self.saw_borrowed_cycle = true;
                false
            }
            ChildSlotState::Missing => false,
        }
    }

    fn propagate_borrowed_cycles(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            for slot in 0..self.declarations.len() {
                if (self.entries[slot] & TYF_HAS_BORROWED_STORAGE) != 0 {
                    continue;
                }
                if self.any_direct_child_has_borrowed(&self.declarations[slot].shape) {
                    self.entries[slot] |= TYF_HAS_BORROWED_STORAGE;
                    changed = true;
                }
            }
        }
    }

    fn any_direct_child_has_borrowed(&self, shape: &StructuralTypeShape) -> bool {
        let field_child_borrowed = |fields: &[StructuralFieldDeclaration]| {
            fields.iter().any(|field| {
                let StructuralFieldType::Structural(child) = field.field_type else {
                    return false;
                };
                self.types
                    .position(child)
                    .is_some_and(|slot| (self.entries[slot] & TYF_HAS_BORROWED_STORAGE) != 0)
            })
        };
        match shape {
            StructuralTypeShape::Record { fields, .. } => field_child_borrowed(fields),
            StructuralTypeShape::Sum { cases } => {
                cases.iter().any(|case| field_child_borrowed(&case.fields))
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                field_child_borrowed(fields)
                    || cases.iter().any(|case| field_child_borrowed(&case.fields))
            }
            StructuralTypeShape::FixedArray { element, length }
                if *length != ArrayExtent::Literal(0) =>
            {
                self.types
                    .position(*element)
                    .is_some_and(|slot| (self.entries[slot] & TYF_HAS_BORROWED_STORAGE) != 0)
            }
            StructuralTypeShape::ElementView { element, .. } => self
                .types
                .position(*element)
                .is_some_and(|slot| (self.entries[slot] & TYF_HAS_BORROWED_STORAGE) != 0),
            _ => false,
        }
    }

    fn compute_all_bits_valid(
        &mut self,
        declaration: &StructuralTypeDeclaration,
    ) -> Result<bool, ()> {
        if matches!(declaration.shape, StructuralTypeShape::Sum { .. })
            && terminal_psi::sum_zero_sentinel_total_integer_by(
                |id| self.types.find(id),
                declaration,
            )
            .is_some()
            && !super::representation_geometry::zero_sentinel_sum_has_scalar_qualification(
                |id| self.types.find(id),
                |field_id| self.is_field_qualified(field_id),
                declaration,
            )
        {
            return Ok(true);
        }
        if declaration.owns_linear_claim
            || declaration.scalar_restriction.is_some()
            || !declaration.requires.is_empty()
        {
            return Ok(false);
        }
        let valid = match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                is_total_scalar(*scalar) && !self.is_primitive_qualified(declaration.id)
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                match self.visit_child_slot(*element) {
                    ChildSlotState::Ready(child_slot) => {
                        let raw = self.entries[child_slot];
                        if (raw & INTERNAL_MISSING_DECLARATION) != 0 {
                            return Err(());
                        }
                        (raw & TYF_ALL_BITS_VALID) != 0
                    }
                    ChildSlotState::Cycle => false,
                    ChildSlotState::Missing => return Err(()),
                }
            }
            StructuralTypeShape::Record { fields, storage }
                if !matches!(
                    storage,
                    StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_)
                ) =>
            {
                let mut any_qualified = false;
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    if self.is_field_qualified(field.id) {
                        any_qualified = true;
                    }
                    let field_valid = match field.field_type {
                        StructuralFieldType::Scalar(scalar) if is_total_scalar(scalar) => true,
                        StructuralFieldType::Structural(child) => {
                            match self.visit_child_slot(child) {
                                ChildSlotState::Ready(child_slot) => {
                                    let raw = self.entries[child_slot];
                                    if (raw & INTERNAL_MISSING_DECLARATION) != 0 {
                                        return Err(());
                                    }
                                    (raw & TYF_ALL_BITS_VALID) != 0
                                }
                                ChildSlotState::Cycle => false,
                                ChildSlotState::Missing => return Err(()),
                            }
                        }
                        _ => false,
                    };
                    if !field_valid {
                        return Ok(false);
                    }
                }
                !any_qualified
            }
            _ => false,
        };
        Ok(valid)
    }

    fn compute_no_padding_and_geometry(
        &mut self,
        declaration: &StructuralTypeDeclaration,
    ) -> (bool, Option<StorageGeometry>) {
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                let Some(geometry) = closed_standalone_scalar_geometry(*scalar) else {
                    return (false, None);
                };
                (true, Some(geometry))
            }
            StructuralTypeShape::FixedArray {
                element,
                length: ArrayExtent::Literal(count),
            } => {
                let ChildSlotState::Ready(child_slot) = self.visit_child_slot(*element) else {
                    return (false, None);
                };
                let Some(elem_geometry) = self.geometries[child_slot] else {
                    return (false, None);
                };
                let elem_props = LayoutPropertyFlags::from_bits(self.entries[child_slot]);
                let elem_summary = LayoutSummary::new(elem_geometry, elem_props);
                match LayoutSummary::fixed_array(elem_summary, *count) {
                    Ok(summary) => (summary.properties.has_no_padding(), Some(summary.geometry)),
                    Err(_) => (false, None),
                }
            }
            StructuralTypeShape::Record { fields, storage } => match storage {
                StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => {
                    let mut summaries = Vec::with_capacity(fields.len());
                    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                        if field.storage.is_some() {
                            return (false, None);
                        }
                        let Some(summary) = self.closed_field_summary(field) else {
                            return (false, None);
                        };
                        summaries.push(summary);
                    }
                    match LayoutSummary::record(&summaries) {
                        Ok((_, summary)) => {
                            (summary.properties.has_no_padding(), Some(summary.geometry))
                        }
                        Err(_) => (false, None),
                    }
                }
                StructuralRecordStorage::Authored(authored) => {
                    let geometry = StorageGeometry {
                        byte_size: authored.byte_size,
                        byte_alignment: authored.byte_alignment,
                    };
                    if authored.byte_alignment == 0 || !authored.byte_alignment.is_power_of_two() {
                        return (false, None);
                    }
                    let mut intervals: Vec<(u64, u64)> = Vec::with_capacity(fields.len());
                    let mut covered_bytes = 0u64;
                    let mut all_no_padding = true;
                    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                        let Some(AuthoredFieldStorage::Direct { byte_offset }) = &field.storage
                        else {
                            return (false, Some(geometry));
                        };
                        let Some(summary) = self.closed_field_summary(field) else {
                            return (false, Some(geometry));
                        };
                        all_no_padding &= summary.properties.has_no_padding();
                        let Some(end) = byte_offset.checked_add(summary.geometry.byte_size) else {
                            return (false, Some(geometry));
                        };
                        if end > authored.byte_size {
                            return (false, Some(geometry));
                        }
                        let Some(next_covered) =
                            covered_bytes.checked_add(summary.geometry.byte_size)
                        else {
                            return (false, Some(geometry));
                        };
                        covered_bytes = next_covered;
                        intervals.push((*byte_offset, end));
                    }
                    if !all_no_padding || covered_bytes != authored.byte_size {
                        return (false, Some(geometry));
                    }
                    if intervals.len() > 1 {
                        intervals.sort_unstable();
                        if intervals.windows(2).any(|pair| pair[0].1 > pair[1].0) {
                            return (false, Some(geometry));
                        }
                    }
                    (true, Some(geometry))
                }
                StructuralRecordStorage::TargetLayout(_)
                | StructuralRecordStorage::AccessView(_)
                | StructuralRecordStorage::Accessor(_) => (false, None),
            },
            StructuralTypeShape::Sum { .. } => {
                let Some(info) =
                    terminal_psi::sum_zero_sentinel_info_by(&|id| self.types.find(id), declaration)
                else {
                    return (false, None);
                };
                let Some(geometry) =
                    closed_standalone_scalar_geometry(ScalarType::Integer(info.integer_type))
                else {
                    return (false, None);
                };
                (true, Some(geometry))
            }
            // Fail closed on any uncertain or target-dependent layout.
            StructuralTypeShape::FixedArray {
                length: ArrayExtent::Application(_) | ArrayExtent::Parameter { .. },
                ..
            }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => (false, None),
        }
    }

    fn closed_field_summary(
        &mut self,
        field: &StructuralFieldDeclaration,
    ) -> Option<LayoutSummary> {
        if let Some(scalar) = field.field_type.scalar_type() {
            let geometry = closed_field_scalar_geometry(scalar)?;
            let all_bits = is_total_scalar(scalar);
            return Some(LayoutSummary::primitive(geometry, all_bits));
        }
        match field.field_type {
            StructuralFieldType::Structural(child) => {
                let ChildSlotState::Ready(child_slot) = self.visit_child_slot(child) else {
                    return None;
                };
                let geometry = self.geometries[child_slot]?;
                let properties = LayoutPropertyFlags::from_bits(self.entries[child_slot]);
                Some(LayoutSummary::new(geometry, properties))
            }
            _ => None,
        }
    }
}

enum ChildSlotState {
    Ready(usize),
    Cycle,
    Missing,
}

#[inline]
fn is_total_scalar(scalar: ScalarType) -> bool {
    matches!(scalar, ScalarType::Integer(integer) if !integer.is_address())
        || matches!(scalar, ScalarType::IeeeFloat(_))
}

#[inline]
fn closed_standalone_scalar_geometry(scalar: ScalarType) -> Option<StorageGeometry> {
    match scalar {
        ScalarType::Integer(integer) if !integer.is_address() => {
            let closed = ClosedIntegerType::try_from(integer).ok()?;
            layout_planning::standalone_integer_geometry(closed.bits())
        }
        ScalarType::BooleanBits(width) => {
            layout_planning::standalone_integer_geometry(width.bits())
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(StorageGeometry {
            byte_size: 4,
            byte_alignment: 4,
        }),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(StorageGeometry {
            byte_size: 8,
            byte_alignment: 8,
        }),
        ScalarType::UnsizedBoolean | ScalarType::Integer(_) | ScalarType::Callable(_) => None,
    }
}

#[inline]
fn closed_field_scalar_geometry(scalar: ScalarType) -> Option<StorageGeometry> {
    match scalar {
        ScalarType::Integer(integer) if !integer.is_address() => {
            let closed = ClosedIntegerType::try_from(integer).ok()?;
            layout_planning::field_integer_geometry(closed.bits())
        }
        ScalarType::BooleanBits(width) => layout_planning::field_integer_geometry(width.bits()),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(StorageGeometry {
            byte_size: 4,
            byte_alignment: 4,
        }),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(StorageGeometry {
            byte_size: 8,
            byte_alignment: 8,
        }),
        ScalarType::UnsizedBoolean | ScalarType::Integer(_) | ScalarType::Callable(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::all_bit_patterns_are_valid;
    use semantic_vocabulary::{
        AuthoredRecordStorage, BoundedIntegerType, IntegerSign, IntegerType, IntegerValue,
        Proposition, ScalarQualificationSetId, StructuralCaseId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, ScalarFieldQualification,
        ScalarPrimitiveQualification, StructuralAccess, StructuralCaseDeclaration,
        StructuralMultiplicity, TerminalIdentityIndex,
    };

    fn ty(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).expect("non-zero structural type id")
    }

    fn u8_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"))
    }

    fn u32_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"))
    }

    fn decl(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: ty(raw),
            identity: TerminalIdentityIndex(raw as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn field(raw: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).expect("non-zero field id"),
            identity: TerminalIdentityIndex(raw as u32),
            field_type,
            storage: None,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
        }
    }

    #[test]
    fn pass1_layout_property_bits_match_recursive_checks_positive_and_negative_twins() {
        let mut module = TerminalModule::declarations();
        // 1: u8 (packed, all bits valid, no borrowed storage)
        // 2: u32 (packed, all bits valid, no borrowed storage)
        // 3: bool (no padding, NOT all bits valid, no borrowed storage)
        // 4: packed record { u32, u32 } -> no_padding=true, all_bits_valid=true
        // 5: padded record { u8, u32 } -> no_padding=false, all_bits_valid=true (fields are total scalars)
        // 6: packed record { u8, bool } -> no_padding=true, all_bits_valid=false
        // 7: reference @u32 -> no_padding=false, all_bits_valid=false, has_borrowed=true
        // 8: record { ref_u32 } -> has_borrowed=true, no_padding=false, all_bits_valid=false
        // 9: record with TargetLayout -> fail closed: no_padding=false
        // 10: tagged sum { Empty, Payload(u32) } (without nonzero proof) -> fail closed: no_padding=false, all_bits_valid=false
        // 11: record { u32 } with requires clause -> no_padding=true, all_bits_valid=false
        // 12: record { qualified u32 } -> no_padding=true, all_bits_valid=false
        // 13: authored packed record { u8 @ 0, u8 @ 1 } size 2 align 1 -> no_padding=true, all_bits_valid=true
        // 14: authored padded record { u8 @ 0, u8 @ 2 } size 4 align 2 -> no_padding=false, all_bits_valid=true
        let mut requires_record = decl(
            11,
            StructuralTypeShape::Record {
                fields: vec![field(11, StructuralFieldType::Scalar(u32_scalar()))],
                storage: StructuralRecordStorage::Packed,
            },
        );
        requires_record.requires.push(Proposition::Truth);

        let mut authored_packed_f0 = field(130, StructuralFieldType::Scalar(u8_scalar()));
        authored_packed_f0.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 0 });
        let mut authored_packed_f1 = field(131, StructuralFieldType::Scalar(u8_scalar()));
        authored_packed_f1.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 1 });

        let mut authored_padded_f0 = field(140, StructuralFieldType::Scalar(u8_scalar()));
        authored_padded_f0.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 0 });
        let mut authored_padded_f1 = field(141, StructuralFieldType::Scalar(u8_scalar()));
        authored_padded_f1.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 2 });

        module.types.structural_types = vec![
            decl(1, StructuralTypeShape::PrimitiveScalar(u8_scalar())),
            decl(2, StructuralTypeShape::PrimitiveScalar(u32_scalar())),
            decl(
                3,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            decl(
                4,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(1, StructuralFieldType::Scalar(u32_scalar())),
                        field(2, StructuralFieldType::Scalar(u32_scalar())),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                5,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(3, StructuralFieldType::Scalar(u8_scalar())),
                        field(4, StructuralFieldType::Scalar(u32_scalar())),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                6,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(5, StructuralFieldType::Scalar(u8_scalar())),
                        field(
                            6,
                            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )),
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                7,
                StructuralTypeShape::Reference {
                    referent: ty(2),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            decl(
                8,
                StructuralTypeShape::Record {
                    fields: vec![field(7, StructuralFieldType::Structural(ty(7)))],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                9,
                StructuralTypeShape::Record {
                    fields: vec![field(8, StructuralFieldType::Scalar(u32_scalar()))],
                    storage: StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                },
            ),
            decl(
                10,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).expect("case 1"),
                            identity: TerminalIdentityIndex(1),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).expect("case 2"),
                            identity: TerminalIdentityIndex(2),
                            fields: vec![field(9, StructuralFieldType::Scalar(u32_scalar()))],
                        },
                    ],
                },
            ),
            requires_record,
            decl(
                12,
                StructuralTypeShape::Record {
                    fields: vec![field(12, StructuralFieldType::Scalar(u32_scalar()))],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                13,
                StructuralTypeShape::Record {
                    fields: vec![authored_packed_f0, authored_packed_f1],
                    storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                        byte_size: 2,
                        byte_alignment: 1,
                    }),
                },
            ),
            decl(
                14,
                StructuralTypeShape::Record {
                    fields: vec![authored_padded_f0, authored_padded_f1],
                    storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 2,
                    }),
                },
            ),
            decl(15, StructuralTypeShape::PrimitiveScalar(u32_scalar())),
            decl(
                16,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(3).expect("case 3"),
                            identity: TerminalIdentityIndex(3),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(4).expect("case 4"),
                            identity: TerminalIdentityIndex(4),
                            fields: vec![field(
                                15,
                                StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                                    BoundedIntegerType::new(
                                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                                        IntegerValue::Unsigned(1),
                                        IntegerValue::Unsigned(255),
                                    )
                                    .expect("nonzero u8"),
                                )),
                            )],
                        },
                    ],
                },
            ),
            decl(
                17,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(5).expect("case 5"),
                            identity: TerminalIdentityIndex(5),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(6).expect("case 6"),
                            identity: TerminalIdentityIndex(6),
                            fields: vec![field(
                                16,
                                StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                                    BoundedIntegerType::new(
                                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                                        IntegerValue::Unsigned(1),
                                        IntegerValue::Unsigned(255),
                                    )
                                    .expect("nonzero u8"),
                                )),
                            )],
                        },
                    ],
                },
            ),
            decl(
                18,
                StructuralTypeShape::Record {
                    fields: vec![field(17, StructuralFieldType::Scalar(u32_scalar()))],
                    storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
            decl(
                19,
                StructuralTypeShape::Record {
                    fields: vec![field(18, StructuralFieldType::Scalar(u32_scalar()))],
                    storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
        ];
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: StructuralFieldId::new(12).expect("field 12"),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u32_scalar(),
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: StructuralFieldId::new(16).expect("field 16"),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u8_scalar(),
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        module
            .types
            .scalar_qualifications
            .primitives
            .push(ScalarPrimitiveQualification {
                structural_type: ty(15),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u32_scalar(),
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });

        let types = StructuralTypeIndex::new(&module.types.structural_types);
        let properties = StructuralLayoutProperties::precompute(&module, &types);

        // Verify 100% equivalence with recursive checks for every declaration.
        for declaration in &module.types.structural_types {
            let expected_all_bits = all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                declaration.id,
            );
            assert_eq!(
                properties.all_bits_valid(&types, declaration.id),
                expected_all_bits,
                "all_bits_valid mismatch for type {:?}",
                declaration.id
            );

            let expected_borrowed = terminal_psi::structural_type_has_borrowed_storage_by(
                |id| types.find(id),
                declaration.id,
            );
            assert_eq!(
                properties.has_borrowed_storage(&types, declaration.id),
                expected_borrowed,
                "has_borrowed_storage mismatch for type {:?}",
                declaration.id
            );
        }

        // Positive/negative twin checks on no_padding & recast/byte-view helpers.
        assert!(properties.flags(&types, ty(4)).can_recast_from_bytes());
        assert!(!properties.flags(&types, ty(5)).has_no_padding());
        assert!(!properties.flags(&types, ty(5)).can_view_as_bytes());
        assert!(properties.flags(&types, ty(6)).can_view_as_bytes());
        assert!(!properties.flags(&types, ty(6)).can_recast_from_bytes());
        assert!(properties.flags(&types, ty(7)).has_borrowed_storage());
        assert!(properties.flags(&types, ty(8)).has_borrowed_storage());
        assert!(!properties.flags(&types, ty(8)).can_view_as_bytes());
        // Unclosed target layout and tagged sum fail closed.
        assert!(!properties.flags(&types, ty(9)).has_no_padding());
        assert!(!properties.flags(&types, ty(10)).has_no_padding());
        assert!(!properties.flags(&types, ty(10)).all_bits_valid());
        // Requires clause & scalar qualification clear all_bits_valid.
        assert!(!properties.flags(&types, ty(11)).all_bits_valid());
        assert!(!properties.flags(&types, ty(12)).all_bits_valid());
        // Authored packed vs padded twin.
        assert!(properties.flags(&types, ty(13)).can_recast_from_bytes());
        assert!(!properties.flags(&types, ty(14)).has_no_padding());
        // Qualified primitive, zero-sentinel sum twin, and access-view/accessor records.
        assert!(!properties.flags(&types, ty(15)).all_bits_valid());
        assert!(properties.flags(&types, ty(16)).all_bits_valid());
        assert!(!properties.flags(&types, ty(17)).all_bits_valid());
        assert!(!properties.flags(&types, ty(18)).all_bits_valid());
        assert!(!properties.flags(&types, ty(19)).all_bits_valid());
    }
}

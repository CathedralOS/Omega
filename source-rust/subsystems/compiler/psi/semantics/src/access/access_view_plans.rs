// Validates the placed-access view and accessor catalog, per-field boundary signatures, canonical `access_view_inputs` ordering, and access-carrier containment.

use semantic_vocabulary::AuthoredFieldStorage;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralFieldType;
use terminal_psi::{
    BoundaryMachineResult, StructuralAccess, StructuralTypeShape, TerminalAccessorKind,
    TerminalModule,
};

pub use terminal_psi::access::AccessViewPlanError;

fn find_declaration(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&terminal_psi::StructuralTypeDeclaration> {
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(row) = declarations.get(slot)
        && row.id == id
        && (slot == 0 || declarations[slot - 1].id < id)
    {
        return Some(row);
    }
    declarations
        .binary_search_by_key(&id, |row| row.id)
        .ok()
        .map(|index| &declarations[index])
}

fn find_unique_declaration(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
    strictly_increasing: bool,
) -> Option<&terminal_psi::StructuralTypeDeclaration> {
    if strictly_increasing {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(row) = declarations.get(slot)
            && row.id == id
        {
            return Some(row);
        }
        return declarations
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|index| &declarations[index]);
    }
    let mut matched = None;
    for row in declarations {
        if row.id == id {
            if matched.is_some() {
                return None;
            }
            matched = Some(row);
        }
    }
    matched
}

#[derive(Default)]
struct SmallU64Set {
    inline_words: [u64; 4], // 256-bit inline bitmap for IDs in 0..256; avoids heap allocation for small dense IDs.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed power-of-two table for IDs >= 256; 0 is the empty sentinel.
    overflow_count: usize, // Populated entries in `overflow_slots`; grows when `(overflow_count + 1) * 4 >= capacity * 3`.
    total_count: usize,
}

impl SmallU64Set {
    #[inline]
    fn len(&self) -> usize {
        self.total_count
    }

    #[inline]
    fn clear(&mut self) {
        self.inline_words = [0; 4];
        if self.overflow_count > 0 {
            if let Some(slots) = &mut self.overflow_slots {
                std::sync::Arc::get_mut(slots)
                    .expect("SmallU64Set overflow slots uniquely owned")
                    .fill(0);
            }
            self.overflow_count = 0;
        }
        self.total_count = 0;
    }

    #[inline]
    fn insert(&mut self, value: u64) -> bool {
        if value < 256 {
            let word_index = (value >> 6) as usize;
            let bit_mask = 1u64 << (value & 63);
            let word = &mut self.inline_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            self.total_count += 1;
            return true;
        }
        self.insert_overflow(value)
    }

    fn insert_overflow(&mut self, value: u64) -> bool {
        debug_assert!(value >= 256);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        }
        let slots = std::sync::Arc::get_mut(
            self.overflow_slots
                .as_mut()
                .expect("overflow u64 set initialized"),
        )
        .expect("SmallU64Set overflow slots uniquely owned");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_u64(value) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = value;
                self.overflow_count += 1;
                self.total_count += 1;
                return true;
            }
            if existing == value {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_u64(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

#[inline]
fn mix_u64(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

fn contains_structural_type_id(sorted: &[StructuralTypeId], target: StructuralTypeId) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = sorted.len() - 1;
    let last = sorted[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(offset) == Some(&target)
    {
        return true;
    }
    sorted[1..last_index].binary_search(&target).is_ok()
}

fn find_carrier_plan_index(
    carriers: &[(StructuralTypeId, usize)],
    target: StructuralTypeId,
) -> Option<usize> {
    let &(first_id, first_idx) = carriers.first()?;
    if target <= first_id {
        return (target == first_id).then_some(first_idx);
    }
    let last_index = carriers.len() - 1;
    let (last_id, last_idx) = carriers[last_index];
    if target >= last_id {
        return (target == last_id).then_some(last_idx);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&(candidate_id, candidate_idx)) = carriers.get(slot)
        && candidate_id == target
    {
        return Some(candidate_idx);
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first_id.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&(candidate_id, candidate_idx)) = carriers.get(offset)
        && candidate_id == target
    {
        return Some(candidate_idx);
    }
    carriers[1..last_index]
        .binary_search_by_key(&target, |(carrier, _)| *carrier)
        .ok()
        .map(|offset| carriers[1 + offset].1)
}

fn contains_access_view_input(
    inputs: &[terminal_psi::TerminalAccessViewInput],
    key: (semantic_vocabulary::MachineId, u32),
) -> bool {
    let Some(first) = inputs.first() else {
        return false;
    };
    let first_key = (first.machine, first.runtime_position);
    if key <= first_key {
        return key == first_key;
    }
    let last_index = inputs.len() - 1;
    let last = &inputs[last_index];
    let last_key = (last.machine, last.runtime_position);
    if key >= last_key {
        return key == last_key;
    }
    if last_index <= 1 {
        return false;
    }
    inputs[1..last_index]
        .binary_search_by_key(&key, |input| (input.machine, input.runtime_position))
        .is_ok()
}

fn accessor_kind_bit(kind: TerminalAccessorKind) -> u8 {
    match kind {
        TerminalAccessorKind::Read => 1 << 0,
        TerminalAccessorKind::Take => 1 << 1,
        TerminalAccessorKind::Write => 1 << 2,
        TerminalAccessorKind::Swap => 1 << 3,
    }
}

/// Layout-backed borrows refer directly to the lifecycle schema. A distinct
/// accessor carrier must instead retain its complete policy correspondence.
pub fn borrowed_view_matches_lifecycle(
    carrier: &terminal_psi::StructuralTypeDeclaration,
    views: &[terminal_psi::TerminalAccessViewPlan],
    lifecycle: &terminal_psi::TerminalAccessLifecyclePlan,
) -> bool {
    if carrier.id == lifecycle.schema
        && matches!(
            carrier.shape,
            terminal_psi::StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::TargetLayout(_),
                ..
            }
        )
    {
        return true;
    }
    views
        .iter()
        .any(|view| view.carrier == carrier.id && access_view_matches_lifecycle(view, lifecycle))
}

/// A view of a lifecycle result uses the same semantic schema, selected policy
/// member and normalized physical placement as the operation that produced it.
pub fn access_view_matches_lifecycle(
    view: &terminal_psi::TerminalAccessViewPlan,
    lifecycle: &terminal_psi::TerminalAccessLifecyclePlan,
) -> bool {
    view.schema == lifecycle.schema
        && view.schema_identity == lifecycle.schema_identity
        && view.policy_identity == lifecycle.policy_identity
        && view.policy_plan_machine_identity == lifecycle.policy_plan_machine_identity
        && view.placement == lifecycle.placement
}

pub(crate) fn access_field_leaf(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    value: &StructuralFieldType,
    mut accessor: StructuralTypeId,
) -> Result<(StructuralFieldType, StructuralTypeId), AccessViewPlanError> {
    let mut value = value.clone();
    let mut visited = SmallU64Set::default();
    loop {
        if !visited.insert(accessor.get()) {
            return Err(AccessViewPlanError::AccessorMissing);
        }
        if value.scalar_type().is_some() {
            return Ok((value, accessor));
        }
        let source = value
            .as_structural()
            .and_then(|identity| find_declaration(declarations, identity))
            .ok_or(AccessViewPlanError::SchemaFieldMismatch)?;
        let view =
            find_declaration(declarations, accessor).ok_or(AccessViewPlanError::AccessorMissing)?;
        match (&source.shape, &view.shape) {
            (
                StructuralTypeShape::FixedArray {
                    element: source_element,
                    length: terminal_psi::ArrayExtent::Literal(source_length),
                },
                StructuralTypeShape::FixedArray {
                    element: view_element,
                    length: terminal_psi::ArrayExtent::Literal(view_length),
                },
            ) if source_length == view_length && *source_length != 0 => {
                let element = find_declaration(declarations, *source_element)
                    .ok_or(AccessViewPlanError::SchemaFieldMismatch)?;
                value = match element.shape {
                    StructuralTypeShape::PrimitiveScalar(scalar) => {
                        StructuralFieldType::Scalar(scalar)
                    }
                    _ => StructuralFieldType::Structural(*source_element),
                };
                accessor = *view_element;
            }
            (
                StructuralTypeShape::Record { .. } | StructuralTypeShape::Sum { .. },
                StructuralTypeShape::Record {
                    storage: terminal_psi::StructuralRecordStorage::Accessor(_),
                    fields,
                },
            ) if fields.is_empty() => return Ok((value, accessor)),
            _ => return Err(AccessViewPlanError::SchemaFieldMismatch),
        }
    }
}

fn collect_accessor_chain(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    mut root: StructuralTypeId,
    out: &mut Vec<StructuralTypeId>,
) {
    let mut visited = SmallU64Set::default();
    while visited.insert(root.get()) {
        out.push(root);
        match find_declaration(declarations, root).map(|row| &row.shape) {
            Some(StructuralTypeShape::FixedArray { element, .. }) => root = *element,
            _ => return,
        }
    }
}

pub(crate) fn is_access_projection_shape(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    mut root: StructuralTypeId,
) -> bool {
    let mut visited = SmallU64Set::default();
    while visited.insert(root.get()) {
        match find_declaration(declarations, root).map(|row| &row.shape) {
            Some(StructuralTypeShape::FixedArray { element, .. }) => root = *element,
            Some(StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Accessor(_),
                fields,
            }) => return fields.is_empty(),
            _ => return false,
        }
    }
    false
}

pub(crate) fn is_access_projection_shape_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    mut root: StructuralTypeId,
) -> bool {
    let mut visited = SmallU64Set::default();
    while visited.insert(root.get()) {
        match types.find(root).map(|row| &row.shape) {
            Some(StructuralTypeShape::FixedArray { element, .. }) => root = *element,
            Some(StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Accessor(_),
                fields,
            }) => return fields.is_empty(),
            _ => return false,
        }
    }
    false
}

pub(crate) fn validate_access_view_catalog(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    identities: &terminal_psi::TerminalIdentityTable,
    plans: &[terminal_psi::TerminalAccessViewPlan],
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
) -> Result<(), AccessViewPlanError> {
    let mut admitted_storage_types = Vec::new();
    for plan in plans {
        admitted_storage_types.push(plan.carrier);
        for field in &plan.fields {
            collect_accessor_chain(declarations, field.accessor, &mut admitted_storage_types);
        }
    }
    if admitted_storage_types.len() > 1 {
        if !admitted_storage_types.is_sorted() {
            admitted_storage_types.sort_unstable();
        }
        admitted_storage_types.dedup();
    }
    for declaration in declarations {
        if matches!(
            declaration.shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            }
        ) && !contains_structural_type_id(&admitted_storage_types, declaration.id)
        {
            return Err(AccessViewPlanError::CarrierStorageMismatch);
        }
    }
    if plans.is_empty() {
        return Ok(());
    }
    let mut carriers = SmallU64Set::default();
    let mut seen_boundaries = SmallU64Set::default();
    let mut accessors = SmallU64Set::default();
    let mut operation_leaves = SmallU64Set::default();
    let mut slots = SmallU64Set::default();
    for plan in plans {
        if !carriers.insert(plan.carrier.get()) {
            return Err(AccessViewPlanError::DuplicateCarrier);
        }
        let view = find_declaration(declarations, plan.carrier)
            .ok_or(AccessViewPlanError::CarrierMissing)?;
        let schema = find_declaration(declarations, plan.schema)
            .ok_or(AccessViewPlanError::SchemaMissing)?;
        let StructuralTypeShape::Record {
            fields: view_fields,
            storage: terminal_psi::StructuralRecordStorage::AccessView(geometry),
        } = &view.shape
        else {
            return Err(AccessViewPlanError::CarrierNotRecord);
        };
        if Some(geometry.byte_size) != plan.placement.layout().size
            || geometry.byte_alignment != plan.placement.layout().align
            || geometry.byte_alignment == 0
            || !geometry.byte_alignment.is_power_of_two()
        {
            return Err(AccessViewPlanError::CarrierStorageMismatch);
        }
        let StructuralTypeShape::Record {
            fields: schema_fields,
            ..
        } = &schema.shape
        else {
            return Err(AccessViewPlanError::SchemaNotRecord);
        };
        let text = |identity| {
            identities
                .text(identity)
                .filter(|text| !text.is_empty())
                .ok_or(AccessViewPlanError::IdentityMissing)
        };
        let expected = terminal_psi::canonical_access_view_identity(
            text(plan.policy_identity)?,
            text(plan.schema_identity)?,
        );
        if text(plan.view_identity)? != expected {
            return Err(AccessViewPlanError::ViewIdentityMismatch);
        }
        text(plan.policy_plan_machine_identity)?;
        slots.clear();
        for field in &plan.fields {
            if !accessors.insert(field.accessor.get()) {
                return Err(AccessViewPlanError::DuplicateAccessor);
            }
            if !slots.insert(u64::from(field.access_slot)) {
                return Err(AccessViewPlanError::FieldSlotMismatch);
            }
            let access = plan
                .placement
                .access()
                .plan()
                .entries()
                .get(field.access_slot as usize)
                .filter(|entry| entry.key().slot() == field.access_slot)
                .filter(|entry| {
                    !matches!(entry.access(), access_vocabulary::FieldAccess::Inaccessible)
                })
                .ok_or(AccessViewPlanError::FieldSlotMismatch)?;
            let view_field = view_fields
                .iter()
                .find(|row| {
                    !row.relevance.is_erased()
                        && row.identity == field.view_field
                        && row.field_type.as_structural() == Some(field.accessor)
                })
                .ok_or(AccessViewPlanError::ViewFieldMismatch)?;
            let mut schema_matches = schema_fields
                .iter()
                .filter(|row| !row.relevance.is_erased() && row.identity == field.schema_field);
            let (Some(schema_field), None) = (schema_matches.next(), schema_matches.next()) else {
                return Err(AccessViewPlanError::SchemaFieldMismatch);
            };
            if view_field.identity != schema_field.identity {
                return Err(AccessViewPlanError::SchemaFieldMismatch);
            }
            let layout_entry = plan
                .placement
                .layout()
                .entries
                .iter()
                .find(|entry| entry.field.as_ref() == access.field())
                .ok_or(AccessViewPlanError::FieldSlotMismatch)?;
            let canonical_member: std::borrow::Cow<'_, str> =
                layout_entry.member_identity.map_or_else(
                    || std::borrow::Cow::Borrowed(layout_entry.field.as_ref()),
                    |identity| std::borrow::Cow::Owned(format!("#{identity}")),
                );
            if text(field.schema_field)? != canonical_member.as_ref() {
                return Err(AccessViewPlanError::SchemaFieldMismatch);
            }
            let (value_leaf, accessor_leaf) =
                access_field_leaf(declarations, &schema_field.field_type, field.accessor)?;
            if !operation_leaves.insert(accessor_leaf.get()) {
                return Err(AccessViewPlanError::DuplicateAccessor);
            }
            let accessor = find_declaration(declarations, accessor_leaf)
                .ok_or(AccessViewPlanError::AccessorMissing)?;
            let StructuralTypeShape::Record {
                fields: accessor_fields,
                storage: terminal_psi::StructuralRecordStorage::Accessor(accessor_geometry),
            } = &accessor.shape
            else {
                return Err(AccessViewPlanError::AccessorMissing);
            };
            let descriptor = plan.placement.access().field_descriptor(access.key());
            let region = plan.placement.access().field_region(access.key());
            if let Some(region) = region {
                let source_type = schema_field
                    .field_type
                    .as_structural()
                    .ok_or(AccessViewPlanError::SchemaFieldMismatch)?;
                if crate::reference_storage_layout(declarations.iter(), source_type)
                    != Some((region.byte_length(), region.byte_alignment()))
                {
                    return Err(AccessViewPlanError::CarrierStorageMismatch);
                }
            }
            let expected_size = if let Some(region) = region {
                let (size, transfer_size) = if let Some(scalar) = value_leaf.scalar_type() {
                    let size = u64::from(
                        crate::reference_storage_byte_width(scalar)
                            .ok_or(AccessViewPlanError::SchemaFieldMismatch)?,
                    );
                    (size, size)
                } else {
                    if region.observation() != access_vocabulary::ObservationModel::Stable {
                        return Err(AccessViewPlanError::SchemaFieldMismatch);
                    }
                    let leaf = value_leaf
                        .as_structural()
                        .ok_or(AccessViewPlanError::SchemaFieldMismatch)?;
                    let (size, alignment) =
                        crate::reference_storage_layout(declarations.iter(), leaf)
                            .ok_or(AccessViewPlanError::CarrierStorageMismatch)?;
                    (size, alignment.min(8))
                };
                if u64::from(region.transfer_width_bits()) != transfer_size * 8 {
                    return Err(AccessViewPlanError::SchemaFieldMismatch);
                }
                size
            } else {
                if value_leaf.scalar_type().is_none() {
                    return Err(AccessViewPlanError::SchemaFieldMismatch);
                }
                descriptor.map_or(0, |descriptor| descriptor.effect_footprint().length_bytes())
            };
            let expected_storage = descriptor
                .map(|descriptor| AuthoredFieldStorage::Direct {
                    byte_offset: descriptor.container_byte_offset(),
                })
                .or_else(|| {
                    region.map(|region| AuthoredFieldStorage::Direct {
                        byte_offset: region.byte_offset(),
                    })
                });
            if !accessor_fields.is_empty()
                || accessor_geometry.byte_size != expected_size
                || accessor_geometry.byte_alignment != 1
                || view_field.storage != expected_storage
            {
                return Err(AccessViewPlanError::CarrierStorageMismatch);
            }
            let mut kind_mask: u8 = 0;
            for operation in &field.operations {
                let kind_bit = accessor_kind_bit(operation.kind);
                if !seen_boundaries.insert(operation.boundary.get()) || (kind_mask & kind_bit) != 0
                {
                    return Err(AccessViewPlanError::DuplicateBoundary);
                }
                kind_mask |= kind_bit;
                let boundary = boundaries
                    .iter()
                    .find(|row| row.id == operation.boundary)
                    .ok_or(AccessViewPlanError::BoundaryMissing)?;
                let name = match operation.kind {
                    TerminalAccessorKind::Read => "read",
                    TerminalAccessorKind::Take => "take",
                    TerminalAccessorKind::Write => "write",
                    TerminalAccessorKind::Swap => "swap",
                };
                if !access.access().operation_names().contains(&name) {
                    return Err(AccessViewPlanError::OperationNotAdmitted);
                }
                let Some(parameter) = boundary.structural_parameters.first() else {
                    return Err(AccessViewPlanError::BoundaryCarrierMismatch);
                };
                let expected_access = if operation.kind == TerminalAccessorKind::Read {
                    StructuralAccess::SharedBorrow
                } else {
                    StructuralAccess::MutableBorrow
                };
                if parameter.structural_type != accessor_leaf || parameter.access != expected_access
                {
                    return Err(AccessViewPlanError::BoundaryCarrierMismatch);
                }
                let signature_matches =
                    accessor_signature_matches(declarations, boundary, operation.kind, &value_leaf);
                if !signature_matches {
                    return Err(AccessViewPlanError::OperationSignatureMismatch);
                }
            }
        }
        if slots.len()
            != plan
                .placement
                .access()
                .plan()
                .entries()
                .iter()
                .filter(|entry| {
                    !matches!(entry.access(), access_vocabulary::FieldAccess::Inaccessible)
                })
                .count()
            || view_fields.len() != plan.fields.len()
        {
            return Err(AccessViewPlanError::FieldSlotMismatch);
        }
    }
    Ok(())
}

fn accessor_signature_matches(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    kind: TerminalAccessorKind,
    leaf: &StructuralFieldType,
) -> bool {
    use terminal_psi::BoundaryParameterKind::{Scalar, Structural};
    if boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
        || boundary.completion != semantic_vocabulary::BoundaryCompletion::NormalReturn
    {
        return false;
    }
    let consumes = matches!(
        kind,
        TerminalAccessorKind::Write | TerminalAccessorKind::Swap
    );
    let returns = kind != TerminalAccessorKind::Write;
    if let Some(scalar) = leaf.scalar_type() {
        let expected_parameters: &[_] = if consumes {
            &[Structural, Scalar]
        } else {
            &[Structural]
        };
        return boundary.parameter_order == expected_parameters
            && boundary.structural_parameters.len() == 1
            && boundary.scalar_parameters.as_slice()
                == if consumes {
                    std::slice::from_ref(&scalar)
                } else {
                    &[]
                }
            && boundary.result
                == if returns {
                    BoundaryMachineResult::Scalar(scalar.into())
                } else {
                    BoundaryMachineResult::Unit
                };
    }
    let Some(value) = leaf
        .as_structural()
        .and_then(|id| find_declaration(declarations, id))
    else {
        return false;
    };
    if kind == TerminalAccessorKind::Read && !value.is_copyable() {
        return false;
    }
    let expected_parameters: &[_] = if consumes {
        &[Structural, Structural]
    } else {
        &[Structural]
    };
    if boundary.parameter_order != expected_parameters
        || !boundary.scalar_parameters.is_empty()
        || boundary.structural_parameters.len() != expected_parameters.len()
    {
        return false;
    }
    if consumes {
        let argument = &boundary.structural_parameters[1];
        if argument.structural_type != value.id
            || argument.access != StructuralAccess::Owned
            || argument.multiplicity != value.multiplicity
        {
            return false;
        }
    }
    if returns {
        matches!(&boundary.result, BoundaryMachineResult::Structural(result)
            if result.structural_type == value.id && result.multiplicity == value.multiplicity
            && result.qualifications.is_empty() && result.projected_qualifications.is_empty())
    } else {
        boundary.result == BoundaryMachineResult::Unit
    }
}

pub fn validate_access_view_plans(module: &TerminalModule) -> Result<(), AccessViewPlanError> {
    validate_access_view_catalog(
        &module.types.structural_types,
        &module.identities,
        &module.access.access_view_plans,
        &module.interfaces.boundary_machines,
    )?;
    let mut carriers = module
        .access
        .access_view_plans
        .iter()
        .enumerate()
        .map(|(plan_index, plan)| (plan.carrier, plan_index))
        .collect::<Vec<_>>();
    if carriers.len() > 1 && !carriers.is_sorted_by_key(|(carrier, _)| *carrier) {
        carriers.sort_unstable_by_key(|(carrier, _)| *carrier);
    }
    // The encoding page fixes one canonical order for this roster; strict
    // order also rejects a second row for the same structural formal.
    if let Some(pair) = module.access.access_view_inputs.windows(2).find(|pair| {
        (pair[0].machine, pair[0].runtime_position) >= (pair[1].machine, pair[1].runtime_position)
    }) {
        return Err(AccessViewPlanError::InputOutOfOrder {
            machine: pair[1].machine,
            runtime_position: pair[1].runtime_position,
        });
    }
    for input in &module.access.access_view_inputs {
        let parameter = crate::access_view_input_parameter(module, input)
            .map_err(|_| AccessViewPlanError::InputPlanMismatch)?;
        let plan_idx = find_carrier_plan_index(&carriers, parameter.structural_type)
            .ok_or(AccessViewPlanError::InputPlanMismatch)?;
        let plan = &module.access.access_view_plans[plan_idx];
        if (
            input.view_identity,
            input.policy_identity,
            input.policy_plan_machine_identity,
            input.schema_identity,
            input.placement_commitment,
            input.placement_report_fingerprint,
        ) != (
            plan.view_identity,
            plan.policy_identity,
            plan.policy_plan_machine_identity,
            plan.schema_identity,
            plan.placement.content_interpretation().commitment(),
            plan.placement.identity().compatibility_fingerprint(),
        ) {
            return Err(AccessViewPlanError::InputPlanMismatch);
        }
    }
    if carriers.is_empty() {
        return Ok(());
    }
    for machine in &module.machines {
        for (runtime_position, parameter) in machine.structural_parameters.iter().enumerate() {
            if parameter.access != StructuralAccess::Owned
                && find_carrier_plan_index(&carriers, parameter.structural_type).is_some()
                && !u32::try_from(runtime_position)
                    .ok()
                    .is_some_and(|position| {
                        contains_access_view_input(
                            &module.access.access_view_inputs,
                            (machine.id, position),
                        )
                    })
            {
                return Err(AccessViewPlanError::InputMissing {
                    machine: machine.id,
                    runtime_position,
                });
            }
        }
    }
    Ok(())
}

fn push_non_erased_structural_fields(
    rows: &[terminal_psi::StructuralFieldDeclaration],
    pending: &mut Vec<StructuralTypeId>,
) {
    for field in rows {
        if !field.relevance.is_erased()
            && let Some(child) = field.field_type.as_structural()
        {
            pending.push(child);
        }
    }
}

pub fn contains_access_carrier(module: &TerminalModule, root: StructuralTypeId) -> bool {
    contains_access_carrier_in_catalog(
        &module.types.structural_types,
        &module.access.access_view_plans,
        root,
    )
}

pub(crate) fn visit_non_erased_child_types(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    mut visit: impl FnMut(StructuralTypeId),
) {
    match &declaration.shape {
        StructuralTypeShape::Record {
            storage:
                terminal_psi::StructuralRecordStorage::AccessView(_)
                | terminal_psi::StructuralRecordStorage::Accessor(_),
            ..
        } => {}
        StructuralTypeShape::Record { fields: rows, .. } => {
            for field in rows {
                if !field.relevance.is_erased()
                    && let Some(child) = field.field_type.as_structural()
                {
                    visit(child);
                }
            }
        }
        StructuralTypeShape::Mixed {
            fields: rows,
            cases,
        }
        | StructuralTypeShape::TargetSum {
            fields: rows,
            cases,
            ..
        } => {
            for field in rows {
                if !field.relevance.is_erased()
                    && let Some(child) = field.field_type.as_structural()
                {
                    visit(child);
                }
            }
            for case in cases {
                for field in &case.fields {
                    if !field.relevance.is_erased()
                        && let Some(child) = field.field_type.as_structural()
                    {
                        visit(child);
                    }
                }
            }
        }
        StructuralTypeShape::Sum { cases } => {
            for case in cases {
                for field in &case.fields {
                    if !field.relevance.is_erased()
                        && let Some(child) = field.field_type.as_structural()
                    {
                        visit(child);
                    }
                }
            }
        }
        StructuralTypeShape::FixedArray { element, length } if length.literal() != Some(0) => {
            visit(*element);
        }
        StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::TypeParameter => {}
    }
}

pub(crate) fn compute_access_carrier_table(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    plans: &[terminal_psi::TerminalAccessViewPlan],
) -> Box<[bool]> {
    let type_count = types.len();
    if type_count == 0 {
        return Box::default();
    }
    let mut has_access = vec![false; type_count];
    let mut queue: Vec<usize> = Vec::new();
    let mut in_degree = vec![0u32; type_count];

    for plan in plans {
        if let Some(position) = types.unique_position(plan.carrier)
            && !has_access[position]
        {
            has_access[position] = true;
            queue.push(position);
        }
        for field in &plan.fields {
            if let Some(position) = types.unique_position(field.accessor)
                && !has_access[position]
            {
                has_access[position] = true;
                queue.push(position);
            }
        }
    }

    let declarations = types.types();
    for (position, declaration) in declarations.iter().enumerate() {
        let is_direct_storage = matches!(
            declaration.shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            }
        );
        if types.unique_position(declaration.id) != Some(position) || is_direct_storage {
            if !has_access[position] {
                has_access[position] = true;
                queue.push(position);
            }
            continue;
        }
        let mut missing_or_duplicate_child = false;
        visit_non_erased_child_types(declaration, |child| {
            if let Some(child_position) = types.unique_position(child) {
                in_degree[child_position] += 1;
            } else {
                missing_or_duplicate_child = true;
            }
        });
        if missing_or_duplicate_child && !has_access[position] {
            has_access[position] = true;
            queue.push(position);
        }
    }

    let mut offsets = vec![0u32; type_count + 1];
    for child_position in 0..type_count {
        offsets[child_position + 1] = offsets[child_position] + in_degree[child_position];
    }
    let total_edges = offsets[type_count] as usize;
    let mut rev_edges = vec![0u32; total_edges];
    let mut cursors = offsets[..type_count].to_vec();

    for (position, declaration) in declarations.iter().enumerate() {
        let is_direct_storage = matches!(
            declaration.shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            }
        );
        if types.unique_position(declaration.id) != Some(position) || is_direct_storage {
            continue;
        }
        let parent_raw = u32::try_from(position).expect("structural type count exceeds u32");
        visit_non_erased_child_types(declaration, |child| {
            if let Some(child_position) = types.unique_position(child) {
                let write_index = cursors[child_position] as usize;
                cursors[child_position] += 1;
                rev_edges[write_index] = parent_raw;
            }
        });
    }

    let mut queue_head = 0usize;
    while queue_head < queue.len() {
        let child_position = queue[queue_head];
        queue_head += 1;
        let edge_start = offsets[child_position] as usize;
        let edge_end = offsets[child_position + 1] as usize;
        for &parent_raw in &rev_edges[edge_start..edge_end] {
            let parent_position = parent_raw as usize;
            if !has_access[parent_position] {
                has_access[parent_position] = true;
                queue.push(parent_position);
            }
        }
    }

    has_access.into_boxed_slice()
}

pub fn contains_access_carrier_in_analyses(
    analyses: &crate::ModuleAnalyses<'_>,
    root: StructuralTypeId,
) -> bool {
    let module = analyses.module();
    let types = analyses.types();
    let Some(position) = types.unique_position(root) else {
        return true;
    };
    if module.access.access_view_plans.is_empty() && !analyses.has_access_storage_or_missing_child()
    {
        return false;
    }
    analyses.access_carrier_types()[position]
}

pub(crate) fn contains_access_carrier_in_catalog(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    plans: &[terminal_psi::TerminalAccessViewPlan],
    root: StructuralTypeId,
) -> bool {
    let strictly_increasing = declarations.windows(2).all(|pair| pair[0].id < pair[1].id);
    let mut pending = vec![root];
    let mut visited = SmallU64Set::default();
    while let Some(identity) = pending.pop() {
        if !visited.insert(identity.get()) {
            continue;
        }
        if plans.iter().any(|plan| {
            plan.carrier == identity || plan.fields.iter().any(|field| field.accessor == identity)
        }) {
            return true;
        }
        let Some(declaration) =
            find_unique_declaration(declarations, identity, strictly_increasing)
        else {
            return true;
        };
        match &declaration.shape {
            StructuralTypeShape::Record {
                storage:
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            } => return true,
            StructuralTypeShape::Record { fields: rows, .. } => {
                push_non_erased_structural_fields(rows, &mut pending);
            }
            StructuralTypeShape::Mixed {
                fields: rows,
                cases,
            }
            | StructuralTypeShape::TargetSum {
                fields: rows,
                cases,
                ..
            } => {
                push_non_erased_structural_fields(rows, &mut pending);
                for case in cases {
                    push_non_erased_structural_fields(&case.fields, &mut pending);
                }
            }
            StructuralTypeShape::Sum { cases } => {
                for case in cases {
                    push_non_erased_structural_fields(&case.fields, &mut pending);
                }
            }
            StructuralTypeShape::FixedArray { element, length } if length.literal() != Some(0) => {
                pending.push(*element)
            }
            StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    false
}

#[cfg(test)]
mod input_order_tests;

#[cfg(test)]
mod small_u64_set_tests {
    use super::SmallU64Set;

    #[test]
    fn small_u64_set_handles_inline_overflow_and_clear() {
        let mut set = SmallU64Set::default();
        for id in [0u64, 1, 63, 64, 128, 255] {
            assert!(set.insert(id));
        }
        assert!(set.overflow_slots.is_none());
        assert_eq!(set.len(), 6);
        assert!(!set.insert(128));
        for step in (0..40u64).rev() {
            assert!(set.insert(1_000 + step * 5));
        }
        assert!(set.overflow_slots.as_ref().is_some_and(|s| s.len() >= 64));
        assert_eq!(set.len(), 46);
        assert!(!set.insert(1_000 + 20 * 5));
        set.clear();
        assert_eq!(set.len(), 0);
        assert!(set.insert(128));
        assert!(set.insert(1_000 + 20 * 5));
    }
}

#[cfg(test)]
mod target_sum_access_tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredRecordStorage, IntegerSign, IntegerType, ScalarType, StructuralCaseId,
        StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralMultiplicity, StructuralRecordStorage,
        StructuralSumStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn decl(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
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

    fn struct_field(id: u64, child: u64, erased: bool) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: if erased {
                BindingRelevance::Erased
            } else {
                BindingRelevance::Relevant
            },
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
            storage: None,
        }
    }

    #[test]
    fn contains_access_carrier_inspects_target_sum_fields_and_cases() {
        let plain = decl(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        );
        let access_carrier = decl(
            2,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
            },
        );
        let plain_target_sum = decl(
            3,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![struct_field(1, 1, false)],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(10),
                    fields: vec![struct_field(2, 1, false)],
                }],
            },
        );
        let direct_field_carrier = decl(
            4,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![struct_field(3, 2, false)],
                cases: Vec::new(),
            },
        );
        let case_field_carrier = decl(
            5,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(11),
                    fields: vec![struct_field(4, 2, false)],
                }],
            },
        );
        let erased_only = decl(
            6,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![struct_field(5, 2, true)],
                cases: Vec::new(),
            },
        );
        let declarations = [
            plain,
            access_carrier,
            plain_target_sum,
            direct_field_carrier,
            case_field_carrier,
            erased_only,
        ];
        assert!(!contains_access_carrier_in_catalog(
            &declarations,
            &[],
            StructuralTypeId::new(3).unwrap()
        ));
        assert!(contains_access_carrier_in_catalog(
            &declarations,
            &[],
            StructuralTypeId::new(4).unwrap()
        ));
        assert!(contains_access_carrier_in_catalog(
            &declarations,
            &[],
            StructuralTypeId::new(5).unwrap()
        ));
        assert!(!contains_access_carrier_in_catalog(
            &declarations,
            &[],
            StructuralTypeId::new(6).unwrap()
        ));
    }

    #[test]
    fn validate_access_view_catalog_rejects_erased_view_and_schema_fields() {
        use access_vocabulary::{BoundaryReach, FieldAccess, StablePermissions};
        use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};
        use terminal_psi::{
            TerminalAccessFieldPlan, TerminalAccessViewPlan, TerminalIdentityTableBuilder,
        };

        let mut identities = TerminalIdentityTableBuilder::default();
        let policy_id = identities.intern("Policy");
        let schema_id = identities.intern("Schema");
        let view_id = identities.intern(&terminal_psi::canonical_access_view_identity(
            "Policy", "Schema",
        ));
        let plan_machine_id = identities.intern("plan_machine");
        let field_name = identities.intern("word");
        let identities = identities.build();

        let layout = LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: vec![LayoutFieldEntryReport {
                field: "word".into(),
                member_identity: None,
                placement: LayoutPlacementReport::At { offset: 0 },
            }],
            offsets: None,
            size: Some(4),
            align: 4,
        };
        let mut access = access_admission::AccessFields::inaccessible(&layout).unwrap();
        access
            .set(
                access.key_at(0).unwrap(),
                FieldAccess::Stable {
                    transfer_width_bits: 32,
                    operations: StablePermissions {
                        read: true,
                        ..Default::default()
                    },
                    exposure: access_vocabulary::AccessExposure::Exported,
                },
            )
            .unwrap();
        let placement =
            access_admission::validate_placement(layout, access, BoundaryReach::default()).unwrap();
        let accessor_id = StructuralTypeId::new(3).unwrap();
        let base_decls = |view_erased: bool, schema_erased: bool| {
            vec![
                decl(
                    1,
                    StructuralTypeShape::Record {
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: field_name,
                            relevance: if schema_erased {
                                BindingRelevance::Erased
                            } else {
                                BindingRelevance::Relevant
                            },
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                            )),
                            storage: None,
                        }],
                        storage: StructuralRecordStorage::Packed,
                    },
                ),
                decl(
                    2,
                    StructuralTypeShape::Record {
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: StructuralFieldId::new(2).unwrap(),
                            identity: field_name,
                            relevance: if view_erased {
                                BindingRelevance::Erased
                            } else {
                                BindingRelevance::Relevant
                            },
                            field_type: StructuralFieldType::Structural(accessor_id),
                            storage: Some(AuthoredFieldStorage::Direct { byte_offset: 0 }),
                        }],
                        storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                            byte_size: 4,
                            byte_alignment: 4,
                        }),
                    },
                ),
                decl(
                    3,
                    StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                            byte_size: 4,
                            byte_alignment: 1,
                        }),
                    },
                ),
            ]
        };
        let plans = [TerminalAccessViewPlan {
            carrier: StructuralTypeId::new(2).unwrap(),
            schema: StructuralTypeId::new(1).unwrap(),
            view_identity: view_id,
            policy_identity: policy_id,
            policy_plan_machine_identity: plan_machine_id,
            schema_identity: schema_id,
            placement,
            fields: vec![TerminalAccessFieldPlan {
                access_slot: 0,
                view_field: field_name,
                schema_field: field_name,
                accessor: accessor_id,
                operations: Vec::new(),
            }],
        }];
        assert_eq!(
            validate_access_view_catalog(&base_decls(false, false), &identities, &plans, &[]),
            Ok(())
        );
        assert_eq!(
            validate_access_view_catalog(&base_decls(true, false), &identities, &plans, &[]),
            Err(AccessViewPlanError::ViewFieldMismatch)
        );
        assert_eq!(
            validate_access_view_catalog(&base_decls(false, true), &identities, &plans, &[]),
            Err(AccessViewPlanError::SchemaFieldMismatch)
        );
    }

    #[test]
    fn access_carrier_table_matches_catalog_walk_across_edge_cases() {
        let mut module = TerminalModule::declarations();
        let make_decl =
            |raw_id: u64, shape: StructuralTypeShape| terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: StructuralTypeId::new(raw_id).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
                requires: Vec::new(),
            };
        let struct_field = |raw_field: u64, target_type: u64| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(raw_field).unwrap(),
            identity: TerminalIdentityIndex(raw_field as u32),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(
                StructuralTypeId::new(target_type).unwrap(),
            ),
            storage: None,
        };
        let record = |raw_id: u64, fields: Vec<StructuralFieldDeclaration>| {
            make_decl(
                raw_id,
                StructuralTypeShape::Record {
                    fields,
                    storage: StructuralRecordStorage::Packed,
                },
            )
        };
        let id = |raw_id: u64| StructuralTypeId::new(raw_id).unwrap();

        // 1 <-> 2 clean cycle; 3 -> 4 -> 3 cycle where 4 reaches AccessView(5);
        // 6 has zero-length FixedArray of AccessView(5) (clean);
        // 7 has non-zero FixedArray of AccessView(5) (carrier);
        // 8 references missing type 99 (fail-closed true);
        // 9 is duplicated (fail-closed true);
        // 10 wraps duplicate 9 (fail-closed true);
        // 11 is referenced as plan.carrier, 12 wraps plan accessor 13.
        module.types.structural_types.extend([
            record(1, vec![struct_field(1, 2)]),
            record(2, vec![struct_field(2, 1)]),
            record(3, vec![struct_field(3, 4)]),
            record(4, vec![struct_field(4, 3), struct_field(5, 5)]),
            make_decl(
                5,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
            make_decl(
                6,
                StructuralTypeShape::FixedArray {
                    element: id(5),
                    length: terminal_psi::ArrayExtent::Literal(0),
                },
            ),
            make_decl(
                7,
                StructuralTypeShape::FixedArray {
                    element: id(5),
                    length: terminal_psi::ArrayExtent::Literal(2),
                },
            ),
            record(8, vec![struct_field(8, 99)]),
            record(9, Vec::new()),
            record(9, Vec::new()),
            record(10, vec![struct_field(10, 9)]),
            record(11, Vec::new()),
            record(12, vec![struct_field(12, 13)]),
            record(13, Vec::new()),
        ]);
        let layout = layout_plans::LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: vec![layout_plans::LayoutFieldEntryReport {
                field: "word".into(),
                member_identity: None,
                placement: layout_plans::LayoutPlacementReport::At { offset: 0 },
            }],
            offsets: None,
            size: Some(8),
            align: 8,
        };
        let access = access_admission::AccessFields::inaccessible(&layout).unwrap();
        let placement = access_admission::validate_placement(
            layout,
            access,
            access_vocabulary::BoundaryReach::from_services([]),
        )
        .unwrap();
        module
            .access
            .access_view_plans
            .push(terminal_psi::TerminalAccessViewPlan {
                carrier: id(11),
                schema: id(1),
                view_identity: TerminalIdentityIndex::ABSENT,
                policy_identity: TerminalIdentityIndex::ABSENT,
                policy_plan_machine_identity: TerminalIdentityIndex::ABSENT,
                schema_identity: TerminalIdentityIndex::ABSENT,
                placement,
                fields: vec![terminal_psi::TerminalAccessFieldPlan {
                    access_slot: 0,
                    view_field: TerminalIdentityIndex::ABSENT,
                    schema_field: TerminalIdentityIndex::ABSENT,
                    accessor: id(13),
                    operations: Vec::new(),
                }],
            });

        let analyses = crate::ModuleAnalyses::new(&module).unwrap();
        for (raw_id, expected) in [
            (1, false),
            (2, false),
            (3, true),
            (4, true),
            (5, true),
            (6, false),
            (7, true),
            (8, true),
            (9, true),
            (10, true),
            (11, true),
            (12, true),
            (13, true),
            (99, true),
        ] {
            let actual_table = contains_access_carrier_in_analyses(&analyses, id(raw_id));
            let actual_walk = contains_access_carrier(&module, id(raw_id));
            assert_eq!(actual_table, expected, "type {raw_id} expected mismatch");
            assert_eq!(actual_table, actual_walk, "type {raw_id} walk mismatch");
        }
    }
}

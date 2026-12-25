// Support module for `calling_policy_plans`: materializes inline callback storage paths (`TerminalCallbackLayouts`) from Terminal declarations and verifies private callback slots do not overlap semantic fields or sibling slots.

use calling_conventions::{
    BoundaryCallbackLayout, CallbackDataGeometry, CallbackInlineFieldGeometry,
    CallbackSlotGeometry, LayoutPlanId, NativeParameterId, NativePlace,
    callback_layout_field_slot_id, callback_layout_slot_id, callback_requirement_id,
};
use native_binding_admission::layout::CallbackLayoutCoordinates;
use semantic_vocabulary::{
    AuthoredFieldStorage, ScalarApplicationId, StructuralFieldId, StructuralTypeId,
};
use target::TargetProfile;
use terminal_psi::{StructuralTypeShape, TerminalModule};
use terminal_semantics::{ReferenceRecordField, ReferenceStorageGeometry, StorageGeometryError};

pub struct CallbackStorageRoot {
    pub record: StructuralTypeId,
    pub parameter: NativeParameterId,
    pub formal_ordinal: u32,
    pub native_ordinal: u32,
}

pub struct MaterializedCallbackLayout {
    pub geometry: BoundaryCallbackLayout,
    pub coordinates: CallbackLayoutCoordinates,
}

pub struct TerminalCallbackLayouts<'module, Extents> {
    module: &'module TerminalModule,
    target: TargetProfile,
    extents: Extents,
    // Memoized record geometry and sorted `(StructuralTypeId, index)` lookup table so shared inline records are closed once.
    closed: Vec<ClosedRecord>,
    closed_by_record: Vec<(StructuralTypeId, usize)>,
}

struct ClosedRecord {
    geometry: CallbackDataGeometry,
    children: Vec<InlineChild>,
    slots: Vec<CallbackSlotGeometry>,
}

#[derive(Clone)]
struct InlineChild {
    field: StructuralFieldId,
    record: StructuralTypeId,
    identity: std::sync::Arc<str>,
    offset: u64,
    size: u64,
    alignment: u64,
}

impl<'module, Extents> TerminalCallbackLayouts<'module, Extents>
where
    Extents: FnMut(ScalarApplicationId) -> Result<u64, StorageGeometryError>,
{
    pub fn new(module: &'module TerminalModule, target: TargetProfile, extents: Extents) -> Self {
        Self {
            module,
            target,
            extents,
            closed: Vec::new(),
            closed_by_record: Vec::new(),
        }
    }

    pub fn for_parameter(
        &mut self,
        root: CallbackStorageRoot,
    ) -> Result<Vec<MaterializedCallbackLayout>, String> {
        let mut output = Vec::new();
        if !callback_storage_has_slots(self.module, self.target, root.record)? {
            return Ok(output);
        }
        let root_index = self.close_record(root.record)?;
        let geometry = self.closed[root_index].geometry.clone();
        self.walk(
            &root,
            &geometry,
            root.record,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut output,
        )?;
        if output.len() > 1 {
            if !output
                .is_sorted_by(|left, right| left.geometry.destination <= right.geometry.destination)
            {
                output.sort_unstable_by(|left, right| {
                    left.geometry.destination.cmp(&right.geometry.destination)
                });
            }
            if output
                .windows(2)
                .any(|pair| pair[0].geometry.destination == pair[1].geometry.destination)
            {
                return Err("canonical callback storage repeats one exact inline path".into());
            }
        }
        Ok(output)
    }

    fn close_record(&mut self, record: StructuralTypeId) -> Result<usize, String> {
        if let Ok(lookup_index) = self
            .closed_by_record
            .binary_search_by_key(&record, |&(closed_record, _)| closed_record)
        {
            return Ok(self.closed_by_record[lookup_index].1);
        }
        let native = self
            .module
            .layouts
            .native_layouts
            .record(record)
            .ok_or("callback record lost its native layout association")?;
        let data_identity = self
            .module
            .identities
            .text(native.data_identity)
            .filter(|identity| !identity.is_empty())
            .ok_or("callback record has no complete nominal data identity")?;
        let nominal_fields = self.module.layouts.native_layouts.fields(native)?;
        let authored = native_binding_admission::layout::terminal_layout_identity(
            self.module,
            record,
            self.target,
        )?;
        let mut storage = ReferenceStorageGeometry::new(
            self.module.types.structural_types.iter(),
            &mut self.extents,
        )
        .with_target_carriers(Some(runtime_abi::target_carrier_layout(
            self.target.native_target(),
        )))
        .with_record_storage(native_binding_admission::layout::TerminalRecordStorage {
            module: self.module,
            target: self.target,
        });
        let (size, alignment) = storage.layout(record).map_err(|error| error.to_string())?;
        let fields = storage
            .record_fields(record)
            .map_err(|error| error.to_string())?;
        let mut natural_bytes = Vec::new();
        if authored.is_none() {
            natural_bytes.reserve(32 + fields.len() * 32);
            for quantity in [
                size,
                alignment,
                self.target.native_target().pointer_size as u64,
                self.target.native_target().pointer_alignment as u64,
            ] {
                natural_bytes.extend_from_slice(&quantity.to_le_bytes());
            }
        }
        let mut children = Vec::new();
        let mut occupied = Vec::new();
        let mut nominal_field_order: Option<Vec<(StructuralFieldId, usize)>> = None;
        for (field_index, field) in fields.into_iter().enumerate() {
            let nominal = if let Some(candidate) = nominal_fields
                .get(field_index)
                .filter(|nominal| nominal.field == field.declaration.id)
            {
                candidate
            } else {
                let order = nominal_field_order.get_or_insert_with(|| {
                    let mut rows: Vec<(StructuralFieldId, usize)> = nominal_fields
                        .iter()
                        .enumerate()
                        .map(|(nominal_index, nominal)| (nominal.field, nominal_index))
                        .collect();
                    if !rows.is_sorted_by_key(|&(field_id, _)| field_id) {
                        rows.sort_unstable_by_key(|&(field_id, _)| field_id);
                    }
                    rows
                });
                let lookup_index = order
                    .binary_search_by_key(&field.declaration.id, |&(field_id, _)| field_id)
                    .map_err(|_| "callback field lost its exact nominal declaration association")?;
                &nominal_fields[order[lookup_index].1]
            };
            let identity = self
                .module
                .identities
                .text(nominal.declaration_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or("callback field has no complete nominal declaration identity")?;
            if authored.is_none() {
                let offset = field
                    .byte_offset
                    .ok_or("natural callback record has fragmented field storage")?;
                natural_bytes.extend_from_slice(&(identity.len() as u64).to_le_bytes());
                natural_bytes.extend_from_slice(identity.as_bytes());
                for quantity in [offset, field.byte_size, field.byte_alignment] {
                    natural_bytes.extend_from_slice(&quantity.to_le_bytes());
                }
            }
            if let Some(child) = field.declaration.field_type.as_structural()
                && self
                    .module
                    .structural_type(child)
                    .is_some_and(|child| matches!(child.shape, StructuralTypeShape::Record { .. }))
                && callback_storage_has_slots(self.module, self.target, child)?
            {
                if field.repeated.is_some()
                    || matches!(field.storage, Some(AuthoredFieldStorage::Fragmented(_)))
                {
                    return Err(
                        "callback inline record does not have one direct field placement".into(),
                    );
                }
                children.push(InlineChild {
                    field: field.declaration.id,
                    record: child,
                    identity: std::sync::Arc::from(identity),
                    offset: field
                        .byte_offset
                        .ok_or("callback inline field has no direct byte offset")?,
                    size: field.byte_size,
                    alignment: field.byte_alignment,
                });
            }
            push_occupied_field_bits(&field, size, &mut occupied)?;
        }
        let (layout, policy) = match &authored {
            Some(authored) => (
                authored.data_layout,
                Some(std::sync::Arc::from(authored.policy_identity)),
            ),
            None => (
                LayoutPlanId::new(calling_conventions::callback_nominal_report_fingerprint(
                    b"omega.callback-natural-data-layout.v1",
                    &[data_identity.as_bytes(), &natural_bytes],
                ))
                .ok_or("callback natural layout has an absent identity")?,
                None,
            ),
        };
        let geometry = CallbackDataGeometry {
            identity: std::sync::Arc::from(data_identity),
            policy,
            layout,
            size,
            alignment,
        };
        let mut slots: Vec<CallbackSlotGeometry> = Vec::new();
        if let Some(authored) = authored {
            let pointer = self.target.native_target();
            let demand_count = authored.realization.report.private_callback_demands.len();
            slots.reserve(demand_count);
            let mut occupied_slot_ranges: Vec<(u64, u64)> = Vec::new();
            let mut seen_slot_ids = Vec::with_capacity(demand_count);
            let mut seen_requirements = Vec::with_capacity(demand_count);
            for demand in &authored.realization.report.private_callback_demands {
                if demand.layout_subject_identity != authored.policy_identity
                    || demand.slot_application.layout_identity.as_ref() != authored.policy_identity
                    || demand.slot_application.semantic_identity.as_ref()
                        != authored.semantic_identity
                    || demand.callback_requirement_identity.as_str()
                        != demand.slot_application.requirement_identity.as_ref()
                {
                    return Err("callback slot changed its exact semantic, policy or requirement application".into());
                }
                let ranges = layout_plans::validate_private_callback_placements(
                    &demand.placements,
                    pointer.pointer_size as u64,
                    pointer.pointer_alignment as u64,
                    size,
                    alignment,
                )?;
                if occupied.iter().any(|occupied| {
                    ranges
                        .iter()
                        .any(|&(start, end)| occupied.overlaps(start, end))
                }) {
                    return Err("callback slot overlaps semantic field storage".into());
                }
                if ranges.iter().any(|&(start, end)| {
                    disjoint_bit_ranges_overlap(&occupied_slot_ranges, start, end)
                }) {
                    return Err("canonical callback private slots overlap".into());
                }
                let slot = callback_layout_slot_id(authored.slot_layout, &demand.slot_identity);
                let requirement = callback_requirement_id(&demand.callback_requirement_identity);
                let slot_insert_index = match seen_slot_ids.binary_search(&slot) {
                    Ok(_) => {
                        return Err(
                            "canonical callback nominal slot or requirement identity collides"
                                .into(),
                        );
                    }
                    Err(insert_index) => insert_index,
                };
                let requirement_insert_index = match seen_requirements
                    .binary_search_by_key(&requirement, |&(seen_requirement, _)| seen_requirement)
                {
                    Ok(existing_index) => {
                        let prior_slot_index: usize = seen_requirements[existing_index].1;
                        if *slots[prior_slot_index].requirement_identity
                            != demand.callback_requirement_identity
                        {
                            return Err(
                                "canonical callback nominal slot or requirement identity collides"
                                    .into(),
                            );
                        }
                        None
                    }
                    Err(insert_index) => Some(insert_index),
                };
                for &(start, end) in &ranges {
                    insert_sorted_bit_range(&mut occupied_slot_ranges, start, end);
                }
                seen_slot_ids.insert(slot_insert_index, slot);
                let next_slot_index = slots.len();
                if let Some(insert_index) = requirement_insert_index {
                    seen_requirements.insert(insert_index, (requirement, next_slot_index));
                }
                slots.push(CallbackSlotGeometry {
                    identity: std::sync::Arc::from(demand.slot_identity.as_str()),
                    policy: std::sync::Arc::from(demand.layout_subject_identity.as_str()),
                    requirement_identity: std::sync::Arc::from(
                        demand.callback_requirement_identity.as_str(),
                    ),
                    layout: authored.slot_layout,
                    slot,
                    requirement,
                    conformance_commitment: demand.slot_application.application_commitment,
                    placements: calling_conventions::PrivateCallbackPlacements::new(
                        &demand.placements,
                    ),
                    size: pointer.pointer_size as u64,
                    alignment: pointer.pointer_alignment as u64,
                });
            }
        }
        let index = self.closed.len();
        self.closed.push(ClosedRecord {
            geometry,
            children,
            slots,
        });
        if let Err(insert_index) = self
            .closed_by_record
            .binary_search_by_key(&record, |&(closed_record, _)| closed_record)
        {
            self.closed_by_record.insert(insert_index, (record, index));
        }
        Ok(index)
    }

    fn walk(
        &mut self,
        formal: &CallbackStorageRoot,
        root: &CallbackDataGeometry,
        record: StructuralTypeId,
        path: &mut Vec<CallbackInlineFieldGeometry>,
        active: &mut Vec<StructuralTypeId>,
        source_path: &mut Vec<StructuralFieldId>,
        output: &mut Vec<MaterializedCallbackLayout>,
    ) -> Result<(), String> {
        if active.contains(&record) || active.len() >= 128 {
            return Err("canonical callback inline path is recursive".into());
        }
        active.push(record);
        let index = self.close_record(record)?;
        let slot_count = self.closed[index].slots.len();
        if slot_count > 0 {
            let mut parent = root;
            let mut base_field_path = Vec::with_capacity(path.len());
            for field in path.iter() {
                base_field_path.push(callback_layout_field_slot_id(
                    parent.layout,
                    &field.identity,
                ));
                parent = &field.child;
            }
            for ordinal in 0..slot_count {
                let terminal = self.closed[index].slots[ordinal].clone();
                let mut field_path = Vec::with_capacity(base_field_path.len() + 1);
                field_path.extend_from_slice(&base_field_path);
                field_path.push(terminal.slot);
                let layout = BoundaryCallbackLayout::new(
                    formal.formal_ordinal,
                    formal.native_ordinal,
                    NativePlace::Field {
                        parameter: formal.parameter,
                        layout: root.layout,
                        field_path,
                    },
                    root.clone(),
                    path,
                    terminal,
                );
                layout.field_placements(self.target.native_target())?;
                output.push(MaterializedCallbackLayout {
                    coordinates: CallbackLayoutCoordinates {
                        destination: layout.destination.clone(),
                        root: formal.record,
                        fields: source_path.clone(),
                        terminal_record: record,
                        slot_ordinal: u32::try_from(ordinal)
                            .map_err(|_| "callback slot roster exceeds u32")?,
                    },
                    geometry: layout,
                });
            }
        }
        for ordinal in 0..self.closed[index].children.len() {
            let field = self.closed[index].children[ordinal].clone();
            let child = self.close_record(field.record)?;
            let geometry = self.closed[child].geometry.clone();
            if field.size != geometry.size || field.alignment != geometry.alignment {
                return Err("callback inline field differs from its exact child storage".into());
            }
            path.push(CallbackInlineFieldGeometry {
                identity: std::sync::Arc::clone(&field.identity),
                offset: field.offset,
                child: geometry,
            });
            source_path.push(field.field);
            self.walk(
                formal,
                root,
                field.record,
                path,
                active,
                source_path,
                output,
            )?;
            source_path.pop();
            path.pop();
        }
        active.pop();
        Ok(())
    }
}

pub fn callback_storage_has_slots(
    module: &TerminalModule,
    target: TargetProfile,
    record: StructuralTypeId,
) -> Result<bool, String> {
    terminal_semantics::callback_storage_has_slots(module, target.target_name(), record)
}

enum OccupiedBits {
    Contiguous {
        start: u64,
        end: u64,
    },
    Repeated {
        start: u64,
        element_size: u64,
        element_count: u64,
        stride: u64,
    },
}

impl OccupiedBits {
    fn overlaps(&self, start: u64, end: u64) -> bool {
        if start >= end {
            return false;
        }
        match *self {
            Self::Contiguous {
                start: occupied,
                end: occupied_end,
            } => occupied < occupied_end && occupied < end && start < occupied_end,
            Self::Repeated {
                start: occupied,
                element_size,
                element_count,
                stride,
            } => {
                if element_size == 0 || element_count == 0 || stride == 0 || end <= occupied {
                    return false;
                }
                // O(1) overlap check against the arithmetic progression of elements without expanding `element_count` (which can be near `u64::MAX / stride`).
                let last = ((end - 1 - occupied) / stride).min(element_count - 1);
                if start <= occupied {
                    return true;
                }
                let need_from_start = start - occupied;
                element_size > need_from_start || last > (need_from_start - element_size) / stride
            }
        }
    }
}

fn push_occupied_field_bits(
    field: &ReferenceRecordField<'_>,
    bound: u64,
    output: &mut Vec<OccupiedBits>,
) -> Result<(), String> {
    if let Some(AuthoredFieldStorage::Fragmented(fragments)) = field.storage {
        for fragment in fragments.fragments() {
            let end = fragment
                .container_byte_offset
                .checked_add(fragment.container_width_bits.div_ceil(8))
                .ok_or("callback transfer container extent overflows")?;
            if end > bound {
                return Err("callback transfer container exceeds its record".into());
            }
            let start = fragment
                .container_byte_offset
                .checked_mul(8)
                .and_then(|base| base.checked_add(fragment.destination_lsb))
                .ok_or("callback semantic fragment start overflows")?;
            let end = start
                .checked_add(fragment.width)
                .ok_or("callback semantic fragment end overflows")?;
            output.push(OccupiedBits::Contiguous { start, end });
        }
    } else {
        let start = field
            .byte_offset
            .ok_or("callback field lost its actual storage offset")?;
        if let Some(repeated) = field.repeated {
            if repeated.element_count != 0 && repeated.element_size != 0 {
                if repeated.element_stride < repeated.element_size {
                    return Err("callback repeated field has overlapping element storage".into());
                }
                let end = (repeated.element_count - 1)
                    .checked_mul(repeated.element_stride)
                    .and_then(|span| start.checked_add(span))
                    .and_then(|last| last.checked_add(repeated.element_size))
                    .ok_or("callback repeated field extent overflows")?;
                if end > bound {
                    return Err("callback repeated field exceeds its record".into());
                }
                output.push(OccupiedBits::Repeated {
                    start: start
                        .checked_mul(8)
                        .ok_or("callback semantic bit offset overflows")?,
                    element_size: repeated
                        .element_size
                        .checked_mul(8)
                        .ok_or("callback element bit extent overflows")?,
                    element_count: repeated.element_count,
                    stride: repeated
                        .element_stride
                        .checked_mul(8)
                        .ok_or("callback element bit stride overflows")?,
                });
            }
        } else if field.byte_size != 0 {
            let end = start
                .checked_add(field.byte_size)
                .ok_or("callback semantic field extent overflows")?;
            if end > bound {
                return Err("callback semantic field exceeds its record".into());
            }
            output.push(OccupiedBits::Contiguous {
                start: start
                    .checked_mul(8)
                    .ok_or("callback semantic bit offset overflows")?,
                end: end
                    .checked_mul(8)
                    .ok_or("callback semantic bit extent overflows")?,
            });
        }
    }
    Ok(())
}

fn disjoint_bit_ranges_overlap(sorted_ranges: &[(u64, u64)], start: u64, end: u64) -> bool {
    let insert_index = sorted_ranges.partition_point(|&(prior_start, _)| prior_start < start);
    let overlaps_prev = insert_index > 0
        && sorted_ranges[insert_index - 1].0 < end
        && start < sorted_ranges[insert_index - 1].1;
    let overlaps_next = insert_index < sorted_ranges.len()
        && sorted_ranges[insert_index].0 < end
        && start < sorted_ranges[insert_index].1;
    overlaps_prev || overlaps_next
}

fn insert_sorted_bit_range(sorted_ranges: &mut Vec<(u64, u64)>, start: u64, end: u64) {
    if sorted_ranges
        .last()
        .is_none_or(|&(last_start, _)| last_start <= start)
    {
        sorted_ranges.push((start, end));
        return;
    }
    let insert_index = sorted_ranges.partition_point(|&(prior_start, _)| prior_start < start);
    sorted_ranges.insert(insert_index, (start, end));
}

#[cfg(test)]
mod tests {
    use super::{OccupiedBits, disjoint_bit_ranges_overlap, insert_sorted_bit_range};

    #[test]
    fn sorted_disjoint_bit_ranges_detect_all_overlap_shapes() {
        let mut ranges = Vec::new();
        insert_sorted_bit_range(&mut ranges, 64, 128);
        insert_sorted_bit_range(&mut ranges, 192, 256);
        insert_sorted_bit_range(&mut ranges, 0, 32);
        assert_eq!(ranges, vec![(0, 32), (64, 128), (192, 256)]);

        // Adjacent non-overlapping gaps are accepted.
        assert!(!disjoint_bit_ranges_overlap(&ranges, 32, 64));
        assert!(!disjoint_bit_ranges_overlap(&ranges, 128, 192));
        assert!(!disjoint_bit_ranges_overlap(&ranges, 256, 320));

        // Partial overlaps with predecessor, successor, exact match, and enclosing.
        assert!(disjoint_bit_ranges_overlap(&ranges, 31, 64));
        assert!(disjoint_bit_ranges_overlap(&ranges, 32, 65));
        assert!(disjoint_bit_ranges_overlap(&ranges, 64, 128));
        assert!(disjoint_bit_ranges_overlap(&ranges, 80, 96));
        assert!(disjoint_bit_ranges_overlap(&ranges, 48, 200));
    }

    #[test]
    fn repeated_storage_preserves_padding_and_half_open_edges() {
        let occupied = OccupiedBits::Repeated {
            start: 8,
            element_size: 4,
            element_count: 3,
            stride: 16,
        };
        for (start, end, overlaps) in [
            (0, 8, false),
            (8, 12, true),
            (12, 24, false),
            (23, 25, true),
            (28, 40, false),
            (40, 44, true),
            (44, 52, false),
            (0, 52, true),
        ] {
            assert_eq!(occupied.overlaps(start, end), overlaps, "{start}..{end}");
        }
    }

    #[test]
    fn repeated_storage_queries_do_not_expand_the_element_count() {
        let count = u64::MAX / 16;
        let occupied = OccupiedBits::Repeated {
            start: 0,
            element_size: 8,
            element_count: count,
            stride: 16,
        };
        let last = (count - 1) * 16;
        assert!(occupied.overlaps(last, last + 8));
        assert!(!occupied.overlaps(last + 8, last + 16));
        assert!(!occupied.overlaps(last + 16, u64::MAX));
    }

    #[test]
    fn occupied_bits_overlap_handles_empty_inverted_zero_stride_and_u64_max() {
        let contiguous = OccupiedBits::Contiguous { start: 0, end: 100 };
        assert!(!contiguous.overlaps(50, 50));
        assert!(!contiguous.overlaps(50, 20));
        let inverted_contiguous = OccupiedBits::Contiguous { start: 64, end: 32 };
        assert!(!inverted_contiguous.overlaps(0, 128));

        let zero_stride = OccupiedBits::Repeated {
            start: 0,
            element_size: 8,
            element_count: 4,
            stride: 0,
        };
        assert!(!zero_stride.overlaps(0, 8));

        let near_max = OccupiedBits::Repeated {
            start: u64::MAX - 24,
            element_size: 8,
            element_count: 2,
            stride: 16,
        };
        assert!(near_max.overlaps(u64::MAX - 8, u64::MAX));
        assert!(!near_max.overlaps(u64::MAX - 16, u64::MAX - 8));
    }
}

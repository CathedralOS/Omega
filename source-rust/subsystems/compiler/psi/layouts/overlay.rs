// Sparse bit-coordinate mapping (`OverlayFields`) between logical scalar bits and group-local physical bit indices for overlay agreement checks.

use crate::{StructuralFieldType, StructuralTypeDeclaration, TargetLayoutRealization};
use semantic_vocabulary::{AuthoredFieldStorage, ScalarType, StructuralFieldId, StructuralTypeId};
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlayField {
    pub record: StructuralTypeId,
    pub field: StructuralFieldId,
    pub scalar: ScalarType,
    pub bits: Arc<[usize]>,
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct OverlayFields {
    groups: Vec<Vec<OverlayField>>,
    // Sorted by `(record, field)` once `finish()` runs; `group()` binary-searches this slice.
    members: Vec<((StructuralTypeId, StructuralFieldId), usize)>,
}

impl OverlayFields {
    pub fn add(
        &mut self,
        record: &StructuralTypeDeclaration,
        layout: &TargetLayoutRealization,
    ) -> Result<(), &'static str> {
        if layout.overlay_members.is_empty() {
            return Ok(());
        }
        if !record.requires.is_empty() {
            return Err("overlay writes need proof of the record requirements");
        }
        let sorted_members;
        let members = if layout
            .overlay_members
            .is_sorted_by_key(|member| (member.group, member.field))
        {
            layout.overlay_members.as_slice()
        } else {
            let mut cloned = layout.overlay_members.clone();
            cloned.sort_unstable_by_key(|member| (member.group, member.field));
            sorted_members = cloned;
            sorted_members.as_slice()
        };
        let mut coordinates = Vec::new();
        let mut fields = Vec::new();
        for group in members.chunk_by(|a, b| a.group == b.group) {
            coordinates.clear();
            fields.clear();
            for member in group {
                let field = record
                    .shape
                    .fields()
                    .find(|f| f.id == member.field)
                    .ok_or("missing overlay field")?;
                let StructuralFieldType::Scalar(ScalarType::Integer(integer)) = field.field_type
                else {
                    return Err("overlay access needs proof of the member's scalar validity");
                };
                let width = integer
                    .bits()
                    .filter(|width| *width <= 128 && !integer.is_address())
                    .ok_or("unsupported overlay integer width")?;
                let storage = find_placement_field(&layout.fields, field.id)
                    .and_then(|placement| {
                        placement
                            .storage
                            .for_target_byte_order(layout.little_endian)
                    })
                    .ok_or("missing overlay field placement")?;
                let mut addresses = Vec::with_capacity(usize::from(width));
                for bit in 0..u64::from(width) {
                    let (byte, shift) = match &storage {
                        AuthoredFieldStorage::Direct { byte_offset } => {
                            let index = if layout.little_endian {
                                bit / 8
                            } else {
                                u64::from(width).div_ceil(8) - 1 - bit / 8
                            };
                            (byte_offset.checked_add(index), bit % 8)
                        }
                        AuthoredFieldStorage::Fragmented(recipe) => {
                            // Installation has translated big-endian fragments to physical bytes.
                            let f = recipe
                                .fragments()
                                .iter()
                                .find(|f| {
                                    bit.checked_sub(f.source_lsb).is_some_and(|i| i < f.width)
                                })
                                .ok_or("overlay field has an unmapped source bit")?;
                            let destination = f
                                .destination_lsb
                                .checked_add(bit - f.source_lsb)
                                .ok_or("overlay bit offset overflows")?;
                            (
                                f.container_byte_offset.checked_add(destination / 8),
                                destination % 8,
                            )
                        }
                        AuthoredFieldStorage::Scalar { .. }
                        | AuthoredFieldStorage::Repeated { .. } => {
                            return Err("overlay member has no scalar bit placement");
                        }
                    };
                    let address = u128::from(byte.ok_or("overlay byte offset overflows")?) * 8
                        + u128::from(shift);
                    coordinates.push(address);
                    addresses.push(address);
                }
                fields.push((member.field, ScalarType::Integer(integer), addresses));
            }
            if coordinates.windows(2).any(|pair| pair[0] >= pair[1]) {
                if !coordinates.is_sorted() {
                    coordinates.sort_unstable();
                }
                coordinates.dedup();
            }
            // Compress physical bit addresses into dense 0..coordinates.len() indices
            // so sparse placements cost space proportional to touched bits rather than
            // total record bit width; contiguous runs hit directly via `bit - first`.
            let first_coord = coordinates.first().copied();
            let last_coord = coordinates.last().copied();
            let index = self.groups.len();
            let mut placed = Vec::with_capacity(fields.len());
            for (field, scalar, addresses) in fields.drain(..) {
                let bits = addresses
                    .into_iter()
                    .map(|bit| {
                        if let (Some(first), Some(last)) = (first_coord, last_coord) {
                            if bit < first || bit > last {
                                return Err("overlay bit missing from its group");
                            }
                            if bit == first {
                                return Ok(0);
                            }
                            let last_index = coordinates.len() - 1;
                            if bit == last {
                                return Ok(last_index);
                            }
                            if last_index <= 1 {
                                return Err("overlay bit missing from its group");
                            }
                            if let Ok(offset) = usize::try_from(bit - first)
                                && coordinates.get(offset) == Some(&bit)
                            {
                                return Ok(offset);
                            }
                            return coordinates[1..last_index]
                                .binary_search(&bit)
                                .map(|offset| 1 + offset)
                                .map_err(|_| "overlay bit missing from its group");
                        }
                        Err("overlay bit missing from its group")
                    })
                    .collect::<Result<_, _>>()?;
                self.members.push(((record.id, field), index));
                placed.push(OverlayField {
                    record: record.id,
                    field,
                    scalar,
                    bits,
                });
            }
            self.groups.push(placed);
        }
        Ok(())
    }

    pub fn finish(&mut self) -> Result<(), &'static str> {
        if self.members.len() > 1 && !self.members.windows(2).all(|p| p[0].0 < p[1].0) {
            if !self.members.is_sorted() {
                self.members.sort_unstable();
            }
            if self.members.windows(2).any(|p| p[0].0 == p[1].0) {
                return Err("overlay field belongs to multiple groups");
            }
        }
        Ok(())
    }

    /// A constructor must supply identical values for each bit requested by
    /// several fields. Bits with only one owner impose no extra premise.
    pub fn check_values(
        &self,
        mut value: impl FnMut(StructuralFieldId) -> Option<u128>,
    ) -> Result<(), &'static str> {
        if self.groups.is_empty() {
            return Ok(());
        }
        let mut uses = Vec::new();
        for group in &self.groups {
            uses.clear();
            let bit_count: usize = group.iter().map(|field| field.bits.len()).sum();
            uses.reserve(bit_count);
            uses.extend(group.iter().flat_map(|field| {
                field
                    .bits
                    .iter()
                    .enumerate()
                    .map(move |(bit_index, &bit)| (bit, field.field, bit_index))
            }));
            if uses.len() > 1 && !uses.is_sorted() {
                uses.sort_unstable();
            }
            for owners in uses
                .chunk_by(|a, b| a.0 == b.0)
                .filter(|owners| owners.len() > 1)
            {
                let mut expected = None;
                for &(_, field, bit_index) in owners {
                    let bit = value(field)
                        .ok_or("cannot prove that overlay field values agree on shared bits")?
                        >> bit_index
                        & 1;
                    if expected.is_some_and(|other| other != bit) {
                        return Err("requested overlay field values disagree on shared bits");
                    }
                    expected = Some(bit);
                }
            }
        }
        Ok(())
    }

    pub fn group(
        &self,
        record: StructuralTypeId,
        field: StructuralFieldId,
    ) -> Option<&[OverlayField]> {
        let first = self.members.first()?;
        let key = (record, field);
        if key < first.0 {
            return None;
        }
        if key == first.0 {
            return Some(&self.groups[first.1]);
        }
        let last_index = self.members.len() - 1;
        let last = &self.members[last_index];
        if key > last.0 {
            return None;
        }
        if key == last.0 {
            return Some(&self.groups[last.1]);
        }
        if last_index <= 1 {
            return None;
        }
        let offset = self.members[1..last_index]
            .binary_search_by_key(&key, |m| m.0)
            .ok()?;
        Some(&self.groups[self.members[1 + offset].1])
    }

    pub const fn is_empty(&self) -> bool {
        self.members.is_empty()
    }
}

fn find_placement_field(
    fields: &[crate::TargetLayoutFieldStorage],
    target: StructuralFieldId,
) -> Option<&crate::TargetLayoutFieldStorage> {
    let first = fields.first()?;
    if target < first.field {
        return None;
    }
    if target == first.field {
        return Some(first);
    }
    let last_index = fields.len() - 1;
    let last = &fields[last_index];
    if target > last.field {
        return None;
    }
    if target == last.field {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.field.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(row) = fields.get(offset)
        && row.field == target
    {
        return Some(row);
    }
    fields[1..last_index]
        .binary_search_by_key(&target, |placement| placement.field)
        .ok()
        .map(|offset| &fields[1 + offset])
}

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
struct OverlayFieldsInner {
    groups: Vec<Vec<OverlayField>>,
    // Sorted by `(record, field)` once `finish()` runs; `group()` binary-searches this slice.
    members: Vec<((StructuralTypeId, StructuralFieldId), usize)>,
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct OverlayFields {
    inner: Option<Arc<OverlayFieldsInner>>,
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
        let inner = Arc::make_mut(
            self.inner
                .get_or_insert_with(|| Arc::new(OverlayFieldsInner::default())),
        );
        let mut coordinates = Vec::new();
        let mut fields = Vec::new();
        for group in members.chunk_by(|left, right| left.group == right.group) {
            coordinates.clear();
            fields.clear();
            for member in group {
                let mut field_matches = record
                    .shape
                    .fields()
                    .filter(|field_decl| field_decl.id == member.field);
                let field = field_matches.next().ok_or("missing overlay field")?;
                if field_matches.next().is_some() {
                    return Err("duplicate overlay field declaration");
                }
                let StructuralFieldType::Scalar(ScalarType::Integer(integer)) = field.field_type
                else {
                    return Err("overlay access needs proof of the member's scalar validity");
                };
                let width = integer
                    .bits()
                    .filter(|width| *width > 0 && *width <= 128 && !integer.is_address())
                    .ok_or("unsupported overlay integer width")?;
                let storage = find_unique_placement_field(&layout.fields, field.id)
                    .and_then(|placement| {
                        placement
                            .storage
                            .for_target_byte_order(layout.little_endian)
                    })
                    .ok_or("missing overlay field placement")?;
                if let AuthoredFieldStorage::Fragmented(recipe) = &storage {
                    for fragment in recipe.fragments() {
                        if fragment.width == 0
                            || fragment
                                .source_lsb
                                .checked_add(fragment.width)
                                .is_none_or(|end| end > u64::from(width))
                        {
                            return Err("overlay field fragment exceeds its logical scalar width");
                        }
                    }
                }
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
                            let mut matches = recipe.fragments().iter().filter(|fragment| {
                                bit.checked_sub(fragment.source_lsb)
                                    .is_some_and(|offset| offset < fragment.width)
                            });
                            let fragment = matches
                                .next()
                                .ok_or("overlay field has an unmapped source bit")?;
                            if matches.next().is_some() {
                                return Err("overlay field has overlapping source bit fragments");
                            }
                            let destination = fragment
                                .destination_lsb
                                .checked_add(bit - fragment.source_lsb)
                                .ok_or("overlay bit offset overflows")?;
                            (
                                fragment.container_byte_offset.checked_add(destination / 8),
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
                    if addresses.contains(&address) {
                        return Err("overlay field maps multiple logical bits to one physical bit");
                    }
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
            let index = inner.groups.len();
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
                inner.members.push(((record.id, field), index));
                placed.push(OverlayField {
                    record: record.id,
                    field,
                    scalar,
                    bits,
                });
            }
            inner.groups.push(placed);
        }
        Ok(())
    }

    pub fn finish(&mut self) -> Result<(), &'static str> {
        let Some(inner_arc) = self.inner.as_mut() else {
            return Ok(());
        };
        if inner_arc.members.len() > 1
            && !inner_arc
                .members
                .windows(2)
                .all(|pair| pair[0].0 < pair[1].0)
        {
            let inner = Arc::make_mut(inner_arc);
            if !inner.members.is_sorted() {
                inner.members.sort_unstable();
            }
            if inner.members.windows(2).any(|pair| pair[0].0 == pair[1].0) {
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
        let Some(inner) = self.inner.as_deref() else {
            return Ok(());
        };
        if inner.groups.is_empty() {
            return Ok(());
        }
        let mut uses = Vec::new();
        for group in &inner.groups {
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
                .chunk_by(|left, right| left.0 == right.0)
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
        let inner = self.inner.as_deref()?;
        let first = inner.members.first()?;
        let key = (record, field);
        if key < first.0 {
            return None;
        }
        if key == first.0 {
            return Some(&inner.groups[first.1]);
        }
        let last_index = inner.members.len() - 1;
        let last = &inner.members[last_index];
        if key > last.0 {
            return None;
        }
        if key == last.0 {
            return Some(&inner.groups[last.1]);
        }
        if last_index <= 1 {
            return None;
        }
        let offset = inner.members[1..last_index]
            .binary_search_by_key(&key, |member| member.0)
            .ok()?;
        Some(&inner.groups[inner.members[1 + offset].1])
    }

    pub const fn is_empty(&self) -> bool {
        self.inner.is_none()
    }
}

fn find_unique_placement_field(
    fields: &[crate::TargetLayoutFieldStorage],
    target: StructuralFieldId,
) -> Option<&crate::TargetLayoutFieldStorage> {
    if fields.len() <= 16 || !fields.is_sorted_by_key(|placement| placement.field) {
        let mut matches = fields.iter().filter(|placement| placement.field == target);
        let found = matches.next()?;
        return matches.next().is_none().then_some(found);
    }
    let start = fields.partition_point(|placement| placement.field < target);
    let found = fields
        .get(start)
        .filter(|placement| placement.field == target)?;
    if fields
        .get(start + 1)
        .is_some_and(|placement| placement.field == target)
    {
        return None;
    }
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeShape, TargetLayoutFieldStorage,
        TargetLayoutSchemaArgument, TargetOverlayMember, TerminalIdentityIndex,
    };
    use semantic_vocabulary::{
        AuthoredBitFragment, AuthoredBitFragments, AuthoredRecordStorage, IntegerSign, IntegerType,
    };

    fn scalar_field(id: u64, bits: u16) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
            )),
            storage: None,
        }
    }

    fn record_decl(fields: Vec<StructuralFieldDeclaration>) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            requires: Vec::new(),
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields,
            },
        }
    }

    fn layout_realization(
        fields: Vec<TargetLayoutFieldStorage>,
        overlay_members: Vec<TargetOverlayMember>,
    ) -> TargetLayoutRealization {
        TargetLayoutRealization {
            schema_argument: TargetLayoutSchemaArgument {
                abi_version: 1,
                fields: Vec::new(),
                retired_field_identities: Vec::new(),
            },
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
            storage: AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 8,
            },
            fields,
            tagged: None,
            overlay_members,
        }
    }

    #[test]
    fn overlay_rejects_overlapping_out_of_range_and_duplicate_bit_fragments() {
        let structural_field_1 = StructuralFieldId::new(1).unwrap();
        let structural_field_2 = StructuralFieldId::new(2).unwrap();
        let record = record_decl(vec![scalar_field(1, 8), scalar_field(2, 8)]);
        let members = vec![
            TargetOverlayMember {
                field: structural_field_1,
                group: 1,
            },
            TargetOverlayMember {
                field: structural_field_2,
                group: 1,
            },
        ];

        // Valid fragmented field covering bits 0..4 and 4..8, paired with unsorted layout.fields.
        let valid_frag = AuthoredBitFragments::new(vec![
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 0,
                width: 4,
                destination_lsb: 0,
            },
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 4,
                width: 4,
                destination_lsb: 4,
            },
        ]);
        let valid_layout = layout_realization(
            vec![
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Fragmented(valid_frag),
                },
            ],
            members.clone(),
        );
        let mut overlays = OverlayFields::default();
        overlays.add(&record, &valid_layout).unwrap();
        overlays.finish().unwrap();
        overlays.check_values(|_| Some(0x5a)).unwrap();
        assert!(
            overlays
                .check_values(|id| if id == structural_field_1 {
                    Some(0x5a)
                } else {
                    Some(0x5b)
                })
                .is_err()
        );

        // Overlapping source bit fragments must fail closed.
        let overlapping = AuthoredBitFragments::new(vec![
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 0,
                width: 6,
                destination_lsb: 0,
            },
            AuthoredBitFragment {
                container_byte_offset: 1,
                container_width_bits: 8,
                source_lsb: 4,
                width: 4,
                destination_lsb: 0,
            },
        ]);
        let overlap_layout = layout_realization(
            vec![
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Fragmented(overlapping),
                },
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
            ],
            members.clone(),
        );
        assert_eq!(
            OverlayFields::default().add(&record, &overlap_layout),
            Err("overlay field has overlapping source bit fragments")
        );

        // Out-of-range fragment beyond the 8-bit logical scalar width must fail closed.
        let out_of_range = AuthoredBitFragments::new(vec![
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 0,
                width: 8,
                destination_lsb: 0,
            },
            AuthoredBitFragment {
                container_byte_offset: 1,
                container_width_bits: 8,
                source_lsb: 8,
                width: 4,
                destination_lsb: 0,
            },
        ]);
        let oor_layout = layout_realization(
            vec![
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Fragmented(out_of_range),
                },
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
            ],
            members.clone(),
        );
        assert_eq!(
            OverlayFields::default().add(&record, &oor_layout),
            Err("overlay field fragment exceeds its logical scalar width")
        );

        // Two logical bits mapped to the same physical bit must fail closed.
        let aliased_phys = AuthoredBitFragments::new(vec![
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 0,
                width: 4,
                destination_lsb: 0,
            },
            AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 8,
                source_lsb: 4,
                width: 4,
                destination_lsb: 0,
            },
        ]);
        let aliased_layout = layout_realization(
            vec![
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Fragmented(aliased_phys),
                },
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
            ],
            members.clone(),
        );
        assert_eq!(
            OverlayFields::default().add(&record, &aliased_layout),
            Err("overlay field maps multiple logical bits to one physical bit")
        );

        // Duplicate placement row in layout.fields must fail closed.
        let dup_placement_layout = layout_realization(
            vec![
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 4 },
                },
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
            ],
            members.clone(),
        );
        assert_eq!(
            OverlayFields::default().add(&record, &dup_placement_layout),
            Err("missing overlay field placement")
        );

        // Duplicate field declaration in record.shape must fail closed.
        let dup_record = record_decl(vec![
            scalar_field(1, 8),
            scalar_field(1, 8),
            scalar_field(2, 8),
        ]);
        assert_eq!(
            OverlayFields::default().add(&dup_record, &valid_layout),
            Err("duplicate overlay field declaration")
        );
    }
}

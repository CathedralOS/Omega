// Target layout applications, per-target realizations, cross-target overlapping-field indices, and sum geometry projection.

use crate::TerminalIdentityIndex;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, StructuralCaseId, StructuralFieldId,
    StructuralTypeId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LayoutApplicationId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralRecordStorage {
    Packed,
    /// Packed callable rows of one finite specialization family.
    FiniteFamily,
    AccessView(AuthoredRecordStorage),
    Accessor(AuthoredRecordStorage),
    Authored(AuthoredRecordStorage),
    TargetLayout(LayoutApplicationId),
}

/// A saved sum requires target selection. Only admission installs the resolved
/// geometry used by physical consumers.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralSumStorage {
    Target(LayoutApplicationId),
    Resolved(std::sync::Arc<layout_plans::ConventionalSumGeometry>),
}

impl StructuralSumStorage {
    /// Native optimization and target receipts bind the same selected geometry.
    pub fn encode_identity(&self, bytes: &mut Vec<u8>) {
        fn offsets(bytes: &mut Vec<u8>, values: &[u64]) {
            bytes.extend_from_slice(&(values.len() as u64).to_le_bytes());
            for value in values {
                bytes.extend_from_slice(&value.to_le_bytes());
            }
        }
        match self {
            Self::Target(application) => {
                bytes.reserve(5);
                bytes.push(0);
                bytes.extend_from_slice(&application.0.to_le_bytes());
            }
            Self::Resolved(geometry) => {
                let case_offset_bytes: usize = geometry
                    .case_field_offsets
                    .iter()
                    .map(|fields| 8 + fields.len() * 8)
                    .sum();
                let tag_bytes = geometry
                    .case_tag_values
                    .as_ref()
                    .map_or(0, |tags| 8 + tags.len() * 8);
                bytes.reserve(
                    2 + 6 * 8
                        + 8
                        + geometry.common_field_offsets.len() * 8
                        + 8
                        + case_offset_bytes
                        + 1
                        + tag_bytes,
                );
                bytes.push(1);
                bytes.push(match geometry.discriminant {
                    layout_plans::SumDiscriminantEncoding::Tagged => 0,
                    layout_plans::SumDiscriminantEncoding::ZeroSentinel => 1,
                });
                for word in [
                    geometry.tag_byte_offset,
                    geometry.tag.byte_size,
                    geometry.tag.byte_alignment,
                    geometry.storage.byte_size,
                    geometry.storage.byte_alignment,
                    geometry.payload_byte_offset,
                ] {
                    bytes.extend_from_slice(&word.to_le_bytes());
                }
                offsets(bytes, &geometry.common_field_offsets);
                bytes.extend_from_slice(&(geometry.case_field_offsets.len() as u64).to_le_bytes());
                for fields in &geometry.case_field_offsets {
                    offsets(bytes, fields);
                }
                bytes.push(u8::from(geometry.case_tag_values.is_some()));
                if let Some(tags) = &geometry.case_tag_values {
                    offsets(bytes, tags);
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutApplication {
    pub id: LayoutApplicationId,
    pub record: StructuralTypeId,
    pub schema: StructuralTypeId,
    pub policy_identity: TerminalIdentityIndex,
    pub plan_identity: TerminalIdentityIndex,
    pub target_inputs: Vec<TargetLayoutInput>,
    pub realizations: Vec<TargetLayoutRealization>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutSchemaArgument {
    pub abi_version: u16,
    pub fields: Vec<TargetLayoutSchemaField>,
    pub retired_field_identities: Vec<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetLayoutSchemaFieldKind {
    Scalar,
    Nested,
    Repeated,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetLayoutFieldLayoutSource {
    Default,
    Scalar,
    Explicit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutSchemaField {
    pub record_field: StructuralFieldId,
    pub schema_field: StructuralFieldId,
    pub key: u64,
    pub identity: Option<u64>,
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub kind: TargetLayoutSchemaFieldKind,
    pub layout_source: TargetLayoutFieldLayoutSource,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutInput {
    pub target: std::sync::Arc<str>,
    pub pointer_size: u64,
    pub pointer_alignment: u64,
    pub case_tag_size: u64,
    pub case_tag_alignment: u64,
    pub little_endian: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetSumCase {
    pub record_case: StructuralCaseId,
    pub schema_case: StructuralCaseId,
    pub key: u64,
    pub identity: Option<u64>,
    pub ordinal: u32,
    pub tag: u64,
    pub fields: Vec<TargetLayoutSchemaField>,
    pub retired_payload_identities: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetTaggedLayout {
    pub tag_byte_offset: u64,
    pub tag_byte_size: u64,
    pub cases: Vec<TargetSumCase>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetOverlayMember {
    pub field: StructuralFieldId,
    pub group: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutRealization {
    pub schema_argument: TargetLayoutSchemaArgument,
    pub target: std::sync::Arc<str>,
    pub pointer_size: u64,
    pub pointer_alignment: u64,
    pub case_tag_size: u64,
    pub case_tag_alignment: u64,
    pub little_endian: bool,
    pub storage: AuthoredRecordStorage,
    pub fields: Vec<TargetLayoutFieldStorage>,
    pub tagged: Option<TargetTaggedLayout>,
    pub overlay_members: Vec<TargetOverlayMember>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutFieldStorage {
    pub field: StructuralFieldId,
    pub storage: AuthoredFieldStorage,
}

/// Physical intersections of distinct fields under any target selected by
/// the program. A proof that relies on disjointness must hold on each target.
// Sorted, deduplicated symmetric pairs `(a, b)` and `(b, a)` across all target realizations.
#[derive(Debug, Default)]
pub struct OverlappingFields(Vec<(StructuralFieldId, StructuralFieldId)>);

impl OverlappingFields {
    pub fn from_applications(
        applications: &[TargetLayoutApplication],
    ) -> Result<Self, &'static str> {
        const LINEAR_LOOKUP_LIMIT: usize = 16;
        let mut pairs = Vec::new();
        let mut bits = Vec::new();
        for layout in applications
            .iter()
            .flat_map(|application| &application.realizations)
        {
            if layout.overlay_members.is_empty() {
                continue;
            }
            bits.clear();
            let fields_sorted = layout.fields.len() > LINEAR_LOOKUP_LIMIT
                && layout.fields.is_sorted_by_key(|placed| placed.field);
            let schema_fields = &layout.schema_argument.fields;
            let schema_sorted = schema_fields.len() > LINEAR_LOOKUP_LIMIT
                && schema_fields.is_sorted_by_key(|input| input.record_field);
            for member in &layout.overlay_members {
                let field = find_unique_field_by_key(
                    &layout.fields,
                    fields_sorted,
                    member.field,
                    |placed| placed.field,
                )
                .ok_or("overlay member lost its placement")?;
                let input =
                    find_unique_field_by_key(schema_fields, schema_sorted, member.field, |input| {
                        input.record_field
                    })
                    .ok_or("overlay member lost its schema field")?;
                for (start, end) in field
                    .storage
                    .occupied_bits(input.byte_size, layout.little_endian)?
                {
                    bits.push((start, end, member.field));
                }
            }
            if bits.len() > 1 && !bits.is_sorted() {
                bits.sort_unstable();
            }
            for (interval_index, &(_, end, first_field)) in bits.iter().enumerate() {
                for &(_, _, second_field) in bits[interval_index + 1..]
                    .iter()
                    .take_while(|entry| entry.0 < end)
                {
                    if first_field != second_field {
                        // Store both directions so `siblings(field)` slices one contiguous
                        // range and `intersects(first, second)` binary-searches `(first, second)` directly.
                        pairs.push((first_field, second_field));
                        pairs.push((second_field, first_field));
                    }
                }
            }
        }
        if pairs.len() > 1 && !pairs.windows(2).all(|pair| pair[0] < pair[1]) {
            if !pairs.is_sorted() {
                pairs.sort_unstable();
            }
            pairs.dedup();
        }
        Ok(Self(pairs))
    }

    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn siblings(
        &self,
        field: StructuralFieldId,
    ) -> impl Iterator<Item = StructuralFieldId> + '_ {
        let start = match self.0.first() {
            None => 0,
            Some(&(first, _)) if field < first || field > self.0[self.0.len() - 1].0 => {
                self.0.len()
            }
            Some(&(first, _)) if field == first => 0,
            Some(_) if self.0.len() == 2 => 1,
            Some(_) => 1 + self.0[1..].partition_point(|(left, _)| *left < field),
        };
        self.0[start..]
            .iter()
            .take_while(move |(left, _)| *left == field)
            .map(|(_, right)| *right)
    }

    pub fn intersects(
        &self,
        first_field: StructuralFieldId,
        second_field: StructuralFieldId,
    ) -> bool {
        let Some(&first) = self.0.first() else {
            return false;
        };
        let key = (first_field, second_field);
        if key < first {
            return false;
        }
        if key == first {
            return true;
        }
        let last_index = self.0.len() - 1;
        let last = self.0[last_index];
        if key > last {
            return false;
        }
        if key == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        self.0[1..last_index].binary_search(&key).is_ok()
    }
}

fn find_unique_field_by_key<T>(
    items: &[T],
    is_sorted: bool,
    target: StructuralFieldId,
    key: impl Fn(&T) -> StructuralFieldId,
) -> Option<&T> {
    if !is_sorted {
        let mut matches = items.iter().filter(|item| key(item) == target);
        let found = matches.next()?;
        return matches.next().is_none().then_some(found);
    }
    let start = items.partition_point(|item| key(item) < target);
    let found = items.get(start).filter(|item| key(item) == target)?;
    if items.get(start + 1).is_some_and(|item| key(item) == target) {
        return None;
    }
    Some(found)
}

impl TargetLayoutRealization {
    pub fn overlay_group(&self, field: StructuralFieldId) -> Option<u64> {
        let is_sorted = self.overlay_members.len() > 16
            && self.overlay_members.is_sorted_by_key(|member| member.field);
        find_unique_field_by_key(&self.overlay_members, is_sorted, field, |member| {
            member.field
        })
        .map(|member| member.group)
    }

    /// Join source field coordinates and case membership with the placements
    /// returned for this target. Byte offsets alone cannot identify a field
    /// in two payloads that use the same storage.
    pub fn sum_geometry(
        &self,
        common: &[crate::StructuralFieldDeclaration],
        cases: &[crate::StructuralCaseDeclaration],
    ) -> Result<layout_plans::ConventionalSumGeometry, &'static str> {
        use layout_plans::StorageGeometry;
        use layout_plans::tagged::{CaseLayout, FieldRegion, TaggedSumLayout};

        let tagged = self.tagged.as_ref().ok_or("sum realization has no tag")?;
        let field_regions = |declared: &[crate::StructuralFieldDeclaration],
                             schema: &[TargetLayoutSchemaField]| {
            let mut regions = Vec::new();
            let mut seen_fields = Vec::new();
            for member in declared
                .iter()
                .filter(|member| !member.relevance.is_erased())
            {
                if seen_fields.contains(&member.id) {
                    return Err("sum declares duplicate field");
                }
                seen_fields.push(member.id);
                let field =
                    find_unique_field_by_key(schema, false, member.id, |field| field.record_field)
                        .ok_or("sum field has no unique schema input")?;
                let placement =
                    find_unique_field_by_key(&self.fields, false, member.id, |placement| {
                        placement.field
                    })
                    .ok_or("sum field has no unique placement")?;
                let AuthoredFieldStorage::Direct {
                    byte_offset: offset,
                } = placement.storage
                else {
                    return Err("tagged layout requires an exact whole-field placement");
                };
                regions.push(FieldRegion {
                    offset,
                    geometry: StorageGeometry {
                        byte_size: field.byte_size,
                        byte_alignment: field.byte_alignment,
                    },
                });
            }
            if regions.len() != schema.len() {
                return Err("sum field roster differs from its schema");
            }
            Ok(regions)
        };
        let common = field_regions(common, &self.schema_argument.fields)?;
        let mut field_count = common.len();
        if tagged.cases.len() != cases.len() {
            return Err("tag table differs from semantic case roster");
        }
        let mut alternatives = Vec::with_capacity(cases.len());
        let mut seen_cases = Vec::with_capacity(cases.len());
        for (ordinal, case) in cases.iter().enumerate() {
            if seen_cases.contains(&case.id) {
                return Err("sum declares duplicate case");
            }
            seen_cases.push(case.id);
            let mut matching_cases = tagged.cases.iter().filter(|row| row.record_case == case.id);
            let input = matching_cases.next().ok_or("sum case has no tag entry")?;
            if matching_cases.next().is_some() {
                return Err("sum case has duplicate tag entry");
            }
            if usize::try_from(input.ordinal) != Ok(ordinal) {
                return Err("sum case ordinal differs from its declaration");
            }
            let payload = field_regions(&case.fields, &input.fields)?;
            field_count += payload.len();
            alternatives.push(CaseLayout {
                tag: input.tag,
                payload,
            });
        }
        if field_count != self.fields.len() {
            return Err("sum contains an unowned field placement");
        }
        let layout = TaggedSumLayout {
            storage: StorageGeometry {
                byte_size: self.storage.byte_size,
                byte_alignment: self.storage.byte_alignment,
            },
            tag: FieldRegion {
                offset: tagged.tag_byte_offset,
                geometry: StorageGeometry {
                    byte_size: tagged.tag_byte_size,
                    byte_alignment: 1,
                },
            },
            common,
            cases: alternatives,
        };
        layout.validate().map_err(|error| error.message())?;
        Ok(layout.sum_geometry())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    fn field_decl(id: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
            storage: None,
        }
    }

    fn schema_field(id: u64) -> TargetLayoutSchemaField {
        let fid = StructuralFieldId::new(id).unwrap();
        TargetLayoutSchemaField {
            record_field: fid,
            schema_field: fid,
            key: id,
            identity: None,
            byte_size: 4,
            byte_alignment: 4,
            kind: TargetLayoutSchemaFieldKind::Scalar,
            layout_source: TargetLayoutFieldLayoutSource::Default,
        }
    }

    #[test]
    fn overlay_group_handles_unsorted_members_and_rejects_duplicates() {
        let structural_field_1 = StructuralFieldId::new(1).unwrap();
        let structural_field_2 = StructuralFieldId::new(2).unwrap();
        let realization = TargetLayoutRealization {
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
                byte_alignment: 4,
            },
            fields: Vec::new(),
            tagged: None,
            overlay_members: vec![
                TargetOverlayMember {
                    field: structural_field_2,
                    group: 7,
                },
                TargetOverlayMember {
                    field: structural_field_1,
                    group: 3,
                },
            ],
        };
        assert_eq!(realization.overlay_group(structural_field_1), Some(3));
        assert_eq!(realization.overlay_group(structural_field_2), Some(7));

        let mut dup = realization;
        dup.overlay_members.push(TargetOverlayMember {
            field: structural_field_1,
            group: 9,
        });
        assert_eq!(dup.overlay_group(structural_field_1), None);
    }

    #[test]
    fn overlapping_fields_and_sum_geometry_reject_duplicate_fields_and_cases() {
        let structural_field_1 = StructuralFieldId::new(1).unwrap();
        let structural_field_2 = StructuralFieldId::new(2).unwrap();
        let structural_case_1 = StructuralCaseId::new(1).unwrap();
        let structural_case_2 = StructuralCaseId::new(2).unwrap();

        let base_realization = TargetLayoutRealization {
            schema_argument: TargetLayoutSchemaArgument {
                abi_version: 1,
                fields: vec![schema_field(1), schema_field(2)],
                retired_field_identities: Vec::new(),
            },
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
            storage: AuthoredRecordStorage {
                byte_size: 16,
                byte_alignment: 4,
            },
            fields: vec![
                TargetLayoutFieldStorage {
                    field: structural_field_1,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 4 },
                },
                TargetLayoutFieldStorage {
                    field: structural_field_2,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 8 },
                },
            ],
            tagged: Some(TargetTaggedLayout {
                tag_byte_offset: 0,
                tag_byte_size: 4,
                cases: vec![
                    TargetSumCase {
                        record_case: structural_case_1,
                        schema_case: structural_case_1,
                        key: 1,
                        identity: None,
                        ordinal: 0,
                        tag: 0,
                        fields: Vec::new(),
                        retired_payload_identities: Vec::new(),
                    },
                    TargetSumCase {
                        record_case: structural_case_2,
                        schema_case: structural_case_2,
                        key: 2,
                        identity: None,
                        ordinal: 1,
                        tag: 1,
                        fields: Vec::new(),
                        retired_payload_identities: Vec::new(),
                    },
                ],
            }),
            overlay_members: vec![TargetOverlayMember {
                field: structural_field_1,
                group: 1,
            }],
        };

        let cases = vec![
            StructuralCaseDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                id: structural_case_1,
                identity: TerminalIdentityIndex::ABSENT,
                fields: Vec::new(),
            },
            StructuralCaseDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                id: structural_case_2,
                identity: TerminalIdentityIndex::ABSENT,
                fields: Vec::new(),
            },
        ];
        assert!(
            base_realization
                .sum_geometry(&[field_decl(1), field_decl(2)], &cases)
                .is_ok()
        );

        // Duplicate declared common field `[f1, f1]` must not spoof a 2-field schema `[f1, f2]`.
        assert_eq!(
            base_realization.sum_geometry(&[field_decl(1), field_decl(1)], &cases),
            Err("sum declares duplicate field")
        );

        // Duplicate placement in `OverlappingFields::from_applications` must fail closed.
        let mut dup_placement = base_realization;
        dup_placement.fields.push(TargetLayoutFieldStorage {
            field: structural_field_1,
            storage: AuthoredFieldStorage::Direct { byte_offset: 12 },
        });
        let app = TargetLayoutApplication {
            id: LayoutApplicationId(1),
            record: StructuralTypeId::new(1).unwrap(),
            schema: StructuralTypeId::new(1).unwrap(),
            policy_identity: TerminalIdentityIndex::ABSENT,
            plan_identity: TerminalIdentityIndex::ABSENT,
            target_inputs: Vec::new(),
            realizations: vec![dup_placement],
        };
        assert_eq!(
            OverlappingFields::from_applications(&[app]).unwrap_err(),
            "overlay member lost its placement"
        );
    }
}

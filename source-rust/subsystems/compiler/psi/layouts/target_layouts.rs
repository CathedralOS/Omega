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
    Resolved(Box<layout_plans::ConventionalSumGeometry>),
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
                bytes.push(0);
                bytes.extend_from_slice(&application.0.to_le_bytes());
            }
            Self::Resolved(geometry) => {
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
    pub target: String,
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutRealization {
    pub schema_argument: TargetLayoutSchemaArgument,
    pub target: String,
    pub pointer_size: u64,
    pub pointer_alignment: u64,
    pub case_tag_size: u64,
    pub case_tag_alignment: u64,
    pub little_endian: bool,
    pub storage: AuthoredRecordStorage,
    pub fields: Vec<TargetLayoutFieldStorage>,
    pub tagged: Option<TargetTaggedLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutFieldStorage {
    pub field: StructuralFieldId,
    pub storage: AuthoredFieldStorage,
}

impl TargetLayoutRealization {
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
            for member in declared
                .iter()
                .filter(|member| !member.relevance.is_erased())
            {
                let field = schema
                    .iter()
                    .find(|field| field.record_field == member.id)
                    .ok_or("sum field has no schema input")?;
                let placement = self
                    .fields
                    .iter()
                    .find(|placement| placement.field == member.id)
                    .ok_or("sum field has no placement")?;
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
        for (ordinal, case) in cases.iter().enumerate() {
            let input = tagged
                .cases
                .iter()
                .find(|row| row.record_case == case.id)
                .ok_or("sum case has no tag entry")?;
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

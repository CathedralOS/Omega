// Source-free fixed-layout schema field descriptors and `FixedStoragePlan` shared between
// compile-time layout planning (`fixed_layouts/side_table.rs`) and layout reporting.

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidSchemaField {
    /// Declared scalar bits for fragment validation, independent of byte padding.
    pub representation_bits: Option<u64>,
    pub schema_field: symbols::SymbolHandle,
    pub key: u64,
    pub declaration_position: u32,
    pub identity: Option<u64>, // Stable member identity when present; `None` falls back to matching by field name.
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub kind: PlanLaidSchemaFieldKind,
    pub layout_source: PlanLaidFieldLayoutSource,
}

impl PlanLaidSchemaField {
    /// A member has one whole-field placement or a complete set of fragments.
    /// A fragmented member has no single addressable byte offset.
    pub fn record_storage(
        &self,
        report: &layout_plans::LayoutPlanReport,
        name: &str,
    ) -> Result<semantic_vocabulary::AuthoredFieldStorage, &'static str> {
        use layout_plans::LayoutPlacementReport;
        use semantic_vocabulary::{
            AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage,
        };
        // Match by `member_identity` when assigned; only fall back to the field's spelling
        // when `identity` is `None`.
        let mut placements = report
            .entries
            .iter()
            .filter(|entry| {
                entry.member_identity == self.identity
                    && (self.identity.is_some() || entry.field.as_ref() == name)
            })
            .map(|entry| entry.placement)
            .peekable();
        match placements.peek() {
            None => return Err("layout omits a field from its exact schema"),
            Some(LayoutPlacementReport::At { offset }) => {
                let storage = AuthoredFieldStorage::Direct {
                    byte_offset: *offset,
                };
                placements.next();
                return if placements.next().is_none() {
                    Ok(storage)
                } else {
                    Err("layout mixes or repeats whole-field placements")
                };
            }
            Some(LayoutPlacementReport::Bits { .. }) => {}
        }
        let fragments = placements
            .map(|placement| match placement {
                LayoutPlacementReport::Bits {
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                } => Ok(AuthoredBitFragment {
                    container_byte_offset: container,
                    container_width_bits: container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                }),
                LayoutPlacementReport::At { .. } => {
                    Err("layout mixes or repeats whole-field placements")
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
            fragments,
        )))
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum PlanLaidFieldLayoutSource {
    #[default]
    Default,
    Scalar,
    Explicit,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum PlanLaidSchemaFieldKind {
    #[default]
    Scalar,
    Nested,
    Repeated,
}

/// The selected geometry for an exact policy application and target. Consumers
/// that use record offsets must establish that the plan represents a record.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum FixedStoragePlan {
    Record(layout_plans::LayoutPlanReport),
    Tagged(layout_plans::tagged::TaggedSumLayout),
    Overlay {
        record: layout_plans::LayoutPlanReport,
        /// (schema field key, group) in the supplying schema's field order.
        members: Vec<(u64, u64)>,
    },
}

impl FixedStoragePlan {
    pub fn record(&self) -> Result<&layout_plans::LayoutPlanReport, &'static str> {
        match self {
            Self::Record(record) => Ok(record),
            Self::Overlay { .. } => Err("operation requires disjoint record storage"),
            Self::Tagged(_) => {
                Err("operation requires a record layout, but the plan describes a tagged sum")
            }
        }
    }

    pub fn extent(&self) -> Option<layout_plans::StorageGeometry> {
        match self {
            Self::Record(record) | Self::Overlay { record, .. } => {
                Some(layout_plans::StorageGeometry {
                    byte_size: record.size?,
                    byte_alignment: record.align,
                })
            }
            Self::Tagged(sum) => Some(sum.storage),
        }
    }
}

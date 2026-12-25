// Arena-backed `NativeLayoutCatalog` storing per-record nominal field identities and target-specific native layout plan realizations.

use crate::{TargetLayoutInput, TerminalIdentityIndex};
pub use application_identity::callback_declarations::PrivateCallbackSlotSelection;
use arena::{Arena, HandleSpan};
use layout_plans::NativeLayoutPlanReport;
use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NativeLayoutCatalog {
    records: Arena<NativeRecordLayout>,
    fields: Arena<NativeLayoutFieldIdentity>,
    realizations: Arena<NativeLayoutRealization>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeRecordLayout {
    pub record: StructuralTypeId,
    pub data_identity: TerminalIdentityIndex,
    pub policy_identity: TerminalIdentityIndex, // Absent marks a natural layout, which must have zero realizations.
    pub semantic_identity: TerminalIdentityIndex,
    fields: HandleSpan<NativeLayoutFieldIdentity>, // Span into `NativeLayoutCatalog::fields`.
    realizations: HandleSpan<NativeLayoutRealization>, // Span into `NativeLayoutCatalog::realizations`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeLayoutFieldIdentity {
    pub field: StructuralFieldId,
    pub declaration_identity: TerminalIdentityIndex,
}

// `Arena` requires `Default` for its unused slot-0 sentinel; these dummy IDs are never read.
impl Default for NativeRecordLayout {
    fn default() -> Self {
        Self {
            record: StructuralTypeId::new(1).expect("arena sentinel"),
            data_identity: Default::default(),
            policy_identity: Default::default(),
            semantic_identity: Default::default(),
            fields: HandleSpan::empty(),
            realizations: HandleSpan::empty(),
        }
    }
}

impl Default for NativeLayoutFieldIdentity {
    fn default() -> Self {
        Self {
            field: StructuralFieldId::new(1).expect("arena sentinel"),
            declaration_identity: Default::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeLayoutRealization {
    pub target: Option<TargetLayoutInput>,
    pub report: NativeLayoutPlanReport<PrivateCallbackSlotSelection>,
}

impl Default for NativeLayoutRealization {
    fn default() -> Self {
        Self {
            target: None,
            report: NativeLayoutPlanReport {
                layout: layout_plans::LayoutPlanReport {
                    schema_report_fingerprint: 0,
                    entries: Vec::new(),
                    offsets: None,
                    size: None,
                    align: 1,
                },
                private_callback_demands: Vec::new(),
            },
        }
    }
}

impl NativeLayoutCatalog {
    pub fn records(&self) -> impl Iterator<Item = &NativeRecordLayout> {
        self.records.iter().map(|(_, record)| record)
    }

    pub fn record(&self, identity: StructuralTypeId) -> Option<&NativeRecordLayout> {
        self.records
            .storage_slice()
            .iter()
            .find(|record| record.record == identity)
    }

    pub fn fields(
        &self,
        record: &NativeRecordLayout,
    ) -> Result<&[NativeLayoutFieldIdentity], String> {
        self.fields
            .span(record.fields)
            .ok_or_else(|| "native layout has stale nominal field storage".into())
    }

    pub fn realizations(
        &self,
        record: &NativeRecordLayout,
    ) -> Result<&[NativeLayoutRealization], String> {
        self.realizations
            .span(record.realizations)
            .ok_or_else(|| "native layout has stale realization storage".into())
    }

    pub fn insert(
        &mut self,
        record: StructuralTypeId,
        data_identity: TerminalIdentityIndex,
        policy_identity: TerminalIdentityIndex,
        semantic_identity: TerminalIdentityIndex,
        fields: impl IntoIterator<Item = NativeLayoutFieldIdentity>,
        realizations: impl IntoIterator<Item = NativeLayoutRealization>,
    ) {
        let fields = self.fields.insert_many(fields);
        let realizations = self.realizations.insert_many(realizations);
        self.records.insert(NativeRecordLayout {
            record,
            data_identity,
            policy_identity,
            semantic_identity,
            fields,
            realizations,
        });
    }

    /// Upgrades an existing natural layout row to a target-layout application,
    /// preserving its declared field roster and attaching the per-target
    /// native layout realizations.
    pub fn set_target_layout(
        &mut self,
        record: StructuralTypeId,
        data_identity: TerminalIdentityIndex,
        policy_identity: TerminalIdentityIndex,
        semantic_identity: TerminalIdentityIndex,
        realizations: impl IntoIterator<Item = NativeLayoutRealization>,
    ) -> bool {
        let Some(handle) = self
            .records
            .iter()
            .find_map(|(handle, entry)| (entry.record == record).then_some(handle))
        else {
            return false;
        };
        let realizations = self.realizations.insert_many(realizations);
        let existing = self.records.get_mut(handle);
        existing.data_identity = data_identity;
        existing.policy_identity = policy_identity;
        existing.semantic_identity = semantic_identity;
        existing.realizations = realizations;
        true
    }

    pub fn for_target(
        &self,
        record: &NativeRecordLayout,
        target: &str,
    ) -> Result<Option<&NativeLayoutRealization>, String> {
        let realizations = self.realizations(record)?;
        if record.policy_identity.is_absent() {
            if !realizations.is_empty() {
                return Err("natural native layout carries authored realizations".into());
            }
            return Ok(None);
        }
        let mut selected = realizations.iter().filter(|realization| {
            realization
                .target
                .as_ref()
                .is_none_or(|facts| facts.target.as_ref() == target)
        });
        let result = selected
            .next()
            .ok_or("native layout has no realization for the selected target")?;
        if selected.next().is_some() {
            return Err("native layout has multiple realizations for the selected target".into());
        }
        Ok(Some(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TerminalIdentityTableBuilder;

    #[test]
    fn set_target_layout_upgrades_natural_record_and_rejects_unknown_record() {
        let mut names = TerminalIdentityTableBuilder::default();
        let data_id = names.intern("Stat");
        let policy_id = names.intern("LinuxStatLayout");
        let record_id = StructuralTypeId::new(1).expect("record id");
        let missing_id = StructuralTypeId::new(2).expect("missing record id");
        let field_id = StructuralFieldId::new(1).expect("field id");

        let mut catalog = NativeLayoutCatalog::default();
        catalog.insert(
            record_id,
            TerminalIdentityIndex::ABSENT,
            TerminalIdentityIndex::ABSENT,
            TerminalIdentityIndex::ABSENT,
            [NativeLayoutFieldIdentity {
                field: field_id,
                declaration_identity: TerminalIdentityIndex::ABSENT,
            }],
            [],
        );

        let realization = NativeLayoutRealization {
            target: Some(TargetLayoutInput {
                target: "linux_x86_64".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            }),
            report: NativeLayoutPlanReport {
                layout: layout_plans::LayoutPlanReport {
                    schema_report_fingerprint: 0,
                    entries: Vec::new(),
                    offsets: None,
                    size: Some(144),
                    align: 8,
                },
                private_callback_demands: Vec::new(),
            },
        };

        assert!(catalog.set_target_layout(
            record_id,
            data_id,
            policy_id,
            data_id,
            [realization.clone()],
        ));
        assert!(
            !catalog.set_target_layout(missing_id, data_id, policy_id, data_id, [realization],)
        );

        let upgraded = catalog.record(record_id).expect("upgraded record");
        assert_eq!(upgraded.data_identity, data_id);
        assert_eq!(upgraded.policy_identity, policy_id);
        assert_eq!(catalog.fields(upgraded).unwrap().len(), 1);
        let selected = catalog
            .for_target(upgraded, "linux_x86_64")
            .unwrap()
            .expect("linux_x86_64 realization");
        assert_eq!(selected.report.layout.size, Some(144));
        assert_eq!(selected.report.layout.align, 8);
    }
}

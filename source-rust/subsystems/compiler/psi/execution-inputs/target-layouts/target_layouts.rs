#![deny(clippy::wildcard_enum_match_arm)]
// We bind a published Psi artifact to a receiving target (`TerminalTargetContext`
// and validated `LayoutTargetFacts`) and admit its precomputed target layouts.
// `admit_target_layouts` walks every `TargetLayoutApplication`, finds the
// realization for the selected target profile, verifies that its pointer, case-tag,
// and endianness facts still match the receiving target (rejecting stale
// realizations), patches record and target-sum storage plus non-erased field
// layouts, builds `OverlayFields`, and filters `access_lifecycle_plans` to at
// most one placement per boundary.
//
// `TargetLayoutGeometry` then overlays the admitted `records` onto the module's
// portable `structural_types` so downstream layout and scalar consumers see
// target-resolved declarations without mutating the artifact.

// Scope boundary: this crate validates and overlays precomputed target
// realizations carried in the artifact. It does not synthesize new layouts from
// scratch or authorize boundary providers.
#![forbid(unsafe_code)]
mod target_context;
pub use layout_plans::LayoutTargetFacts;
use semantic_vocabulary::StructuralTypeId;
pub use target_context::{TerminalEntryError, TerminalTargetContext, terminal_target_context};
pub use terminal_psi::layouts::overlay::{OverlayField, OverlayFields};
use terminal_psi::{
    LayoutApplicationId, StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityIndex, TerminalPsiIdentity,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetLayoutClosure {
    application: LayoutApplicationId,
    record: StructuralTypeId,
    policy: TerminalIdentityIndex,
}
impl TargetLayoutClosure {
    pub const fn application(&self) -> LayoutApplicationId {
        self.application
    }
    pub const fn record(&self) -> StructuralTypeId {
        self.record
    }
    pub const fn policy(&self) -> TerminalIdentityIndex {
        self.policy
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedTargetLayouts {
    terminal_psi: TerminalPsiIdentity,
    target: layout_plans::LayoutTargetFacts,
    closures: std::sync::Arc<[TargetLayoutClosure]>,
    pub overlay_fields: OverlayFields,
    records: std::sync::Arc<[StructuralTypeDeclaration]>, // Sorted by `StructuralTypeId` for dense-slot probe + binary search.
    lifecycles: std::sync::Arc<[terminal_psi::TerminalAccessLifecyclePlan]>, // At most one placement per boundary.
}
impl AdmittedTargetLayouts {
    pub const fn terminal_psi(&self) -> TerminalPsiIdentity {
        self.terminal_psi
    }
    pub fn target(&self) -> &str {
        &self.target.profile
    }
    /// The exact facts validated at admission, including when the
    /// artifact has no layout applications or lifecycle rows.
    pub fn target_facts(&self) -> &layout_plans::LayoutTargetFacts {
        &self.target
    }
    pub fn closures(&self) -> &[TargetLayoutClosure] {
        &self.closures
    }
    pub fn resolved_records(&self) -> &[StructuralTypeDeclaration] {
        &self.records
    }
    pub fn resolved_lifecycles(&self) -> &[terminal_psi::TerminalAccessLifecyclePlan] {
        &self.lifecycles
    }
    pub fn geometry<'a>(
        &'a self,
        artifact: impl Into<terminal_codec::TerminalExecutionView<'a>>,
    ) -> Result<TargetLayoutGeometry<'a>, TargetLayoutSelectionError> {
        let artifact = artifact.into();
        if artifact.identity() != self.terminal_psi {
            return Err(TargetLayoutSelectionError::ArtifactIdentityMismatch);
        }
        Ok(TargetLayoutGeometry {
            artifact,
            layouts: Some(self),
        })
    }
}

#[derive(Clone, Copy)]
pub struct TargetLayoutGeometry<'a> {
    artifact: terminal_codec::TerminalExecutionView<'a>,
    layouts: Option<&'a AdmittedTargetLayouts>,
}
impl<'a> TargetLayoutGeometry<'a> {
    /// Borrow portable geometry only; unresolved target layouts remain unresolved.
    pub fn unscoped(artifact: terminal_codec::TerminalExecutionView<'a>) -> Self {
        Self {
            artifact,
            layouts: None,
        }
    }
    // Probe the 1-based dense slot first, then check endpoints before falling
    // back to an interior binary search over `records[1..last_index]`.
    fn resolved_record(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        let records = &self.layouts?.records;
        let first = records.first()?;
        if let Some(slot) = id
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(row) = records.get(slot)
            && row.id == id
        {
            return Some(row);
        }
        if id <= first.id {
            return (first.id == id).then_some(first);
        }
        let last_index = records.len() - 1;
        let last = &records[last_index];
        if id >= last.id {
            return (last.id == id).then_some(last);
        }
        if last_index <= 1 {
            return None;
        }
        let position = records[1..last_index]
            .binary_search_by_key(&id, |row| row.id)
            .ok()?;
        Some(&records[1 + position])
    }
    pub fn declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.resolved_record(id)
            .or_else(|| self.artifact.module().structural_type(id))
    }
    pub fn declarations(&self) -> impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone + '_ {
        self.artifact
            .module()
            .types
            .structural_types
            .iter()
            .map(move |row| self.resolved_record(row.id).unwrap_or(row))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetLayoutSelectionError {
    ArtifactIdentityMismatch,
    MissingMember {
        application: LayoutApplicationId,
        target: std::sync::Arc<str>,
    },
    StaleApplication(LayoutApplicationId),
    InvalidTargetInput(std::borrow::Cow<'static, str>),
    InvalidLifecycle {
        boundary: semantic_vocabulary::BoundaryMachineId,
        reason: &'static str,
    },
}
impl std::fmt::Display for TargetLayoutSelectionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidLifecycle { boundary, reason } => {
                write!(formatter, "lifecycle {boundary:?}: {reason}")
            }
            Self::InvalidTargetInput(reason) => {
                write!(formatter, "layout target input: {reason}")
            }
            Self::ArtifactIdentityMismatch => write!(
                formatter,
                "layout selections belong to a different Terminal artifact"
            ),
            Self::MissingMember {
                application,
                target,
            } => write!(
                formatter,
                "layout application {} has no member for target `{target}`",
                application.0
            ),
            Self::StaleApplication(application) => write!(
                formatter,
                "layout application {} has stale geometry or family custody",
                application.0
            ),
        }
    }
}
impl std::error::Error for TargetLayoutSelectionError {}

pub fn admit_target_layouts<'artifact>(
    artifact: impl Into<terminal_codec::TerminalExecutionView<'artifact>>,
    selections: &TerminalTargetContext,
    target: &layout_plans::LayoutTargetFacts,
) -> Result<AdmittedTargetLayouts, TargetLayoutSelectionError> {
    let artifact = artifact.into();
    if artifact.identity() != selections.terminal_psi() {
        return Err(TargetLayoutSelectionError::ArtifactIdentityMismatch);
    }
    target
        .validate()
        .map_err(|reason| TargetLayoutSelectionError::InvalidTargetInput(reason.into()))?;
    if target.profile.as_ref() != selections.target() {
        return Err(TargetLayoutSelectionError::InvalidTargetInput(
            "receiving catalog and selected target disagree".into(),
        ));
    }
    let module = artifact.module();
    let app_count = module.layouts.target_layout_applications.len();
    let mut records = Vec::with_capacity(app_count);
    let mut closures = Vec::with_capacity(app_count);
    let mut overlay_fields = OverlayFields::default();
    for application in &module.layouts.target_layout_applications {
        let stale = || TargetLayoutSelectionError::StaleApplication(application.id);
        let Some(realization) =
            find_unique_realization(&application.realizations, selections.target())
                .map_err(|()| stale())?
        else {
            continue;
        };
        if realization.pointer_size != target.pointer_size
            || realization.pointer_alignment != target.pointer_alignment
            || realization.case_tag_size != target.case_tag_size
            || realization.case_tag_alignment != target.case_tag_alignment
            || realization.little_endian != target.little_endian
        {
            return Err(stale());
        }
        let mut record = module
            .structural_type(application.record)
            .ok_or_else(stale)?
            .clone();
        if let StructuralTypeShape::Record { storage, .. } = &mut record.shape
            && *storage == StructuralRecordStorage::TargetLayout(application.id)
            && realization.tagged.is_none()
        {
            *storage = StructuralRecordStorage::Authored(realization.storage);
        } else if let StructuralTypeShape::TargetSum {
            storage,
            fields,
            cases,
        } = &mut record.shape
            && *storage == terminal_psi::StructuralSumStorage::Target(application.id)
        {
            *storage = terminal_psi::StructuralSumStorage::Resolved(std::sync::Arc::new(
                realization
                    .sum_geometry(fields, cases)
                    .map_err(|_| stale())?,
            ));
        } else {
            return Err(stale());
        }
        let fields_strictly_sorted = realization
            .fields
            .windows(2)
            .all(|pair| pair[0].field < pair[1].field);
        for field in record
            .shape
            .fields_mut()
            .filter(|field| !field.relevance.is_erased())
        {
            let row = find_unique_field(&realization.fields, fields_strictly_sorted, field.id)
                .map_err(|()| stale())?
                .ok_or_else(stale)?;
            field.storage = Some(
                row.storage
                    .for_target_byte_order(realization.little_endian)
                    .ok_or_else(stale)?,
            );
        }
        overlay_fields
            .add(&record, realization)
            .map_err(|reason| TargetLayoutSelectionError::InvalidTargetInput(reason.into()))?;
        closures.push(TargetLayoutClosure {
            application: application.id,
            record: application.record,
            policy: application.policy_identity,
        });
        records.push(record);
    }
    if let Some(duplicate_application) = find_duplicate_closure(&closures) {
        return Err(TargetLayoutSelectionError::StaleApplication(
            duplicate_application,
        ));
    }
    overlay_fields
        .finish()
        .map_err(|reason| TargetLayoutSelectionError::InvalidTargetInput(reason.into()))?;
    if records.len() > 1 && !records.is_sorted_by_key(|record| record.id) {
        records.sort_unstable_by_key(|record| record.id);
    }
    let mut lifecycles: Vec<terminal_psi::TerminalAccessLifecyclePlan> =
        Vec::with_capacity(module.access.access_lifecycle_plans.len());
    let mut lifecycles_strictly_ascending = true;
    for plan in &module.access.access_lifecycle_plans {
        if let Some(input) = &plan.target
            && !lifecycle_target_matches(input, target).map_err(|reason| {
                TargetLayoutSelectionError::InvalidLifecycle {
                    boundary: plan.boundary,
                    reason,
                }
            })?
        {
            continue;
        }
        if let Some(previous) = lifecycles.last() {
            match previous.boundary.cmp(&plan.boundary) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(TargetLayoutSelectionError::InvalidLifecycle {
                        boundary: plan.boundary,
                        reason: "multiple placements apply to the selected target",
                    });
                }
                std::cmp::Ordering::Greater => {
                    lifecycles_strictly_ascending = false;
                }
            }
        }
        lifecycles.push(plan.clone());
    }
    if !lifecycles_strictly_ascending
        && let Some(boundary) = find_duplicate_boundary_key(&lifecycles, |plan| plan.boundary)
    {
        return Err(TargetLayoutSelectionError::InvalidLifecycle {
            boundary,
            reason: "multiple placements apply to the selected target",
        });
    }
    Ok(AdmittedTargetLayouts {
        terminal_psi: artifact.identity(),
        target: target.clone(),
        closures: closures.into(),
        overlay_fields,
        records: records.into(),
        lifecycles: lifecycles.into(),
    })
}

fn find_unique_realization<'a>(
    realizations: &'a [terminal_psi::TargetLayoutRealization],
    target: &str,
) -> Result<Option<&'a terminal_psi::TargetLayoutRealization>, ()> {
    if realizations.is_empty() {
        return Ok(None);
    }
    let strictly_sorted = realizations
        .windows(2)
        .all(|pair| pair[0].target.as_ref() < pair[1].target.as_ref());
    if strictly_sorted {
        return Ok(find_sorted_by(realizations, |row| {
            row.target.as_ref().cmp(target)
        }));
    }
    let mut matched = None;
    for row in realizations {
        if row.target.as_ref() == target {
            if matched.is_some() {
                return Err(());
            }
            matched = Some(row);
        }
    }
    Ok(matched)
}

fn find_unique_field(
    fields: &[terminal_psi::TargetLayoutFieldStorage],
    fields_strictly_sorted: bool,
    id: semantic_vocabulary::StructuralFieldId,
) -> Result<Option<&terminal_psi::TargetLayoutFieldStorage>, ()> {
    if fields_strictly_sorted {
        return Ok(find_dense_or_sorted_field(fields, id));
    }
    let mut matched = None;
    for row in fields {
        if row.field == id {
            if matched.is_some() {
                return Err(());
            }
            matched = Some(row);
        }
    }
    Ok(matched)
}

fn find_duplicate_closure(closures: &[TargetLayoutClosure]) -> Option<LayoutApplicationId> {
    if closures.len() <= 1 {
        return None;
    }
    if closures.len() <= 16 {
        for (index, closure) in closures.iter().enumerate() {
            if closures[..index].iter().any(|prior| {
                prior.record == closure.record || prior.application == closure.application
            }) {
                return Some(closure.application);
            }
        }
        return None;
    }
    let mut by_record: Vec<(StructuralTypeId, LayoutApplicationId)> = closures
        .iter()
        .map(|closure| (closure.record, closure.application))
        .collect();
    if !by_record.is_sorted_by_key(|&(record, _)| record) {
        by_record.sort_unstable_by_key(|&(record, _)| record);
    }
    if let Some(pair) = by_record.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Some(pair[1].1);
    }
    let mut by_app: Vec<LayoutApplicationId> =
        closures.iter().map(|closure| closure.application).collect();
    if !by_app.is_sorted() {
        by_app.sort_unstable();
    }
    by_app
        .windows(2)
        .find(|pair| pair[0] == pair[1])
        .map(|pair| pair[1])
}

fn find_duplicate_boundary_key<T>(
    items: &[T],
    key: impl Fn(&T) -> semantic_vocabulary::BoundaryMachineId,
) -> Option<semantic_vocabulary::BoundaryMachineId> {
    if items.len() <= 1 {
        return None;
    }
    if items.len() <= 16 {
        for (index, item) in items.iter().enumerate() {
            let boundary = key(item);
            if items[..index].iter().any(|prior| key(prior) == boundary) {
                return Some(boundary);
            }
        }
        return None;
    }
    let mut boundaries: Vec<semantic_vocabulary::BoundaryMachineId> =
        items.iter().map(key).collect();
    boundaries.sort_unstable();
    boundaries
        .windows(2)
        .find(|pair| pair[0] == pair[1])
        .map(|pair| pair[1])
}

fn find_sorted_by<T>(items: &[T], mut compare: impl FnMut(&T) -> std::cmp::Ordering) -> Option<&T> {
    let first = items.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(first),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = items.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &items[last_index];
    match compare(last) {
        std::cmp::Ordering::Equal => return Some(last),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    let position = items[1..last_index].binary_search_by(compare).ok()?;
    Some(&items[1 + position])
}

// Same 1-based dense-slot probe + endpoint + interior binary-search pattern
// used for `TargetLayoutGeometry::resolved_record`.
fn find_dense_or_sorted_field(
    fields: &[terminal_psi::TargetLayoutFieldStorage],
    id: semantic_vocabulary::StructuralFieldId,
) -> Option<&terminal_psi::TargetLayoutFieldStorage> {
    let first = fields.first()?;
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(row) = fields.get(slot)
        && row.field == id
    {
        return Some(row);
    }
    if id <= first.field {
        return (first.field == id).then_some(first);
    }
    let last_index = fields.len() - 1;
    let last = &fields[last_index];
    if id >= last.field {
        return (last.field == id).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    let position = fields[1..last_index]
        .binary_search_by_key(&id, |row| row.field)
        .ok()?;
    Some(&fields[1 + position])
}

fn lifecycle_target_matches(
    input: &terminal_psi::TargetLayoutInput,
    target: &layout_plans::LayoutTargetFacts,
) -> Result<bool, &'static str> {
    if input.target != target.profile {
        return Ok(false);
    }
    if input.pointer_size != target.pointer_size
        || input.pointer_alignment != target.pointer_alignment
    {
        return Err("pointer geometry differs from the receiving target");
    }
    if input.case_tag_size != target.case_tag_size
        || input.case_tag_alignment != target.case_tag_alignment
    {
        return Err("case tag geometry differs from the receiving target");
    }
    if input.little_endian != target.little_endian {
        return Err("byte order differs from the receiving target");
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lifecycle_admission_checks_the_selected_catalog_not_just_its_profile_name() {
        let target = layout_plans::LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let valid = terminal_psi::TargetLayoutInput {
            target: std::sync::Arc::clone(&target.profile),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        assert_eq!(lifecycle_target_matches(&valid, &target), Ok(true));
        let mut other = valid.clone();
        other.target = "linux_arm64".into();
        assert_eq!(lifecycle_target_matches(&other, &target), Ok(false));
        let mut altered = valid.clone();
        altered.pointer_size = 4;
        assert_eq!(
            lifecycle_target_matches(&altered, &target),
            Err("pointer geometry differs from the receiving target")
        );
        let mut altered = valid.clone();
        altered.pointer_alignment = 4;
        assert!(lifecycle_target_matches(&altered, &target).is_err());
        let mut altered = valid.clone();
        altered.case_tag_size = 8;
        assert_eq!(
            lifecycle_target_matches(&altered, &target),
            Err("case tag geometry differs from the receiving target")
        );
        let mut altered = valid.clone();
        altered.case_tag_alignment = 2;
        assert!(lifecycle_target_matches(&altered, &target).is_err());
        let mut altered = valid;
        altered.little_endian = false;
        assert_eq!(
            lifecycle_target_matches(&altered, &target),
            Err("byte order differs from the receiving target")
        );
    }

    #[test]
    fn unique_realization_field_closure_and_lifecycle_checks_reject_unsorted_duplicates() {
        let make_realization = |target: &str| terminal_psi::TargetLayoutRealization {
            schema_argument: terminal_psi::TargetLayoutSchemaArgument {
                abi_version: 1,
                fields: Vec::new(),
                retired_field_identities: Vec::new(),
            },
            target: target.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
            storage: semantic_vocabulary::AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 8,
            },
            fields: Vec::new(),
            tagged: None,
            overlay_members: Vec::new(),
        };

        // Unsorted realizations find the unique target and reject duplicates.
        let unsorted = [
            make_realization("linux_x86_64"),
            make_realization("linux_arm64"),
        ];
        assert_eq!(
            find_unique_realization(&unsorted, "linux_arm64")
                .unwrap()
                .map(|r| r.target.as_ref()),
            Some("linux_arm64")
        );
        assert_eq!(find_unique_realization(&unsorted, "macos_arm64"), Ok(None));
        let duplicated = [
            make_realization("linux_x86_64"),
            make_realization("linux_arm64"),
            make_realization("linux_x86_64"),
        ];
        assert!(find_unique_realization(&duplicated, "linux_x86_64").is_err());

        // Unsorted fields find the unique field and reject duplicate field ids.
        let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
        let direct = semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 0 };
        let unsorted_fields = [
            terminal_psi::TargetLayoutFieldStorage {
                field: f2,
                storage: direct.clone(),
            },
            terminal_psi::TargetLayoutFieldStorage {
                field: f1,
                storage: direct.clone(),
            },
        ];
        assert_eq!(
            find_unique_field(&unsorted_fields, false, f1)
                .unwrap()
                .map(|row| row.field),
            Some(f1)
        );
        let dup_fields = [
            terminal_psi::TargetLayoutFieldStorage {
                field: f2,
                storage: direct.clone(),
            },
            terminal_psi::TargetLayoutFieldStorage {
                field: f1,
                storage: direct.clone(),
            },
            terminal_psi::TargetLayoutFieldStorage {
                field: f2,
                storage: direct,
            },
        ];
        assert!(find_unique_field(&dup_fields, false, f2).is_err());

        // Duplicate record or application ids in closures are rejected across both small and large paths.
        let structural_type_1 = StructuralTypeId::new(1).unwrap();
        let structural_type_2 = StructuralTypeId::new(2).unwrap();
        let dup_record_closures = [
            TargetLayoutClosure {
                application: LayoutApplicationId(1),
                record: structural_type_1,
                policy: TerminalIdentityIndex::default(),
            },
            TargetLayoutClosure {
                application: LayoutApplicationId(2),
                record: structural_type_2,
                policy: TerminalIdentityIndex::default(),
            },
            TargetLayoutClosure {
                application: LayoutApplicationId(3),
                record: structural_type_1,
                policy: TerminalIdentityIndex::default(),
            },
        ];
        assert_eq!(
            find_duplicate_closure(&dup_record_closures),
            Some(LayoutApplicationId(3))
        );
        let mut large_closures: Vec<TargetLayoutClosure> = (1u32..=20)
            .map(|idx| TargetLayoutClosure {
                application: LayoutApplicationId(idx),
                record: StructuralTypeId::new(u64::from(idx)).unwrap(),
                policy: TerminalIdentityIndex::default(),
            })
            .collect();
        assert_eq!(find_duplicate_closure(&large_closures), None);
        large_closures.push(TargetLayoutClosure {
            application: LayoutApplicationId(21),
            record: StructuralTypeId::new(5).unwrap(),
            policy: TerminalIdentityIndex::default(),
        });
        assert!(find_duplicate_closure(&large_closures).is_some());

        // Non-adjacent duplicate lifecycle boundaries are caught across small and large slices.
        let b1 = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        let b2 = semantic_vocabulary::BoundaryMachineId::new(2).unwrap();
        assert_eq!(find_duplicate_boundary_key(&[b1, b2, b1], |&b| b), Some(b1));
        assert_eq!(find_duplicate_boundary_key(&[b2, b1], |&b| b), None);
        let mut large_boundaries: Vec<_> = (1u64..=20)
            .rev()
            .map(|id| semantic_vocabulary::BoundaryMachineId::new(id).unwrap())
            .collect();
        assert_eq!(find_duplicate_boundary_key(&large_boundaries, |&b| b), None);
        let b7 = semantic_vocabulary::BoundaryMachineId::new(7).unwrap();
        large_boundaries.push(b7);
        assert_eq!(
            find_duplicate_boundary_key(&large_boundaries, |&b| b),
            Some(b7)
        );
    }
}

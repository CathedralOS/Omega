// Normalized layout plan reports, deterministic placement sort keys, replay-equivalence checks, and FNV-1a fingerprints.

use crate::materialization_records::field_identities::validate_materialization_field_identities;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum LayoutPlacementReport {
    At {
        offset: u64,
    },
    Bits {
        container: u64,
        container_width: u64,
        destination_lsb: u64,
        source_lsb: u64,
        width: u64,
    },
}

impl Default for LayoutPlacementReport {
    fn default() -> Self {
        Self::At { offset: 0 }
    }
}

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct LayoutFieldEntryReport {
    pub field: Arc<str>,
    pub member_identity: Option<u64>,
    pub placement: LayoutPlacementReport,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct LayoutPlanReport {
    pub schema_report_fingerprint: u64,
    pub entries: Vec<LayoutFieldEntryReport>,
    pub offsets: Option<Vec<u64>>,
    pub size: Option<u64>,
    pub align: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumPayloadFieldLayoutReport {
    pub field: Arc<str>,
    pub member_identity: Option<u64>,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumCaseLayoutReport {
    pub case: Arc<str>,
    pub member_identity: Option<u64>,
    pub ordinal: u32,
    pub payload_fields: Vec<ConventionalSumPayloadFieldLayoutReport>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumLayoutReport {
    pub schema_report_fingerprint: u64,
    pub tag_offset: u64,
    pub tag_size: u64,
    pub tag_align: u64,
    pub common_fields: Vec<ConventionalSumPayloadFieldLayoutReport>,
    pub cases: Vec<ConventionalSumCaseLayoutReport>,
    pub size: u64,
    pub align: u64,
}

pub const CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PrivateCallbackLayoutDemandReport<SlotApplication> {
    pub slot_application: SlotApplication,
    pub slot_identity: Arc<str>,
    pub layout_subject_identity: Arc<str>,
    pub callback_requirement_identity: Arc<str>,
    pub placements: Vec<LayoutPlacementReport>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeLayoutPlanReport<SlotApplication> {
    pub layout: LayoutPlanReport,
    pub private_callback_demands: Vec<PrivateCallbackLayoutDemandReport<SlotApplication>>,
}

// @Volatile: Prefix `omega.layout-plan.v3` and `.max(1)` (reserving `0` as absent)
// are relied on by cached layout report comparisons; bump the tag on encoding changes.
pub fn normalized_layout_plan_report_fingerprint(layout: &LayoutPlanReport) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::new();
    hash.bytes(b"omega.layout-plan.v3");
    hash.u64(layout.schema_report_fingerprint);
    hash.byte(u8::from(layout.size.is_some()));
    if let Some(size) = layout.size {
        hash.u64(size);
    }
    hash.u64(layout.align);
    hash.u64(layout.entries.len() as u64);
    if entries_are_sorted(&layout.entries) {
        for entry in &layout.entries {
            hash_layout_entry(&mut hash, entry);
        }
    } else {
        for entry in sorted_entries(layout) {
            hash_layout_entry(&mut hash, entry);
        }
    }
    hash.finish().max(1)
}

fn hash_layout_entry(hash: &mut wire::fnv1a::Fnv1a, entry: &LayoutFieldEntryReport) {
    hash_optional_member_identity(hash, entry.member_identity, &entry.field);
    match entry.placement {
        LayoutPlacementReport::At { offset } => {
            hash.byte(0);
            hash.u64(offset);
        }
        LayoutPlacementReport::Bits {
            container,
            container_width,
            destination_lsb,
            source_lsb,
            width,
        } => {
            hash.byte(1);
            for value in [
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            ] {
                hash.u64(value);
            }
        }
    }
}

// @Volatile: Prefix `omega.conventional-sum-layout.v1` and `.max(1)` (reserving `0`
// as absent) are relied on by cached sum-layout comparisons.
pub fn normalized_conventional_sum_layout_report_fingerprint(
    layout: &ConventionalSumLayoutReport,
) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::new();
    hash.bytes(b"omega.conventional-sum-layout.v1");
    for value in [
        layout.schema_report_fingerprint,
        layout.tag_offset,
        layout.tag_size,
        layout.tag_align,
        layout.size,
        layout.align,
        layout.cases.len() as u64,
    ] {
        hash.u64(value);
    }
    if !layout.common_fields.is_empty() {
        hash.u64(layout.common_fields.len() as u64);
        for field in &layout.common_fields {
            hash_optional_member_identity(&mut hash, field.member_identity, &field.field);
            for value in [field.offset, field.size, field.align] {
                hash.u64(value);
            }
        }
    }
    for case in &layout.cases {
        hash.u64(u64::from(case.ordinal));
        hash_optional_member_identity(&mut hash, case.member_identity, &case.case);
        hash.u64(case.payload_fields.len() as u64);
        for field in &case.payload_fields {
            hash_optional_member_identity(&mut hash, field.member_identity, &field.field);
            for value in [field.offset, field.size, field.align] {
                hash.u64(value);
            }
        }
    }
    hash.finish().max(1)
}

pub fn conventional_sum_layout_reports_match_for_replay(
    current: &ConventionalSumLayoutReport,
    retained: &ConventionalSumLayoutReport,
) -> bool {
    if current.schema_report_fingerprint != retained.schema_report_fingerprint
        || current.tag_offset != retained.tag_offset
        || current.tag_size != retained.tag_size
        || current.tag_align != retained.tag_align
        || current.size != retained.size
        || current.align != retained.align
        || current.cases.len() != retained.cases.len()
        || current.common_fields.len() != retained.common_fields.len()
        || !conventional_sum_member_identities_are_unambiguous(current)
        || !conventional_sum_member_identities_are_unambiguous(retained)
    {
        return false;
    }

    if !conventional_sum_fields_match(&current.common_fields, &retained.common_fields) {
        return false;
    }

    current
        .cases
        .iter()
        .zip(&retained.cases)
        .all(|(current_case, retained_case)| {
            current_case.member_identity == retained_case.member_identity
                && (current_case.member_identity.is_some()
                    || current_case.case == retained_case.case)
                && current_case.ordinal == retained_case.ordinal
                && conventional_sum_fields_match(
                    &current_case.payload_fields,
                    &retained_case.payload_fields,
                )
        })
}

fn conventional_sum_fields_match(
    current: &[ConventionalSumPayloadFieldLayoutReport],
    retained: &[ConventionalSumPayloadFieldLayoutReport],
) -> bool {
    current.len() == retained.len()
        && current.iter().zip(retained).all(|(current, retained)| {
            current.member_identity == retained.member_identity
                && (current.member_identity.is_some() || current.field == retained.field)
                && current.offset == retained.offset
                && current.size == retained.size
                && current.align == retained.align
        })
}

fn conventional_sum_member_identities_are_unambiguous(
    layout: &ConventionalSumLayoutReport,
) -> bool {
    !has_repeated_member(&layout.common_fields, |field| {
        (field.member_identity, &field.field)
    }) && !has_repeated_member(&layout.cases, |case| (case.member_identity, &case.case))
        && layout.cases.iter().all(|case| {
            !has_repeated_member(&case.payload_fields, |field| {
                (field.member_identity, &field.field)
            })
        })
}

/// A member with an identity repeats only that identity; an unidentified
/// member repeats only another unidentified member with the same name.
fn has_repeated_member<Member>(
    members: &[Member],
    member: impl Fn(&Member) -> (Option<u64>, &str),
) -> bool {
    let key = |item| {
        let (identity, name) = member(item);
        (identity, identity.is_none().then_some(name))
    };
    // Small member lists (<= 16) avoid heap allocation via pairwise scan; larger lists
    // first check for strictly ascending keys before allocating and sorting.
    if members.len() <= 16 {
        return members.iter().enumerate().any(|(member_index, item)| {
            members[..member_index]
                .iter()
                .any(|prior| key(prior) == key(item))
        });
    }
    let mut strictly_ascending = true;
    for pair in members.windows(2) {
        match key(&pair[0]).cmp(&key(&pair[1])) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Greater => {
                strictly_ascending = false;
                break;
            }
        }
    }
    if strictly_ascending {
        return false;
    }
    let mut keys: Vec<_> = members.iter().map(key).collect();
    keys.sort_unstable();
    keys.windows(2).any(|pair| pair[0] == pair[1])
}

fn hash_optional_member_identity(hash: &mut wire::fnv1a::Fnv1a, identity: Option<u64>, name: &str) {
    match identity {
        Some(identity) => {
            hash.byte(1);
            hash.u64(identity);
        }
        None => {
            hash.byte(0);
            hash.u64(name.len() as u64);
            hash.bytes(name.as_bytes());
        }
    }
}

fn compare_entries(
    left: &LayoutFieldEntryReport,
    right: &LayoutFieldEntryReport,
) -> std::cmp::Ordering {
    member_sort_key(left)
        .cmp(&member_sort_key(right))
        .then_with(|| {
            layout_placement_sort_key(&left.placement)
                .cmp(&layout_placement_sort_key(&right.placement))
        })
}

fn entries_are_sorted(entries: &[LayoutFieldEntryReport]) -> bool {
    entries.len() <= 1
        || entries
            .windows(2)
            .all(|pair| compare_entries(&pair[0], &pair[1]) != std::cmp::Ordering::Greater)
}

fn sorted_entries(layout: &LayoutPlanReport) -> Vec<&LayoutFieldEntryReport> {
    let mut entries = layout.entries.iter().collect::<Vec<_>>();
    entries.sort_unstable_by(|left, right| compare_entries(left, right));
    entries
}

fn compare_canonical_placements(
    left: &[LayoutPlacementReport],
    right: &[LayoutPlacementReport],
) -> std::cmp::Ordering {
    left.len().cmp(&right.len()).then_with(|| {
        let mut left_buf = Vec::new();
        let left_sorted: &[LayoutPlacementReport] =
            if left.len() <= 1 || left.is_sorted_by_key(layout_placement_sort_key) {
                left
            } else {
                left_buf.extend(left.iter().copied());
                left_buf.sort_unstable_by_key(layout_placement_sort_key);
                left_buf.as_slice()
            };
        let mut right_buf = Vec::new();
        let right_sorted: &[LayoutPlacementReport] =
            if right.len() <= 1 || right.is_sorted_by_key(layout_placement_sort_key) {
                right
            } else {
                right_buf.extend(right.iter().copied());
                right_buf.sort_unstable_by_key(layout_placement_sort_key);
                right_buf.as_slice()
            };
        left_sorted
            .iter()
            .map(layout_placement_sort_key)
            .cmp(right_sorted.iter().map(layout_placement_sort_key))
    })
}

fn compare_callback_demands<SlotApplication>(
    left: &PrivateCallbackLayoutDemandReport<SlotApplication>,
    right: &PrivateCallbackLayoutDemandReport<SlotApplication>,
) -> std::cmp::Ordering {
    left.slot_identity
        .cmp(&right.slot_identity)
        .then_with(|| {
            left.callback_requirement_identity
                .cmp(&right.callback_requirement_identity)
        })
        .then_with(|| {
            left.layout_subject_identity
                .cmp(&right.layout_subject_identity)
        })
        .then_with(|| compare_canonical_placements(&left.placements, &right.placements))
}

fn hash_callback_demand<SlotApplication>(
    hash: &mut wire::fnv1a::Fnv1a,
    demand: &PrivateCallbackLayoutDemandReport<SlotApplication>,
    sorted_placements_scratch: &mut Vec<LayoutPlacementReport>,
) {
    for identity in [
        demand.slot_identity.as_bytes(),
        demand.layout_subject_identity.as_bytes(),
        demand.callback_requirement_identity.as_bytes(),
    ] {
        hash.u64(identity.len() as u64);
        hash.bytes(identity);
    }
    let placements: &[LayoutPlacementReport] = if demand.placements.len() <= 1
        || demand
            .placements
            .is_sorted_by_key(layout_placement_sort_key)
    {
        &demand.placements
    } else {
        sorted_placements_scratch.clear();
        sorted_placements_scratch.extend(demand.placements.iter().copied());
        sorted_placements_scratch.sort_unstable_by_key(layout_placement_sort_key);
        sorted_placements_scratch.as_slice()
    };
    hash.u64(placements.len() as u64);
    for placement in placements {
        let (tag, first, second, third, fourth, fifth) = layout_placement_sort_key(placement);
        hash.u64(u64::from(tag));
        for value in [first, second, third, fourth, fifth] {
            hash.u64(value);
        }
    }
}

// @Volatile: Prefix `omega.native-layout-plan.v2` and `.max(1)` (reserving `0` as
// absent) are relied on by native layout plan caching.
pub fn normalized_native_layout_plan_report_fingerprint<SlotApplication>(
    layout: &NativeLayoutPlanReport<SlotApplication>,
) -> u64 {
    let mut hash = wire::fnv1a::Fnv1a::new();
    hash.bytes(b"omega.native-layout-plan.v2");
    hash.u64(normalized_layout_plan_report_fingerprint(&layout.layout));
    hash.u64(layout.private_callback_demands.len() as u64);
    if layout.private_callback_demands.is_empty() {
        return hash.finish().max(1);
    }
    let mut sorted_placements_scratch = Vec::new();
    let demands_already_sorted = layout.private_callback_demands.len() <= 1
        || layout.private_callback_demands.windows(2).all(|pair| {
            compare_callback_demands(&pair[0], &pair[1]) != std::cmp::Ordering::Greater
        });
    if demands_already_sorted {
        for demand in &layout.private_callback_demands {
            hash_callback_demand(&mut hash, demand, &mut sorted_placements_scratch);
        }
    } else {
        let mut demands = layout.private_callback_demands.iter().collect::<Vec<_>>();
        demands.sort_unstable_by(|left, right| compare_callback_demands(left, right));
        for demand in demands {
            hash_callback_demand(&mut hash, demand, &mut sorted_placements_scratch);
        }
    }
    hash.finish().max(1)
}

pub fn layout_plan_reports_match_for_replay(
    current: &LayoutPlanReport,
    retained: &LayoutPlanReport,
) -> bool {
    if current.schema_report_fingerprint != retained.schema_report_fingerprint
        || current.size != retained.size
        || current.align != retained.align
        || current.entries.len() != retained.entries.len()
        || current.offsets != retained.offsets
        || validate_materialization_field_identities(current).is_err()
        || validate_materialization_field_identities(retained).is_err()
    {
        return false;
    }

    let entries_match = |current: &LayoutFieldEntryReport, retained: &LayoutFieldEntryReport| {
        current.member_identity == retained.member_identity
            && (current.member_identity.is_some() || current.field == retained.field)
            && current.placement == retained.placement
    };
    let current_sorted = entries_are_sorted(&current.entries);
    let retained_sorted = entries_are_sorted(&retained.entries);
    match (current_sorted, retained_sorted) {
        (true, true) => current
            .entries
            .iter()
            .zip(&retained.entries)
            .all(|(current, retained)| entries_match(current, retained)),
        (true, false) => current
            .entries
            .iter()
            .zip(sorted_entries(retained))
            .all(|(current, retained)| entries_match(current, retained)),
        (false, true) => sorted_entries(current)
            .into_iter()
            .zip(&retained.entries)
            .all(|(current, retained)| entries_match(current, retained)),
        (false, false) => sorted_entries(current)
            .into_iter()
            .zip(sorted_entries(retained))
            .all(|(current, retained)| entries_match(current, retained)),
    }
}

fn member_sort_key(entry: &LayoutFieldEntryReport) -> (u8, u64, &str) {
    match entry.member_identity {
        Some(identity) => (0, identity, ""),
        None => (1, 0, entry.field.as_ref()),
    }
}

pub fn layout_placement_sort_key(
    placement: &LayoutPlacementReport,
) -> (u8, u64, u64, u64, u64, u64) {
    match *placement {
        LayoutPlacementReport::At { offset } => (0, offset, 0, 0, 0, 0),
        LayoutPlacementReport::Bits {
            container,
            container_width,
            destination_lsb,
            source_lsb,
            width,
        } => (
            1,
            container,
            container_width,
            destination_lsb,
            source_lsb,
            width,
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_member_checks_work_across_linear_and_sorted_paths() {
        let make_sum = |case_count: usize, dup_last: bool| ConventionalSumLayoutReport {
            schema_report_fingerprint: 7,
            tag_offset: 0,
            tag_size: 4,
            tag_align: 4,
            common_fields: vec![],
            cases: (0..case_count)
                .map(|case_index| {
                    let id = if dup_last && case_index + 1 == case_count {
                        0
                    } else {
                        case_index as u64
                    };
                    ConventionalSumCaseLayoutReport {
                        case: format!("c{case_index}").into(),
                        member_identity: Some(id),
                        ordinal: case_index as u32,
                        payload_fields: vec![],
                    }
                })
                .collect(),
            size: 4,
            align: 4,
        };
        let small_ok = make_sum(4, false);
        assert!(conventional_sum_layout_reports_match_for_replay(
            &small_ok, &small_ok
        ));
        let small_dup = make_sum(4, true);
        assert!(!conventional_sum_layout_reports_match_for_replay(
            &small_dup, &small_dup
        ));
        let large_ok = make_sum(20, false);
        assert!(conventional_sum_layout_reports_match_for_replay(
            &large_ok, &large_ok
        ));
        let large_dup = make_sum(20, true);
        assert!(!conventional_sum_layout_reports_match_for_replay(
            &large_dup, &large_dup
        ));
    }

    #[test]
    fn normalized_fingerprints_are_order_independent_and_deterministic() {
        let alpha = LayoutFieldEntryReport {
            field: "alpha".into(),
            member_identity: Some(10),
            placement: LayoutPlacementReport::At { offset: 0 },
        };
        let beta = LayoutFieldEntryReport {
            field: "beta".into(),
            member_identity: Some(20),
            placement: LayoutPlacementReport::At { offset: 8 },
        };
        let plan_ab = LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: vec![alpha.clone(), beta.clone()],
            offsets: None,
            size: Some(16),
            align: 8,
        };
        let plan_ba = LayoutPlanReport {
            entries: vec![beta, alpha],
            ..plan_ab.clone()
        };
        let plan_fp = normalized_layout_plan_report_fingerprint(&plan_ab);
        assert_eq!(plan_fp, normalized_layout_plan_report_fingerprint(&plan_ba));
        assert_ne!(plan_fp, 0);

        let first_callback_demand = PrivateCallbackLayoutDemandReport {
            slot_application: (),
            slot_identity: "slot_a".into(),
            layout_subject_identity: "subj".into(),
            callback_requirement_identity: "req_a".into(),
            placements: vec![
                LayoutPlacementReport::At { offset: 8 },
                LayoutPlacementReport::At { offset: 0 },
            ],
        };
        let second_callback_demand = PrivateCallbackLayoutDemandReport {
            slot_application: (),
            slot_identity: "slot_b".into(),
            layout_subject_identity: "subj".into(),
            callback_requirement_identity: "req_b".into(),
            placements: vec![LayoutPlacementReport::Bits {
                container: 0,
                container_width: 64,
                destination_lsb: 0,
                source_lsb: 0,
                width: 64,
            }],
        };
        let native_a = NativeLayoutPlanReport {
            layout: plan_ab,
            private_callback_demands: vec![
                first_callback_demand.clone(),
                second_callback_demand.clone(),
            ],
        };
        let native_b = NativeLayoutPlanReport {
            layout: plan_ba,
            private_callback_demands: vec![
                second_callback_demand,
                PrivateCallbackLayoutDemandReport {
                    placements: vec![
                        LayoutPlacementReport::At { offset: 0 },
                        LayoutPlacementReport::At { offset: 8 },
                    ],
                    ..first_callback_demand
                },
            ],
        };
        let native_fp = normalized_native_layout_plan_report_fingerprint(&native_a);
        assert_eq!(
            native_fp,
            normalized_native_layout_plan_report_fingerprint(&native_b)
        );
        assert_ne!(native_fp, 0);
        assert_ne!(native_fp, plan_fp);

        // Demands sharing `(slot_identity, callback_requirement_identity)` still produce
        // identical fingerprints regardless of input order.
        let tied_a = PrivateCallbackLayoutDemandReport {
            slot_application: (),
            slot_identity: "shared_slot".into(),
            layout_subject_identity: "subj_a".into(),
            callback_requirement_identity: "shared_req".into(),
            placements: vec![LayoutPlacementReport::At { offset: 8 }],
        };
        let tied_b = PrivateCallbackLayoutDemandReport {
            slot_application: (),
            slot_identity: "shared_slot".into(),
            layout_subject_identity: "subj_b".into(),
            callback_requirement_identity: "shared_req".into(),
            placements: vec![LayoutPlacementReport::At { offset: 0 }],
        };
        let tied_c = PrivateCallbackLayoutDemandReport {
            slot_application: (),
            slot_identity: "shared_slot".into(),
            layout_subject_identity: "subj_a".into(),
            callback_requirement_identity: "shared_req".into(),
            placements: vec![LayoutPlacementReport::At { offset: 0 }],
        };
        let original_tied_order = NativeLayoutPlanReport {
            layout: native_a.layout.clone(),
            private_callback_demands: vec![tied_a.clone(), tied_b.clone(), tied_c.clone()],
        };
        let permuted_tied_order = NativeLayoutPlanReport {
            layout: native_a.layout,
            private_callback_demands: vec![tied_b, tied_c, tied_a],
        };
        assert_eq!(
            normalized_native_layout_plan_report_fingerprint(&original_tied_order),
            normalized_native_layout_plan_report_fingerprint(&permuted_tied_order)
        );
    }

    #[test]
    fn large_member_lists_and_one_sided_sorted_replay_match_consistently() {
        let make_sum = |reverse_cases: bool, duplicate_last: bool| {
            let mut cases: Vec<_> = (0u32..20)
                .map(|ordinal| ConventionalSumCaseLayoutReport {
                    case: format!("case_{ordinal:02}").into(),
                    member_identity: Some(u64::from(ordinal + 1)),
                    ordinal,
                    payload_fields: vec![],
                })
                .collect();
            if reverse_cases {
                cases.reverse();
            }
            if duplicate_last {
                cases[19].member_identity = cases[0].member_identity;
            }
            ConventionalSumLayoutReport {
                schema_report_fingerprint: 7,
                tag_offset: 0,
                tag_size: 1,
                tag_align: 1,
                common_fields: vec![],
                cases,
                size: 1,
                align: 1,
            }
        };
        let ascending = make_sum(false, false);
        assert!(conventional_sum_layout_reports_match_for_replay(
            &ascending, &ascending
        ));
        let reversed = make_sum(true, false);
        assert!(conventional_sum_layout_reports_match_for_replay(
            &reversed, &reversed
        ));
        let duplicated = make_sum(false, true);
        assert!(!conventional_sum_layout_reports_match_for_replay(
            &duplicated,
            &duplicated
        ));

        let sorted_plan = LayoutPlanReport {
            schema_report_fingerprint: 9,
            entries: vec![
                LayoutFieldEntryReport {
                    field: "alpha".into(),
                    member_identity: Some(1),
                    placement: LayoutPlacementReport::At { offset: 0 },
                },
                LayoutFieldEntryReport {
                    field: "beta".into(),
                    member_identity: Some(2),
                    placement: LayoutPlacementReport::At { offset: 8 },
                },
            ],
            offsets: Some(vec![0, 8]),
            size: Some(16),
            align: 8,
        };
        let mut unsorted_plan = sorted_plan.clone();
        unsorted_plan.entries.reverse();
        assert!(layout_plan_reports_match_for_replay(
            &sorted_plan,
            &unsorted_plan
        ));
        assert!(layout_plan_reports_match_for_replay(
            &unsorted_plan,
            &sorted_plan
        ));
    }
}

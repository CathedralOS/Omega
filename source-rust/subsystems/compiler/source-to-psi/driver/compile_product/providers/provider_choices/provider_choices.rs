// We normalize executed Build provider overrides, supplier exports, dependency
// defaults, and authored source defaults (`authored_defaults`) directly over
// Stage 02 `SymbolId`s while the exact source is still present. For each
// target, explicit Build overrides take precedence over both authored source
// defaults and dependency defaults; any two distinct providers bound to the
// same slot on overlapping targets fail closed with `ConflictingProviders`.
// `SeenTargetSet` scans linearly up to `SEEN_TARGET_INLINE_LIMIT` (16) targets
// and promotes to an open-addressed power-of-two slot table at 50% load so
// typical builds with a handful of targets avoid allocating a hash table.

// Scope boundary: this module only chooses source-level provider records and
// collects their declaration root `SymbolId`s. Full conformance contracts are
// checked later by the lowered-form checker, and no native/ABI `ProviderPlan`
// is fabricated here.

mod authored_defaults;
pub use authored_defaults::{
    SideTableTargetProviderDefaults, retain_provider_defaults_from_side_tables,
};

use crate::compile_product::provider_declarations::SideTableProviderSelection;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::SymbolId;

/// Side-table counterpart of [`PreparedProviderChoices`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTablePreparedProviderChoices {
    pub selections: Vec<SideTableProviderSelection>, // Normalized non-conflicting provider bindings.
    pub declaration_roots: Vec<SymbolId>, // Deduplicated Stage 02 symbols of all selected subjects and providers.
}

/// Side-table provider-choice normalizer: selects target-matching explicit
/// providers and non-conflicting fallback defaults with fail-closed duplicate
/// slot refusal, completely decoupled from `TypedTrees`.
pub fn prepare_provider_choices_from_side_tables(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    target: Option<&str>,
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let matches_target = |selection: &SideTableProviderSelection| {
        selection.target.is_none_or(|choice_target| {
            target.is_none_or(|name| choice_target.canonical_name() == name)
        })
    };
    let targets_overlap =
        |left: Option<semantic_vocabulary::source_selections::ProductTarget>,
         right: Option<semantic_vocabulary::source_selections::ProductTarget>| {
            left.is_none() || right.is_none() || left == right
        };
    let mut selections: Vec<SideTableProviderSelection> = Vec::new();
    let mut declaration_roots: Vec<SymbolId> = Vec::new();

    for selection in explicit.iter().filter(|choice| matches_target(choice)) {
        let mut already_covered = false;
        for existing in &selections {
            if existing.subject.same_slot(&selection.subject)
                && targets_overlap(existing.target, selection.target)
            {
                if existing.provider.symbol != selection.provider.symbol {
                    let conflict_target = selection
                        .target
                        .or(existing.target)
                        .map(|choice_target| choice_target.canonical_name())
                        .or(target);
                    let message = match conflict_target {
                        Some(target_name) => format!(
                            "conflicting providers on target `{target_name}`: the Build declares `{}` and `{}`",
                            existing.provider.path, selection.provider.path
                        ),
                        None => format!(
                            "provider slot `{}` has conflicting selections `{}` and `{}`",
                            selection.subject.path, existing.provider.path, selection.provider.path
                        ),
                    };
                    return Err(diagnostic(DriverRefusalKind::ConflictingProviders, message));
                }
                if existing.target == selection.target || existing.target.is_none() {
                    already_covered = true;
                }
            }
        }
        if already_covered {
            continue;
        }
        selections.push(selection.clone());
        for sym in [selection.subject.symbol, selection.provider.symbol] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    for default_selection in defaults.iter().filter(|choice| matches_target(choice)) {
        // A target filter already limited both lists to applicable rows.
        if selections.iter().any(|existing| {
            existing.subject.same_slot(&default_selection.subject)
                && (target.is_some()
                    || existing.target.is_none()
                    || existing.target == default_selection.target)
        }) {
            continue;
        }
        selections.push(default_selection.clone());
        for sym in [
            default_selection.subject.symbol,
            default_selection.provider.symbol,
        ] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

/// Side-table counterpart of [`prepare_export`]: validates supplier-exported
/// provider selections directly over Stage 02 [`SymbolId`]s, refusing targeted
/// exports and conflicting duplicate slot exports fail-closed.
pub fn prepare_export_from_side_tables(
    exports: &[SideTableProviderSelection],
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut selections: Vec<SideTableProviderSelection> = Vec::with_capacity(exports.len());
    let mut declaration_roots: Vec<SymbolId> = Vec::new();
    for export in exports {
        if export.subject.application.is_some() || export.provider.application.is_some() {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "an applied generic provider export needs its exact closed application in Psi",
            ));
        }
        if export.target.is_some() {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "a supplier export does not choose its receiver or target",
            ));
        }
        if let Some(existing) = selections
            .iter()
            .find(|existing| existing.subject.same_slot(&export.subject))
        {
            if existing.provider.symbol != export.provider.symbol {
                return Err(diagnostic(
                    DriverRefusalKind::ConflictingProviders,
                    format!(
                        "conflicting exported providers for slot `{}`: `{}` and `{}`",
                        export.subject.path, existing.provider.path, export.provider.path
                    ),
                ));
            }
            continue;
        }
        selections.push(export.clone());
        for sym in [export.subject.symbol, export.provider.symbol] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    declaration_roots.sort_unstable();
    declaration_roots.dedup();
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

/// Side-table counterpart of [`prepare_with_source_defaults`]: normalizes
/// explicit Build overrides, dependency defaults, and authored source defaults
/// across all requested and declared targets directly over Stage 02
/// [`SymbolId`]s, failing closed on conflicting overrides or competing
/// defaults with [`DriverRefusalKind::ConflictingProviders`].
pub fn prepare_with_source_defaults_from_side_tables(
    targets: &[&str],
    overrides: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    source_defaults: &[SideTableTargetProviderDefaults],
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut seen_targets = SeenTargetSet::default();
    let mut selections: Vec<SideTableProviderSelection> = Vec::new();
    let mut declaration_roots: Vec<SymbolId> = Vec::new();

    let source_default_targets = source_defaults
        .iter()
        .filter_map(|row| row.target.as_deref());
    let declared_targets = defaults
        .iter()
        .chain(overrides)
        .filter_map(|row| row.target.map(|target| target.canonical_name()))
        .chain(source_default_targets);

    for target in targets.iter().copied().chain(declared_targets) {
        if !seen_targets.insert(target) {
            continue;
        }
        let matches_target = |selection: &SideTableProviderSelection,
                              outer_target: Option<&str>|
         -> Result<bool, Vec<Diagnostic>> {
            let inner_target = selection.target.map(|choice| choice.canonical_name());
            if outer_target
                .zip(inner_target)
                .is_some_and(|(outer, inner)| outer != inner)
            {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider default changed its exact source target",
                ));
            }
            Ok(outer_target
                .or(inner_target)
                .is_none_or(|selected| selected == target))
        };

        let mut target_overrides: Vec<&SideTableProviderSelection> = Vec::new();
        for selection in overrides {
            if !matches_target(selection, None)? {
                continue;
            }
            if let Some(existing) = target_overrides
                .iter()
                .find(|existing| existing.subject.same_slot(&selection.subject))
            {
                if existing.provider.symbol != selection.provider.symbol {
                    return Err(diagnostic(
                        DriverRefusalKind::ConflictingProviders,
                        format!(
                            "conflicting providers on target `{target}`: the Build declares `{}` and `{}`",
                            existing.provider.path, selection.provider.path
                        ),
                    ));
                }
                continue;
            }
            target_overrides.push(selection);
        }

        let mut target_defaults: Vec<&SideTableProviderSelection> = Vec::new();
        for wrapper in source_defaults {
            for selection in &wrapper.selections {
                if !matches_target(selection, wrapper.target.as_deref())? {
                    continue;
                }
                if target_overrides
                    .iter()
                    .any(|override_row| override_row.subject.same_slot(&selection.subject))
                {
                    continue;
                }
                if let Some(existing) = target_defaults
                    .iter()
                    .find(|existing| existing.subject.same_slot(&selection.subject))
                {
                    if existing.provider.symbol != selection.provider.symbol {
                        return Err(diagnostic(
                            DriverRefusalKind::ConflictingProviders,
                            format!(
                                "conflicting providers on target `{target}`: the target package declares `{}` and `{}`",
                                existing.provider.path, selection.provider.path
                            ),
                        ));
                    }
                    continue;
                }
                target_defaults.push(selection);
            }
        }
        for selection in defaults {
            if !matches_target(selection, None)? {
                continue;
            }
            if target_overrides
                .iter()
                .any(|override_row| override_row.subject.same_slot(&selection.subject))
            {
                continue;
            }
            if let Some(existing) = target_defaults
                .iter()
                .find(|existing| existing.subject.same_slot(&selection.subject))
            {
                if existing.provider.symbol != selection.provider.symbol {
                    return Err(diagnostic(
                        DriverRefusalKind::ConflictingProviders,
                        format!(
                            "conflicting providers on target `{target}`: the target package declares `{}` and `{}`",
                            existing.provider.path, selection.provider.path
                        ),
                    ));
                }
                continue;
            }
            target_defaults.push(selection);
        }

        for selection in target_overrides.into_iter().chain(target_defaults) {
            if !selections.contains(selection) {
                selections.push(selection.clone());
            }
            for sym in [selection.subject.symbol, selection.provider.symbol] {
                if !declaration_roots.contains(&sym) {
                    declaration_roots.push(sym);
                }
            }
        }
    }
    declaration_roots.sort_unstable();
    declaration_roots.dedup();
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

#[cfg(test)]
type Slot = ((u32, u32), Option<String>);

fn diagnostic(kind: DriverRefusalKind, reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic::error(reason).with_refusal_kind(kind)]
}

#[cfg(test)]
fn shares_source_receiver(left: &[String], right: &[String]) -> bool {
    left.iter().any(|left_row| right.contains(left_row))
}

#[cfg(test)]
fn expand_slots(slot: (u32, u32), application: Option<&str>, available: &[Slot]) -> Vec<Slot> {
    match application {
        Some(application) => vec![(slot, Some(application.to_owned()))],
        None => {
            let start = available.partition_point(|candidate| candidate.0 < slot);
            let end = available[start..].partition_point(|candidate| candidate.0 == slot) + start;
            if start == end {
                vec![(slot, None)]
            } else {
                available[start..end].to_vec()
            }
        }
    }
}

#[cfg(test)]
fn slot_matches_declaration(
    slot: (u32, u32),
    application: Option<&str>,
    available: &[Slot],
    target_slot: &Slot,
) -> bool {
    if slot != target_slot.0 {
        return false;
    }
    match (application, target_slot.1.as_deref()) {
        (Some(application), Some(target_application)) => application == target_application,
        (Some(_), None) => false,
        (None, None) => {
            let start = available.partition_point(|candidate| candidate.0 < slot);
            available
                .get(start)
                .is_none_or(|candidate| candidate.0 != slot)
        }
        (None, Some(_)) => available.binary_search(target_slot).is_ok(),
    }
}

const SEEN_TARGET_INLINE_LIMIT: usize = 16;
const EMPTY_TARGET_SLOT: u32 = u32::MAX;

fn target_name_hash(target_name: &str) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, target_name)
}

#[derive(Default)]
struct SeenTargetSet<'a> {
    entries: Vec<&'a str>,     // Inserted target names in insertion order.
    slots: Option<Box<[u32]>>, // Open-addressed index into `entries` once `entries.len() > 16`; `EMPTY_TARGET_SLOT` marks empty.
}

impl<'a> SeenTargetSet<'a> {
    fn contains(&self, target_name: &str) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&target_name);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_TARGET_SLOT {
                return false;
            }
            if self.entries[entry_slot as usize] == target_name {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_TARGET_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, target_name) in self.entries.iter().copied().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("seen target index fits u32");
            assert!(
                entry_slot != EMPTY_TARGET_SLOT,
                "seen target index collides with empty slot sentinel"
            );
            let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_TARGET_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, target_name: &'a str) -> bool {
        if self.contains(target_name) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(target_name);
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(entry_index).expect("seen target index fits u32");
                assert!(
                    entry_slot != EMPTY_TARGET_SLOT,
                    "seen target index collides with empty slot sentinel"
                );
                let slot_mask = slots.len() - 1;
                let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_TARGET_SLOT {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = entry_slot;
            }
        } else if self.entries.len() > SEEN_TARGET_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

#[cfg(test)]
mod slot_matching_tests {
    use super::{
        SeenTargetSet, Slot, expand_slots, prepare_export_from_side_tables, shares_source_receiver,
        slot_matches_declaration,
    };
    use crate::compile_product::provider_declarations::{
        SideTableProviderSelection, SideTableProviderSelectionIdentity,
    };
    use source_text::{SourceId, SourceSpan, Span};
    use symbol_resolved_trees::side_table::SymbolId;

    #[test]
    fn exported_generic_application_requires_exact_psi_identity() {
        let export = SideTableProviderSelection {
            subject: SideTableProviderSelectionIdentity {
                symbol: SymbolId::new(2).unwrap(),
                path: "Output<u32>".to_owned(),
                application: Some("Output<u32>".to_owned()),
                application_graph: None,
            },
            provider: SideTableProviderSelectionIdentity {
                symbol: SymbolId::new(3).unwrap(),
                path: "Writer".to_owned(),
                application: None,
                application_graph: None,
            },
            target: None,
            composition_mode: Default::default(),
            source_span: SourceSpan::new(SourceId(0), Span::new(0, 1)),
        };
        let refusal = prepare_export_from_side_tables(&[export]).unwrap_err();
        assert!(refusal[0].message.contains("exact closed application"));
    }

    #[test]
    fn matches_slot_agrees_with_slots_contains_for_applied_and_bare_declarations() {
        let mut available: Vec<Slot> = vec![
            ((1, 1), Some("AppA".to_owned())),
            ((1, 1), Some("AppB".to_owned())),
            ((3, 1), Some("AppC".to_owned())),
        ];
        available.sort();

        let declarations: [((u32, u32), Option<&str>); 3] =
            [((1, 1), None), ((2, 1), None), ((1, 1), Some("AppB"))];
        let probes: Vec<Slot> = vec![
            ((1, 1), None),
            ((1, 1), Some("AppA".to_owned())),
            ((1, 1), Some("AppB".to_owned())),
            ((1, 1), Some("AppZ".to_owned())),
            ((2, 1), None),
            ((2, 1), Some("AppA".to_owned())),
            ((3, 1), Some("AppC".to_owned())),
        ];
        for (slot, application) in declarations {
            let expanded = expand_slots(slot, application, &available);
            for probe in &probes {
                assert_eq!(
                    slot_matches_declaration(slot, application, &available, probe),
                    expanded.contains(probe),
                    "mismatch for probe {probe:?}"
                );
            }
        }
        assert!(shares_source_receiver(
            &["RecvA".to_owned(), "RecvB".to_owned()],
            &["RecvB".to_owned()],
        ));
        assert!(!shares_source_receiver(
            &["RecvA".to_owned()],
            &["RecvC".to_owned()],
        ));

        let target_names: Vec<String> = (0..32).map(|step| format!("target-{step}")).collect();
        let mut seen = SeenTargetSet::default();
        for name in &target_names {
            assert!(seen.insert(name.as_str()));
            assert!(!seen.insert(name.as_str()));
        }
        assert!(seen.slots.is_some());
        for name in target_names.iter().rev() {
            assert!(!seen.insert(name.as_str()));
        }
    }
}

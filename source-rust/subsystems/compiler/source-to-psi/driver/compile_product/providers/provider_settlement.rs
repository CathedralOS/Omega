// Computes the remaining layout-preparation or provider-judgment work needed to settle boundary slots for a target.

use crate::compile_product::provider_declarations::SideTableProviderSelection;
use symbol_resolved_trees::side_table::SymbolId;

/// Side-table counterpart of `Supply` pairing a boundary slot [`SymbolId`] with
/// its admitted provider [`SymbolId`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTableSupply {
    pub slot: SymbolId,     // Boundary trait slot being satisfied.
    pub provider: SymbolId, // Admitted provider declaration chosen for `slot`.
}

/// Side-table counterpart of [`ChosenDefaultLayout`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableChosenDefaultLayout {
    pub target: String, // Canonical target name (matches `ProductTarget::canonical_name`).
    pub selection: SideTableProviderSelection,
}

/// Side-table counterpart of [`ProviderWork`], decoupled from `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableProviderWork {
    Complete,
    JudgeProviders(Vec<SideTableSupply>), // Providers whose layouts are ready and whose bodies still need Stage 06 checking.
    PrepareLayouts(Vec<SideTableChosenDefaultLayout>), // Cumulative set of default layouts (existing + newly missing) to prepare before judging.
}

/// Project a [`SideTableProviderSelection`] into its [`SideTableSupply`].
pub fn selected_supply_from_side_tables(selection: &SideTableProviderSelection) -> SideTableSupply {
    SideTableSupply {
        slot: selection.subject.symbol,
        provider: selection.provider.symbol,
    }
}

/// Determine remaining provider work for `target` directly over Stage 02
/// [`SymbolId`]s without `TypedTrees`.
pub fn settle_provider_work_from_side_tables(
    required_slots: &[SymbolId],
    judged_providers: &[SymbolId],
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    prepared_defaults: &[SideTableChosenDefaultLayout],
    target: &str,
) -> SideTableProviderWork {
    let mut missing_layouts = Vec::new();
    let mut pending_supplies = Vec::new();

    for &slot in required_slots {
        let explicit_match = explicit.iter().find(|selection| {
            selection.subject.symbol == slot
                && selection
                    .target
                    .is_none_or(|choice_target| choice_target.canonical_name() == target)
        });
        if let Some(selection) = explicit_match {
            if !judged_providers.contains(&selection.provider.symbol) {
                let supply = selected_supply_from_side_tables(selection);
                if !pending_supplies.contains(&supply) {
                    pending_supplies.push(supply);
                }
            }
            continue;
        }
        let default_match = defaults.iter().find(|selection| {
            selection.subject.symbol == slot
                && selection
                    .target
                    .is_none_or(|choice_target| choice_target.canonical_name() == target)
        });
        if let Some(selection) = default_match {
            let chosen = SideTableChosenDefaultLayout {
                target: target.to_owned(),
                selection: selection.clone(),
            };
            if !prepared_defaults.contains(&chosen) {
                if !missing_layouts.contains(&chosen) {
                    missing_layouts.push(chosen);
                }
            } else if !judged_providers.contains(&selection.provider.symbol) {
                let supply = selected_supply_from_side_tables(selection);
                if !pending_supplies.contains(&supply) {
                    pending_supplies.push(supply);
                }
            }
        }
    }

    // Layout preparation must finish before we judge default provider bodies,
    // so any missing default layouts preempt pending provider judgments.
    if !missing_layouts.is_empty() {
        let mut combined = prepared_defaults.to_vec();
        for layout in missing_layouts {
            if !combined.contains(&layout) {
                combined.push(layout);
            }
        }
        SideTableProviderWork::PrepareLayouts(combined)
    } else if !pending_supplies.is_empty() {
        SideTableProviderWork::JudgeProviders(pending_supplies)
    } else {
        SideTableProviderWork::Complete
    }
}

/// Target default provider whose storage layouts must be prepared for `target`
/// (wiki/spec/layouts/plans.md#layout-demand-and-validation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChosenDefaultLayout {
    pub target: String,
    pub selection: crate::compile_product::provider_declarations::ProviderSelection,
}

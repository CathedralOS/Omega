//! Resolves provider bodies during source checking. Targets supply only
//! declared numeric capabilities; native ABI planning and codegen run later.
use crate::compile_product::provider_declarations::SideTableProviderSelection;
use crate::driver::judge_lowered_source;
use checked_program_to_psi as production;
use checked_program_to_psi::{
    DeclaredBoundaryRequirement as ReachedBoundaryRequirement, PreparedTargetSupply, SupplyPurpose,
    SupplySelection, TargetSupplyRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_source_publication::source_roster;
use prepared_typed_trees_to_lowered_program::LoweredRosterClosure;
use symbol_resolved_trees::side_table::SymbolId;

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests;

/// Side-table counterpart of `Supply` pairing a boundary slot [`SymbolId`] with
/// its admitted provider [`SymbolId`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTableSupply {
    pub slot: SymbolId,
    pub provider: SymbolId,
}

/// Side-table counterpart of [`ChosenDefaultLayout`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableChosenDefaultLayout {
    pub target: String,
    pub selection: SideTableProviderSelection,
}

/// Side-table counterpart of [`ProviderWork`], decoupled from `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableProviderWork {
    Complete,
    JudgeProviders(Vec<SideTableSupply>),
    PrepareLayouts(Vec<SideTableChosenDefaultLayout>),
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

/// Side-table counterpart of [`predict_default_layouts`]: predicts uncontested,
/// unoutranked target default layouts reachable from `roots`, `build`
/// selections, and already-predicted defaults directly over Stage 02
/// [`SymbolId`]s, sorted deterministically by target then declaration order.
#[allow(dead_code)]
pub(in super::super) fn predict_default_layouts_from_side_tables(
    roots: &[SymbolId],
    targets: &[&str],
    build: &[SideTableProviderSelection],
    native_bindings: &[crate::compile_product::SideTableNativeBuildSupply],
    defaults: &[crate::compile_product::provider_choices::SideTableTargetProviderDefaults],
    mut demanded_dependencies: impl FnMut(SymbolId) -> Vec<SymbolId>,
) -> Vec<SideTableChosenDefaultLayout> {
    let mut predicted = Vec::new();
    if roots.is_empty() || defaults.iter().all(|row| row.selections.is_empty()) {
        return predicted;
    }
    let applies = |selection: &SideTableProviderSelection, target: &str| {
        selection
            .target
            .is_none_or(|selected| selected.canonical_name() == target)
    };
    let mut outranked_slots: Vec<SymbolId> = Vec::new();
    let mut available_slot_owners: Vec<(SymbolId, usize)> = Vec::new();
    let mut available: Vec<&SideTableProviderSelection> = Vec::new();

    for &target in targets {
        available.clear();
        available.extend(
            defaults
                .iter()
                .filter(|row| row.target.as_deref().is_none_or(|row| row == target))
                .flat_map(|row| &row.selections)
                .filter(|selection| applies(selection, target)),
        );
        if available.is_empty() {
            continue;
        }
        let target_build: Vec<&SideTableProviderSelection> = build
            .iter()
            .filter(|selection| applies(selection, target))
            .collect();
        outranked_slots.clear();
        for selection in &target_build {
            outranked_slots.push(selection.subject.symbol);
        }
        for supply in native_bindings {
            if supply.selection.target.canonical_name() == target {
                outranked_slots.push(supply.selection.subject);
            }
        }
        available_slot_owners.clear();
        for (available_index, selection) in available.iter().enumerate() {
            available_slot_owners.push((selection.subject.symbol, available_index));
        }
        available_slot_owners.sort_unstable();
        available_slot_owners.dedup();
        for pair in available_slot_owners.windows(2) {
            if pair[0].0 == pair[1].0 {
                outranked_slots.push(pair[0].0);
            }
        }
        outranked_slots.sort_unstable();
        outranked_slots.dedup();

        let mut reached: Vec<SymbolId> = Vec::new();
        let mut queue: Vec<SymbolId> = roots.to_vec();
        for selection in &target_build {
            queue.push(selection.provider.symbol);
        }
        let mut target_predicted: Vec<SideTableChosenDefaultLayout> = Vec::new();
        loop {
            while let Some(symbol) = queue.pop() {
                if reached.contains(&symbol) {
                    continue;
                }
                reached.push(symbol);
                for next in demanded_dependencies(symbol) {
                    if !reached.contains(&next) {
                        queue.push(next);
                    }
                }
            }
            let before = available.len();
            available.retain(|selection| {
                let is_reached = outranked_slots
                    .binary_search(&selection.subject.symbol)
                    .is_err()
                    && reached.contains(&selection.subject.symbol);
                if is_reached {
                    queue.push(selection.provider.symbol);
                    target_predicted.push(SideTableChosenDefaultLayout {
                        target: target.to_owned(),
                        selection: (*selection).clone(),
                    });
                }
                !is_reached
            });
            if available.is_empty() || available.len() == before {
                break;
            }
        }
        predicted.extend(target_predicted);
    }
    predicted.sort_by_cached_key(|layout| {
        (
            targets.iter().position(|target| *target == layout.target),
            defaults
                .iter()
                .flat_map(|row| &row.selections)
                .position(|selection| *selection == layout.selection),
        )
    });
    predicted
}

/// Iterate the single bound slot or all coordinates of an operator family in
/// canonical order. The roster and the default predictor see the same slots.
pub(crate) fn selected_supplies(
    selection: &crate::compile_product::provider_declarations::ProviderSelection,
) -> impl Iterator<Item = crate::source_state::trait_definition::Supply> + '_ {
    use crate::compile_product::provider_declarations::ProviderSelectionSubject;
    use crate::source_state::trait_definition::Supply;
    let provider = selection.provider_type.symbol;
    let (single, coordinates) = match &selection.subject {
        ProviderSelectionSubject::BoundaryTrait(identity)
        | ProviderSelectionSubject::BoundaryRequirement(identity) => {
            (Some(identity.symbol), &[][..])
        }
        ProviderSelectionSubject::BoundaryOperatorFamily(family) => (None, family.coordinates()),
    };
    single
        .into_iter()
        .chain(coordinates.iter().map(|coordinate| coordinate.symbol))
        .map(move |slot| Supply { slot, provider })
}

/// Inputs for scanning provider demand on a lowered closure before Stage 06.
pub(in super::super) struct LoweredSupplySource<'a> {
    pub targets: &'a [super::super::entries::source_targets::SourceTarget],
    pub lowered: &'a LoweredRosterClosure<'a>,
    pub build: &'a [crate::compile_product::provider_declarations::ProviderSelection],
    pub native_bindings: &'a [provider_choice_inputs::NativeBuildSupply],
    pub defaults: &'a [crate::compile_product::provider_declarations::TargetProviderDefaults],
    pub layout_prepared: &'a [ChosenDefaultLayout],
    /// True if `layout_prepared` came from [`predict_default_layouts`] and is unconfirmed.
    pub predicted: bool,
}

/// Inputs for scanning provider demand on an accepted Product.
pub(in super::super) struct ProductSupplySource<'a> {
    pub targets: &'a [super::super::entries::source_targets::SourceTarget],
    /// Checked source and roster from the previous pass.
    pub publication: &'a judge_lowered_source::SourcePublication,
    /// Build provider selections and target package defaults.
    pub build: &'a [crate::compile_product::provider_declarations::ProviderSelection],
    pub native_bindings: &'a [provider_choice_inputs::NativeBuildSupply],
    pub defaults: &'a [crate::compile_product::provider_declarations::TargetProviderDefaults],
    /// Target defaults whose layouts are already prepared.
    pub layout_prepared: &'a [ChosenDefaultLayout],
}

/// Target default provider whose storage layouts must be prepared for `target`
/// (wiki/spec/layouts/plans.md#layout-demand-and-validation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChosenDefaultLayout {
    pub target: String,
    pub selection: crate::compile_product::provider_declarations::ProviderSelection,
}

/// Next step requested by a provider-demand scan.
#[derive(Debug)]
pub(in super::super) enum ProviderWork {
    /// Publication already includes every provider chosen by any target.
    Complete,
    /// Additional reachable providers to check on the current prepared source.
    JudgeProviders(Vec<crate::source_state::trait_definition::Supply>),
    /// Targets chose unprepared default layouts; re-prepare the source for all
    /// listed defaults (existing plus new) and re-check.
    PrepareLayouts(Vec<ChosenDefaultLayout>),
}

/// Result of scanning a lowered closure; can report `Mispredicted` only when
/// prepared from predicted defaults.
#[derive(Debug)]
pub(in super::super) enum LoweredWork {
    /// Proceed with the scanned work.
    Settle(ProviderWork),
    /// Targets did not match the predicted defaults; discard this source and
    /// resolve from an unprepared source instead.
    Mispredicted,
}

/// Scan result plus fields used to confirm or reject a default prediction.
#[cfg(feature = "legacy-typed-trees")]
struct ProviderScan {
    work: ProviderWork,
    /// All checked defaults chosen by targets (prepared or not).
    chosen_layouts: Vec<ChosenDefaultLayout>,
    /// True if every target walk succeeded (failed walks cannot confirm predictions).
    every_target_walked: bool,
}

/// Shared view over a lowered or checked Product's requirements and declarations.
#[cfg(feature = "legacy-typed-trees")]
enum ProviderEvidence<'a> {
    Lowered(&'a terminal_check_tables::program::Elaboration),
    Checked(&'a production::AcceptedTerminalSource),
}

#[cfg(feature = "legacy-typed-trees")]
impl<'a> ProviderEvidence<'a> {
    fn elaboration(&self) -> &'a terminal_check_tables::program::Elaboration {
        match self {
            Self::Lowered(elaboration) => elaboration,
            Self::Checked(accepted) => accepted.closure().elaboration(),
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
struct ModuleDemand<'a> {
    evidence: ProviderEvidence<'a>,
    declared: Vec<ReachedBoundaryRequirement>,
    roots: Vec<semantic_vocabulary::MachineId>,
}

#[cfg(feature = "legacy-typed-trees")]
impl<'a> ModuleDemand<'a> {
    fn read(
        source: &crate::source_state::FrozenTypedTrees,
        evidence: ProviderEvidence<'a>,
        roster: &source_roster::SourceCompilationRoster,
    ) -> Result<Self, Vec<Diagnostic>> {
        let elaboration = evidence.elaboration();
        let declared = production::boundary_requirements_declared_for(source, elaboration)
            .map_err(|error| vec![error])?;
        // Treat every bound Build entry as a walk root across all targets
        // until per-target entry selection narrows this.
        let mut roots = roster
            .entries
            .iter()
            .map(|entry| {
                elaboration
                    .machines
                    .iter()
                    .find_map(|(machine, symbol)| (*symbol == *entry).then_some(machine))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "no product route yet: the accepted module does not hold a program entry the Build binds",
                            )
                            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                        ]
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        for exported in &roster.exported_machines {
            if let Some(machine) = elaboration
                .machines
                .iter()
                .find_map(|(machine, symbol)| (*symbol == *exported).then_some(machine))
                && !roots.contains(&machine)
            {
                roots.push(machine);
            }
        }
        Ok(Self {
            evidence,
            declared,
            roots,
        })
    }

    fn prepare(
        &self,
        source: &crate::source_state::FrozenTypedTrees,
        build: &[crate::compile_product::provider_declarations::ProviderSelection],
        native_bindings: &[provider_choice_inputs::NativeBuildSupply],
        defaults: &[crate::compile_product::provider_declarations::TargetProviderDefaults],
        target: Option<&str>,
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<PreparedTargetSupply, Vec<Diagnostic>> {
        // Include exported provider members as roots so entryless suppliers walk their dependencies.
        let elaboration = self.evidence.elaboration();
        let module = &elaboration.module;
        let mut roots = std::borrow::Cow::Borrowed(self.roots.as_slice());
        if !module.interfaces.provider_exports.is_empty() {
            let roots = roots.to_mut();
            roots.extend(
                module
                    .interfaces
                    .provider_exports
                    .iter()
                    .flat_map(|record| record.members.iter().map(|member| member.machine)),
            );
            roots.sort_unstable();
            roots.dedup();
        }
        let request = TargetSupplyRequest {
            purpose: SupplyPurpose::Product,
            source,
            module,
            declared: &self.declared,
            boundary_symbols: Some(&elaboration.boundaries),
            roots: &roots,
            judged: &elaboration.supplied,
            build,
            native_bindings,
            defaults,
            target,
            numeric_support,
        };
        match self.evidence {
            ProviderEvidence::Lowered(elaboration) => PreparedTargetSupply::prepare_from_lowered(
                request,
                &elaboration.static_conformances,
            ),
            ProviderEvidence::Checked(_) => PreparedTargetSupply::prepare(request),
        }
    }
}

fn has_chosen_default(
    rows: &[ChosenDefaultLayout],
    target: &str,
    selection: &crate::compile_product::provider_declarations::ProviderSelection,
) -> bool {
    rows.iter()
        .any(|existing| existing.target == target && existing.selection == *selection)
}

fn symbol_order_key(symbol: symbols::SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[allow(clippy::too_many_arguments)]
#[cfg(feature = "legacy-typed-trees")]
fn scan_provider_work(
    demand: &ModuleDemand<'_>,
    source: &crate::source_state::FrozenTypedTrees,
    roster: &source_roster::SourceCompilationRoster,
    targets: &[super::super::entries::source_targets::SourceTarget],
    build: &[crate::compile_product::provider_declarations::ProviderSelection],
    native_bindings: &[provider_choice_inputs::NativeBuildSupply],
    defaults: &[crate::compile_product::provider_declarations::TargetProviderDefaults],
    layout_prepared: &[ChosenDefaultLayout],
) -> Result<ProviderScan, Vec<Diagnostic>> {
    let external = &demand.evidence.elaboration().external_provider_candidates;
    let mut new_supplies = Vec::new();
    let mut unprepared = Vec::new();
    let mut chosen_layouts = Vec::new();
    let mut every_target_walked = true;
    for profile in targets {
        let Ok(supply) = demand.prepare(
            source,
            build,
            native_bindings,
            defaults,
            Some(profile.numeric_support.target),
            Some(&profile.numeric_support),
        ) else {
            every_target_walked = false;
            continue;
        };
        for requirement in supply.requirements() {
            let Some(supply) = requirement.chosen() else {
                continue;
            };
            // Native bindings add no checked body or deferred layout.
            let SupplySelection::Checked(selection) = &supply.selection else {
                continue;
            };
            if defaults
                .iter()
                .any(|row| row.selections.contains(selection))
            {
                let target_name = profile.numeric_support.target;
                let needs_unprepared = !has_chosen_default(layout_prepared, target_name, selection)
                    && !has_chosen_default(&unprepared, target_name, selection);
                let needs_chosen = !has_chosen_default(&chosen_layouts, target_name, selection);
                if needs_unprepared || needs_chosen {
                    let layout = ChosenDefaultLayout {
                        target: target_name.to_owned(),
                        selection: selection.clone(),
                    };
                    if needs_unprepared {
                        if needs_chosen {
                            unprepared.push(layout.clone());
                            chosen_layouts.push(layout);
                        } else {
                            unprepared.push(layout);
                        }
                    } else {
                        chosen_layouts.push(layout);
                    }
                }
            }
            // Skip already-checked bodies; re-adding by declaration loses generic tuples.
            if requirement.realization.is_some() {
                continue;
            }
            // Skip external members that already have a header for Stage 06.
            let template_slot = source
                .closed_requirement_application(requirement.reached.requirement)
                .map_or(requirement.reached.requirement, |closed| closed.template);
            let chosen = crate::source_state::trait_definition::Supply {
                slot: requirement.reached.requirement,
                provider: selection.provider_type.symbol,
            };
            if external.iter().any(|candidate| {
                candidate.requirement == requirement.reached.boundary
                    && chosen
                        .realization(source, template_slot)
                        .is_ok_and(|machine| machine.symbol == candidate.source)
            }) {
                continue;
            }
            if !roster.supplies.contains(&chosen) && !new_supplies.contains(&chosen) {
                new_supplies.push(chosen);
            }
        }
        for numeric in supply.numeric_machines() {
            if numeric.realization.is_some() {
                continue;
            }
            let chosen = crate::source_state::trait_definition::Supply {
                slot: numeric.requirement,
                provider: numeric.machine,
            };
            if !roster.supplies.contains(&chosen) && !new_supplies.contains(&chosen) {
                new_supplies.push(chosen);
            }
        }
    }
    let work = if !unprepared.is_empty() {
        let mut layouts = layout_prepared.to_vec();
        layouts.append(&mut unprepared);
        let names = targets
            .iter()
            .map(|profile| profile.numeric_support.target)
            .collect::<Vec<_>>();
        order_layouts(&mut layouts, &names, defaults);
        ProviderWork::PrepareLayouts(layouts)
    } else if new_supplies.is_empty() {
        ProviderWork::Complete
    } else {
        ProviderWork::JudgeProviders(new_supplies)
    };
    Ok(ProviderScan {
        work,
        chosen_layouts,
        every_target_walked,
    })
}

/// Sorts chosen defaults by target order, then declaration order, so prepared
/// sources do not depend on discovery order.
fn order_layouts(
    layouts: &mut [ChosenDefaultLayout],
    targets: &[&str],
    defaults: &[crate::compile_product::provider_declarations::TargetProviderDefaults],
) {
    layouts.sort_by_cached_key(|layout| {
        (
            targets.iter().position(|target| *target == layout.target),
            defaults
                .iter()
                .flat_map(|row| &row.selections)
                .position(|selection| *selection == layout.selection),
        )
    });
}

/// Scans target provider choices from a lowered closure before Stage 06.
/// Stops on lowering failures so Stage 06 reports them unchanged. Confirms a
/// predicted source only when every target walk succeeds and chooses the exact
/// predicted defaults.
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn next_provider_work_from_lowered(
    source: LoweredSupplySource<'_>,
) -> Result<LoweredWork, Vec<Diagnostic>> {
    let Some(elaboration) = source.lowered.closure() else {
        // Discard predicted sources on lowering failure so unchosen defaults do not cause errors.
        if source.predicted {
            return Ok(LoweredWork::Mispredicted);
        }
        return Ok(LoweredWork::Settle(ProviderWork::Complete));
    };
    let roster = source.lowered.roster();
    let trees = source.lowered.source().trees();
    let demand = ModuleDemand::read(trees, ProviderEvidence::Lowered(elaboration), roster)?;
    let scan = scan_provider_work(
        &demand,
        trees,
        roster,
        source.targets,
        source.build,
        source.native_bindings,
        source.defaults,
        source.layout_prepared,
    )?;
    let confirmed = scan.every_target_walked
        && scan.chosen_layouts.len() == source.layout_prepared.len()
        && source
            .layout_prepared
            .iter()
            .all(|layout| scan.chosen_layouts.contains(layout));
    if source.predicted && !confirmed {
        return Ok(LoweredWork::Mispredicted);
    }
    Ok(LoweredWork::Settle(scan.work))
}

/// Scans target provider choices from an accepted Product. Chosen checked
/// providers become roots; unprepared default layouts are prepared before
/// checking those providers.
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn next_provider_work(
    source: ProductSupplySource<'_>,
) -> Result<ProviderWork, Vec<Diagnostic>> {
    let accepted = source.publication.accepted()?;
    let roster = source.publication.roster()?;
    let demand = ModuleDemand::read(
        accepted.source(),
        ProviderEvidence::Checked(accepted),
        roster,
    )?;
    scan_provider_work(
        &demand,
        accepted.source(),
        roster,
        source.targets,
        source.build,
        source.native_bindings,
        source.defaults,
        source.layout_prepared,
    )
    .map(|scan| scan.work)
}

/// Predicts which target default providers resolution will choose, letting the
/// driver prepare and lower once instead of once per provider nesting level.
///
/// Follows transitive references via [`FixedLayoutTargetScope::demanded_declarations`]
/// from entries, Build providers, and already-predicted defaults, selecting any
/// uncontested, unoutranked default whose requirement is reached.
///
/// Only an optimization: resolution confirms the lowered walk picks the exact
/// predicted set and otherwise returns [`LoweredWork::Mispredicted`].
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn predict_default_layouts(
    program: &crate::source_state::TypedTrees,
    roots: &[symbols::SymbolHandle],
    targets: &[&str],
    build: &[crate::compile_product::provider_declarations::ProviderSelection],
    native_bindings: &[provider_choice_inputs::NativeBuildSupply],
    defaults: &[crate::compile_product::provider_declarations::TargetProviderDefaults],
) -> Vec<ChosenDefaultLayout> {
    use crate::compile_product::provider_declarations::ProviderSelection;
    use crate::compile_time_invocations::FixedLayoutTargetScope;
    let applies = |selection: &ProviderSelection, target: &str| {
        selection
            .target
            .is_none_or(|selected| selected.canonical_name() == target)
    };
    let mut predicted = Vec::new();
    if roots.is_empty() || defaults.iter().all(|row| row.selections.is_empty()) {
        return predicted;
    }
    let dependencies = crate::source_state::references::ComputationDependencyRows::of(program);
    let mut outranked_slots: Vec<(u32, u32)> = Vec::new();
    let mut available_slot_owners: Vec<((u32, u32), usize)> = Vec::new();
    let mut available = Vec::new();
    for &target in targets {
        available.clear();
        available.extend(
            defaults
                .iter()
                .filter(|row| row.target.as_deref().is_none_or(|row| row == target))
                .flat_map(|row| &row.selections)
                .filter(|selection| applies(selection, target)),
        );
        if available.is_empty() {
            continue;
        }
        let target_build = build
            .iter()
            .filter(|selection| applies(selection, target))
            .cloned()
            .collect::<Vec<_>>();
        outranked_slots.clear();
        for selection in &target_build {
            outranked_slots
                .extend(selected_supplies(selection).map(|supply| symbol_order_key(supply.slot)));
        }
        for supply in native_bindings {
            if supply.selection.target.canonical_name() == target {
                outranked_slots.push(symbol_order_key(supply.selection.subject));
            }
        }
        available_slot_owners.clear();
        for (available_index, selection) in available.iter().enumerate() {
            available_slot_owners.extend(
                selected_supplies(selection)
                    .map(|supply| (symbol_order_key(supply.slot), available_index)),
            );
        }
        available_slot_owners.sort_unstable();
        available_slot_owners.dedup();
        for pair in available_slot_owners.windows(2) {
            if pair[0].0 == pair[1].0 {
                outranked_slots.push(pair[0].0);
            }
        }
        outranked_slots.sort_unstable();
        outranked_slots.dedup();

        let mut scope = FixedLayoutTargetScope {
            checks_subject: false,
            target: target.to_owned(),
            facts: None,
            entry_declarations: roots.to_vec(),
            provider_declarations: target_build,
        };
        // Predicted selections form a suffix of the scope. Move them into
        // the result once the walk finishes instead of cloning each twice.
        let build_count = scope.provider_declarations.len();
        // Stop predicting if the closure fails to load; normal resolution handles it.
        while let Ok(reached) = scope.demanded_declarations(program, &dependencies) {
            // Contested slots were settled over the full set above. Only
            // unchosen candidates need another pass through the closure.
            let before = available.len();
            available.retain(|selection| {
                let named = selected_supplies(selection).any(|supply| {
                    outranked_slots
                        .binary_search(&symbol_order_key(supply.slot))
                        .is_err()
                        && supply
                            .requirements(program)
                            .any(|requirement| reached.contains(requirement))
                });
                if named {
                    scope.provider_declarations.push((*selection).clone());
                }
                !named
            });
            if available.is_empty() || available.len() == before {
                break;
            }
        }
        predicted.extend(
            scope
                .provider_declarations
                .into_iter()
                .skip(build_count)
                .map(|selection| ChosenDefaultLayout {
                    target: target.to_owned(),
                    selection,
                }),
        );
    }
    order_layouts(&mut predicted, targets, defaults);
    predicted
}

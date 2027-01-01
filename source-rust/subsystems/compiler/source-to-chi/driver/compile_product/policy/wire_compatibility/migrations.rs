// Canonical `FormatMigration<Lineage, Old, New>` discovery and directed
// reachability search (`wiki/spec/layouts/codecs.md#historical-lineages-and-migration`).
//
// Discovers migration conformances strictly by canonical toolchain trait
// identity in `source/library/core/wire/format_lineage.omg` and performs
// exact-lineage BFS reachability from `Peer` to `Local`.

use super::codecs::{
    RealizationProvenance, WireConformanceMachineRef, extract_conformance_member_refs,
};
use super::schema::symbol_display_name;
use semantic_vocabulary::MachineId;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_psi::TerminalModule;

/// Snapshot of one canonical `FormatMigration<Lineage, Old, New>` conformance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredMigrationConformance {
    pub conformance_symbol: SymbolId,
    pub name: Box<str>,
    pub lineage_symbol: SymbolId,
    pub old_symbol: SymbolId,
    pub new_symbol: SymbolId,
    pub old_name: Box<str>,
    pub new_name: Box<str>,
    pub is_selected: bool,
    pub provider_label: Box<str>,
    pub member_machines: Box<[WireConformanceMachineRef]>,
}

/// Post-Stage 06 checked migration edge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedMigrationEdge {
    pub conformance_symbol: SymbolId,
    pub name: Box<str>,
    pub lineage_symbol: SymbolId,
    pub old_symbol: SymbolId,
    pub new_symbol: SymbolId,
    pub old_name: Box<str>,
    pub new_name: Box<str>,
    pub is_selected: bool,
    pub is_checked_in_stage06: bool,
    pub provenance: RealizationProvenance,
}

/// One directed step along a proved migration route.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationRouteStep {
    pub conformance_name: Box<str>,
    pub old_name: Box<str>,
    pub new_name: Box<str>,
    pub provenance: RealizationProvenance,
}

/// Outcome of searching for a directed migration route from `Peer` to `Local`
/// under a specific `Lineage`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MigrationRouteOutcome {
    /// `Peer == Local` (0-hop identity migration).
    ZeroHop,
    /// Multi-hop (or 1-hop) directed path of checked `FormatMigration` edges.
    Path(Box<[MigrationRouteStep]>),
    /// No complete directed path exists under the demanded `Lineage`.
    Missing { lineage_edge_count: usize },
}

/// Checks whether `trait_symbol` is canonical toolchain `FormatMigration` from
/// `source/library/core/wire/format_lineage.omg`.
pub(crate) fn is_toolchain_format_migration_trait(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    trait_symbol: SymbolId,
) -> bool {
    let Some(handle) = resolved.unique_item_for_symbol(syntax, trait_symbol) else {
        return false;
    };
    let Item::Trait(definition) = syntax.root_item(handle) else {
        return false;
    };
    if definition.name.as_str(syntax) != "FormatMigration" {
        return false;
    }
    if resolved.item_symbol(dense_index, handle) != Some(trait_symbol) {
        return false;
    }
    let Some(file) = sources.get(definition.name.source_span().source_id) else {
        return false;
    };
    if !file.origin.is_toolchain() {
        return false;
    }
    let normalized = file.path.to_string_lossy().replace('\\', "/");
    normalized.ends_with("wire/format_lineage.omg")
}

/// Discovers all canonical `FormatMigration<Lineage, Old, New>` conformances.
pub fn discover_format_migrations(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    selected_conformance_symbols: &[u32],
    machine_for_symbol: &impl Fn(SymbolId) -> Option<MachineId>,
) -> Box<[DiscoveredMigrationConformance]> {
    let mut discovered: Vec<DiscoveredMigrationConformance> = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Conformance(conformance) = syntax.root_item(handle) else {
            continue;
        };
        let Some(conformance_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        let Some(trait_symbol) = resolved.conformance_trait(conformance_symbol) else {
            continue;
        };
        if !is_toolchain_format_migration_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            trait_symbol,
        ) {
            continue;
        }
        let trait_args = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        if trait_args.len() != 3 {
            continue;
        }
        let Some(lineage_symbol) = resolved.type_symbol(dense_index, trait_args[0]) else {
            continue;
        };
        let Some(old_symbol) = resolved.type_symbol(dense_index, trait_args[1]) else {
            continue;
        };
        let Some(new_symbol) = resolved.type_symbol(dense_index, trait_args[2]) else {
            continue;
        };
        let old_name = symbol_display_name(syntax, resolved, old_symbol);
        let new_name = symbol_display_name(syntax, resolved, new_symbol);
        let name = conformance
            .alias
            .as_ref()
            .map(|alias| Box::from(alias.as_str(syntax)))
            .unwrap_or_else(|| {
                Box::from(format!(
                    "FormatMigration<{}, {}, {}>",
                    symbol_display_name(syntax, resolved, lineage_symbol),
                    old_name,
                    new_name
                ))
            });
        let provider_label = sources
            .get(conformance.trait_name.source_span().source_id)
            .map(|file| Box::from(file.path.to_string_lossy().replace('\\', "/")))
            .unwrap_or_else(|| Box::from("unknown_provider"));
        let is_selected = selected_conformance_symbols
            .binary_search(&conformance_symbol.raw())
            .is_ok();
        let member_machines = extract_conformance_member_refs(
            syntax,
            resolved,
            conformance_symbol,
            conformance,
            machine_for_symbol,
        );
        discovered.push(DiscoveredMigrationConformance {
            conformance_symbol,
            name,
            lineage_symbol,
            old_symbol,
            new_symbol,
            old_name,
            new_name,
            is_selected,
            provider_label,
            member_machines,
        });
    }
    discovered.sort_unstable_by(|left, right| {
        left.lineage_symbol
            .raw()
            .cmp(&right.lineage_symbol.raw())
            .then_with(|| left.old_symbol.raw().cmp(&right.old_symbol.raw()))
            .then_with(|| left.new_symbol.raw().cmp(&right.new_symbol.raw()))
            .then_with(|| left.name.cmp(&right.name))
    });
    discovered.into_boxed_slice()
}

/// Checks discovered migration conformances against the Stage 06 checked
/// [`TerminalModule`].
pub fn check_migrations_against_stage06(
    discovered: &[DiscoveredMigrationConformance],
    module: &TerminalModule,
) -> Box<[CheckedMigrationEdge]> {
    let mut checked: Vec<CheckedMigrationEdge> = Vec::with_capacity(discovered.len());
    for entry in discovered {
        let mut has_boundary = false;
        let mut has_synthesized = false;
        let mut all_members_checked = !entry.member_machines.is_empty();
        for member in &entry.member_machines {
            if member.is_boundary {
                has_boundary = true;
            }
            if member.is_synthesized {
                has_synthesized = true;
            }
            match member.machine_id.and_then(|id| module.machine(id)) {
                Some(machine) => {
                    if machine.assembly_verbatim {
                        has_boundary = true;
                    }
                }
                None => {
                    all_members_checked = false;
                }
            }
        }
        let provenance = if has_boundary {
            RealizationProvenance::AdmittedProvider(entry.provider_label.clone())
        } else if has_synthesized && !all_members_checked {
            RealizationProvenance::AdmittedCompiler
        } else if all_members_checked {
            RealizationProvenance::Derived
        } else {
            RealizationProvenance::AdmittedCompiler
        };
        checked.push(CheckedMigrationEdge {
            conformance_symbol: entry.conformance_symbol,
            name: entry.name.clone(),
            lineage_symbol: entry.lineage_symbol,
            old_symbol: entry.old_symbol,
            new_symbol: entry.new_symbol,
            old_name: entry.old_name.clone(),
            new_name: entry.new_name.clone(),
            is_selected: entry.is_selected,
            is_checked_in_stage06: all_members_checked,
            provenance,
        });
    }
    checked.into_boxed_slice()
}

/// Finds a shortest directed migration path from `peer_symbol` to
/// `local_symbol` using ONLY checked `FormatMigration` edges whose
/// `lineage_symbol` matches `lineage_symbol` exactly.
pub fn find_migration_route(
    edges: &[CheckedMigrationEdge],
    lineage_symbol: SymbolId,
    peer_symbol: SymbolId,
    local_symbol: SymbolId,
) -> MigrationRouteOutcome {
    if peer_symbol == local_symbol {
        return MigrationRouteOutcome::ZeroHop;
    }

    let eligible: Vec<usize> = edges
        .iter()
        .enumerate()
        .filter_map(|(edge_index, edge)| {
            (edge.lineage_symbol == lineage_symbol && edge.is_checked_in_stage06)
                .then_some(edge_index)
        })
        .collect();
    if eligible.is_empty() {
        return MigrationRouteOutcome::Missing {
            lineage_edge_count: 0,
        };
    }

    // BFS over flat arrays: `visited_nodes` stores `(symbol, parent_slot, edge_index)`.
    let mut visited_nodes: Vec<(SymbolId, Option<usize>, Option<usize>)> =
        Vec::with_capacity(eligible.len() + 1);
    visited_nodes.push((peer_symbol, None, None));
    let mut queue_head = 0usize;
    let mut goal_slot: Option<usize> = None;

    while queue_head < visited_nodes.len() {
        let current_symbol = visited_nodes[queue_head].0;
        for &edge_index in &eligible {
            let edge = &edges[edge_index];
            if edge.old_symbol != current_symbol {
                continue;
            }
            let next_symbol = edge.new_symbol;
            if visited_nodes
                .iter()
                .any(|&(seen_symbol, _, _)| seen_symbol == next_symbol)
            {
                continue;
            }
            let next_slot = visited_nodes.len();
            visited_nodes.push((next_symbol, Some(queue_head), Some(edge_index)));
            if next_symbol == local_symbol {
                goal_slot = Some(next_slot);
                break;
            }
        }
        if goal_slot.is_some() {
            break;
        }
        queue_head += 1;
    }

    let Some(mut cursor) = goal_slot else {
        return MigrationRouteOutcome::Missing {
            lineage_edge_count: eligible.len(),
        };
    };

    let mut reversed_steps: Vec<MigrationRouteStep> = Vec::new();
    while let (_, Some(parent_slot), Some(edge_index)) = visited_nodes[cursor] {
        let edge = &edges[edge_index];
        reversed_steps.push(MigrationRouteStep {
            conformance_name: edge.name.clone(),
            old_name: edge.old_name.clone(),
            new_name: edge.new_name.clone(),
            provenance: edge.provenance.clone(),
        });
        cursor = parent_slot;
    }
    reversed_steps.reverse();
    MigrationRouteOutcome::Path(reversed_steps.into_boxed_slice())
}

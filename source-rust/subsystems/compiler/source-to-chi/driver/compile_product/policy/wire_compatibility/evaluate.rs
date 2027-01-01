// Directional 5-fact wire compatibility evaluator
// (`wiki/spec/build/configuration.md#directional-wire-compatibility`).
//
// Evaluates ALL 5 directional facts (`Readable`, `Writable`, `PreserveUnknown`,
// `Canonical`, `CompleteMigration`) for every executed demand, returning both
// the complete `WireProtocolReport` and any unmet-demand refusal diagnostics.
// Omitted facts are always evaluated and rendered in the report, but ONLY
// demanded facts in `demanded_facts_mask` can fail the build.

use super::codecs::{
    CheckedCodecConformance, DiscoveredCodecConformance, WireCodecTraitKind,
    check_codecs_against_stage06, discover_wire_codec_conformances,
};
use super::migrations::{
    CheckedMigrationEdge, DiscoveredMigrationConformance, MigrationRouteOutcome,
    check_migrations_against_stage06, discover_format_migrations, find_migration_route,
};
use super::report::{DirectionalFactReport, WireProtocolReport, WireProtocolReportEntry};
use super::schema::{
    SchemaTransferCheck, WireSchemaRecord, check_schema_transfer, extract_wire_schema,
    symbol_display_name,
};
use super::{
    SideTableAdmittedWireCompatibilityDemand, WIRE_FACT_CANONICAL, WIRE_FACT_COMPLETE_MIGRATION,
    WIRE_FACT_PRESERVE_UNKNOWN, WIRE_FACT_READABLE, WIRE_FACT_WRITABLE, wire_fact_label,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::MachineId;
use semantic_vocabulary::source_selections::WireCompatibilityFact;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_psi::TerminalModule;
use typed_trees::side_table::TypedSideTable;

/// Compact source-free snapshot of wire compatibility demands, schemas, codecs,
/// and migrations captured before Stage 05 drops frontend tables.
#[derive(Debug, Clone)]
pub struct WireCompatibilitySnapshot {
    pub demands: Box<[SnapshotWireDemand]>,
    pub schemas: Box<[WireSchemaRecord]>,
    pub codecs: Box<[DiscoveredCodecConformance]>,
    pub migrations: Box<[DiscoveredMigrationConformance]>,
}

/// One admitted wire compatibility demand paired with its display names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotWireDemand {
    pub demand: SideTableAdmittedWireCompatibilityDemand,
    pub edge_name: Box<str>,
    pub lineage_name: Box<str>,
    pub local_name: Box<str>,
    pub peer_name: Box<str>,
}

/// Complete post-Stage 06 evaluation result carrying BOTH the deterministic
/// `04_wire_protocols.txt` report and any unmet-demand refusal diagnostics.
#[derive(Debug, Clone)]
pub struct WireCompatibilityEvaluation {
    pub report: WireProtocolReport,
    pub refusals: Box<[Diagnostic]>,
}

impl WireCompatibilityEvaluation {
    pub fn is_ok(&self) -> bool {
        self.refusals.is_empty()
    }
}

/// Captures the wire compatibility snapshot before the Stage 05 cliff drops
/// `SyntaxTrees`, `ResolvedSideTable`, and `TypedSideTable`.
#[allow(clippy::too_many_arguments)]
pub fn capture_wire_compatibility_snapshot(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    sources: &crate::source_inputs::SourceMap,
    demands: &[SideTableAdmittedWireCompatibilityDemand],
    selected_conformance_symbols: &[u32],
    machine_for_symbol: &impl Fn(SymbolId) -> Option<MachineId>,
) -> WireCompatibilitySnapshot {
    let mut sorted_selected: Vec<u32> = selected_conformance_symbols.to_vec();
    sorted_selected.sort_unstable();
    sorted_selected.dedup();

    let mut schema_symbols: Vec<SymbolId> = Vec::with_capacity(demands.len() * 2);
    let mut snapshot_demands: Vec<SnapshotWireDemand> = Vec::with_capacity(demands.len());
    for demand in demands {
        schema_symbols.push(demand.local_symbol);
        schema_symbols.push(demand.peer_symbol);
        snapshot_demands.push(SnapshotWireDemand {
            demand: demand.clone(),
            edge_name: symbol_display_name(syntax, resolved, demand.edge_symbol),
            lineage_name: symbol_display_name(syntax, resolved, demand.lineage_symbol),
            local_name: symbol_display_name(syntax, resolved, demand.local_symbol),
            peer_name: symbol_display_name(syntax, resolved, demand.peer_symbol),
        });
    }
    schema_symbols.sort_unstable_by_key(|symbol| symbol.raw());
    schema_symbols.dedup();

    let schemas: Box<[WireSchemaRecord]> = schema_symbols
        .into_iter()
        .map(|symbol| extract_wire_schema(syntax, dense_index, resolved, typed, sources, symbol))
        .collect();
    let codecs = discover_wire_codec_conformances(
        syntax,
        dense_index,
        resolved,
        sources,
        &sorted_selected,
        machine_for_symbol,
    );
    let migrations = discover_format_migrations(
        syntax,
        dense_index,
        resolved,
        sources,
        &sorted_selected,
        machine_for_symbol,
    );

    WireCompatibilitySnapshot {
        demands: snapshot_demands.into_boxed_slice(),
        schemas,
        codecs,
        migrations,
    }
}

/// Evaluates all captured directional wire compatibility demands post-Stage 06
/// over the checked [`TerminalModule`].
pub fn evaluate_wire_compatibility(
    snapshot: &WireCompatibilitySnapshot,
    module: &TerminalModule,
) -> WireCompatibilityEvaluation {
    let checked_codecs = check_codecs_against_stage06(&snapshot.codecs, module);
    let checked_migrations = check_migrations_against_stage06(&snapshot.migrations, module);
    evaluate_with_checked_evidence(
        &snapshot.demands,
        &snapshot.schemas,
        &checked_codecs,
        &checked_migrations,
    )
}

/// Pure evaluation kernel over checked schemas, codecs, and migration edges
/// (directly unit-testable without needing a full compiler run).
pub fn evaluate_with_checked_evidence(
    demands: &[SnapshotWireDemand],
    schemas: &[WireSchemaRecord],
    codecs: &[CheckedCodecConformance],
    migrations: &[CheckedMigrationEdge],
) -> WireCompatibilityEvaluation {
    let mut entries: Vec<WireProtocolReportEntry> = Vec::with_capacity(demands.len());
    let mut refusals: Vec<Diagnostic> = Vec::new();

    for snapshot_demand in demands {
        let demand = &snapshot_demand.demand;
        let local_schema = find_schema(schemas, demand.local_symbol);
        let peer_schema = find_schema(schemas, demand.peer_symbol);

        let local_codecs: Box<[CheckedCodecConformance]> = codecs
            .iter()
            .filter(|codec| codec.value_symbol == demand.local_symbol)
            .cloned()
            .collect();
        let peer_codecs: Box<[CheckedCodecConformance]> = codecs
            .iter()
            .filter(|codec| codec.value_symbol == demand.peer_symbol)
            .cloned()
            .collect();

        let readable = evaluate_directional_decode(
            peer_schema,
            local_schema,
            &local_codecs,
            WireCompatibilityFact::Readable,
            (demand.demanded_facts_mask & WIRE_FACT_READABLE) != 0,
            "local",
            "peer",
        );
        let writable = evaluate_directional_decode(
            local_schema,
            peer_schema,
            &peer_codecs,
            WireCompatibilityFact::Writable,
            (demand.demanded_facts_mask & WIRE_FACT_WRITABLE) != 0,
            "peer",
            "local",
        );
        let preserve_unknown = evaluate_preserve_unknown(
            &local_codecs,
            &snapshot_demand.local_name,
            (demand.demanded_facts_mask & WIRE_FACT_PRESERVE_UNKNOWN) != 0,
        );
        let canonical = evaluate_canonical(
            &local_codecs,
            &snapshot_demand.local_name,
            (demand.demanded_facts_mask & WIRE_FACT_CANONICAL) != 0,
        );
        let migration_route = find_migration_route(
            migrations,
            demand.lineage_symbol,
            demand.peer_symbol,
            demand.local_symbol,
        );
        let complete_migration = evaluate_complete_migration(
            &migration_route,
            &snapshot_demand.lineage_name,
            &snapshot_demand.peer_name,
            &snapshot_demand.local_name,
            (demand.demanded_facts_mask & WIRE_FACT_COMPLETE_MIGRATION) != 0,
        );

        let facts = [
            readable,
            writable,
            preserve_unknown,
            canonical,
            complete_migration,
        ];
        for fact_report in &facts {
            if fact_report.demanded && !fact_report.satisfied {
                refusals.push(
                    Diagnostic::error(format!(
                        "wire compatibility demand `{}` (lineage `{}`, local `{}`, peer `{}`) failed `{}`: {}",
                        snapshot_demand.edge_name,
                        snapshot_demand.lineage_name,
                        snapshot_demand.local_name,
                        snapshot_demand.peer_name,
                        wire_fact_label(fact_report.fact),
                        fact_report.explanation
                    ))
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid)
                    .with_source_span(demand.source_span),
                );
            }
        }

        let mut historical_shapes: Vec<Box<str>> = Vec::new();
        for edge in migrations {
            if edge.lineage_symbol == demand.lineage_symbol && edge.is_checked_in_stage06 {
                if !historical_shapes.contains(&edge.old_name) {
                    historical_shapes.push(edge.old_name.clone());
                }
                if !historical_shapes.contains(&edge.new_name) {
                    historical_shapes.push(edge.new_name.clone());
                }
            }
        }
        historical_shapes.sort_unstable();

        entries.push(WireProtocolReportEntry {
            edge_name: snapshot_demand.edge_name.clone(),
            lineage_name: snapshot_demand.lineage_name.clone(),
            local_schema: local_schema.cloned(),
            peer_schema: peer_schema.cloned(),
            local_codecs,
            peer_codecs,
            accepted_historical_shapes: historical_shapes.into_boxed_slice(),
            migration_route,
            facts,
        });
    }

    entries.sort_unstable_by(|left, right| {
        left.edge_name
            .cmp(&right.edge_name)
            .then_with(|| left.lineage_name.cmp(&right.lineage_name))
            .then_with(|| {
                let left_local = left
                    .local_schema
                    .as_ref()
                    .map(|schema| schema.display_name.as_ref())
                    .unwrap_or("");
                let right_local = right
                    .local_schema
                    .as_ref()
                    .map(|schema| schema.display_name.as_ref())
                    .unwrap_or("");
                left_local.cmp(right_local)
            })
    });

    WireCompatibilityEvaluation {
        report: WireProtocolReport {
            entries: entries.into_boxed_slice(),
        },
        refusals: refusals.into_boxed_slice(),
    }
}

fn find_schema(schemas: &[WireSchemaRecord], symbol: SymbolId) -> Option<&WireSchemaRecord> {
    schemas
        .binary_search_by_key(&symbol.raw(), |schema| schema.symbol.raw())
        .ok()
        .and_then(|position| schemas.get(position))
}

fn best_checked_decoder(codecs: &[CheckedCodecConformance]) -> Option<&CheckedCodecConformance> {
    let mut best: Option<&CheckedCodecConformance> = None;
    for codec in codecs {
        if !codec.is_checked_in_stage06 || codec.trait_kind == WireCodecTraitKind::Encode {
            continue;
        }
        let rank = |entry: &CheckedCodecConformance| -> u8 {
            let trait_rank = match entry.trait_kind {
                WireCodecTraitKind::PreservingDecode => 3,
                WireCodecTraitKind::ProjectingDecode => 2,
                WireCodecTraitKind::StrictDecode => 1,
                WireCodecTraitKind::Encode => 0,
            };
            let selected_bonus = if entry.is_selected { 4 } else { 0 };
            selected_bonus + trait_rank
        };
        if best.is_none_or(|current| rank(codec) > rank(current)) {
            best = Some(codec);
        }
    }
    best
}

fn evaluate_directional_decode(
    sender_schema: Option<&WireSchemaRecord>,
    receiver_schema: Option<&WireSchemaRecord>,
    receiver_codecs: &[CheckedCodecConformance],
    fact: WireCompatibilityFact,
    demanded: bool,
    receiver_role: &str,
    sender_role: &str,
) -> DirectionalFactReport {
    let (Some(sender), Some(receiver)) = (sender_schema, receiver_schema) else {
        return DirectionalFactReport {
            fact,
            demanded,
            satisfied: false,
            explanation: Box::from(format!(
                "missing extracted schema record for {sender_role} or {receiver_role}"
            )),
        };
    };
    let Some(decoder) = best_checked_decoder(receiver_codecs) else {
        return DirectionalFactReport {
            fact,
            demanded,
            satisfied: false,
            explanation: Box::from(format!(
                "{receiver_role} schema `{}` has no Stage 06 checked decoder conformance (`StrictDecode`, `ProjectingDecode`, or `PreservingDecode`)",
                receiver.display_name
            )),
        };
    };
    let reject_unknown = decoder.trait_kind == WireCodecTraitKind::StrictDecode;
    match check_schema_transfer(sender, receiver, reject_unknown) {
        SchemaTransferCheck::Compatible {
            unknown_sender_members,
        } => {
            let detail = if unknown_sender_members == 0 {
                format!(
                    "{receiver_role} decoder `{}` ({}) accepts every `{}` shape",
                    decoder.name,
                    decoder.trait_kind.label(),
                    sender.display_name
                )
            } else {
                format!(
                    "{receiver_role} decoder `{}` ({}) accepts every `{}` shape ({unknown_sender_members} unknown {sender_role} member(s) handled by {})",
                    decoder.name,
                    decoder.trait_kind.label(),
                    sender.display_name,
                    decoder.trait_kind.unknown_member_behavior_label()
                )
            };
            DirectionalFactReport {
                fact,
                demanded,
                satisfied: true,
                explanation: detail.into_boxed_str(),
            }
        }
        SchemaTransferCheck::Incompatible(reason) => DirectionalFactReport {
            fact,
            demanded,
            satisfied: false,
            explanation: reason,
        },
    }
}

fn evaluate_preserve_unknown(
    local_codecs: &[CheckedCodecConformance],
    local_name: &str,
    demanded: bool,
) -> DirectionalFactReport {
    if let Some(preserving) = local_codecs.iter().find(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::PreservingDecode
    }) {
        return DirectionalFactReport {
            fact: WireCompatibilityFact::PreserveUnknown,
            demanded,
            satisfied: true,
            explanation: Box::from(format!(
                "checked `PreservingDecode` conformance `{}` preserves unknown members in `Relayed<{local_name}>` / `OpaqueWireRemainder` ({})",
                preserving.name,
                preserving.provenance.render()
            )),
        };
    }

    let has_strict = local_codecs.iter().any(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::StrictDecode
    });
    let has_projecting = local_codecs.iter().any(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::ProjectingDecode
    });
    let explanation = if has_projecting {
        format!(
            "local schema `{local_name}` only has `ProjectingDecode` (which drops unknown members) and no checked `PreservingDecode`; projecting decoding never satisfies `PreserveUnknown`"
        )
    } else if has_strict {
        format!(
            "local schema `{local_name}` only has `StrictDecode` (which rejects unknown members) and no checked `PreservingDecode`; strict decoding never satisfies `PreserveUnknown` simply by validating known fields"
        )
    } else {
        format!(
            "local schema `{local_name}` has no Stage 06 checked `PreservingDecode<Policy, {local_name}>` conformance"
        )
    };
    DirectionalFactReport {
        fact: WireCompatibilityFact::PreserveUnknown,
        demanded,
        satisfied: false,
        explanation: explanation.into_boxed_str(),
    }
}

fn evaluate_canonical(
    local_codecs: &[CheckedCodecConformance],
    local_name: &str,
    demanded: bool,
) -> DirectionalFactReport {
    if let Some(canonical_encoder) = local_codecs
        .iter()
        .find(|codec| codec.trait_kind == WireCodecTraitKind::Encode && codec.canonical_proved)
    {
        return DirectionalFactReport {
            fact: WireCompatibilityFact::Canonical,
            demanded,
            satisfied: true,
            explanation: Box::from(format!(
                "checked `Encode` conformance `{}` (policy `{}`) proves canonical wire encoding ({})",
                canonical_encoder.name,
                canonical_encoder.policy_name,
                canonical_encoder.provenance.render()
            )),
        };
    }

    let explanation = match local_codecs
        .iter()
        .find(|codec| codec.trait_kind == WireCodecTraitKind::Encode)
    {
        Some(encoder) => format!(
            "encoder `{}` for `{local_name}` (policy `{}`, {}) lacks proved canonical encoding evidence",
            encoder.name,
            encoder.policy_name,
            encoder.provenance.render()
        ),
        None => format!(
            "local schema `{local_name}` has no checked `Encode<Policy, {local_name}>` conformance with canonical encoding evidence"
        ),
    };
    DirectionalFactReport {
        fact: WireCompatibilityFact::Canonical,
        demanded,
        satisfied: false,
        explanation: explanation.into_boxed_str(),
    }
}

fn evaluate_complete_migration(
    route: &MigrationRouteOutcome,
    lineage_name: &str,
    peer_name: &str,
    local_name: &str,
    demanded: bool,
) -> DirectionalFactReport {
    match route {
        MigrationRouteOutcome::ZeroHop => DirectionalFactReport {
            fact: WireCompatibilityFact::CompleteMigration,
            demanded,
            satisfied: true,
            explanation: Box::from(format!(
                "0-hop identity migration: peer `{peer_name}` and local `{local_name}` are the same schema under lineage `{lineage_name}`"
            )),
        },
        MigrationRouteOutcome::Path(steps) => {
            let mut chain = String::new();
            for (index, step) in steps.iter().enumerate() {
                if index > 0 {
                    chain.push_str(" -> ");
                }
                chain.push_str(&format!(
                    "{} ({} -> {})",
                    step.conformance_name, step.old_name, step.new_name
                ));
            }
            DirectionalFactReport {
                fact: WireCompatibilityFact::CompleteMigration,
                demanded,
                satisfied: true,
                explanation: Box::from(format!(
                    "{}-hop checked migration path under lineage `{lineage_name}`: {chain}",
                    steps.len()
                )),
            }
        }
        MigrationRouteOutcome::Missing { lineage_edge_count } => DirectionalFactReport {
            fact: WireCompatibilityFact::CompleteMigration,
            demanded,
            satisfied: false,
            explanation: Box::from(format!(
                "no directed checked `FormatMigration<{lineage_name}, ..., ...>` path from `{peer_name}` to `{local_name}` ({lineage_edge_count} checked edge(s) in lineage `{lineage_name}`)"
            )),
        },
    }
}

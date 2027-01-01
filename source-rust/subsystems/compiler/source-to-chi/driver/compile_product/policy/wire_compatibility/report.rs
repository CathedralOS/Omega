// Deterministic `04_wire_protocols.txt` report formatter
// (`wiki/spec/build/configuration.md#directional-wire-compatibility`).
//
// Formats schema and codec identities, numbered and retired members, accepted
// historical shapes, migration routes, unknown-member behavior,
// canonicalization, derived/admitted realization provenance, and every
// directional fact + explanation (both demanded and omitted).

use super::codecs::{CheckedCodecConformance, WireCodecTraitKind};
use super::migrations::MigrationRouteOutcome;
use super::schema::WireSchemaRecord;
use super::wire_fact_label;
use semantic_vocabulary::source_selections::WireCompatibilityFact;
use std::fmt::Write as _;

/// Evaluation verdict and explanation for one of the 5 directional facts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectionalFactReport {
    pub fact: WireCompatibilityFact,
    pub demanded: bool,
    pub satisfied: bool,
    pub explanation: Box<str>,
}

/// Complete report section for one executed `Build::require_wire_compatibility`
/// demand.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireProtocolReportEntry {
    pub edge_name: Box<str>,
    pub lineage_name: Box<str>,
    pub local_schema: Option<WireSchemaRecord>,
    pub peer_schema: Option<WireSchemaRecord>,
    pub local_codecs: Box<[CheckedCodecConformance]>,
    pub peer_codecs: Box<[CheckedCodecConformance]>,
    pub accepted_historical_shapes: Box<[Box<str>]>,
    pub migration_route: MigrationRouteOutcome,
    pub facts: [DirectionalFactReport; 5],
}

/// Complete deterministic `04_wire_protocols.txt` report payload.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WireProtocolReport {
    pub entries: Box<[WireProtocolReportEntry]>,
}

impl WireProtocolReport {
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Renders the canonical deterministic `04_wire_protocols.txt` artifact
    /// text. Every directional fact (demanded and omitted) is emitted with its
    /// status and explanation.
    pub fn render_04_wire_protocols_txt(&self) -> String {
        let mut output = String::new();
        let _ = writeln!(output, "# 04_wire_protocols.txt");
        let _ = writeln!(output, "demands: {}", self.entries.len());
        if self.entries.is_empty() {
            let _ = writeln!(output, "status: no executed wire compatibility demands");
            return output;
        }
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let _ = writeln!(output);
            let _ = writeln!(
                output,
                "## demand[{}] edge={} lineage={}",
                entry_index, entry.edge_name, entry.lineage_name
            );
            render_schema(&mut output, "local_schema", entry.local_schema.as_ref());
            render_schema(&mut output, "peer_schema", entry.peer_schema.as_ref());
            render_codecs(&mut output, "local_codecs", &entry.local_codecs);
            render_codecs(&mut output, "peer_codecs", &entry.peer_codecs);
            render_historical_shapes(&mut output, &entry.accepted_historical_shapes);
            render_migration_route(&mut output, &entry.migration_route);
            render_unknown_member_behavior(&mut output, &entry.local_codecs);
            render_canonicalization(&mut output, &entry.local_codecs);
            let _ = writeln!(output, "directional_facts:");
            for fact in &entry.facts {
                let demand_tag = if fact.demanded { "demanded" } else { "omitted" };
                let verdict_tag = if fact.satisfied { "SATISFIED" } else { "UNMET" };
                let _ = writeln!(
                    output,
                    "  - {} [{}] {}: {}",
                    wire_fact_label(fact.fact),
                    demand_tag,
                    verdict_tag,
                    fact.explanation
                );
            }
        }
        output
    }
}

fn render_schema(output: &mut String, label: &str, schema: Option<&WireSchemaRecord>) {
    let Some(schema) = schema else {
        let _ = writeln!(output, "{label}: <missing>");
        return;
    };
    let kind = if schema.is_sum_type { "sum" } else { "record" };
    let _ = writeln!(
        output,
        "{label}: {} (symbol#{}, kind={kind})",
        schema.display_name,
        schema.symbol.raw()
    );
    if schema.members.is_empty() {
        let _ = writeln!(output, "  numbered_members: none");
    } else {
        let _ = writeln!(output, "  numbered_members:");
        for member in &schema.members {
            let presence = if member.is_optional {
                "optional"
            } else {
                "required"
            };
            let _ = writeln!(
                output,
                "    - #{}: {} : {} [{}]",
                member.number, member.name, member.type_signature, presence
            );
            if !member.retired_payload_numbers.is_empty() {
                let _ = write!(output, "      retired_payload_identities:");
                for retired in &member.retired_payload_numbers {
                    let _ = write!(output, " #{retired}");
                }
                let _ = writeln!(output);
            }
        }
    }
    if schema.retired_numbers.is_empty() {
        let _ = writeln!(output, "  retired_members: none");
    } else {
        let _ = write!(output, "  retired_members:");
        for retired in &schema.retired_numbers {
            let _ = write!(output, " #{retired}");
        }
        let _ = writeln!(output);
    }
}

fn render_codecs(output: &mut String, label: &str, codecs: &[CheckedCodecConformance]) {
    if codecs.is_empty() {
        let _ = writeln!(output, "{label}: none");
        return;
    }
    let _ = writeln!(output, "{label}:");
    for codec in codecs {
        let checked_tag = if codec.is_checked_in_stage06 {
            "checked"
        } else {
            "unchecked"
        };
        let _ = writeln!(
            output,
            "  - {} trait={} policy={} [{}] provenance={}",
            codec.name,
            codec.trait_kind.label(),
            codec.policy_name,
            checked_tag,
            codec.provenance.render()
        );
    }
}

fn render_historical_shapes(output: &mut String, shapes: &[Box<str>]) {
    if shapes.is_empty() {
        let _ = writeln!(output, "accepted_historical_shapes: none");
        return;
    }
    let _ = write!(output, "accepted_historical_shapes:");
    for (index, shape) in shapes.iter().enumerate() {
        if index > 0 {
            let _ = write!(output, ",");
        }
        let _ = write!(output, " {shape}");
    }
    let _ = writeln!(output);
}

fn render_migration_route(output: &mut String, route: &MigrationRouteOutcome) {
    match route {
        MigrationRouteOutcome::ZeroHop => {
            let _ = writeln!(output, "migration_route: 0-hop (peer == local)");
        }
        MigrationRouteOutcome::Path(steps) => {
            let _ = writeln!(output, "migration_route: {}-hop", steps.len());
            for (step_index, step) in steps.iter().enumerate() {
                let _ = writeln!(
                    output,
                    "  - step[{}]: {} ({} -> {}) provenance={}",
                    step_index,
                    step.conformance_name,
                    step.old_name,
                    step.new_name,
                    step.provenance.render()
                );
            }
        }
        MigrationRouteOutcome::Missing { lineage_edge_count } => {
            let _ = writeln!(
                output,
                "migration_route: none (checked_lineage_edges={lineage_edge_count})"
            );
        }
    }
}

fn render_unknown_member_behavior(output: &mut String, local_codecs: &[CheckedCodecConformance]) {
    let behavior = if local_codecs.iter().any(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::PreservingDecode
    }) {
        WireCodecTraitKind::PreservingDecode.unknown_member_behavior_label()
    } else if local_codecs.iter().any(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::ProjectingDecode
    }) {
        WireCodecTraitKind::ProjectingDecode.unknown_member_behavior_label()
    } else if local_codecs.iter().any(|codec| {
        codec.is_checked_in_stage06 && codec.trait_kind == WireCodecTraitKind::StrictDecode
    }) {
        WireCodecTraitKind::StrictDecode.unknown_member_behavior_label()
    } else {
        "None (no checked local decoder)"
    };
    let _ = writeln!(output, "unknown_member_behavior: {behavior}");
}

fn render_canonicalization(output: &mut String, local_codecs: &[CheckedCodecConformance]) {
    let status = match local_codecs
        .iter()
        .find(|codec| codec.trait_kind == WireCodecTraitKind::Encode && codec.canonical_proved)
    {
        Some(encoder) => format!(
            "proved (encoder={}, policy={}, provenance={})",
            encoder.name,
            encoder.policy_name,
            encoder.provenance.render()
        ),
        None => "unproved".to_owned(),
    };
    let _ = writeln!(output, "canonicalization: {status}");
}

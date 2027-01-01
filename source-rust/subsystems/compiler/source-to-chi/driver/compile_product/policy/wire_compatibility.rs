// Executed-only Product admission for `Build::require_wire_compatibility`:
// validates root-Build authority, resolves the 4 nominal Product `data`
// operands `(Edge, Lineage, Local, Peer)` to unique visible Stage 02 symbols,
// encodes the closed 5-fact bitmask, and enforces the post-resolution
// soundness gate until Wave 17B directional evaluation lands.

#[path = "wire_compatibility/codecs.rs"]
pub mod codecs;
#[path = "wire_compatibility/evaluate.rs"]
pub mod evaluate;
#[path = "wire_compatibility/migrations.rs"]
pub mod migrations;
#[path = "wire_compatibility/report.rs"]
pub mod report;
#[path = "wire_compatibility/schema.rs"]
pub mod schema;

pub use evaluate::{capture_wire_compatibility_snapshot, evaluate_wire_compatibility};
pub use report::WireProtocolReport;

pub const fn wire_fact_label(fact: WireCompatibilityFact) -> &'static str {
    match fact {
        WireCompatibilityFact::Readable => "Readable",
        WireCompatibilityFact::Writable => "Writable",
        WireCompatibilityFact::PreserveUnknown => "PreserveUnknown",
        WireCompatibilityFact::Canonical => "Canonical",
        WireCompatibilityFact::CompleteMigration => "CompleteMigration",
    }
}

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationOperand, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::source_selections::WireCompatibilityFact;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

pub const WIRE_FACT_READABLE: u8 = 1u8 << (WireCompatibilityFact::Readable as u8);
pub const WIRE_FACT_WRITABLE: u8 = 1u8 << (WireCompatibilityFact::Writable as u8);
pub const WIRE_FACT_PRESERVE_UNKNOWN: u8 = 1u8 << (WireCompatibilityFact::PreserveUnknown as u8);
pub const WIRE_FACT_CANONICAL: u8 = 1u8 << (WireCompatibilityFact::Canonical as u8);
pub const WIRE_FACT_COMPLETE_MIGRATION: u8 =
    1u8 << (WireCompatibilityFact::CompleteMigration as u8);
pub const WIRE_FACT_ALL_KNOWN: u8 = WIRE_FACT_READABLE
    | WIRE_FACT_WRITABLE
    | WIRE_FACT_PRESERVE_UNKNOWN
    | WIRE_FACT_CANONICAL
    | WIRE_FACT_COMPLETE_MIGRATION;

/// Resolved executed `Build::require_wire_compatibility` directional demand
/// keyed by Stage 02 [`SymbolId`]s and the closed 5-fact bitmask.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedWireCompatibilityDemand {
    pub edge_symbol: SymbolId,
    pub lineage_symbol: SymbolId,
    pub local_symbol: SymbolId,
    pub peer_symbol: SymbolId,
    pub demanded_facts_mask: u8,
    pub source_span: source_text::SourceSpan,
}

fn refuse(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

fn activation_package_identity(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: SymbolId,
) -> Option<PackageKeyIdentity> {
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if resolved.item_symbol(dense_index, handle) == Some(activation) {
            return sources
                .get(machine.name.source_span().source_id)
                .and_then(|file| file.package_identity);
        }
    }
    None
}

fn build_product_data_index(
    syntax: &SyntaxTrees,
    sources: &crate::source_inputs::SourceMap,
) -> super::super::declaration_lookup::RootNameIndex {
    let mut index = super::super::declaration_lookup::RootNameIndex::new();
    for &handle in syntax.root_item_handles() {
        if let Item::Data(definition) = syntax.root_item(handle) {
            let span = definition.name.source_span();
            if sources.source_is_selected(span.source_id)
                && sources.get(span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
            {
                index.insert(definition.name.as_str(syntax), handle);
            }
        }
    }
    index
}

fn resolve_nominal_data_operand(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    data_index: &super::super::declaration_lookup::RootNameIndex,
    request: &ProductDeclarationRequest,
    operand: &ProductDeclarationOperand,
    role_label: &str,
) -> Result<SymbolId, Vec<Diagnostic>> {
    if operand.application.is_some() {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` must name an unapplied Product `data` declaration",
                operand.path
            ),
        ));
    }
    let scope = super::super::declaration_lookup::SideTableProductScope::new(
        sources,
        resolved,
        operand.source_span,
        &operand.path,
    );
    let mut matches = data_index
        .iter_named(scope.leaf_name())
        .filter_map(|handle| {
            let Item::Data(definition) = syntax.root_item(handle) else {
                return None;
            };
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            if !scope.contains(sources, name, span, definition.is_public) {
                return None;
            }
            resolved.item_symbol(dense_index, handle)
        });
    match (matches.next(), matches.next()) {
        (Some(symbol), None) => Ok(symbol),
        (Some(_), Some(_)) => Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` is ambiguous across visible Product `data` declarations",
                operand.path
            ),
        )),
        (None, _) => Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` must name one visible Product `data` declaration",
                operand.path
            ),
        )),
    }
}

fn verify_root_build_origin(
    sources: &crate::source_inputs::SourceMap,
    span: source_text::SourceSpan,
    effective_root_package: Option<PackageKeyIdentity>,
    request: &ProductDeclarationRequest,
) -> Result<(), Vec<Diagnostic>> {
    let origin_file = sources
        .get(span.source_id)
        .and_then(|original| sources.rejoined_source_id(original))
        .and_then(|rejoined| sources.get(rejoined));
    let Some(file) = origin_file else {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demand must originate from a Build-scope source",
        ));
    };
    if file.dependency_scope != source_provenance::DependencyScope::Build {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demand must originate from a Build-scope source",
        ));
    }
    if let Some(root_pkg) = effective_root_package
        && file.package_identity != Some(root_pkg)
    {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demands may only be registered by the root Build, not a non-root dependency",
        ));
    }
    Ok(())
}

/// Resolves ONLY executed `BuildOperation::WireCompatibilityRequest`
/// selections; unexecuted declared calls demand nothing and produce an empty
/// slice.
pub(super) fn resolve_executed_wire_compatibility_demands(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    root_package: Option<PackageKeyIdentity>,
    executed: &[ExecutedProductSelection],
) -> Result<Box<[SideTableAdmittedWireCompatibilityDemand]>, Vec<Diagnostic>> {
    let mut demands: Vec<SideTableAdmittedWireCompatibilityDemand> = Vec::new();
    let mut data_index: Option<super::super::declaration_lookup::RootNameIndex> = None;
    let mut effective_root_cache: Option<Option<PackageKeyIdentity>> = None;

    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::WireCompatibilityRequest)
    {
        let Some(activation_symbol) = activation else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "wire compatibility demand has no authoritative Build activation",
            ));
        };
        if event.target.is_some() || event.composition.is_some() || event.test_group.is_some() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand accepts no target, composition mode, or test group configuration",
            ));
        }

        let effective_root_package = *effective_root_cache.get_or_insert_with(|| {
            root_package.or_else(|| {
                activation_package_identity(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    activation_symbol,
                )
            })
        });
        verify_root_build_origin(
            sources,
            event.request.source_span,
            effective_root_package,
            &event.request,
        )?;
        if let Some(selecting_span) = event.selecting_machine {
            verify_root_build_origin(
                sources,
                selecting_span,
                effective_root_package,
                &event.request,
            )?;
            let author = super::super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                selecting_span,
            )
            .or_else(|| {
                super::super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    event.request.source_span,
                )
            });
            if author.is_none() {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    "executed wire compatibility demand has no authoritative root Build author",
                ));
            }
        }

        event.request.validate_shape().map_err(|reason| {
            refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [edge_op, lineage_op, local_op, peer_op, fact_ops @ ..] =
            event.request.operands.as_ref()
        else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand requires 4 nominal `data` operands and at least 1 directional fact",
            ));
        };

        let mut demanded_facts_mask = 0u8;
        for fact_operand in fact_ops {
            let Some(fact) = WireCompatibilityFact::from_name(&fact_operand.path) else {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!("unknown wire compatibility fact `{}`", fact_operand.path),
                ));
            };
            let bit = 1u8 << (fact as u8);
            if (demanded_facts_mask & bit) != 0 {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!(
                        "wire compatibility fact `{}` is requested twice",
                        fact_operand.path
                    ),
                ));
            }
            demanded_facts_mask |= bit;
        }
        if demanded_facts_mask == 0 || (demanded_facts_mask & !WIRE_FACT_ALL_KNOWN) != 0 {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand requires at least one known directional fact",
            ));
        }

        let index = data_index.get_or_insert_with(|| build_product_data_index(syntax, sources));
        let edge_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            edge_op,
            "edge",
        )?;
        let lineage_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            lineage_op,
            "lineage",
        )?;
        let local_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            local_op,
            "local schema",
        )?;
        let peer_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            peer_op,
            "peer schema",
        )?;

        let admitted = SideTableAdmittedWireCompatibilityDemand {
            edge_symbol,
            lineage_symbol,
            local_symbol,
            peer_symbol,
            demanded_facts_mask,
            source_span: event.request.source_span,
        };
        if !demands.iter().any(|existing| {
            existing.edge_symbol == admitted.edge_symbol
                && existing.lineage_symbol == admitted.lineage_symbol
                && existing.local_symbol == admitted.local_symbol
                && existing.peer_symbol == admitted.peer_symbol
                && existing.demanded_facts_mask == admitted.demanded_facts_mask
        }) {
            demands.push(admitted);
        }
    }

    Ok(demands.into_boxed_slice())
}

/// Collects Stage 02 conformance member machine symbols for canonical toolchain
/// wire codec and `FormatMigration` conformances so Stage 05 lowers and
/// Stage 06 checks them even when not directly reached from `main`.
pub(crate) fn collect_wire_conformance_root_symbols(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
) -> Box<[u32]> {
    let mut roots: Vec<u32> = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Conformance(conformance) = syntax.root_item(handle) else {
            continue;
        };
        if !conformance.type_parameters.is_empty() {
            continue;
        }
        let Some(conformance_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        let Some(trait_symbol) = resolved.conformance_trait(conformance_symbol) else {
            continue;
        };
        let is_wire_codec = codecs::classify_toolchain_wire_codec_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            trait_symbol,
        )
        .is_some();
        let is_migration = migrations::is_toolchain_format_migration_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            trait_symbol,
        );
        if !is_wire_codec && !is_migration {
            continue;
        }
        for (ordinal, member) in syntax
            .items
            .conformance_members(conformance.members)
            .iter()
            .enumerate()
        {
            if matches!(
                member,
                syntax_trees::item::ConformanceMember::Machine(machine)
                    if machine.type_parameters.is_empty() && !machine.boundary
            ) && let Some(member_symbol) =
                resolved.conformance_member_symbol(conformance_symbol.raw(), ordinal)
            {
                roots.push(member_symbol.raw());
            }
        }
    }
    roots.sort_unstable();
    roots.dedup();
    roots.into_boxed_slice()
}

/// Legacy Wave 17A pre-Stage 06 soundness gate kept only for Wave 17A
/// declaration-admission unit tests in `declarations.rs`. Production builds
/// evaluate wire compatibility post-Stage 06 in `execution.rs`.
#[cfg(test)]
pub(crate) fn enforce_wire_compatibility_demands(
    demands: &[SideTableAdmittedWireCompatibilityDemand],
) -> Result<(), Vec<Diagnostic>> {
    if let Some(first) = demands.first() {
        return Err(vec![
            Diagnostic::error("wire compatibility directional evaluation pending Wave 17B")
                .with_refusal_kind(DriverRefusalKind::UnsupportedBuildOperation)
                .with_source_span(first.source_span),
        ]);
    }
    Ok(())
}

#[cfg(test)]
mod evaluator_tests {
    use super::codecs::{CheckedCodecConformance, RealizationProvenance, WireCodecTraitKind};
    use super::evaluate::{SnapshotWireDemand, evaluate_with_checked_evidence};
    use super::migrations::CheckedMigrationEdge;
    use super::schema::{WireSchemaMember, WireSchemaRecord};
    use super::{
        SideTableAdmittedWireCompatibilityDemand, WIRE_FACT_CANONICAL,
        WIRE_FACT_COMPLETE_MIGRATION, WIRE_FACT_PRESERVE_UNKNOWN, WIRE_FACT_READABLE,
        WIRE_FACT_WRITABLE,
    };
    use semantic_vocabulary::source_selections::WireCompatibilityFact;
    use symbol_resolved_trees::side_table::SymbolId;

    fn sym(raw: u32) -> SymbolId {
        SymbolId::new(raw).expect("nonzero symbol id")
    }

    fn field(number: u64, name: &str, ty: &str, is_optional: bool) -> WireSchemaMember {
        let full = if is_optional {
            format!("Optional<{ty}>")
        } else {
            ty.to_owned()
        };
        WireSchemaMember {
            number,
            name: Box::from(name),
            is_variant: false,
            is_optional,
            type_signature: Box::from(full),
            inner_type_signature: Box::from(ty),
            payload_members: Box::new([]),
            retired_payload_numbers: Box::new([]),
            retired_payload_collision: None,
            duplicate_payload_number: None,
            unnumbered_payload_members: Box::new([]),
        }
    }

    fn record_schema(
        raw_sym: u32,
        name: &str,
        members: Vec<WireSchemaMember>,
        retired: Vec<u64>,
    ) -> WireSchemaRecord {
        let mut sorted_members = members;
        sorted_members.sort_unstable_by_key(|entry| entry.number);
        let mut sorted_retired = retired;
        sorted_retired.sort_unstable();
        sorted_retired.dedup();
        let retired_collision = sorted_members.iter().find_map(|member| {
            sorted_retired
                .binary_search(&member.number)
                .ok()
                .map(|_| member.number)
        });
        let duplicate_number = sorted_members
            .windows(2)
            .find_map(|pair| (pair[0].number == pair[1].number).then_some(pair[0].number));
        WireSchemaRecord {
            symbol: sym(raw_sym),
            display_name: Box::from(name),
            is_sum_type: false,
            members: sorted_members.into_boxed_slice(),
            retired_numbers: sorted_retired.into_boxed_slice(),
            retired_collision,
            duplicate_number,
            unnumbered_members: Box::new([]),
        }
    }

    fn checked_codec(
        conf_sym: u32,
        name: &str,
        trait_kind: WireCodecTraitKind,
        policy_name: &str,
        value_sym: u32,
        canonical_proved: bool,
        provenance: RealizationProvenance,
    ) -> CheckedCodecConformance {
        CheckedCodecConformance {
            conformance_symbol: sym(conf_sym),
            name: Box::from(name),
            trait_kind,
            policy_symbol: Some(sym(900)),
            policy_name: Box::from(policy_name),
            value_symbol: sym(value_sym),
            is_selected: true,
            is_checked_in_stage06: true,
            canonical_proved,
            provenance,
        }
    }

    fn migration_edge(
        conf_sym: u32,
        name: &str,
        lineage: u32,
        old: u32,
        old_name: &str,
        new: u32,
        new_name: &str,
    ) -> CheckedMigrationEdge {
        CheckedMigrationEdge {
            conformance_symbol: sym(conf_sym),
            name: Box::from(name),
            lineage_symbol: sym(lineage),
            old_symbol: sym(old),
            new_symbol: sym(new),
            old_name: Box::from(old_name),
            new_name: Box::from(new_name),
            is_selected: true,
            is_checked_in_stage06: true,
            provenance: RealizationProvenance::Derived,
        }
    }

    fn demand_row(edge: u32, lineage: u32, local: u32, peer: u32, mask: u8) -> SnapshotWireDemand {
        SnapshotWireDemand {
            demand: SideTableAdmittedWireCompatibilityDemand {
                edge_symbol: sym(edge),
                lineage_symbol: sym(lineage),
                local_symbol: sym(local),
                peer_symbol: sym(peer),
                demanded_facts_mask: mask,
                source_span: source_text::SourceSpan::default(),
            },
            edge_name: Box::from("ChannelEdge"),
            lineage_name: Box::from("EventLineage"),
            local_name: Box::from("LocalV3"),
            peer_name: Box::from("PeerV1"),
        }
    }

    #[test]
    fn negative_twin_strict_and_projecting_never_satisfy_preserve_unknown() {
        let local = record_schema(10, "LocalV3", vec![field(1, "id", "u64", false)], vec![]);
        let peer = record_schema(11, "PeerV1", vec![field(1, "id", "u64", false)], vec![]);
        let demand = demand_row(
            1,
            2,
            10,
            11,
            WIRE_FACT_READABLE | WIRE_FACT_PRESERVE_UNKNOWN,
        );

        // StrictDecode validates all known fields -> Readable passes, PreserveUnknown MUST FAIL.
        let strict_eval = evaluate_with_checked_evidence(
            std::slice::from_ref(&demand),
            &[local.clone(), peer.clone()],
            &[checked_codec(
                100,
                "LocalStrict",
                WireCodecTraitKind::StrictDecode,
                "CompactBinary",
                10,
                false,
                RealizationProvenance::Derived,
            )],
            &[],
        );
        assert!(
            !strict_eval.is_ok(),
            "StrictDecode must fail PreserveUnknown"
        );
        assert_eq!(strict_eval.refusals.len(), 1);
        assert!(strict_eval.refusals[0].message.contains("PreserveUnknown"));
        assert!(
            strict_eval
                .report
                .render_04_wire_protocols_txt()
                .contains("strict decoding never satisfies `PreserveUnknown`")
        );

        // ProjectingDecode drops unknown fields -> PreserveUnknown MUST FAIL.
        let projecting_eval = evaluate_with_checked_evidence(
            &[demand],
            &[local, peer],
            &[checked_codec(
                101,
                "LocalProjecting",
                WireCodecTraitKind::ProjectingDecode,
                "CompactBinary",
                10,
                false,
                RealizationProvenance::Derived,
            )],
            &[],
        );
        assert!(
            !projecting_eval.is_ok(),
            "ProjectingDecode must fail PreserveUnknown"
        );
        assert_eq!(projecting_eval.refusals.len(), 1);
        assert!(
            projecting_eval.refusals[0]
                .message
                .contains("PreserveUnknown")
        );
    }

    #[test]
    fn negative_twin_retired_number_reuse_and_missing_required_field_fail_readable() {
        let local_with_retired =
            record_schema(10, "LocalV3", vec![field(1, "id", "u64", false)], vec![2]);
        let peer_reusing_retired = record_schema(
            11,
            "PeerV1",
            vec![
                field(1, "id", "u64", false),
                field(2, "legacy", "u32", false),
            ],
            vec![],
        );
        let codec = checked_codec(
            100,
            "LocalPreserving",
            WireCodecTraitKind::PreservingDecode,
            "CompactBinary",
            10,
            false,
            RealizationProvenance::Derived,
        );
        let demand = demand_row(1, 2, 10, 11, WIRE_FACT_READABLE);

        let retired_eval = evaluate_with_checked_evidence(
            std::slice::from_ref(&demand),
            &[local_with_retired, peer_reusing_retired],
            std::slice::from_ref(&codec),
            &[],
        );
        assert!(
            !retired_eval.is_ok(),
            "retired #2 collision must fail Readable"
        );
        assert!(
            retired_eval.refusals[0]
                .message
                .contains("retired member identity #2")
        );

        // Local reuses its own retired #5.
        let local_self_retired = record_schema(
            10,
            "LocalV3",
            vec![field(5, "reused", "u64", false)],
            vec![5],
        );
        let peer_ok = record_schema(11, "PeerV1", vec![field(5, "reused", "u64", false)], vec![]);
        let self_retired_eval = evaluate_with_checked_evidence(
            std::slice::from_ref(&demand),
            &[local_self_retired, peer_ok],
            std::slice::from_ref(&codec),
            &[],
        );
        assert!(
            !self_retired_eval.is_ok(),
            "self-reused retired #5 must fail"
        );
        assert!(
            self_retired_eval.refusals[0]
                .message
                .contains("reuses retired member identity #5")
        );

        // Missing required field #2 in Peer.
        let local_req = record_schema(
            10,
            "LocalV3",
            vec![
                field(1, "id", "u64", false),
                field(2, "required_tag", "u32", false),
            ],
            vec![],
        );
        let peer_missing = record_schema(11, "PeerV1", vec![field(1, "id", "u64", false)], vec![]);
        let missing_eval =
            evaluate_with_checked_evidence(&[demand], &[local_req, peer_missing], &[codec], &[]);
        assert!(
            !missing_eval.is_ok(),
            "missing required field must fail Readable"
        );
        assert!(
            missing_eval.refusals[0]
                .message
                .contains("required member #2")
        );
    }

    #[test]
    fn negative_twin_wrong_lineage_and_broken_chain_fail_complete_migration() {
        let local = record_schema(12, "LocalV3", vec![field(1, "id", "u64", false)], vec![]);
        let peer = record_schema(10, "PeerV1", vec![field(1, "id", "u64", false)], vec![]);
        let demand = demand_row(1, 2, 12, 10, WIRE_FACT_COMPLETE_MIGRATION);

        // Edge exists under lineage 99, NOT demanded lineage 2.
        let wrong_lineage_eval = evaluate_with_checked_evidence(
            std::slice::from_ref(&demand),
            &[peer.clone(), local.clone()],
            &[],
            &[migration_edge(
                200,
                "WrongLineageMig",
                99,
                10,
                "PeerV1",
                12,
                "LocalV3",
            )],
        );
        assert!(
            !wrong_lineage_eval.is_ok(),
            "wrong lineage must fail CompleteMigration"
        );
        assert!(
            wrong_lineage_eval.refusals[0]
                .message
                .contains("CompleteMigration")
        );

        // Broken 2-hop chain: V1 -> V2 exists, V2 -> V3 missing.
        let broken_chain_eval = evaluate_with_checked_evidence(
            &[demand],
            &[peer, local],
            &[],
            &[migration_edge(201, "V1ToV2", 2, 10, "PeerV1", 11, "MidV2")],
        );
        assert!(
            !broken_chain_eval.is_ok(),
            "broken chain must fail CompleteMigration"
        );
    }

    #[test]
    fn negative_twin_unproved_canonical_encode_fails_canonical() {
        let local = record_schema(10, "LocalV3", vec![field(1, "id", "u64", false)], vec![]);
        let peer = record_schema(11, "PeerV1", vec![field(1, "id", "u64", false)], vec![]);
        let demand = demand_row(1, 2, 10, 11, WIRE_FACT_CANONICAL);

        let eval = evaluate_with_checked_evidence(
            &[demand],
            &[local, peer],
            &[checked_codec(
                100,
                "OpaqueEncode",
                WireCodecTraitKind::Encode,
                "CustomForeign",
                10,
                false,
                RealizationProvenance::AdmittedProvider(Box::from("foreign_codec.omg")),
            )],
            &[],
        );
        assert!(
            !eval.is_ok(),
            "unproved canonical encode must fail Canonical"
        );
        assert!(eval.refusals[0].message.contains("Canonical"));
        let report_txt = eval.report.render_04_wire_protocols_txt();
        assert!(report_txt.contains("Admitted (trusted party: foreign_codec.omg)"));
        assert!(report_txt.contains("canonicalization: unproved"));
    }

    #[test]
    fn positive_twins_omitted_facts_preserving_decode_two_hop_and_zero_hop_migration() {
        let local = record_schema(
            12,
            "LocalV3",
            vec![
                field(1, "id", "u64", false),
                field(2, "note", "u32", true), // Optional<u32>
            ],
            vec![9],
        );
        let peer = record_schema(
            10,
            "PeerV1",
            vec![
                field(1, "id", "u64", false),
                field(3, "extra_peer", "u8", false),
            ],
            vec![],
        );

        // Positive twin 1: demand ONLY Readable (omit Canonical/PreserveUnknown/Writable/CompleteMigration).
        // Even though Canonical/Writable/PreserveUnknown/CompleteMigration are UNMET, build PASSES
        // and 04_wire_protocols.txt still renders ALL 5 facts with explanations.
        let omitted_eval = evaluate_with_checked_evidence(
            &[demand_row(1, 2, 12, 10, WIRE_FACT_READABLE)],
            &[peer.clone(), local.clone()],
            &[checked_codec(
                100,
                "LocalProjecting",
                WireCodecTraitKind::ProjectingDecode,
                "CompactBinary",
                12,
                false,
                RealizationProvenance::Derived,
            )],
            &[],
        );
        assert!(
            omitted_eval.is_ok(),
            "omitted unmet facts must not fail the build: {:?}",
            omitted_eval.refusals
        );
        let report_txt = omitted_eval.report.render_04_wire_protocols_txt();
        assert!(report_txt.contains("Readable [demanded] SATISFIED"));
        assert!(report_txt.contains("Writable [omitted] UNMET"));
        assert!(report_txt.contains("PreserveUnknown [omitted] UNMET"));
        assert!(report_txt.contains("Canonical [omitted] UNMET"));
        assert!(report_txt.contains("CompleteMigration [omitted] UNMET"));
        assert!(report_txt.contains("retired_members: #9"));

        // Positive twin 2: PreservingDecode satisfies PreserveUnknown, proved Encode satisfies
        // Canonical, and 2-hop FormatMigration<L, V1, V2> + <L, V2, V3> satisfies CompleteMigration.
        let full_eval = evaluate_with_checked_evidence(
            &[demand_row(
                1,
                2,
                12,
                10,
                WIRE_FACT_READABLE
                    | WIRE_FACT_PRESERVE_UNKNOWN
                    | WIRE_FACT_CANONICAL
                    | WIRE_FACT_COMPLETE_MIGRATION,
            )],
            &[peer.clone(), local.clone()],
            &[
                checked_codec(
                    100,
                    "LocalPreserving",
                    WireCodecTraitKind::PreservingDecode,
                    "CompactBinary",
                    12,
                    false,
                    RealizationProvenance::Derived,
                ),
                checked_codec(
                    101,
                    "LocalCompactEncode",
                    WireCodecTraitKind::Encode,
                    "compact_binary",
                    12,
                    true,
                    RealizationProvenance::Derived,
                ),
            ],
            &[
                migration_edge(200, "V1ToV2", 2, 10, "PeerV1", 11, "MidV2"),
                migration_edge(201, "V2ToV3", 2, 11, "MidV2", 12, "LocalV3"),
            ],
        );
        assert!(
            full_eval.is_ok(),
            "valid PreservingDecode + Canonical + 2-hop migration must pass: {:?}",
            full_eval.refusals
        );
        let full_report = full_eval.report.render_04_wire_protocols_txt();
        assert!(full_report.contains("migration_route: 2-hop"));
        assert!(full_report.contains("V1ToV2 (PeerV1 -> MidV2)"));
        assert!(full_report.contains("V2ToV3 (MidV2 -> LocalV3)"));
        assert!(full_report.contains("PreserveUnknown [demanded] SATISFIED"));
        assert!(full_report.contains("Canonical [demanded] SATISFIED"));
        assert!(full_report.contains("CompleteMigration [demanded] SATISFIED"));

        // Positive twin 3: 0-hop identity migration when Peer == Local.
        let zero_hop = evaluate_with_checked_evidence(
            &[demand_row(
                1,
                2,
                12,
                12,
                WIRE_FACT_COMPLETE_MIGRATION | WIRE_FACT_WRITABLE,
            )],
            &[local],
            &[checked_codec(
                100,
                "LocalStrict",
                WireCodecTraitKind::StrictDecode,
                "CompactBinary",
                12,
                false,
                RealizationProvenance::Derived,
            )],
            &[],
        );
        assert!(zero_hop.is_ok(), "0-hop Peer == Local must pass");
        assert!(
            zero_hop
                .report
                .render_04_wire_protocols_txt()
                .contains("migration_route: 0-hop (peer == local)")
        );
        assert_eq!(
            zero_hop.report.entries[0].facts[4].fact,
            WireCompatibilityFact::CompleteMigration
        );
    }
}

// Canonical toolchain wire codec discovery and post-Stage 06 realization
// provenance classification (`Derived` vs `Admitted`).
//
// Discovers `Encode<Policy, Value>`, `StrictDecode<Policy, Value>`,
// `ProjectingDecode<Policy, Value>`, and `PreservingDecode<Policy, Value>`
// strictly by canonical toolchain trait identity in `source/library/core/wire/wire.omg`
// (never by display name alone).

use super::schema::symbol_display_name;
use semantic_vocabulary::MachineId;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{ConformanceItem, ConformanceMember, Item};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_psi::TerminalModule;

/// Canonical wire codec trait kinds declared in `source/library/core/wire/wire.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum WireCodecTraitKind {
    Encode,
    StrictDecode,
    ProjectingDecode,
    PreservingDecode,
}

impl WireCodecTraitKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Encode => "Encode",
            Self::StrictDecode => "StrictDecode",
            Self::ProjectingDecode => "ProjectingDecode",
            Self::PreservingDecode => "PreservingDecode",
        }
    }

    pub const fn unknown_member_behavior_label(self) -> &'static str {
        match self {
            Self::Encode => "N/A (Encoder)",
            Self::StrictDecode => "Strict (rejects unknown members)",
            Self::ProjectingDecode => "Projecting (drops unknown members)",
            Self::PreservingDecode => "Preserving (retains unknown members in OpaqueWireRemainder)",
        }
    }
}

/// Trust classification for a codec or migration realization
/// (`wiki/spec/layouts/codecs.md#agreement-and-trust`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RealizationProvenance {
    /// Authored or generated body independently checked by Stage 06 against the
    /// public requirement.
    Derived,
    /// Generated/synthesized realization accepted without independent checked
    /// agreement proof; names the compiler as trusted party.
    AdmittedCompiler,
    /// Opaque or foreign realization; names its provider as trusted party.
    AdmittedProvider(Box<str>),
}

impl RealizationProvenance {
    pub fn render(&self) -> String {
        match self {
            Self::Derived => "Derived (independently checked in Stage 06)".to_owned(),
            Self::AdmittedCompiler => "Admitted (trusted party: compiler)".to_owned(),
            Self::AdmittedProvider(provider) => {
                format!("Admitted (trusted party: {provider})")
            }
        }
    }
}

/// Reference to one conformance member machine captured before the Stage 05
/// cliff so Stage 06 checking results can be inspected by [`MachineId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireConformanceMachineRef {
    pub member_symbol: SymbolId,
    pub machine_id: Option<MachineId>,
    pub is_synthesized: bool,
    pub is_boundary: bool,
}

/// Snapshot of one canonical wire codec conformance captured before Stage 05
/// drops frontend tables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredCodecConformance {
    pub conformance_symbol: SymbolId,
    pub name: Box<str>,
    pub trait_kind: WireCodecTraitKind,
    pub policy_symbol: Option<SymbolId>,
    pub policy_name: Box<str>,
    pub value_symbol: SymbolId,
    pub is_selected: bool,
    pub policy_is_compact_binary: bool,
    pub provider_label: Box<str>,
    pub member_machines: Box<[WireConformanceMachineRef]>,
}

/// Post-Stage 06 checked codec record with resolved trust provenance and
/// canonicalization evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedCodecConformance {
    pub conformance_symbol: SymbolId,
    pub name: Box<str>,
    pub trait_kind: WireCodecTraitKind,
    pub policy_symbol: Option<SymbolId>,
    pub policy_name: Box<str>,
    pub value_symbol: SymbolId,
    pub is_selected: bool,
    pub is_checked_in_stage06: bool,
    pub canonical_proved: bool,
    pub provenance: RealizationProvenance,
}

/// Identifies whether `trait_symbol` is one of the 4 canonical wire codec traits
/// declared in toolchain `source/library/core/wire/wire.omg`.
pub(crate) fn classify_toolchain_wire_codec_trait(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    trait_symbol: SymbolId,
) -> Option<WireCodecTraitKind> {
    let handle = resolved.unique_item_for_symbol(syntax, trait_symbol)?;
    let Item::Trait(definition) = syntax.root_item(handle) else {
        return None;
    };
    if resolved.item_symbol(dense_index, handle) != Some(trait_symbol) {
        return None;
    }
    let file = sources.get(definition.name.source_span().source_id)?;
    if !file.origin.is_toolchain() {
        return None;
    }
    let normalized = file.path.to_string_lossy().replace('\\', "/");
    if !normalized.ends_with("wire/wire.omg") {
        return None;
    }
    match definition.name.as_str(syntax) {
        "Encode" => Some(WireCodecTraitKind::Encode),
        "StrictDecode" => Some(WireCodecTraitKind::StrictDecode),
        "ProjectingDecode" => Some(WireCodecTraitKind::ProjectingDecode),
        "PreservingDecode" => Some(WireCodecTraitKind::PreservingDecode),
        _ => None,
    }
}

/// Checks whether a policy symbol originates from toolchain
/// `wire/compact_binary.omg` (canonical compact binary encoding policy).
fn is_toolchain_compact_binary_policy(
    syntax: &SyntaxTrees,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    policy_symbol: Option<SymbolId>,
) -> bool {
    let Some(symbol) = policy_symbol else {
        return false;
    };
    let Some(handle) = resolved.unique_item_for_symbol(syntax, symbol) else {
        return false;
    };
    let span = match syntax.root_item(handle) {
        Item::Data(definition) => definition.name.source_span(),
        Item::Trait(definition) => definition.name.source_span(),
        Item::Machine(machine) => machine.name.source_span(),
        Item::Conformance(conformance) => conformance.trait_name.source_span(),
        Item::Const(constant) => constant.declaration.name.source_span(),
        Item::Domain(domain) => domain.name.source_span(),
        Item::TypeAlias(alias) => alias.name.source_span(),
        Item::Measure(_) | Item::Package(_) | Item::Use(_) => return false,
    };
    let Some(file) = sources.get(span.source_id) else {
        return false;
    };
    if !file.origin.is_toolchain() {
        return false;
    }
    let normalized = file.path.to_string_lossy().replace('\\', "/");
    normalized.ends_with("wire/compact_binary.omg")
}

pub(crate) fn extract_conformance_member_refs(
    syntax: &SyntaxTrees,
    resolved: &ResolvedSideTable,
    conformance_symbol: SymbolId,
    conformance: &ConformanceItem,
    machine_for_symbol: &impl Fn(SymbolId) -> Option<MachineId>,
) -> Box<[WireConformanceMachineRef]> {
    let mut refs: Vec<WireConformanceMachineRef> = Vec::new();
    for (ordinal, member) in syntax
        .items
        .conformance_members(conformance.members)
        .iter()
        .enumerate()
    {
        let Some(member_symbol) =
            resolved.conformance_member_symbol(conformance_symbol.raw(), ordinal)
        else {
            continue;
        };
        let (is_synthesized, is_boundary) = match member {
            ConformanceMember::Machine(machine) => (false, machine.boundary),
            ConformanceMember::TraitDefault { machine, .. } => (false, machine.boundary),
            ConformanceMember::Synthesized(machine) => (true, machine.boundary),
            ConformanceMember::Selection { .. } => (false, false),
        };
        refs.push(WireConformanceMachineRef {
            member_symbol,
            machine_id: machine_for_symbol(member_symbol),
            is_synthesized,
            is_boundary,
        });
    }
    refs.into_boxed_slice()
}

/// Discovers all canonical wire codec conformances from `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`.
pub fn discover_wire_codec_conformances(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    selected_conformance_symbols: &[u32],
    machine_for_symbol: &impl Fn(SymbolId) -> Option<MachineId>,
) -> Box<[DiscoveredCodecConformance]> {
    let mut discovered: Vec<DiscoveredCodecConformance> = Vec::new();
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
        let Some(trait_kind) = classify_toolchain_wire_codec_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            trait_symbol,
        ) else {
            continue;
        };
        let trait_args = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        if trait_args.len() != 2 {
            continue;
        }
        let policy_symbol = resolved.type_symbol(dense_index, trait_args[0]);
        let Some(value_symbol) = resolved.type_symbol(dense_index, trait_args[1]) else {
            continue;
        };
        let policy_name = match policy_symbol {
            Some(sym) => symbol_display_name(syntax, resolved, sym),
            None => Box::from("<policy>"),
        };
        let name = conformance
            .alias
            .as_ref()
            .map(|alias| Box::from(alias.as_str(syntax)))
            .unwrap_or_else(|| {
                Box::from(format!(
                    "{}<{}, {}>",
                    trait_kind.label(),
                    policy_name,
                    symbol_display_name(syntax, resolved, value_symbol)
                ))
            });
        let provider_label = sources
            .get(conformance.trait_name.source_span().source_id)
            .map(|file| Box::from(file.path.to_string_lossy().replace('\\', "/")))
            .unwrap_or_else(|| Box::from("unknown_provider"));
        let is_selected = selected_conformance_symbols
            .binary_search(&conformance_symbol.raw())
            .is_ok();
        let policy_is_compact_binary =
            is_toolchain_compact_binary_policy(syntax, resolved, sources, policy_symbol);
        let member_machines = extract_conformance_member_refs(
            syntax,
            resolved,
            conformance_symbol,
            conformance,
            machine_for_symbol,
        );
        discovered.push(DiscoveredCodecConformance {
            conformance_symbol,
            name,
            trait_kind,
            policy_symbol,
            policy_name,
            value_symbol,
            is_selected,
            policy_is_compact_binary,
            provider_label,
            member_machines,
        });
    }
    discovered.sort_unstable_by(|left, right| {
        left.value_symbol
            .raw()
            .cmp(&right.value_symbol.raw())
            .then_with(|| left.trait_kind.cmp(&right.trait_kind))
            .then_with(|| left.name.cmp(&right.name))
            .then_with(|| {
                left.conformance_symbol
                    .raw()
                    .cmp(&right.conformance_symbol.raw())
            })
    });
    discovered.into_boxed_slice()
}

/// Classifies each discovered codec conformance against the Stage 06 checked
/// [`TerminalModule`] for `Derived` vs `Admitted` provenance and canonical
/// encoding evidence.
pub fn check_codecs_against_stage06(
    discovered: &[DiscoveredCodecConformance],
    module: &TerminalModule,
) -> Box<[CheckedCodecConformance]> {
    let mut checked: Vec<CheckedCodecConformance> = Vec::with_capacity(discovered.len());
    for entry in discovered {
        let mut has_boundary = false;
        let mut has_synthesized = false;
        let mut all_members_checked = !entry.member_machines.is_empty();
        let mut has_checked_ensures_or_body = false;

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
                    if !machine.contract.ensures.is_empty() || !machine.blocks.is_empty() {
                        has_checked_ensures_or_body = true;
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
        } else if all_members_checked && has_checked_ensures_or_body {
            RealizationProvenance::Derived
        } else {
            RealizationProvenance::AdmittedCompiler
        };

        // Canonical encoding requires a checked, derived `Encode` realization
        // backed by the canonical `compact_binary` policy or explicit checked
        // contract evidence; unproved/opaque encoders fail closed.
        let canonical_proved = entry.trait_kind == WireCodecTraitKind::Encode
            && all_members_checked
            && provenance == RealizationProvenance::Derived
            && entry.policy_is_compact_binary;

        checked.push(CheckedCodecConformance {
            conformance_symbol: entry.conformance_symbol,
            name: entry.name.clone(),
            trait_kind: entry.trait_kind,
            policy_symbol: entry.policy_symbol,
            policy_name: entry.policy_name.clone(),
            value_symbol: entry.value_symbol,
            is_selected: entry.is_selected,
            is_checked_in_stage06: all_members_checked,
            canonical_proved,
            provenance,
        });
    }
    checked.into_boxed_slice()
}

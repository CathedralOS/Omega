//! Materialize exported immutable `CLayout`/`LayoutStorage` constants,
//! validate `PrivateCallbackSlot` bindings (`Build::bind` and
//! `Build::select_provider`), enforce foreign-entry crash/suspension rules,
//! and synthesize the unexported anchor machine for pure-data shared libraries.

use application_identity::callback_declarations::PrivateCallbackSlotSelection;
use application_identity::const_value::{DecodedCanonicalConstValue, decode_declaration_value};
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi::AcceptedTerminalSource;
use diagnostics::{Diagnostic, DriverRefusalKind};
use language_core::core_vocabulary::CoreVocabulary;
use layout_plans::{LayoutPlacementReport, LayoutTargetFacts, StorageGeometry};
use lowered_source_publication::source_roster::{
    PreparedExportedDataObject, PreparedExportedDataRelocation,
};
use numeric_literals::FloatFormat;
use provider_choice_inputs::{ProviderSelection, ProviderSelectionSubject};
use semantic_vocabulary::CrashCause;
use semantic_vocabulary::source_selections::ProductTarget;
use source_text::SourceSpan;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::types::TypeReferenceNode as SyntaxTypeReferenceNode;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::TypedTrees;
use typed_trees::source_state::data::DataMember;
use typed_trees::source_state::expression::StaticMachineArgument;
use typed_trees::source_state::types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode};

use super::super::entries::source_targets::SourceTarget;
use super::super::policy::declaration_lookup::ProductScope;
use crate::declaration_selection::{ProductEntryBinding, RootBindingSelection};

pub(crate) const DATA_ONLY_ANCHOR_NAME: &str = "@foreign-shared-library-data-anchor";

/// Side-table counterpart of [`AdmittedNativeExportConstant`] keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedNativeExportConstant {
    pub symbol: SymbolId,
    pub declaration_path: String,
    pub target: ProductTarget,
    pub source_span: SourceSpan,
}

/// Side-table counterpart of [`PrivateCallbackSlotBinding`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTablePrivateCallbackSlotBinding {
    pub slot_path: String,
    pub slot_symbol: SymbolId,
    pub implementation_path: String,
    pub implementation_symbol: SymbolId,
    pub source_span: SourceSpan,
}

/// Side-table counterpart of [`validate_exported_data_const`]: verifies directly
/// over frozen `SyntaxTrees` + `ResolvedSideTable` that `symbol` is a `const`
/// carrying a closed non-generic `CLayout<T>` / `LayoutStorage<T, Policy>` record.
pub fn validate_exported_data_const_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    symbol: SymbolId,
    path: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(source_span)
    };
    let Some(constant) = syntax
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| {
            if resolved.item_symbol(dense_index, handle) != Some(symbol) {
                return None;
            }
            match syntax.root_item(handle) {
                Item::Const(constant) => Some(constant),
                _ => None,
            }
        })
    else {
        return Err(refuse(format!(
            "native data export `{path}` lost its constant declaration"
        )));
    };
    let carrier_node = syntax
        .tables
        .type_references
        .type_reference(constant.declaration.type_reference);
    let SyntaxTypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = carrier_node
    else {
        return Err(refuse(format!(
            "native data export `{path}` must have an immutable `CLayout`/`LayoutStorage` type"
        )));
    };
    let carrier_name = base_name.as_str(syntax);
    let is_layout_carrier = matches!(carrier_name, "CLayout" | "LayoutStorage");
    if !is_layout_carrier {
        return Err(refuse(format!(
            "native data export `{path}` must have an immutable `CLayout`/`LayoutStorage` type, got `{carrier_name}`"
        )));
    }
    let type_args = syntax
        .tables
        .type_references
        .type_reference_handles(*arguments);
    let Some(&semantic_arg) = type_args.first() else {
        return Err(refuse(format!(
            "native data export `{path}` requires a closed record semantic type"
        )));
    };
    let semantic_name = match syntax.tables.type_references.type_reference(semantic_arg) {
        SyntaxTypeReferenceNode::Named(identifier) => identifier.as_str(syntax),
        _ => {
            return Err(refuse(format!(
                "native data export `{path}` requires a closed record semantic type"
            )));
        }
    };
    let Some(data_def) = syntax.root_items().find_map(|item| match item {
        Item::Data(data) if data.name.as_str(syntax) == semantic_name => Some(data),
        _ => None,
    }) else {
        return Err(refuse(format!(
            "native data export `{path}` requires a closed record semantic type"
        )));
    };
    if !syntax
        .tables
        .items
        .type_parameters(data_def.type_parameters)
        .is_empty()
    {
        return Err(refuse(format!(
            "native data export `{path}` cannot export an open generic layout record"
        )));
    }
    Ok(())
}

/// Side-table counterpart of [`partition_root_and_callback_bindings`]: splits
/// target `ProgramEntry` requests from `PrivateCallbackSlot` bindings directly
/// over frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn partition_root_and_callback_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    requests: &[ProductEntryBinding],
    targets: &[SourceTarget],
    allow_private_callback_slots: bool,
) -> Result<
    (
        Vec<ProductEntryBinding>,
        Vec<SideTablePrivateCallbackSlotBinding>,
    ),
    Vec<Diagnostic>,
> {
    let mut program_entries = Vec::new();
    let mut callback_requests = Vec::new();
    for request in requests {
        if allow_private_callback_slots && !is_program_entry_slot(request.slot.as_str(), targets) {
            callback_requests.push(request);
        } else {
            program_entries.push(request.clone());
        }
    }
    if callback_requests.is_empty() {
        return Ok((program_entries, Vec::new()));
    }
    let mut bindings: Vec<SideTablePrivateCallbackSlotBinding> =
        Vec::with_capacity(callback_requests.len());
    let mut diagnostics = Vec::new();
    for request in callback_requests {
        let slot_path = request.slot.as_str();
        let slot_name = slot_path.rsplit("::").next().unwrap_or(slot_path);
        let implementation_path = match &request.implementation {
            RootBindingSelection::AuthoredPath(path) => path.as_str(),
            RootBindingSelection::Described(described) => described.machine_name.as_str(),
        };
        let impl_name = implementation_path
            .rsplit("::")
            .next()
            .unwrap_or(implementation_path);
        let mut slot_matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Const(constant) = syntax.root_item(handle) else {
                    return None;
                };
                if constant.declaration.name.as_str(syntax) != slot_name {
                    return None;
                }
                if !sources.source_is_selected(constant.declaration.name.source_span().source_id) {
                    return None;
                }
                resolved.item_symbol(dense_index, handle)
            });
        let Some(slot_symbol) = (match (slot_matches.next(), slot_matches.next()) {
            (Some(sym), None) => Some(sym),
            _ => None,
        }) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "private callback slot `{slot_path}` has no unique selected declaration"
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
                .with_source_span(request.source_span),
            );
            continue;
        };
        let mut impl_matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Machine(machine) = syntax.root_item(handle) else {
                    return None;
                };
                if machine.name.as_str(syntax) != impl_name {
                    return None;
                }
                if !sources.source_is_selected(machine.name.source_span().source_id) {
                    return None;
                }
                resolved.item_symbol(dense_index, handle)
            });
        let Some(implementation_symbol) = (match (impl_matches.next(), impl_matches.next()) {
            (Some(sym), None) => Some(sym),
            _ => None,
        }) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "private callback implementation `{implementation_path}` has no unique selected machine"
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                .with_source_span(request.source_span),
            );
            continue;
        };
        if let Some(existing) = bindings
            .iter()
            .find(|existing| existing.slot_symbol == slot_symbol)
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "private callback slot `{slot_path}` is already bound to `{}`; it cannot also bind `{implementation_path}`",
                    existing.implementation_path
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingDuplicateSlot)
                .with_source_span(request.source_span),
            );
            continue;
        }
        bindings.push(SideTablePrivateCallbackSlotBinding {
            slot_path: slot_path.to_owned(),
            slot_symbol,
            implementation_path: implementation_path.to_owned(),
            implementation_symbol,
            source_span: request.source_span,
        });
    }
    if diagnostics.is_empty() {
        Ok((program_entries, bindings))
    } else {
        Err(diagnostics)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct AdmittedNativeExportConstant {
    pub symbol: SymbolHandle,
    pub declaration_path: String,
    pub target: ProductTarget,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone)]
pub(crate) struct PrivateCallbackSlotBinding {
    pub slot_path: String,
    pub slot_symbol: SymbolHandle,
    pub slot_selection: PrivateCallbackSlotSelection,
    pub implementation_path: String,
    pub implementation_symbol: SymbolHandle,
    pub source_span: SourceSpan,
}

/// Validate that a resolved `const` declaration is an unrestricted, closed
/// `CLayout<T>` or `LayoutStorage<T, Policy>` record eligible for foreign
/// shared-library data export.
/// Side-table counterpart of [`PreparedExportedDataObject`], carrying encoded
/// constant bytes and target metadata with zero `TypedTrees` dependency.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTablePreparedExportedDataObject {
    pub target: String,
    pub declaration_path: String,
    pub symbol: SymbolId,
    pub bytes: Vec<u8>,
    pub align: u32,
}

fn check_foreign_callable_contract_from_side_tables(
    module: &terminal_psi::TerminalModule,
    machine_symbols: &[(SymbolId, semantic_vocabulary::MachineId)],
    symbol: SymbolId,
    label: &str,
    role: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let Some(&(_, machine_id)) = machine_symbols.iter().find(|(sym, _)| *sym == symbol) else {
        return Err(Diagnostic::error(format!(
            "internal compiler error: {role} `{label}` is missing from the lowered Psi program"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    let Some(machine) = module.machine(machine_id) else {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` lost its checked Terminal machine record"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    if machine
        .contract
        .crash_routes
        .iter()
        .any(|bucket| bucket.cause != CrashCause::Abort)
    {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may unwind a non-abort Omega crash (`Trap`) across foreign frames; declare `crashes none` or abort-only boundary handling"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    if machine.contract.published_may_suspend {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may suspend, which is forbidden across a foreign C ABI entry"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    Ok(())
}

/// Side-table counterpart of `validate_foreign_callable_contracts`: verifies
/// directly against `TerminalModule` (zero `TypedTrees`) that every exported
/// foreign function, private callback, and data-relocation target machine is
/// present, non-suspending, and abort-only on crash routes.
#[allow(dead_code)]
pub fn validate_foreign_callable_contracts_from_side_tables(
    module: &terminal_psi::TerminalModule,
    machine_symbols: &[(SymbolId, semantic_vocabulary::MachineId)],
    export_machines: &[(SymbolId, &str, SourceSpan)],
    callback_bindings: &[SideTablePrivateCallbackSlotBinding],
    relocation_targets: &[(SymbolId, &str, SourceSpan)],
) -> Result<(), Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let mut checked: Vec<SymbolId> = Vec::new();

    for &(symbol, path, span) in export_machines {
        if checked.contains(&symbol) {
            continue;
        }
        checked.push(symbol);
        if let Err(diagnostic) = check_foreign_callable_contract_from_side_tables(
            module,
            machine_symbols,
            symbol,
            path,
            "exported foreign function",
            span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for binding in callback_bindings {
        if checked.contains(&binding.implementation_symbol) {
            continue;
        }
        checked.push(binding.implementation_symbol);
        if let Err(diagnostic) = check_foreign_callable_contract_from_side_tables(
            module,
            machine_symbols,
            binding.implementation_symbol,
            &binding.implementation_path,
            "private callback",
            binding.source_span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for &(symbol, path, span) in relocation_targets {
        if checked.contains(&symbol) {
            continue;
        }
        checked.push(symbol);
        if let Err(diagnostic) = check_foreign_callable_contract_from_side_tables(
            module,
            machine_symbols,
            symbol,
            path,
            "private callback",
            span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(())
}

/// Side-table counterpart of `materialize_exported_constants`: encodes scalar
/// `const` exports directly from `PreparedSideTable` + frozen `SyntaxTrees`,
/// with zero `TypedTrees` dependency.
#[allow(dead_code)]
pub fn materialize_exported_constants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &prepared_source::side_table::PreparedSideTable,
    exports: &[SideTableAdmittedNativeExportConstant],
) -> Result<Vec<SideTablePreparedExportedDataObject>, Vec<Diagnostic>> {
    let mut objects: Vec<SideTablePreparedExportedDataObject> = Vec::with_capacity(exports.len());
    let mut diagnostics = Vec::new();

    for export in exports {
        let target_name = export.target.canonical_name().to_owned();
        if objects.iter().any(|existing| {
            existing.target == target_name && existing.declaration_path == export.declaration_path
        }) {
            continue;
        }
        let Some(const_def) = syntax
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                let Item::Const(definition) = syntax.root_item(handle) else {
                    return None;
                };
                let sym = resolved.item_symbol(dense_index, handle)?;
                (sym == export.symbol).then_some(definition)
            })
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "exported constant `{}` is not a const declaration in side-table syntax",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let Some(const_value) = prepared.symbol_const_value(export.symbol.raw()) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "exported constant `{}` has no folded constant value in PreparedSideTable",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let type_name = match syntax
            .type_references
            .type_reference(const_def.type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Named(ident) => ident.as_str(syntax),
            _ => "",
        };
        let (byte_width, signed) = match type_name {
            "bool" | "u8" => (1usize, false),
            "i8" => (1usize, true),
            "u16" => (2usize, false),
            "i16" => (2usize, true),
            "u32" => (4usize, false),
            "i32" => (4usize, true),
            "u64" | "usize" | "address" => (8usize, false),
            "i64" | "isize" => (8usize, true),
            _ => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "exported constant `{}` has unsupported side-table scalar export type `{type_name}`",
                        export.declaration_path
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(export.source_span),
                );
                continue;
            }
        };
        let encoded_u64: u64 = match const_value {
            prepared_source::side_table::PreparedConstValue::Uint(value) => {
                if signed {
                    let max = (1u64 << (byte_width * 8 - 1)) - 1;
                    if value > max {
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "exported constant `{}` value {value} exceeds signed `{type_name}` range",
                                export.declaration_path
                            ))
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                            .with_source_span(export.source_span),
                        );
                        continue;
                    }
                } else if byte_width < 8 {
                    let max = (1u64 << (byte_width * 8)) - 1;
                    if value > max {
                        diagnostics.push(
                            Diagnostic::error(format!(
                                "exported constant `{}` value {value} exceeds unsigned `{type_name}` range",
                                export.declaration_path
                            ))
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                            .with_source_span(export.source_span),
                        );
                        continue;
                    }
                }
                value
            }
            prepared_source::side_table::PreparedConstValue::Int(value) => {
                if !signed && value < 0 {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "exported constant `{}` value {value} is negative for unsigned `{type_name}`",
                            export.declaration_path
                        ))
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                        .with_source_span(export.source_span),
                    );
                    continue;
                }
                value as u64
            }
            prepared_source::side_table::PreparedConstValue::Bool(flag) => u64::from(flag),
            _ => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "exported constant `{}` has non-scalar folded value",
                        export.declaration_path
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(export.source_span),
                );
                continue;
            }
        };
        let bytes = encoded_u64.to_le_bytes()[..byte_width].to_vec();
        objects.push(SideTablePreparedExportedDataObject {
            target: target_name,
            declaration_path: export.declaration_path.clone(),
            symbol: export.symbol,
            bytes,
            align: byte_width as u32,
        });
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    if objects.len() > 1 {
        objects.sort_by(|left, right| {
            left.target
                .cmp(&right.target)
                .then_with(|| left.declaration_path.cmp(&right.declaration_path))
        });
    }
    Ok(objects)
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn validate_exported_data_const(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    path: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(source_span)
    };
    let declaration = typed.const_declaration_by_symbol(symbol).ok_or_else(|| {
        refuse(format!(
            "native data export `{path}` lost its constant declaration"
        ))
    })?;
    let carrier = declaration.declared_type;
    if !typed.type_reference_table.contains_type_reference(carrier)
        || typed.stored_value_multiplicity(carrier) != language_core::Multiplicity::Unrestricted
    {
        return Err(refuse(format!(
            "native data export `{path}` must have an unrestricted immutable storage type"
        )));
    }
    let underlying = typed.unwrapped_type_reference(carrier).ok_or_else(|| {
        refuse(format!(
            "native data export `{path}` has no resolved underlying type"
        ))
    })?;
    let Some(storage) = typed.layout_storage_arguments(underlying) else {
        return Err(refuse(format!(
            "native data export `{path}` must have an immutable `CLayout`/`LayoutStorage` type, got `{}`",
            typed.display_type_reference(carrier)
        )));
    };
    let Some(data) = typed.closed_data_definition(storage.semantic_type) else {
        return Err(refuse(format!(
            "native data export `{path}` requires a closed record semantic type"
        )));
    };
    if !data.type_parameters.is_empty() {
        return Err(refuse(format!(
            "native data export `{path}` cannot export an open generic layout record"
        )));
    }
    Ok(())
}

/// Whether `slot` names a target `ProgramEntry` root slot rather than a
/// `PrivateCallbackSlot` declaration.
pub(crate) fn is_program_entry_slot(slot: &str, targets: &[SourceTarget]) -> bool {
    let Some((_, name)) = slot.rsplit_once("::") else {
        return false;
    };
    name == "ProgramEntry"
        || targets
            .iter()
            .any(|target| target.entry_slot_for_binding(slot).is_some())
}

#[cfg(feature = "legacy-typed-trees")]
/// Partition `Build::bind` requests into target `ProgramEntry` root bindings
/// and `PrivateCallbackSlot` bindings (permitted when the Product declares
/// foreign shared-library exports).
pub(crate) fn partition_root_and_callback_bindings(
    typed: &TypedTrees,
    requests: &[ProductEntryBinding],
    targets: &[SourceTarget],
    allow_private_callback_slots: bool,
) -> Result<(Vec<ProductEntryBinding>, Vec<PrivateCallbackSlotBinding>), Vec<Diagnostic>> {
    let mut program_entries = Vec::new();
    let mut callback_requests = Vec::new();
    for request in requests {
        if allow_private_callback_slots && !is_program_entry_slot(request.slot.as_str(), targets) {
            callback_requests.push(request);
        } else {
            program_entries.push(request.clone());
        }
    }
    if callback_requests.is_empty() {
        return Ok((program_entries, Vec::new()));
    }
    let exact_sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
    let mut bindings: Vec<PrivateCallbackSlotBinding> = Vec::with_capacity(callback_requests.len());
    let mut diagnostics = Vec::new();
    for request in callback_requests {
        match resolve_private_callback_binding(typed, request, exact_sources) {
            Ok(binding) => {
                if let Some(existing) = bindings
                    .iter()
                    .find(|existing| existing.slot_symbol == binding.slot_symbol)
                {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "private callback slot `{}` is already bound to `{}`; it cannot also bind `{}`",
                            binding.slot_path,
                            existing.implementation_path,
                            binding.implementation_path
                        ))
                        .with_refusal_kind(DriverRefusalKind::RootBindingDuplicateSlot)
                        .with_source_span(request.source_span),
                    );
                } else {
                    bindings.push(binding);
                }
            }
            Err(diagnostic) => diagnostics.push(diagnostic),
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok((program_entries, bindings))
}

#[cfg(feature = "legacy-typed-trees")]
fn resolve_private_callback_binding(
    typed: &TypedTrees,
    request: &ProductEntryBinding,
    exact_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PrivateCallbackSlotBinding, Diagnostic> {
    let occurrence = typed.symbols.rejoin_product_occurrence(request.source_span);
    if occurrence.span.start != occurrence.span.end
        && typed
            .symbols
            .source_map()
            .is_some_and(|sources| !sources.source_is_selected(occurrence.source_id))
    {
        return Err(Diagnostic::error(
            "private callback slot binding's build source is absent from the selected source context",
        )
        .with_refusal_kind(DriverRefusalKind::RootBindingSourceUnselected)
        .with_source_span(request.source_span));
    }

    // 1. Resolve the slot path to a visible `PrivateCallbackSlot` conformance.
    let slot_scope = ProductScope::new(typed, occurrence, &request.slot);
    let mut slot_candidates = typed
        .conformances()
        .iter()
        .filter(|conformance| typed.symbols.symbol_source_is_selected(conformance.symbol))
        .filter(|conformance| slot_scope.contains(typed, conformance.symbol, conformance.is_public))
        .collect::<Vec<_>>();
    if slot_candidates.len() > 1 {
        let exact_matches = slot_candidates
            .iter()
            .copied()
            .filter(|conformance| {
                typed.symbols.display_path(conformance.symbol, "::") == slot_scope.path
            })
            .collect::<Vec<_>>();
        if !exact_matches.is_empty() {
            slot_candidates = exact_matches;
        }
    }
    let conformance = match slot_candidates.as_slice() {
        [conformance] => *conformance,
        [] => {
            return Err(Diagnostic::error(format!(
                "root binding slot `{}` is neither a target `ProgramEntry` slot nor a visible `PrivateCallbackSlot` declaration",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span));
        }
        _ => {
            return Err(Diagnostic::error(format!(
                "private callback slot `{}` is ambiguous within this Product",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span));
        }
    };
    if typed.core_vocabulary(conformance.trait_symbol) != Some(CoreVocabulary::PrivateCallbackSlot)
    {
        return Err(Diagnostic::error(format!(
            "binding slot `{}` must implement `core::layout::PrivateCallbackSlot`",
            request.slot
        ))
        .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
        .with_source_span(request.source_span));
    }
    let slot_symbol = conformance.symbol;
    let slot_selection = typed
        .private_callback_slot_selection(
            &StaticMachineArgument {
                symbol: slot_symbol,
                ..Default::default()
            },
            slot_symbol,
            exact_sources,
        )
        .map_err(|reason| {
            Diagnostic::error(format!(
                "private callback slot `{}` is invalid: {reason}",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span)
        })?;

    // 2. Resolve the callback implementation path to a visible Product machine.
    let (implementation_path, implementation_symbol) = match &request.implementation {
        RootBindingSelection::Described(described) => {
            let selected = crate::source_symbols::rejoin_declaration(
                &described.declaration,
                &typed.symbols,
                typed.machines().iter().filter_map(|machine| {
                    typed
                        .symbols
                        .symbol_source_is_selected(machine.symbol)
                        .then_some(machine.symbol)
                }),
            )
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                    .with_source_span(request.source_span)
            })?;
            (described.machine_name.clone(), selected)
        }
        RootBindingSelection::AuthoredPath(implementation) => {
            let impl_scope = ProductScope::new(typed, occurrence, implementation);
            let mut candidates = typed
                .machines()
                .iter()
                .filter(|machine| typed.symbols.symbol_source_is_selected(machine.symbol))
                .filter(|machine| impl_scope.contains(typed, machine.symbol, machine.is_public))
                .collect::<Vec<_>>();
            if candidates.len() > 1 {
                let exact_matches = candidates
                    .iter()
                    .copied()
                    .filter(|machine| {
                        typed.symbols.display_path(machine.symbol, "::") == impl_scope.path
                    })
                    .collect::<Vec<_>>();
                if !exact_matches.is_empty() {
                    candidates = exact_matches;
                }
            }
            match candidates.as_slice() {
                [machine] => (implementation.clone(), machine.symbol),
                [] => {
                    return Err(Diagnostic::error(format!(
                        "private callback slot `{}` names unknown callback machine `{implementation}`",
                        request.slot
                    ))
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                    .with_source_span(request.source_span));
                }
                _ => {
                    return Err(Diagnostic::error(format!(
                        "private callback binding `{implementation}` is ambiguous within this Product"
                    ))
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetAmbiguous)
                    .with_source_span(request.source_span));
                }
            }
        }
    };

    // 3. Enforce nominal requirement satisfaction (structural coincidence is
    //    rejected per wiki/spec/build/private_callbacks.md).
    let machine = typed
        .machine_by_symbol(implementation_symbol)
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "private callback `{implementation_path}` lost its machine declaration"
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(request.source_span)
        })?;
    if !machine.type_parameters.is_empty() || !machine.lifetime_parameters.is_empty() {
        return Err(Diagnostic::error(format!(
            "private callback `{implementation_path}` bound to `{}` must be a closed non-generic machine",
            request.slot
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(request.source_span));
    }
    let mut satisfied_identities = Vec::new();
    let mut matches_required = false;
    for edge in typed.machine_trait_conformances(machine) {
        if let Some(typed_trees::source_state::machine::SatisfiedDeclaration::Trait {
            definition,
            requirement,
        }) =
            typed_trees::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        {
            let identity = typed.trait_requirement_callable_identity_text(definition, requirement);
            if definition.is_boundary && identity == slot_selection.requirement_identity {
                matches_required = true;
                break;
            }
            satisfied_identities.push(identity);
        }
    }
    if !matches_required
        && let Some((_, row)) = typed.owned_conformance_realization(implementation_symbol)
        && let Some((definition, requirement)) = typed.trait_machine_signature(row.requirement)
    {
        let identity = typed.trait_requirement_callable_identity_text(definition, requirement);
        if definition.is_boundary && identity == slot_selection.requirement_identity {
            matches_required = true;
        } else {
            satisfied_identities.push(identity);
        }
    }
    if !matches_required {
        let message = if satisfied_identities.is_empty() {
            format!(
                "callback `{implementation_path}` bound to private callback slot `{}` must explicitly declare `satisfies` for requirement `{}` (structural signature coincidence is not accepted)",
                request.slot, slot_selection.requirement_identity
            )
        } else {
            format!(
                "callback `{implementation_path}` satisfies `{}`, but private callback slot `{}` requires `{}`",
                satisfied_identities.join("`, `"),
                request.slot,
                slot_selection.requirement_identity
            )
        };
        return Err(Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(request.source_span));
    }

    Ok(PrivateCallbackSlotBinding {
        slot_path: request.slot.clone(),
        slot_symbol,
        slot_selection,
        implementation_path,
        implementation_symbol,
        source_span: request.source_span,
    })
}

#[cfg(feature = "legacy-typed-trees")]
/// Pure-data shared libraries export only immutable `CLayout`/`LayoutStorage`
/// constants and may have zero exported machines or callbacks (including when
/// constants are pure record literals with no `evaluation_entry` machine).
/// Synthesize one internal unexported unit anchor machine so the single native
/// pipeline still lowers and emits a valid non-empty `.text` section without
/// ever exporting the anchor.
pub(crate) fn ensure_data_only_shared_library_anchor(
    typed: &mut TypedTrees,
    export_machines_empty: bool,
    export_constants: &[AdmittedNativeExportConstant],
    callback_bindings: &[PrivateCallbackSlotBinding],
) -> Option<SymbolHandle> {
    if !export_machines_empty || export_constants.is_empty() || !callback_bindings.is_empty() {
        return None;
    }
    let origin = export_constants.first()?.symbol;
    let symbol = typed.symbols.insert_generated_root_from(
        origin,
        symbols::SymbolKind::Machine,
        DATA_ONLY_ANCHOR_NAME,
    );
    let state_symbol = typed
        .symbols
        .insert_generated_children(
            symbol,
            [(symbols::SymbolKind::State, DATA_ONLY_ANCHOR_NAME)],
        )
        .start();
    let mut machine = typed_trees::source_state::machine::Machine {
        symbol,
        name: typed_trees::source_state::name::Identifier::generated(DATA_ONLY_ANCHOR_NAME),
        ..Default::default()
    };
    let state = typed_trees::source_state::state::State {
        symbol: state_symbol,
        name: machine.name.clone(),
        return_type: typed.type_reference_table.insert(TypeReferenceNode::Unit),
        ..Default::default()
    };
    typed.push_machine_state(&mut machine, state);
    typed.push_machine(machine);
    Some(symbol)
}

#[cfg(feature = "legacy-typed-trees")]
/// Verify after Stage 06 checking that every exported foreign function and
/// every bound private callback (whether bound via `Build::bind` or
/// `Build::select_provider`) obeys the foreign-entry contract: no unwinding
/// Omega `Trap` crash routes across foreign frames and no coroutine suspension.
pub(crate) fn validate_foreign_callable_contracts(
    typed: &TypedTrees,
    accepted: &AcceptedTerminalSource,
    export_machines: &[super::super::policy::product_policy::AdmittedNativeExportMachine],
    callback_bindings: &[PrivateCallbackSlotBinding],
    exported_data: &[PreparedExportedDataObject],
) -> Result<(), Vec<Diagnostic>> {
    let module = accepted.module();
    let mut diagnostics = Vec::new();
    let mut checked = Vec::new();

    for export in export_machines {
        if checked.contains(&export.symbol) {
            continue;
        }
        checked.push(export.symbol);
        if let Err(diagnostic) = check_foreign_callable_contract(
            accepted,
            module,
            export.symbol,
            || std::borrow::Cow::Borrowed(export.declaration_path.as_str()),
            "exported foreign function",
            export.source_span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for binding in callback_bindings {
        if checked.contains(&binding.implementation_symbol) {
            continue;
        }
        checked.push(binding.implementation_symbol);
        if let Err(diagnostic) = check_foreign_callable_contract(
            accepted,
            module,
            binding.implementation_symbol,
            || std::borrow::Cow::Borrowed(binding.implementation_path.as_str()),
            "private callback",
            binding.source_span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for object in exported_data {
        for relocation in &object.relocations {
            if checked.contains(&relocation.target_symbol) {
                continue;
            }
            checked.push(relocation.target_symbol);
            let span = typed
                .symbols
                .symbol_provenance_source_span(relocation.target_symbol)
                .unwrap_or_default();
            if let Err(diagnostic) = check_foreign_callable_contract(
                accepted,
                module,
                relocation.target_symbol,
                || {
                    std::borrow::Cow::Owned(
                        typed.symbols.display_path(relocation.target_symbol, "::"),
                    )
                },
                "private callback",
                span,
            ) {
                diagnostics.push(diagnostic);
            }
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn check_foreign_callable_contract<'a>(
    accepted: &AcceptedTerminalSource,
    module: &terminal_psi::TerminalModule,
    symbol: SymbolHandle,
    label: impl FnOnce() -> std::borrow::Cow<'a, str>,
    role: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let Some(machine_id) = accepted.machine_of(symbol) else {
        let label = label();
        return Err(Diagnostic::error(format!(
            "internal compiler error: {role} `{label}` is missing from the lowered Psi program"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    let Some(machine) = module.machine(machine_id) else {
        let label = label();
        return Err(Diagnostic::error(format!(
            "{role} `{label}` lost its checked Terminal machine record"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    if machine
        .contract
        .crash_routes
        .iter()
        .any(|bucket| bucket.cause != CrashCause::Abort)
    {
        let label = label();
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may unwind a non-abort Omega crash (`Trap`) across foreign frames; declare `crashes none` or abort-only boundary handling"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    if machine.contract.published_may_suspend {
        let label = label();
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may suspend, which is forbidden across a foreign C ABI entry"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
/// Encode every exported `CLayout`/`LayoutStorage` constant into target-ordered
/// initialized data bytes and resolve each `PrivateCallbackSlot` demand to its
/// Build-bound checked callback machine (via `Build::bind` or
/// `Build::select_provider`).
pub(crate) fn materialize_exported_constants(
    program: &TypedTrees,
    exports: &[AdmittedNativeExportConstant],
    explicit_providers: &[ProviderSelection],
    callback_bindings: &[PrivateCallbackSlotBinding],
) -> Result<(Vec<PreparedExportedDataObject>, Vec<SymbolHandle>), Vec<Diagnostic>> {
    let mut objects: Vec<PreparedExportedDataObject> = Vec::with_capacity(exports.len());
    let mut callback_roots = Vec::new();
    let mut diagnostics = Vec::new();

    for export in exports {
        let target_name = export.target.canonical_name();
        if objects.iter().any(|existing| {
            existing.target == target_name && existing.declaration_path == export.declaration_path
        }) {
            continue;
        }
        match encode_exported_constant(
            program,
            export,
            explicit_providers,
            callback_bindings,
            &mut callback_roots,
        ) {
            Ok(object) => objects.push(object),
            Err(diagnostic) => diagnostics.push(diagnostic),
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    if objects.len() > 1 {
        objects.sort_by(|left, right| {
            left.target
                .cmp(&right.target)
                .then_with(|| left.declaration_path.cmp(&right.declaration_path))
        });
    }
    Ok((objects, callback_roots))
}

#[cfg(feature = "legacy-typed-trees")]
fn encode_exported_constant(
    typed: &TypedTrees,
    export: &AdmittedNativeExportConstant,
    explicit_providers: &[ProviderSelection],
    callback_bindings: &[PrivateCallbackSlotBinding],
    callback_roots: &mut Vec<SymbolHandle>,
) -> Result<PreparedExportedDataObject, Diagnostic> {
    let target_name = export.target.canonical_name();
    let declaration_path = export.declaration_path.as_str();
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(export.source_span)
    };
    validate_exported_data_const(typed, export.symbol, declaration_path, export.source_span)?;
    let declaration = typed
        .const_declaration_by_symbol(export.symbol)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` lost its typed declaration"
            ))
        })?;
    let Some(evaluated) = declaration.evaluated_value.as_ref() else {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` was not evaluated for target `{target_name}`"
        )));
    };
    let Some(encoding) = evaluated.encoding() else {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` has no deterministic constant encoding"
        )));
    };
    let decoded = decode_declaration_value(encoding).ok_or_else(|| {
        refuse(format!(
            "native export constant `{declaration_path}` has an unreadable constant value"
        ))
    })?;
    let underlying = typed
        .unwrapped_type_reference(declaration.declared_type)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` lost its resolved carrier type"
            ))
        })?;
    let storage = typed.layout_storage_arguments(underlying).ok_or_else(|| {
        refuse(format!(
            "native export operand `{declaration_path}` must be a machine or an immutable `CLayout`/`LayoutStorage` constant"
        ))
    })?;
    let plan = typed
        .plan_laid_layout_for_type(storage.application)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has no evaluated `LayoutStorage` plan for target `{target_name}`"
            ))
        })?;
    let target_layout = plan
        .target_layouts(typed)
        .iter()
        .find(|row| row.target.as_str() == target_name)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has no `LayoutStorage` geometry for target `{target_name}`"
            ))
        })?;
    let size = target_layout
        .geometry
        .validated_layout
        .extent()
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has a dynamic layout size; exported shared-library data requires a fixed size"
            ))
        })?;
    let byte_len = usize::try_from(size.byte_size).map_err(|_| {
        refuse(format!(
            "native export constant `{declaration_path}` size overflows host address space"
        ))
    })?;
    if byte_len == 0 {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` has zero size and cannot be exported as a shared-library data symbol"
        )));
    }
    let align = size.byte_alignment;
    let mut bytes = vec![0u8; byte_len];
    let mut relocations = Vec::new();
    let mut encoder = LayoutByteEncoder {
        typed,
        target: export.target,
        target_name,
        target_facts: &target_layout.target_facts,
        declaration_path,
        explicit_providers,
        callback_bindings,
        bytes: &mut bytes,
        relocations: &mut relocations,
        callback_roots,
    };
    encoder
        .encode_plan_laid_storage(0, underlying, &decoded, 0)
        .map_err(refuse)?;
    if relocations.len() > 1 && !relocations.is_sorted_by_key(|reloc| reloc.offset) {
        relocations.sort_by_key(|reloc| reloc.offset);
    }
    Ok(PreparedExportedDataObject {
        target: target_name.to_owned(),
        declaration_path: declaration_path.to_owned(),
        bytes,
        align,
        relocations,
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn resolve_private_callback_machine_from_providers(
    program: &TypedTrees,
    requirement_identity: &str,
    target: ProductTarget,
    explicit_providers: &[ProviderSelection],
) -> Result<Option<SymbolHandle>, String> {
    let mut matches = Vec::new();
    for selection in explicit_providers {
        if selection.target.is_some_and(|selected| selected != target) {
            continue;
        }
        let Some(conformance) = program.conformance_by_symbol(selection.provider_type.symbol)
        else {
            continue;
        };
        for row in &conformance.rows {
            if !row.realization_machine.is_valid() {
                continue;
            }
            let subject_matches = match &selection.subject {
                ProviderSelectionSubject::BoundaryTrait(trait_id) => {
                    row.declaring_trait == trait_id.symbol
                        || conformance.trait_symbol == trait_id.symbol
                }
                ProviderSelectionSubject::BoundaryRequirement(req_id) => {
                    row.requirement == req_id.symbol
                }
                ProviderSelectionSubject::BoundaryOperatorFamily(_) => false,
            };
            if !subject_matches {
                continue;
            }
            let Some((boundary, signature)) = program.trait_machine_signature(row.requirement)
            else {
                continue;
            };
            let candidate_identity =
                program.trait_requirement_callable_identity_text(boundary, signature);
            if candidate_identity == requirement_identity
                && !matches.contains(&row.realization_machine)
            {
                matches.push(row.realization_machine);
            }
        }
    }
    match matches.as_slice() {
        [] => Ok(None),
        [machine] => Ok(Some(*machine)),
        _ => Err(format!(
            "multiple `Build::select_provider` bindings compete for `PrivateCallbackSlot` requirement `{requirement_identity}` on target `{}`",
            target.canonical_name()
        )),
    }
}

#[cfg(feature = "legacy-typed-trees")]
struct LayoutByteEncoder<'a> {
    typed: &'a TypedTrees,
    target: ProductTarget,
    target_name: &'a str,
    target_facts: &'a LayoutTargetFacts,
    declaration_path: &'a str,
    explicit_providers: &'a [ProviderSelection],
    callback_bindings: &'a [PrivateCallbackSlotBinding],
    bytes: &'a mut [u8],
    relocations: &'a mut Vec<PreparedExportedDataRelocation>,
    callback_roots: &'a mut Vec<SymbolHandle>,
}

#[cfg(feature = "legacy-typed-trees")]
impl LayoutByteEncoder<'_> {
    fn encode_plan_laid_storage(
        &mut self,
        base_offset: u64,
        reference: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
        depth: usize,
    ) -> Result<(), String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported layout exceeds supported nesting depth".into());
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported layout storage lost its carrier")?;
        let storage = self
            .typed
            .layout_storage_arguments(underlying)
            .ok_or("exported storage is not a LayoutStorage application")?;
        let data = self
            .typed
            .closed_data_definition(storage.semantic_type)
            .ok_or("exported layout storage lost its semantic record")?;
        let plan = self
            .typed
            .plan_laid_layout_for_type(storage.application)
            .ok_or("exported layout storage has no evaluated plan")?;
        let geometry = plan
            .geometry_for_target(self.typed, Some(self.target_name))
            .ok_or_else(|| {
                format!(
                    "exported layout storage has no evaluated geometry for target `{}`",
                    self.target_name
                )
            })?;
        if let typed_trees::FixedStoragePlan::Tagged(sum) = &geometry.validated_layout {
            return self.encode_data(base_offset, data, value, depth, Some(sum));
        }
        let layout = geometry.validated_layout.record()?;
        let size = layout
            .size
            .ok_or("exported layout storage has no fixed extent")?;
        let DecodedCanonicalConstValue::Record { fields, .. } = value else {
            return Err("exported layout constant value is not a record".into());
        };
        let declared_fields = self
            .typed
            .data_members(data)
            .iter()
            .filter_map(|member| member.as_field())
            .filter(|field| !field.relevance.is_erased())
            .collect::<Vec<_>>();
        for entry in &layout.entries {
            let declared_field = declared_fields
                .iter()
                .copied()
                .find(|field| {
                    if let Some(identity) = entry.member_identity {
                        field.identity == Some(identity)
                    } else {
                        field.name.as_str() == entry.field
                    }
                })
                .ok_or_else(|| {
                    format!(
                        "exported layout field `{}` is missing from its semantic record",
                        entry.field
                    )
                })?;
            let (_, field_value) = fields
                .iter()
                .find(|(name, _)| name == declared_field.name.as_str())
                .ok_or_else(|| {
                    format!(
                        "exported constant omits value for field `{}`",
                        declared_field.name.as_str()
                    )
                })?;
            match entry.placement {
                LayoutPlacementReport::At { offset } => {
                    let field_offset = base_offset
                        .checked_add(offset)
                        .ok_or("exported field offset overflows")?;
                    self.encode_value(
                        field_offset,
                        declared_field.type_reference,
                        field_value,
                        depth + 1,
                    )?;
                }
                LayoutPlacementReport::Bits {
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                } => {
                    let container_offset = base_offset
                        .checked_add(container)
                        .ok_or("exported bitfield container offset overflows")?;
                    self.write_bitfield(
                        container_offset,
                        container_width,
                        destination_lsb,
                        source_lsb,
                        width,
                        field_value,
                    )?;
                }
            }
        }

        // Resolve every PrivateCallbackSlot demand in this LayoutStorage via
        // either explicit `Build::bind(builder, Slot, callback)` or
        // `Build::select_provider::<Boundary, Provider>`.
        for demand in &geometry.private_callback_demands {
            let slot_symbol = demand.slot_application.application.declaration;
            let slot_name = || self.typed.symbols.display_path(slot_symbol, "::");
            let bound_by_slot = self
                .callback_bindings
                .iter()
                .find(|binding| binding.slot_symbol == slot_symbol);
            if let Some(binding) = bound_by_slot
                && binding.slot_selection != demand.slot_application.selection
            {
                return Err(format!(
                    "bound private callback slot `{}` does not match the exact `PrivateCallbackSlot` application demanded by `{}`",
                    binding.slot_path, self.declaration_path
                ));
            }
            let bound_by_provider = resolve_private_callback_machine_from_providers(
                self.typed,
                &demand.callback_requirement_identity,
                self.target,
                self.explicit_providers,
            )?;
            let target_symbol = match (bound_by_slot, bound_by_provider) {
                (Some(binding), Some(provider_machine))
                    if binding.implementation_symbol != provider_machine =>
                {
                    return Err(format!(
                        "exported layout `{}` `PrivateCallbackSlot` `{}` has competing `Build::bind` and `Build::select_provider` callback bindings",
                        self.declaration_path,
                        slot_name()
                    ));
                }
                (Some(binding), _) => binding.implementation_symbol,
                (None, Some(provider_machine)) => provider_machine,
                (None, None) => {
                    return Err(format!(
                        "exported layout `{}` requires `PrivateCallbackSlot` `{}` (`{}`), which is not bound by `Build::bind` or `Build::select_provider`",
                        self.declaration_path,
                        slot_name(),
                        demand.callback_requirement_identity
                    ));
                }
            };
            let [LayoutPlacementReport::At { offset }] = demand.placements.as_slice() else {
                return Err(format!(
                    "exported layout `{}` splits or misplaces `PrivateCallbackSlot` `{}`; shared-library relocations require one 8-byte `FieldPlan::At` pointer slot",
                    self.declaration_path,
                    slot_name()
                ));
            };
            if self.target_facts.pointer_size != 8 {
                return Err(format!(
                    "exported callback relocation on target `{}` requires 64-bit pointer storage",
                    self.target_name
                ));
            }
            let end = offset
                .checked_add(8)
                .ok_or("private callback slot offset overflows")?;
            if end > size {
                return Err(format!(
                    "private callback slot `{}` at offset {offset} exceeds the {size}-byte layout",
                    slot_name()
                ));
            }
            let abs_offset = base_offset
                .checked_add(*offset)
                .ok_or("private callback relocation offset overflows")?;
            let start = usize::try_from(abs_offset)
                .map_err(|_| "private callback relocation offset exceeds host address space")?;
            let slot_bytes = self
                .bytes
                .get_mut(start..start + 8)
                .ok_or("private callback slot falls outside exported data extent")?;
            slot_bytes.fill(0);
            if !self.callback_roots.contains(&target_symbol) {
                self.callback_roots.push(target_symbol);
            }
            self.relocations.push(PreparedExportedDataRelocation {
                offset: abs_offset,
                target_symbol,
            });
        }
        Ok(())
    }

    fn encode_value(
        &mut self,
        offset: u64,
        reference: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
        depth: usize,
    ) -> Result<(), String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported data exceeds supported nesting depth".into());
        }
        if let Some(primitive) = self.typed.primitive_type_reference(reference) {
            return self.write_primitive(offset, primitive, value);
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported field lost its carrier type")?;
        if self.typed.layout_storage_arguments(underlying).is_some() {
            return self.encode_plan_laid_storage(offset, underlying, value, depth + 1);
        }
        match self.typed.type_reference_table.type_reference(underlying) {
            TypeReferenceNode::Unit => Ok(()),
            TypeReferenceNode::FixedArray { element_type, .. } => {
                let DecodedCanonicalConstValue::Array { values, .. } = value else {
                    return Err("exported fixed-array field is not an array constant".into());
                };
                let length = self
                    .typed
                    .closed_fixed_array_length(underlying)
                    .ok_or("exported fixed-array field has no closed extent")?;
                if values.len() != length {
                    return Err(
                        "exported fixed-array constant length disagrees with its type".into(),
                    );
                }
                let element_geometry = self.value_geometry(*element_type, depth + 1)?;
                for (index, element) in values.iter().enumerate() {
                    let index_u64 =
                        u64::try_from(index).map_err(|_| "exported array index overflows u64")?;
                    let element_offset = element_geometry
                        .byte_size
                        .checked_mul(index_u64)
                        .and_then(|delta| offset.checked_add(delta))
                        .ok_or("exported array element offset overflows")?;
                    self.encode_value(element_offset, *element_type, element, depth + 1)?;
                }
                Ok(())
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = self
                    .typed
                    .closed_data_definition(underlying)
                    .ok_or("exported field has no closed data definition")?;
                if data.quotient.is_some() {
                    return Err("exported field needs its selected quotient representation".into());
                }
                self.encode_data(offset, data, value, depth + 1, None)
            }
            _ => Err("exported field type has no fixed constant byte representation".into()),
        }
    }

    fn encode_data(
        &mut self,
        base_offset: u64,
        data: &typed_trees::source_state::data::DataDefinition,
        value: &DecodedCanonicalConstValue,
        depth: usize,
        tagged: Option<&layout_plans::tagged::TaggedSumLayout>,
    ) -> Result<(), String> {
        let mut common_fields = Vec::new();
        let mut variants = Vec::new();
        for member in self.typed.data_members(data) {
            match member {
                DataMember::Field(field) if !field.relevance.is_erased() => {
                    common_fields.push(field);
                }
                DataMember::Variant(variant) => {
                    variants.push(variant);
                }
                DataMember::Field(_) => {}
            }
        }
        if variants.is_empty() {
            let DecodedCanonicalConstValue::Record { fields, .. } = value else {
                return Err("exported conventional record field is not a record constant".into());
            };
            let geometries = common_fields
                .iter()
                .map(|field| self.value_geometry(field.type_reference, depth))
                .collect::<Result<Vec<_>, _>>()?;
            let (offsets, _) = layout_plans::packing::conventional_record_geometry(geometries)
                .map_err(|error| format!("conventional record geometry: {error:?}"))?;
            for (field, rel_offset) in common_fields.iter().zip(offsets) {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!("exported record omits field `{}`", field.name.as_str())
                    })?;
                let abs_offset = base_offset
                    .checked_add(rel_offset)
                    .ok_or("exported nested record field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            Ok(())
        } else {
            let DecodedCanonicalConstValue::Variant {
                case_name, fields, ..
            } = value
            else {
                return Err("exported sum field is not a variant constant".into());
            };
            let sum_geometry = if let Some(placement) = tagged {
                if placement.common.len() != common_fields.len()
                    || placement.cases.len() != variants.len()
                {
                    return Err(
                        "exported tagged sum geometry differs from its semantic declaration".into(),
                    );
                }
                placement.sum_geometry()
            } else {
                let common_geometries = common_fields
                    .iter()
                    .map(|field| self.value_geometry(field.type_reference, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut case_geometries = Vec::with_capacity(variants.len());
                for variant in &variants {
                    let mut payload_geoms = Vec::new();
                    for field in self.typed.data_payload_fields(variant) {
                        if !field.relevance.is_erased() {
                            payload_geoms.push(self.value_geometry(field.type_reference, depth)?);
                        }
                    }
                    case_geometries.push(payload_geoms);
                }
                layout_plans::packing::conventional_sum_geometry(
                    StorageGeometry {
                        byte_size: self.target_facts.case_tag_size,
                        byte_alignment: self.target_facts.case_tag_alignment,
                    },
                    common_geometries,
                    case_geometries,
                )
                .map_err(|error| format!("conventional sum geometry: {error:?}"))?
            };
            let (case_index, variant) = variants
                .iter()
                .enumerate()
                .find(|(_, variant)| variant.name.as_str() == case_name)
                .ok_or_else(|| {
                    format!("exported variant `{case_name}` is absent from its sum type")
                })?;
            match sum_geometry.discriminant {
                layout_plans::SumDiscriminantEncoding::Tagged => {
                    let tag_offset = base_offset
                        .checked_add(sum_geometry.tag_byte_offset)
                        .ok_or("exported variant tag offset overflows")?;
                    self.write_unsigned(
                        tag_offset,
                        sum_geometry.tag.byte_size,
                        u128::from(
                            sum_geometry
                                .tag_for_case(case_index)
                                .ok_or("case has no represented tag")?,
                        ),
                    )?;
                }
                layout_plans::SumDiscriminantEncoding::ZeroSentinel => {
                    // Case 0 is encoded as all-zero bytes (already zero-initialized);
                    // case 1 writes its nonzero payload below.
                }
            }
            for (field, rel_offset) in common_fields.iter().zip(&sum_geometry.common_field_offsets)
            {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!(
                            "exported variant omits common field `{}`",
                            field.name.as_str()
                        )
                    })?;
                let abs_offset = base_offset
                    .checked_add(*rel_offset)
                    .ok_or("exported variant common field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            let payload_fields = self
                .typed
                .data_payload_fields(variant)
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .collect::<Vec<_>>();
            if payload_fields.len() != sum_geometry.case_field_offsets[case_index].len() {
                return Err("exported case payload differs from its selected layout".into());
            }
            for (field, rel_offset) in payload_fields
                .iter()
                .zip(&sum_geometry.case_field_offsets[case_index])
            {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!(
                            "exported variant omits payload field `{}`",
                            field.name.as_str()
                        )
                    })?;
                let abs_offset = base_offset
                    .checked_add(*rel_offset)
                    .ok_or("exported variant payload field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            Ok(())
        }
    }

    fn value_geometry(
        &self,
        reference: TypeReferenceHandle,
        depth: usize,
    ) -> Result<StorageGeometry, String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported type exceeds supported nesting depth".into());
        }
        if let Some(primitive) = self.typed.primitive_type_reference(reference) {
            return match primitive {
                PrimitiveType::Integer(carrier) => {
                    let integer = semantic_vocabulary::ClosedIntegerType::from_fixed(carrier)
                        .ok_or("exported integer must have a fixed-width native type")?;
                    layout_planning::field_integer_geometry(integer.bits()).ok_or_else(|| {
                        "exported integer has no established storage geometry".into()
                    })
                }
                PrimitiveType::UnboundedInteger(_) => Err(
                    "an unbounded mathematical integer has no fixed native storage geometry".into(),
                ),
                PrimitiveType::Bool => Ok(StorageGeometry {
                    byte_size: 1,
                    byte_alignment: 1,
                }),
                PrimitiveType::F32 => Ok(StorageGeometry {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
                PrimitiveType::F64 => Ok(StorageGeometry {
                    byte_size: 8,
                    byte_alignment: 8,
                }),
                PrimitiveType::Addr => Ok(StorageGeometry {
                    byte_size: self.target_facts.pointer_size,
                    byte_alignment: self.target_facts.pointer_alignment,
                }),
                PrimitiveType::Selector => {
                    Err("a selector has no default field representation".into())
                }
            };
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported field lost its carrier type")?;
        if let Some(plan) = self.typed.plan_laid_layout_for_type(underlying) {
            return plan
                .geometry_for_target(self.typed, Some(self.target_name))
                .ok_or("nested layout is unavailable for this exact target")?
                .validated_layout
                .extent()
                .ok_or_else(|| "dynamic nested layout has no fixed extent".into());
        }
        match self.typed.type_reference_table.type_reference(underlying) {
            TypeReferenceNode::Unit => Ok(StorageGeometry {
                byte_size: 0,
                byte_alignment: 1,
            }),
            TypeReferenceNode::FixedArray { element_type, .. } => {
                let element = self.value_geometry(*element_type, depth + 1)?;
                let length = self
                    .typed
                    .closed_fixed_array_length(underlying)
                    .ok_or("exported array extent is not a known length")?;
                let count = u64::try_from(length).map_err(|_| "array extent overflows u64")?;
                Ok(StorageGeometry {
                    byte_size: element
                        .byte_size
                        .checked_mul(count)
                        .ok_or("array byte extent overflows")?,
                    byte_alignment: element.byte_alignment,
                })
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = self
                    .typed
                    .closed_data_definition(underlying)
                    .ok_or("exported field has no closed data definition")?;
                let mut common = Vec::new();
                let mut cases = Vec::new();
                for member in self.typed.data_members(data) {
                    match member {
                        DataMember::Field(field) if !field.relevance.is_erased() => {
                            common.push(self.value_geometry(field.type_reference, depth + 1)?);
                        }
                        DataMember::Variant(variant) => {
                            cases.push(
                                self.typed
                                    .data_payload_fields(variant)
                                    .iter()
                                    .filter(|field| !field.relevance.is_erased())
                                    .map(|field| {
                                        self.value_geometry(field.type_reference, depth + 1)
                                    })
                                    .collect::<Result<Vec<_>, _>>()?,
                            );
                        }
                        DataMember::Field(_) => {}
                    }
                }
                if cases.is_empty() {
                    layout_plans::packing::conventional_record_geometry(common)
                        .map(|(_, geometry)| geometry)
                } else {
                    layout_plans::packing::conventional_sum_geometry(
                        StorageGeometry {
                            byte_size: self.target_facts.case_tag_size,
                            byte_alignment: self.target_facts.case_tag_alignment,
                        },
                        common,
                        cases,
                    )
                    .map(|geometry| geometry.storage)
                }
                .map_err(|error| format!("nested field geometry: {error:?}"))
            }
            _ => Err("exported field needs an established fixed representation".into()),
        }
    }

    fn write_primitive(
        &mut self,
        offset: u64,
        primitive: PrimitiveType,
        value: &DecodedCanonicalConstValue,
    ) -> Result<(), String> {
        match (primitive, value) {
            (PrimitiveType::Bool, DecodedCanonicalConstValue::Boolean(boolean)) => {
                self.write_slice(offset, &[u8::from(*boolean)])
            }
            (
                PrimitiveType::F32,
                DecodedCanonicalConstValue::Float {
                    format: FloatFormat::F32,
                    bits,
                },
            ) => {
                let word = u32::try_from(*bits).map_err(|_| "f32 bits exceed u32")?;
                let encoded = if self.target_facts.little_endian {
                    word.to_le_bytes()
                } else {
                    word.to_be_bytes()
                };
                self.write_slice(offset, &encoded)
            }
            (
                PrimitiveType::F64,
                DecodedCanonicalConstValue::Float {
                    format: FloatFormat::F64,
                    bits,
                },
            ) => {
                let encoded = if self.target_facts.little_endian {
                    bits.to_le_bytes()
                } else {
                    bits.to_be_bytes()
                };
                self.write_slice(offset, &encoded)
            }
            (PrimitiveType::Addr, DecodedCanonicalConstValue::Integer { value, .. }) => {
                let raw = value
                    .to_u128()
                    .ok_or("exported address constant is negative or exceeds u128")?;
                self.write_unsigned(offset, self.target_facts.pointer_size, raw)
            }
            (
                PrimitiveType::Integer(carrier),
                DecodedCanonicalConstValue::Integer { value, .. },
            ) => {
                let integer = semantic_vocabulary::ClosedIntegerType::from_fixed(carrier)
                    .ok_or("exported integer must have a fixed-width native type")?;
                let bits = u64::from(integer.bits());
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
                    return Err(format!(
                        "exported integer width {bits} is not byte-addressable"
                    ));
                }
                if !carrier.admits(value) {
                    return Err(format!(
                        "exported integer {value} falls outside {carrier} range"
                    ));
                }
                let raw = if carrier.is_signed() {
                    value
                        .to_i128()
                        .ok_or("exported signed integer overflows i128")?
                        as u128
                } else {
                    value
                        .to_u128()
                        .ok_or("exported unsigned integer overflows u128")?
                };
                self.write_unsigned(offset, bits / 8, raw)
            }
            _ => Err("exported primitive constant disagrees with its field type".into()),
        }
    }

    fn write_bitfield(
        &mut self,
        container_offset: u64,
        container_width: u64,
        destination_lsb: u64,
        source_lsb: u64,
        width: u64,
        value: &DecodedCanonicalConstValue,
    ) -> Result<(), String> {
        if !matches!(container_width, 8 | 16 | 32 | 64) {
            return Err(format!(
                "exported bitfield container width {container_width} is unsupported"
            ));
        }
        let byte_width = usize::try_from(container_width / 8).expect("bounded container width");
        let raw_bits: u128 = match value {
            DecodedCanonicalConstValue::Boolean(boolean) => u128::from(*boolean),
            DecodedCanonicalConstValue::Integer { value, .. } => value
                .to_u128()
                .or_else(|| value.to_i128().map(|signed| signed as u128))
                .ok_or("exported bitfield value overflows 128-bit integer")?,
            _ => return Err("exported bitfield value must be an integer or bool".into()),
        };
        let mask: u64 = if width == 64 {
            u64::MAX
        } else if width < 64 {
            (1u64 << width) - 1
        } else {
            return Err("exported bitfield width exceeds 64 bits".into());
        };
        let extracted = ((raw_bits >> source_lsb) as u64) & mask;
        let shift = u32::try_from(destination_lsb).map_err(|_| "bitfield shift overflow")?;
        let shifted = extracted
            .checked_shl(shift)
            .ok_or("bitfield destination shift overflows")?;
        let clear_mask = mask
            .checked_shl(shift)
            .ok_or("bitfield destination mask overflows")?;
        let start = usize::try_from(container_offset)
            .map_err(|_| "bitfield container offset overflows host size")?;
        let slice = self
            .bytes
            .get_mut(start..start + byte_width)
            .ok_or("bitfield container falls outside exported data extent")?;
        let mut word_bytes = [0u8; 8];
        if self.target_facts.little_endian {
            word_bytes[..byte_width].copy_from_slice(slice);
            let existing = u64::from_le_bytes(word_bytes);
            let updated = (existing & !clear_mask) | shifted;
            slice.copy_from_slice(&updated.to_le_bytes()[..byte_width]);
        } else {
            word_bytes[8 - byte_width..].copy_from_slice(slice);
            let existing = u64::from_be_bytes(word_bytes);
            let updated = (existing & !clear_mask) | shifted;
            slice.copy_from_slice(&updated.to_be_bytes()[8 - byte_width..]);
        }
        Ok(())
    }

    fn write_unsigned(&mut self, offset: u64, byte_width: u64, value: u128) -> Result<(), String> {
        let width = usize::try_from(byte_width).map_err(|_| "byte width overflows host size")?;
        if !matches!(width, 1 | 2 | 4 | 8 | 16) {
            return Err(format!("unsupported integer byte width {width}"));
        }
        if self.target_facts.little_endian {
            let encoded = value.to_le_bytes();
            self.write_slice(offset, &encoded[..width])
        } else {
            let encoded = value.to_be_bytes();
            self.write_slice(offset, &encoded[16 - width..])
        }
    }

    fn write_slice(&mut self, offset: u64, source: &[u8]) -> Result<(), String> {
        let start = usize::try_from(offset).map_err(|_| "exported field offset overflows")?;
        let end = start
            .checked_add(source.len())
            .ok_or("exported field end offset overflows")?;
        let destination = self
            .bytes
            .get_mut(start..end)
            .ok_or("exported field extends past fixed layout size")?;
        destination.copy_from_slice(source);
        Ok(())
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::*;
    use bignum::BigInt;
    use numeric_literals::LandedIntegerType;

    fn int_const(value: i128) -> DecodedCanonicalConstValue {
        DecodedCanonicalConstValue::Integer {
            integer_type: LandedIntegerType::U64,
            value: BigInt::from(value),
        }
    }

    fn make_facts(little_endian: bool) -> LayoutTargetFacts {
        LayoutTargetFacts {
            profile: "test".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian,
        }
    }

    #[test]
    fn exported_integers_use_the_declared_width_order_and_range() {
        let typed = TypedTrees::default();
        let primitive =
            |name| PrimitiveType::from_landed_integer(LandedIntegerType::from_name(name).unwrap());
        let le_facts = make_facts(true);
        let mut bytes = [0xeeu8; 16];
        let mut relocations = Vec::new();
        let mut callback_roots = Vec::new();
        {
            let mut encoder = LayoutByteEncoder {
                typed: &typed,
                target: ProductTarget::LinuxX86_64,
                target_name: "linux_x86_64",
                target_facts: &le_facts,
                declaration_path: "TEST",
                explicit_providers: &[],
                callback_bindings: &[],
                bytes: &mut bytes,
                relocations: &mut relocations,
                callback_roots: &mut callback_roots,
            };
            // u8 field writes exactly 1 byte and must not clobber adjacent bytes.
            encoder
                .write_primitive(0, primitive("u8"), &int_const(0x5a))
                .expect("8-bit unsigned field");
            // 32-bit unsigned field writes 4 little-endian bytes.
            encoder
                .write_primitive(4, primitive("u32"), &int_const(0x1234_5678))
                .expect("32-bit unsigned field");
            // 16-bit signed negative field writes two's-complement bytes.
            encoder
                .write_primitive(8, primitive("i16"), &int_const(-2))
                .expect("16-bit signed field");
            // Out-of-range values must be refused rather than truncated.
            assert!(
                encoder
                    .write_primitive(0, primitive("u8"), &int_const(256))
                    .is_err()
            );
            assert!(
                encoder
                    .write_primitive(0, primitive("i8"), &int_const(-129))
                    .is_err()
            );
            // Bitfield extraction into an existing container preserves unrelated bits.
            encoder
                .write_bitfield(12, 32, 4, 0, 12, &int_const(0x0abc))
                .expect("bitfield write");
        }
        assert_eq!(bytes[0], 0x5a);
        assert_eq!(bytes[1], 0xee, "u8 field must not clobber byte 1");
        assert_eq!(&bytes[4..8], &0x1234_5678u32.to_le_bytes());
        assert_eq!(&bytes[8..10], &(-2i16).to_le_bytes());
        assert_eq!(
            u32::from_le_bytes(bytes[12..16].try_into().unwrap()) & 0x0000_fff0,
            0x0000_abc0
        );

        // Verify big-endian byte ordering for u32 field.
        let be_facts = make_facts(false);
        let mut be_bytes = [0u8; 8];
        let mut encoder = LayoutByteEncoder {
            typed: &typed,
            target: ProductTarget::LinuxX86_64,
            target_name: "be_test",
            target_facts: &be_facts,
            declaration_path: "TEST_BE",
            explicit_providers: &[],
            callback_bindings: &[],
            bytes: &mut be_bytes,
            relocations: &mut relocations,
            callback_roots: &mut callback_roots,
        };
        encoder
            .write_primitive(0, primitive("u32"), &int_const(0x1122_3344))
            .expect("big-endian u32 field");
        assert_eq!(&be_bytes[0..4], &[0x11, 0x22, 0x33, 0x44]);
    }

    #[test]
    fn side_table_native_export_const_validation_and_callback_partitioning() {
        use super::{
            partition_root_and_callback_bindings_from_side_tables,
            validate_exported_data_const_from_side_tables,
        };
        use crate::declaration_selection::{ProductEntryBinding, RootBindingSelection};
        use std::path::PathBuf;
        use std::sync::Arc;

        let source_text = "\
data CLayout<T> { value: T; }
data Header { version: u32; }
const HEADER: CLayout<Header> = 0;
const BAD_CONST: u32 = 1;
const MY_CALLBACK_SLOT: u32 = 2;
machine on_event() { }
";
        let mut sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let source_id = sources
            .add_with_metadata(
                PathBuf::from("src/lib.omg"),
                source_text.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        let lexed =
            source_lexer::lex_unit_reusing(source_text, &mut scratch).expect("lex export source");
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            Some(true),
            &lexed,
        )
        .expect("parse export source");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let find_const_sym = |name: &str| {
            resolved
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|handle| match resolved.ast.root_item(handle) {
                    syntax_trees::item::Item::Const(constant)
                        if constant.declaration.name.as_str(&resolved.ast) == name =>
                    {
                        resolved
                            .side_table
                            .item_symbol(&resolved.dense_index, handle)
                    }
                    _ => None,
                })
                .expect("const symbol present")
        };

        let span = source_text::SourceSpan::new(source_id, source_text::Span::new(0, 5));
        let header_sym = find_const_sym("HEADER");
        validate_exported_data_const_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            header_sym,
            "HEADER",
            span,
        )
        .expect("CLayout<Header> const should be valid for export");

        let bad_sym = find_const_sym("BAD_CONST");
        let err = validate_exported_data_const_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            bad_sym,
            "BAD_CONST",
            span,
        )
        .unwrap_err();
        assert_eq!(
            err.refusal_kind,
            Some(DriverRefusalKind::NativeBindingInvalid.into())
        );

        let requests = vec![
            ProductEntryBinding {
                slot: "linux_x86_64::ProgramEntry".to_owned(),
                implementation: RootBindingSelection::AuthoredPath("on_event".to_owned()),
                source_span: span,
            },
            ProductEntryBinding {
                slot: "MY_CALLBACK_SLOT".to_owned(),
                implementation: RootBindingSelection::AuthoredPath("on_event".to_owned()),
                source_span: span,
            },
        ];
        let (entries, callbacks) = partition_root_and_callback_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &requests,
            &[],
            true,
        )
        .expect("partition should separate ProgramEntry and PrivateCallbackSlot");
        assert_eq!(entries.len(), 1);
        assert_eq!(callbacks.len(), 1);
        assert_eq!(callbacks[0].slot_path, "MY_CALLBACK_SLOT");
        assert_eq!(callbacks[0].implementation_path, "on_event");
    }

    #[test]
    fn side_table_foreign_callable_validation_and_constant_materialization_fail_closed() {
        let source = "public const ANSWER: u32 = 42u32;
public machine clean_fn() -> u32 reaches none { 7u32 }
public machine trapping_fn() -> u32 crashes Trap { crash Trap; }";
        let mut files = crate::source_inputs::SourceMap::default();
        let sid = files
            .add_checked_instance(
                std::path::Path::new("pkg/main.omg").to_path_buf(),
                source,
                "pkg".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(std::sync::Arc::new(files.clone()), vec![sid], vec![])
                .unwrap();
        let syntax = std::sync::Arc::unwrap_or_clone(parsed.syntax.trees);
        let req = crate::driver::side_table_pipeline::SideTablePipelineRequest::from_syntax_trees(
            syntax.clone(),
        );
        let elaboration =
            crate::driver::side_table_pipeline::lower_syntax_to_psi_via_side_tables(req, None)
                .expect("side-table lowering succeeds");
        let module = &elaboration.module;
        let clean_machine = module
            .machines
            .iter()
            .find(|m| {
                m.contract
                    .declaration
                    .as_ref()
                    .and_then(|d| module.identities.text(d.machine.identity()))
                    == Some("clean_fn")
            })
            .expect("clean_fn lowered");
        let trap_machine = module
            .machines
            .iter()
            .find(|m| {
                m.contract
                    .declaration
                    .as_ref()
                    .and_then(|d| module.identities.text(d.machine.identity()))
                    == Some("trapping_fn")
            })
            .expect("trapping_fn lowered");

        let clean_sym = SymbolId::new(10).unwrap();
        let trap_sym = SymbolId::new(11).unwrap();
        let missing_sym = SymbolId::new(12).unwrap();
        let mapping = vec![(clean_sym, clean_machine.id), (trap_sym, trap_machine.id)];

        // Positive: abort-only, non-suspending machine passes.
        validate_foreign_callable_contracts_from_side_tables(
            module,
            &mapping,
            &[(clean_sym, "clean_fn", SourceSpan::default())],
            &[],
            &[],
        )
        .expect("clean foreign machine passes");

        // Negative twins: Trap-crashing and missing machines fail closed.
        let trap_err = validate_foreign_callable_contracts_from_side_tables(
            module,
            &mapping,
            &[(trap_sym, "trapping_fn", SourceSpan::default())],
            &[],
            &[],
        )
        .expect_err("trapping_fn must fail closed");
        assert!(
            trap_err
                .iter()
                .any(|e| e.message.contains("non-abort Omega crash")),
            "{trap_err:?}"
        );

        let missing_err = validate_foreign_callable_contracts_from_side_tables(
            module,
            &mapping,
            &[(missing_sym, "missing_fn", SourceSpan::default())],
            &[],
            &[],
        )
        .expect_err("missing_fn must fail closed");
        assert!(
            missing_err
                .iter()
                .any(|e| e.message.contains("missing from the lowered Psi program")),
            "{missing_err:?}"
        );

        // Positive + negative twin for materialize_exported_constants_from_side_tables:
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );
        let answer_sym = typed
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                matches!(typed.ast.root_item(handle), Item::Const(_))
                    .then(|| typed.resolved.item_symbol(&typed.dense_index, handle))
                    .flatten()
            })
            .expect("ANSWER const symbol");
        let export = SideTableAdmittedNativeExportConstant {
            target: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
            symbol: answer_sym,
            declaration_path: "ANSWER".to_owned(),
            source_span: SourceSpan::default(),
        };
        let objects = materialize_exported_constants_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared,
            &[export],
        )
        .expect("ANSWER constant materializes");
        assert_eq!(objects.len(), 1);
        assert_eq!(objects[0].bytes, 42u32.to_le_bytes().to_vec());
        assert_eq!(objects[0].align, 4);

        let missing_const = SideTableAdmittedNativeExportConstant {
            target: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
            symbol: SymbolId::new(9999).unwrap(),
            declaration_path: "MISSING".to_owned(),
            source_span: SourceSpan::default(),
        };
        let err = materialize_exported_constants_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared,
            &[missing_const],
        )
        .expect_err("missing const must fail closed");
        assert!(
            err.iter()
                .any(|e| e.message.contains("not a const declaration")),
            "{err:?}"
        );
    }
}

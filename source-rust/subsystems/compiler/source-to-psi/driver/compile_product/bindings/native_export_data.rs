//! Materialize exported immutable `CLayout`/`LayoutStorage` constants,
//! validate `PrivateCallbackSlot` bindings (`Build::bind` and
//! `Build::select_provider`), enforce foreign-entry crash/suspension rules,
//! and synthesize the unexported anchor machine for pure-data shared libraries.

use super::super::entries::source_targets::SourceTarget;
use crate::declaration_selection::{ProductEntryBinding, RootBindingSelection};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::ProductTarget;
use source_text::SourceSpan;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::types::TypeReferenceNode as SyntaxTypeReferenceNode;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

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
    names: crate::compile_product::ProductNames<'_>,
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
    let sources = names.sources;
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
        let resolve = |reason: &'static str| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
                    .with_source_span(request.source_span),
            ]
        };
        let (slot_source, slot_name) = names
            .resolve(request.source_span.source_id, slot_path)
            .map_err(resolve)?;
        let implementation_path = match &request.implementation {
            RootBindingSelection::AuthoredPath(path) => path.as_str(),
            RootBindingSelection::Described(described) => described.machine_name.as_str(),
        };
        let (implementation_source, implementation_name) = names
            .resolve(request.source_span.source_id, implementation_path)
            .map_err(resolve)?;
        let mut slot_matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Const(constant) = syntax.root_item(handle) else {
                    return None;
                };
                if constant.declaration.name.as_str(syntax) != slot_name
                    || slot_source.is_some_and(|source| {
                        source != constant.declaration.name.source_span().source_id
                    })
                {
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
                if machine.name.as_str(syntax) != implementation_name
                    || implementation_source
                        .is_some_and(|source| source != machine.name.source_span().source_id)
                {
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

/// Whether `slot` names a target `ProgramEntry` root slot rather than a
/// `PrivateCallbackSlot` declaration.
pub(crate) fn is_program_entry_slot(slot: &str, targets: &[SourceTarget]) -> bool {
    targets
        .iter()
        .any(|target| target.entry_slot_for_binding(slot).is_some())
}

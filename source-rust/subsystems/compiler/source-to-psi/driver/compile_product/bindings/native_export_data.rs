// Validates exported `CLayout`/`LayoutStorage` constants, partitions `PrivateCallbackSlot` bindings from `ProgramEntry` slots, and materializes exported data objects.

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

fn resolves_to_layout_storage(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    remaining_depth: usize,
) -> bool {
    let Some(target_symbol) = resolved.type_symbol(dense_index, type_reference) else {
        return false;
    };
    if resolved.layout_storage_symbols.contains(&target_symbol) {
        return true;
    }
    if remaining_depth == 0 {
        return false;
    }
    syntax.root_item_handles().iter().copied().any(|handle| {
        if resolved.item_symbol(dense_index, handle) != Some(target_symbol) {
            return false;
        }
        match syntax.root_item(handle) {
            Item::TypeAlias(alias) => resolves_to_layout_storage(
                syntax,
                dense_index,
                resolved,
                alias.expansion,
                remaining_depth - 1,
            ),
            _ => false,
        }
    })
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
    // Follow up to 8 type-alias hops so cyclic aliases fail closed instead of
    // recursing indefinitely.
    let is_layout_carrier = resolves_to_layout_storage(
        syntax,
        dense_index,
        resolved,
        constant.declaration.type_reference,
        8,
    );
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
    let data_def = resolved
        .type_symbol(dense_index, semantic_arg)
        .and_then(|semantic_symbol| {
            syntax
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|handle| {
                    if resolved.item_symbol(dense_index, handle) != Some(semantic_symbol) {
                        return None;
                    }
                    match syntax.root_item(handle) {
                        Item::Data(data) => Some(data),
                        _ => None,
                    }
                })
        });
    let Some(data_def) = data_def else {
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
                let Item::Conformance(conformance) = syntax.root_item(handle) else {
                    return None;
                };
                let alias = conformance.alias.as_ref()?;
                if alias.as_str(syntax) != slot_name
                    || slot_source.is_some_and(|source| source != alias.source_span().source_id)
                {
                    return None;
                }
                if !sources.source_is_selected(alias.source_span().source_id) {
                    return None;
                }
                let symbol = resolved.item_symbol(dense_index, handle)?;
                Some((symbol, conformance))
            });
        let Some((slot_symbol, slot_conformance)) =
            (match (slot_matches.next(), slot_matches.next()) {
                (Some(found), None) => Some(found),
                _ => None,
            })
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "private callback slot `{slot_path}` has no unique selected declaration"
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
                .with_source_span(request.source_span),
            );
            continue;
        };
        let (required_trait_symbol, required_method_name, requirement_identity) =
            match resolve_private_callback_slot_requirement(
                syntax,
                dense_index,
                resolved,
                slot_symbol,
                slot_conformance,
                slot_path,
                request.source_span,
            ) {
                Ok(requirement) => requirement,
                Err(diagnostic) => {
                    diagnostics.push(diagnostic);
                    continue;
                }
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
                let symbol = resolved.item_symbol(dense_index, handle)?;
                Some((symbol, machine))
            });
        let Some((implementation_symbol, implementation_machine)) =
            (match (impl_matches.next(), impl_matches.next()) {
                (Some(found), None) => Some(found),
                _ => None,
            })
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "private callback implementation `{implementation_path}` has no unique selected machine"
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                .with_source_span(request.source_span),
            );
            continue;
        };
        if let Err(diagnostic) = validate_private_callback_implementation(
            syntax,
            dense_index,
            resolved,
            slot_path,
            implementation_path,
            implementation_machine,
            required_trait_symbol,
            &required_method_name,
            &requirement_identity,
            request.source_span,
        ) {
            diagnostics.push(diagnostic);
            continue;
        }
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

fn find_trait_by_symbol<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    trait_symbol: SymbolId,
) -> Option<&'a syntax_trees::item::TraitDefinition> {
    syntax
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| {
            if resolved.item_symbol(dense_index, handle) != Some(trait_symbol) {
                return None;
            }
            match syntax.root_item(handle) {
                Item::Trait(trait_def) => Some(trait_def),
                _ => None,
            }
        })
}

fn resolve_private_callback_slot_requirement(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    slot_symbol: SymbolId,
    conformance: &syntax_trees::item::ConformanceItem,
    slot_path: &str,
    source_span: SourceSpan,
) -> Result<(SymbolId, String, String), Diagnostic> {
    let invalid_slot = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(source_span)
    };
    let Some(trait_symbol) = resolved.conformance_trait(slot_symbol) else {
        return Err(invalid_slot(format!(
            "binding slot `{slot_path}` must implement `core::layout::PrivateCallbackSlot`"
        )));
    };
    let Some(slot_trait) = find_trait_by_symbol(syntax, dense_index, resolved, trait_symbol) else {
        return Err(invalid_slot(format!(
            "binding slot `{slot_path}` must implement `core::layout::PrivateCallbackSlot`"
        )));
    };
    if slot_trait.name.as_str(syntax) != "PrivateCallbackSlot" {
        return Err(invalid_slot(format!(
            "binding slot `{slot_path}` must implement `core::layout::PrivateCallbackSlot`"
        )));
    }
    let trait_args = syntax
        .tables
        .type_references
        .type_reference_handles(conformance.trait_arguments);
    let Some(&requirement_arg) = trait_args.get(2) else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` is missing its callable requirement argument"
        )));
    };
    let SyntaxTypeReferenceNode::ConstExpression(callable_expr) = syntax
        .tables
        .type_references
        .type_reference(requirement_arg)
    else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` requirement argument must be a `reflect::callable(...)` expression"
        )));
    };
    let syntax_trees::expression::ExpressionNode::Call(call) =
        syntax.tables.expressions.expression(*callable_expr)
    else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` requirement argument must be a `reflect::callable(...)` call"
        )));
    };
    let call_args = syntax.tables.expressions.expression_handles(call.arguments);
    let [requirement_expr] = call_args else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` callable requirement must name one boundary trait machine"
        )));
    };
    let Some(member_symbol) = resolved.expression_symbol(dense_index, *requirement_expr) else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` callable requirement did not resolve to a boundary trait machine"
        )));
    };
    let Some((req_trait_symbol, req_ordinal)) = resolved.trait_method(member_symbol) else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` callable requirement must name a boundary trait machine"
        )));
    };
    let Some(req_trait) = find_trait_by_symbol(syntax, dense_index, resolved, req_trait_symbol)
    else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` lost its requirement trait declaration"
        )));
    };
    if !req_trait.is_boundary {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` requirement `{}` must belong to a boundary trait",
            req_trait.name.as_str(syntax)
        )));
    }
    let req_signatures = syntax.tables.items.state_signatures(req_trait.machines);
    let Some(&sig_handle) = req_signatures.get(req_ordinal as usize) else {
        return Err(invalid_slot(format!(
            "private callback slot `{slot_path}` lost its requirement machine signature"
        )));
    };
    let method_name = syntax
        .tables
        .items
        .state_signature(sig_handle)
        .name
        .as_str(syntax)
        .to_owned();
    let requirement_identity = format!("{}::{}", req_trait.name.as_str(syntax), method_name);
    Ok((req_trait_symbol, method_name, requirement_identity))
}

#[allow(clippy::too_many_arguments)]
fn validate_private_callback_implementation(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    slot_path: &str,
    implementation_path: &str,
    machine: &syntax_trees::item::Machine,
    required_trait_symbol: SymbolId,
    required_method_name: &str,
    requirement_identity: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    if !syntax
        .tables
        .items
        .type_parameters(machine.type_parameters)
        .is_empty()
        || !machine.lifetime_parameters.is_empty()
    {
        return Err(Diagnostic::error(format!(
            "private callback `{implementation_path}` bound to `{slot_path}` must be a closed non-generic machine"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    // Callbacks must name the exact boundary requirement via an explicit
    // `satisfies` clause; matching parameter/return types alone is refused.
    let mut satisfied_identities = Vec::new();
    let mut matches_required = false;
    for clause in syntax.tables.items.satisfies_clauses(machine.satisfies) {
        let clause_span = clause.trait_name.source_span();
        let Some(clause_trait_symbol) = resolved
            .satisfied_traits
            .iter()
            .find_map(|&(span, symbol)| (span == clause_span).then_some(symbol))
        else {
            continue;
        };
        let Some(clause_trait) =
            find_trait_by_symbol(syntax, dense_index, resolved, clause_trait_symbol)
        else {
            continue;
        };
        let Some(req_ident) = clause.requirement.as_ref() else {
            continue;
        };
        let req_name = req_ident.as_str(syntax);
        if clause_trait.is_boundary
            && clause_trait_symbol == required_trait_symbol
            && req_name == required_method_name
        {
            matches_required = true;
            break;
        }
        satisfied_identities.push(format!(
            "{}::{}",
            clause_trait.name.as_str(syntax),
            req_name
        ));
    }
    if !matches_required {
        let message = if satisfied_identities.is_empty() {
            format!(
                "callback `{implementation_path}` bound to private callback slot `{slot_path}` must explicitly declare `satisfies` for requirement `{requirement_identity}` (structural signature coincidence is not accepted)"
            )
        } else {
            format!(
                "callback `{implementation_path}` satisfies `{}`, but private callback slot `{slot_path}` requires `{requirement_identity}`",
                satisfied_identities.join("`, `")
            )
        };
        return Err(Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(source_span));
    }
    Ok(())
}

/// Materialize target-scoped [`checked_program_to_psi::ExportedDataObject`] entries
/// for admitted immutable `CLayout`/`LayoutStorage` constant exports from the
/// Stage 03/04 additive side tables.
pub fn materialize_exported_data_objects_from_side_tables(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    exports: &[SideTableAdmittedNativeExportConstant],
) -> Result<Vec<checked_program_to_psi::ExportedDataObject>, Vec<Diagnostic>> {
    let syntax = &typed.ast;
    let dense_index = &typed.dense_index;
    let resolved = &typed.resolved;
    let mut objects: Vec<checked_program_to_psi::ExportedDataObject> =
        Vec::with_capacity(exports.len());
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
                if resolved.item_symbol(dense_index, handle) != Some(export.symbol) {
                    return None;
                }
                match syntax.root_item(handle) {
                    Item::Const(definition) => Some(definition),
                    _ => None,
                }
            })
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native data export `{}` lost its constant declaration",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let const_type = typed
            .type_reference_type(const_def.declaration.type_reference)
            .map(|ty| ty.raw());
        let (value_sym, policy_sym) = match syntax
            .tables
            .type_references
            .type_reference(const_def.declaration.type_reference)
        {
            SyntaxTypeReferenceNode::Generic { arguments, .. } => {
                let args = syntax
                    .tables
                    .type_references
                    .type_reference_handles(*arguments);
                let val = args
                    .first()
                    .and_then(|&arg| resolved.type_symbol(dense_index, arg))
                    .map(|sym| sym.raw());
                let pol = args
                    .get(1)
                    .and_then(|&arg| resolved.type_symbol(dense_index, arg))
                    .map(|sym| sym.raw());
                (val, pol)
            }
            _ => (None, None),
        };
        let layout_entry = prepared.fixed_layouts.iter().find(|entry| {
            entry.target_name == target_name
                && (const_type.is_some_and(|raw| entry.layout_storage_type == raw)
                    || (value_sym == Some(entry.value_symbol_id)
                        && (policy_sym.is_none() || policy_sym == Some(entry.policy_symbol_id))))
        });
        let Some(layout_entry) = layout_entry else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native data export `{}` has no settled fixed layout for target `{target_name}`",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let byte_size = usize::try_from(layout_entry.byte_size).unwrap_or(0);
        let bytes = vec![0u8; byte_size];
        let align = layout_entry.byte_alignment.max(1);
        objects.push(checked_program_to_psi::ExportedDataObject {
            target: target_name,
            declaration_path: export.declaration_path.clone(),
            bytes,
            align,
            relocations: Vec::new(),
        });
    }

    if diagnostics.is_empty() {
        Ok(objects)
    } else {
        Err(diagnostics)
    }
}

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

/// Admitted native export constant keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedNativeExportConstant {
    pub symbol: SymbolId,
    pub declaration_path: Box<str>,
    pub target: ProductTarget,
    pub source_span: SourceSpan,
}

/// Private callback slot binding keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTablePrivateCallbackSlotBinding {
    pub slot_path: Box<str>,
    pub slot_symbol: SymbolId,
    pub implementation_path: Box<str>,
    pub implementation_symbol: SymbolId,
    pub source_span: SourceSpan,
}

/// Single-pass symbol index over root items needed for native data export
/// validation, callback slot resolution, and constant materialization.
pub(in super::super) struct ExportDataRootIndex {
    items_by_symbol: arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
}

impl ExportDataRootIndex {
    pub(in super::super) fn new(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
    ) -> Self {
        let mut items_by_symbol = arena::FlatFnvMap::new();
        for &handle in syntax.root_item_handles() {
            if matches!(
                syntax.root_item(handle),
                Item::Const(_)
                    | Item::TypeAlias(_)
                    | Item::Data(_)
                    | Item::Trait(_)
                    | Item::Conformance(_)
            ) && let Some(symbol) = resolved.item_symbol(dense_index, handle)
            {
                items_by_symbol.insert(symbol.raw(), handle);
            }
        }
        Self { items_by_symbol }
    }

    fn const_item<'a>(
        &self,
        syntax: &'a SyntaxTrees,
        symbol: SymbolId,
    ) -> Option<(
        syntax_trees::item::ItemHandle,
        &'a syntax_trees::item::ConstDefinition,
    )> {
        let &handle = self.items_by_symbol.get(symbol.raw())?;
        match syntax.root_item(handle) {
            Item::Const(constant) => Some((handle, constant)),
            _ => None,
        }
    }

    fn type_alias<'a>(
        &self,
        syntax: &'a SyntaxTrees,
        symbol: SymbolId,
    ) -> Option<&'a syntax_trees::item::TypeAliasDefinition> {
        let &handle = self.items_by_symbol.get(symbol.raw())?;
        match syntax.root_item(handle) {
            Item::TypeAlias(alias) => Some(alias),
            _ => None,
        }
    }

    fn data_item<'a>(
        &self,
        syntax: &'a SyntaxTrees,
        symbol_raw: u32,
    ) -> Option<&'a syntax_trees::item::DataDefinition> {
        let &handle = self.items_by_symbol.get(symbol_raw)?;
        match syntax.root_item(handle) {
            Item::Data(data) => Some(data),
            _ => None,
        }
    }

    fn conformance_item<'a>(
        &self,
        syntax: &'a SyntaxTrees,
        symbol: SymbolId,
    ) -> Option<&'a syntax_trees::item::ConformanceItem> {
        let &handle = self.items_by_symbol.get(symbol.raw())?;
        match syntax.root_item(handle) {
            Item::Conformance(conformance) => Some(conformance),
            _ => None,
        }
    }
}

fn resolves_to_layout_storage(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    index: &ExportDataRootIndex,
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
    index
        .type_alias(syntax, target_symbol)
        .is_some_and(|alias| {
            resolves_to_layout_storage(
                syntax,
                dense_index,
                resolved,
                index,
                alias.expansion,
                remaining_depth - 1,
            )
        })
}

/// Verifies over frozen `SyntaxTrees` and `ResolvedSideTable` that `symbol` is a
/// `const`
/// carrying a closed non-generic `CLayout<T>` / `LayoutStorage<T, Policy>` record.
pub fn validate_exported_data_const_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    symbol: SymbolId,
    path: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let index = ExportDataRootIndex::new(syntax, dense_index, resolved);
    validate_exported_data_const_with_index(
        syntax,
        dense_index,
        resolved,
        &index,
        symbol,
        path,
        source_span,
    )
}

pub(in super::super) fn validate_exported_data_const_with_index(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    index: &ExportDataRootIndex,
    symbol: SymbolId,
    path: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(source_span)
    };
    let Some((_, constant)) = index.const_item(syntax, symbol) else {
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
        index,
        constant.declaration.type_reference,
        8,
    );
    if !is_layout_carrier {
        return Err(refuse(format!(
            "native data export `{path}` must have an immutable `CLayout`/`LayoutStorage` type, got `{carrier_name}`"
        )));
    }
    let type_arguments = syntax
        .tables
        .type_references
        .type_reference_handles(*arguments);
    let Some(&semantic_arg) = type_arguments.first() else {
        return Err(refuse(format!(
            "native data export `{path}` requires a closed record semantic type"
        )));
    };
    let data_def = resolved
        .type_symbol(dense_index, semantic_arg)
        .and_then(|semantic_symbol| index.data_item(syntax, semantic_symbol.raw()));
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

/// Splits target `ProgramEntry` requests from `PrivateCallbackSlot` bindings over
/// frozen `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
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
        if allow_private_callback_slots && !is_program_entry_slot(request.slot.as_ref(), targets) {
            callback_requests.push(request);
        } else {
            program_entries.push(request.clone());
        }
    }
    if callback_requests.is_empty() {
        return Ok((program_entries, Vec::new()));
    }
    let mut aliased_conformances =
        crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
    let mut selected_machines =
        crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
    let mut traits_by_symbol = arena::FlatFnvMap::<u32, syntax_trees::item::ItemHandle>::new();
    for &handle in syntax.root_item_handles() {
        match syntax.root_item(handle) {
            Item::Conformance(conformance) => {
                if let Some(alias) = conformance.alias.as_ref()
                    && sources.source_is_selected(alias.source_span().source_id)
                {
                    aliased_conformances.insert(alias.as_str(syntax), handle);
                }
            }
            Item::Machine(machine) => {
                if sources.source_is_selected(machine.name.source_span().source_id) {
                    selected_machines.insert(machine.name.as_str(syntax), handle);
                }
            }
            Item::Trait(_) => {
                if let Some(symbol) = resolved.item_symbol(dense_index, handle) {
                    traits_by_symbol.insert(symbol.raw(), handle);
                }
            }
            Item::Capability(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::TypeAlias(_) => {}
        }
    }
    let mut bindings: Vec<SideTablePrivateCallbackSlotBinding> =
        Vec::with_capacity(callback_requests.len());
    let mut diagnostics = Vec::new();
    for request in callback_requests {
        let slot_path = request.slot.as_ref();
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
            RootBindingSelection::AuthoredPath(path) => path.as_ref(),
            RootBindingSelection::Described(described) => described.machine_name.as_ref(),
        };
        let (implementation_source, implementation_name) = names
            .resolve(request.source_span.source_id, implementation_path)
            .map_err(resolve)?;
        let mut slot_matches = aliased_conformances
            .iter_named(slot_name)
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
        let callback_ctx = CallbackSlotContext {
            syntax,
            dense_index,
            resolved,
            items_by_symbol: &traits_by_symbol,
        };
        let (required_trait_symbol, required_method_name, requirement_identity) =
            match resolve_private_callback_slot_requirement(
                callback_ctx,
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
        let mut impl_matches = selected_machines
            .iter_named(implementation_name)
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
            callback_ctx,
            slot_path,
            implementation_path,
            implementation_machine,
            CallbackRequirement {
                trait_symbol: required_trait_symbol,
                method_name: &required_method_name,
                identity: &requirement_identity,
            },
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
            slot_path: Box::from(slot_path),
            slot_symbol,
            implementation_path: Box::from(implementation_path),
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
    items_by_symbol: &arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
    trait_symbol: SymbolId,
) -> Option<&'a syntax_trees::item::TraitDefinition> {
    let &handle = items_by_symbol.get(trait_symbol.raw())?;
    match syntax.root_item(handle) {
        Item::Trait(trait_def) => Some(trait_def),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct CallbackSlotContext<'a> {
    syntax: &'a SyntaxTrees,
    dense_index: &'a DenseSyntaxIndex,
    resolved: &'a ResolvedSideTable,
    items_by_symbol: &'a arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
}

#[derive(Clone, Copy)]
struct CallbackRequirement<'a> {
    trait_symbol: SymbolId,
    method_name: &'a str,
    identity: &'a str,
}

fn resolve_private_callback_slot_requirement(
    context: CallbackSlotContext<'_>,
    slot_symbol: SymbolId,
    conformance: &syntax_trees::item::ConformanceItem,
    slot_path: &str,
    source_span: SourceSpan,
) -> Result<(SymbolId, String, String), Diagnostic> {
    let CallbackSlotContext {
        syntax,
        dense_index,
        resolved,
        items_by_symbol,
    } = context;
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
    let Some(slot_trait) = find_trait_by_symbol(syntax, items_by_symbol, trait_symbol) else {
        return Err(invalid_slot(format!(
            "binding slot `{slot_path}` must implement `core::layout::PrivateCallbackSlot`"
        )));
    };
    if slot_trait.name.as_str(syntax) != "PrivateCallbackSlot" {
        return Err(invalid_slot(format!(
            "binding slot `{slot_path}` must implement `core::layout::PrivateCallbackSlot`"
        )));
    }
    let trait_arguments = syntax
        .tables
        .type_references
        .type_reference_handles(conformance.trait_arguments);
    let Some(&requirement_arg) = trait_arguments.get(2) else {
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
    let call_arguments = syntax.tables.expressions.expression_handles(call.arguments);
    let [requirement_expr] = call_arguments else {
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
    let Some(req_trait) = find_trait_by_symbol(syntax, items_by_symbol, req_trait_symbol) else {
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

fn validate_private_callback_implementation(
    context: CallbackSlotContext<'_>,
    slot_path: &str,
    implementation_path: &str,
    machine: &syntax_trees::item::Machine,
    required: CallbackRequirement<'_>,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let CallbackSlotContext {
        syntax,
        resolved,
        items_by_symbol,
        ..
    } = context;
    let CallbackRequirement {
        trait_symbol: required_trait_symbol,
        method_name: required_method_name,
        identity: requirement_identity,
    } = required;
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
        let Some(clause_trait) = find_trait_by_symbol(syntax, items_by_symbol, clause_trait_symbol)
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
    callback_bindings: &[SideTablePrivateCallbackSlotBinding],
    providers: &[super::super::providers::provider_declarations::SideTableProviderSelection],
    resolve_machine: impl Fn(SymbolId) -> Option<semantic_vocabulary::MachineId>,
) -> Result<Vec<checked_program_to_psi::ExportedDataObject>, Vec<Diagnostic>> {
    if exports.is_empty() {
        return Ok(Vec::new());
    }
    let syntax = &typed.ast;
    let dense_index = &typed.dense_index;
    let resolved = &typed.resolved;
    let root_index = ExportDataRootIndex::new(syntax, dense_index, resolved);
    let eval_context = crate::compile_time_invocations::side_table::SideTableContext {
        syntax,
        dense_index,
        resolved,
        typed: &typed.typed,
        prepared,
    };
    let mut objects: Vec<checked_program_to_psi::ExportedDataObject> =
        Vec::with_capacity(exports.len());
    let mut diagnostics = Vec::new();

    for export in exports {
        let target_name = export.target.canonical_name().to_owned();
        if objects.iter().any(|existing| {
            existing.target.as_ref() == target_name
                && existing.declaration_path.as_ref() == export.declaration_path.as_ref()
        }) {
            continue;
        }
        let Some((const_handle, const_def)) = root_index.const_item(syntax, export.symbol) else {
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
                let value_symbol = args
                    .first()
                    .and_then(|&arg| resolved.type_symbol(dense_index, arg))
                    .map(|sym| sym.raw());
                let policy_symbol = args
                    .get(1)
                    .and_then(|&arg| resolved.type_symbol(dense_index, arg))
                    .map(|sym| sym.raw());
                (value_symbol, policy_symbol)
            }
            _ => (None, None),
        };
        let layout_entry = prepared.fixed_layouts.iter().find(|entry| {
            entry.target_name.as_ref() == target_name.as_str()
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
        let evaluated = match crate::compile_time_invocations::execute_initializer(
            &eval_context,
            None,
            const_handle,
        ) {
            Ok(value) => value,
            Err(mut errs) => {
                diagnostics.append(&mut errs);
                continue;
            }
        };
        let byte_size = usize::try_from(layout_entry.byte_size).unwrap_or(0);
        let mut bytes = vec![0u8; byte_size];
        let mut relocations = Vec::new();
        let encode_ctx = ExportEncodingContext {
            typed,
            prepared,
            root_index: &root_index,
            callback_bindings,
            providers,
            resolve_machine: &resolve_machine,
            export_path: &export.declaration_path,
        };
        if let Err(reason) = encode_laid_out_value(
            encode_ctx,
            layout_entry,
            &evaluated,
            0,
            &mut bytes,
            &mut relocations,
        ) {
            diagnostics.push(
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(export.source_span),
            );
            continue;
        }
        relocations.sort_by_key(|reloc| reloc.offset);
        let align = layout_entry.byte_alignment.max(1);
        objects.push(checked_program_to_psi::ExportedDataObject {
            target: target_name.into(),
            declaration_path: export.declaration_path.as_ref().into(),
            bytes,
            align,
            relocations,
        });
    }

    if diagnostics.is_empty() {
        Ok(objects)
    } else {
        Err(diagnostics)
    }
}

fn resolve_private_slot_from_provider(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    root_index: &ExportDataRootIndex,
    providers: &[super::super::providers::provider_declarations::SideTableProviderSelection],
    slot_symbol_id: u32,
    target_name: &str,
    export_path: &str,
) -> Result<Option<(SymbolId, String)>, String> {
    let syntax = &typed.ast;
    let dense_index = &typed.dense_index;
    let resolved = &typed.resolved;
    let Some(slot_sym) = SymbolId::new(slot_symbol_id) else {
        return Ok(None);
    };
    let Some(slot_conformance) = root_index.conformance_item(syntax, slot_sym) else {
        return Ok(None);
    };
    let (required_trait_symbol, required_method_name, _) =
        resolve_private_callback_slot_requirement(
            CallbackSlotContext {
                syntax,
                dense_index,
                resolved,
                items_by_symbol: &root_index.items_by_symbol,
            },
            slot_sym,
            slot_conformance,
            export_path,
            SourceSpan::default(),
        )
        .map_err(|diag| diag.message)?;
    let Some(selection) = providers.iter().find(|selection| {
        selection.subject.symbol == required_trait_symbol
            && selection
                .target
                .is_none_or(|target| target.canonical_name() == target_name)
    }) else {
        return Ok(None);
    };
    let Some(provider_conformance) = root_index.conformance_item(syntax, selection.provider.symbol)
    else {
        return Ok(None);
    };
    let Some(member_index) = syntax
        .items
        .conformance_members(provider_conformance.members)
        .iter()
        .enumerate()
        .find_map(|(member_index, member)| match member {
            syntax_trees::item::ConformanceMember::Machine(machine)
                if machine.name.as_str(syntax) == required_method_name =>
            {
                Some(member_index)
            }
            _ => None,
        })
    else {
        return Ok(None);
    };
    let Some(member_symbol) =
        resolved.conformance_member_symbol(selection.provider.symbol.raw(), member_index)
    else {
        return Ok(None);
    };
    Ok(Some((
        member_symbol,
        format!("{}::{}", selection.provider.path, required_method_name),
    )))
}

struct ExportEncodingContext<'a, F> {
    typed: &'a symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &'a prepared_source::side_table::PreparedSideTable,
    root_index: &'a ExportDataRootIndex,
    callback_bindings: &'a [SideTablePrivateCallbackSlotBinding],
    providers: &'a [super::super::providers::provider_declarations::SideTableProviderSelection],
    resolve_machine: &'a F,
    export_path: &'a str,
}

impl<F> Clone for ExportEncodingContext<'_, F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for ExportEncodingContext<'_, F> {}

#[derive(Clone, Copy)]
struct FieldWriteTarget<'a> {
    target_name: &'a str,
    little_endian: bool,
    field_type_raw: u32,
    offset: u64,
    byte_size: u64,
}

fn encode_laid_out_value<F: Fn(SymbolId) -> Option<semantic_vocabulary::MachineId>>(
    context: ExportEncodingContext<'_, F>,
    layout: &prepared_source::side_table::PreparedFixedLayoutEntry,
    value: &crate::compile_time_invocations::BuildTimeValue,
    base_offset: u64,
    bytes: &mut [u8],
    relocations: &mut Vec<checked_program_to_psi::ExportedDataRelocation>,
) -> Result<(), String> {
    use crate::compile_time_invocations::BuildTimeValue;
    use semantic_vocabulary::AuthoredFieldStorage;
    let ExportEncodingContext {
        typed,
        root_index,
        callback_bindings,
        providers,
        resolve_machine,
        export_path,
        ..
    } = context;

    for private_field in &layout.private_fields {
        let (impl_symbol, impl_label) = if let Some(binding) = callback_bindings
            .iter()
            .find(|binding| binding.slot_symbol.raw() == private_field.slot_symbol_id)
        {
            (
                binding.implementation_symbol,
                binding.implementation_path.to_string(),
            )
        } else if let Some(found) = resolve_private_slot_from_provider(
            typed,
            root_index,
            providers,
            private_field.slot_symbol_id,
            &layout.target_name,
            export_path,
        )? {
            found
        } else {
            return Err(format!(
                "exported data `{export_path}` has an unbound `PrivateCallbackSlot` at offset {}",
                base_offset + private_field.byte_offset
            ));
        };
        let Some(target_machine) = resolve_machine(impl_symbol) else {
            return Err(format!(
                "exported data `{export_path}` PrivateCallbackSlot target `{impl_label}` was not lowered"
            ));
        };
        relocations.push(checked_program_to_psi::ExportedDataRelocation {
            offset: base_offset + private_field.byte_offset,
            target_machine,
        });
    }

    let BuildTimeValue::Struct { fields, .. } = value else {
        return Err(format!(
            "exported data `{export_path}` did not evaluate to a struct value"
        ));
    };
    let field_types = collect_data_field_types(typed, root_index, layout.value_symbol_id);
    for (storage_entry, schema_field) in layout
        .field_storages
        .iter()
        .zip(layout.schema_fields.iter())
    {
        let field_position = storage_entry.declaration_position as usize;
        let Some((_, field_value)) = fields.get(field_position) else {
            return Err(format!(
                "exported data `{export_path}` is missing evaluated field at position {field_position}"
            ));
        };
        let field_type_raw = field_types.get(field_position).copied().unwrap_or(0);
        match &storage_entry.storage {
            AuthoredFieldStorage::Scalar { byte_offset, .. }
            | AuthoredFieldStorage::Direct { byte_offset } => {
                let offset = base_offset + *byte_offset;
                encode_field_value(
                    context,
                    FieldWriteTarget {
                        target_name: &layout.target_name,
                        little_endian: layout.little_endian,
                        field_type_raw,
                        offset,
                        byte_size: schema_field.byte_size,
                    },
                    field_value,
                    bytes,
                    relocations,
                )?;
            }
            AuthoredFieldStorage::Repeated {
                byte_offset,
                element_stride,
            } => {
                let BuildTimeValue::Array(elements) = field_value else {
                    return Err(format!(
                        "exported data `{export_path}` repeated field at position {field_position} did not evaluate to an array"
                    ));
                };
                for (index, element) in elements.iter().enumerate() {
                    let elem_offset =
                        base_offset + *byte_offset + (index as u64) * (*element_stride);
                    encode_field_value(
                        context,
                        FieldWriteTarget {
                            target_name: &layout.target_name,
                            little_endian: layout.little_endian,
                            field_type_raw: 0,
                            offset: elem_offset,
                            byte_size: *element_stride,
                        },
                        element,
                        bytes,
                        relocations,
                    )?;
                }
            }
            AuthoredFieldStorage::Fragmented(_) => {
                return Err(format!(
                    "exported data `{export_path}` bit-fragmented field at position {field_position} is not yet supported in side-table export encoding"
                ));
            }
        }
    }
    Ok(())
}

fn collect_data_field_types(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    root_index: &ExportDataRootIndex,
    value_symbol_id: u32,
) -> Vec<u32> {
    let syntax = &typed.ast;
    let Some(data) = root_index.data_item(syntax, value_symbol_id) else {
        return Vec::new();
    };
    syntax
        .items
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            syntax_trees::item::DataMember::Field(field) if !field.relevance.is_erased() => Some(
                typed
                    .type_reference_type(field.type_reference)
                    .map_or(0, |field_type| field_type.raw()),
            ),
            _ => None,
        })
        .collect()
}

fn encode_field_value<F: Fn(SymbolId) -> Option<semantic_vocabulary::MachineId>>(
    context: ExportEncodingContext<'_, F>,
    target: FieldWriteTarget<'_>,
    value: &crate::compile_time_invocations::BuildTimeValue,
    bytes: &mut [u8],
    relocations: &mut Vec<checked_program_to_psi::ExportedDataRelocation>,
) -> Result<(), String> {
    use crate::compile_time_invocations::BuildTimeValue;
    let ExportEncodingContext {
        prepared,
        export_path,
        ..
    } = context;
    let FieldWriteTarget {
        target_name,
        little_endian,
        field_type_raw,
        offset,
        byte_size,
    } = target;
    let start = usize::try_from(offset).map_err(|_| "export offset overflow".to_owned())?;
    let len = usize::try_from(byte_size).map_err(|_| "export size overflow".to_owned())?;
    let end = start
        .checked_add(len)
        .ok_or_else(|| "export slice overflow".to_owned())?;
    if end > bytes.len() {
        return Err(format!(
            "exported data `{export_path}` field write {start}..{end} exceeds object size {}",
            bytes.len()
        ));
    }
    match value {
        BuildTimeValue::Int(int_val) => {
            let raw = (*int_val as u64).to_le_bytes();
            let raw_be = (*int_val as u64).to_be_bytes();
            if len > 8 {
                return Err(format!(
                    "exported data `{export_path}` integer field width {len} exceeds 8 bytes"
                ));
            }
            if little_endian {
                bytes[start..end].copy_from_slice(&raw[..len]);
            } else {
                bytes[start..end].copy_from_slice(&raw_be[8 - len..]);
            }
            Ok(())
        }
        BuildTimeValue::Bool(flag) => {
            if len != 1 {
                return Err(format!(
                    "exported data `{export_path}` bool field width {len} != 1"
                ));
            }
            bytes[start] = u8::from(*flag);
            Ok(())
        }
        BuildTimeValue::Float(float_val) => match *float_val {
            semantic_vocabulary::IeeeFloatValue::Binary32(bits) if len == 4 => {
                let raw = if little_endian {
                    bits.to_le_bytes()
                } else {
                    bits.to_be_bytes()
                };
                bytes[start..end].copy_from_slice(&raw);
                Ok(())
            }
            semantic_vocabulary::IeeeFloatValue::Binary64(bits) if len == 8 => {
                let raw = if little_endian {
                    bits.to_le_bytes()
                } else {
                    bits.to_be_bytes()
                };
                bytes[start..end].copy_from_slice(&raw);
                Ok(())
            }
            _ => Err(format!(
                "exported data `{export_path}` float field width {len} does not match {float_val:?}"
            )),
        },
        BuildTimeValue::Array(elements) => {
            if elements.is_empty() {
                return Ok(());
            }
            let stride = byte_size / (elements.len() as u64);
            for (index, element) in elements.iter().enumerate() {
                encode_field_value(
                    context,
                    FieldWriteTarget {
                        target_name,
                        little_endian,
                        field_type_raw: 0,
                        offset: offset + (index as u64) * stride,
                        byte_size: stride,
                    },
                    element,
                    bytes,
                    relocations,
                )?;
            }
            Ok(())
        }
        BuildTimeValue::Struct { .. } => {
            let nested = prepared.fixed_layouts.iter().find(|entry| {
                entry.target_name.as_ref() == target_name
                    && field_type_raw != 0
                    && entry.layout_storage_type == field_type_raw
            });
            let Some(nested) = nested else {
                return Err(format!(
                    "exported data `{export_path}` nested struct field has no settled fixed layout for target `{target_name}`"
                ));
            };
            encode_laid_out_value(context, nested, value, offset, bytes, relocations)
        }
        BuildTimeValue::Unit => Ok(()),
        other => Err(format!(
            "exported data `{export_path}` unsupported evaluated field value: {other:?}"
        )),
    }
}

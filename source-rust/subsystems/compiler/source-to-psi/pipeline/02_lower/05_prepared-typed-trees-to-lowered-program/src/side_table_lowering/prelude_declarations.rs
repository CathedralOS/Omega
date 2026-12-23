// Pre-indexed Stage 05 declaration snapshot for an immutable `BuildPrelude`.
//
// Scope boundary: captures the prelude-prefix outputs of `trait_defaults`,
// `SideTableContext::new` (`member_parameters` and `local_aliases`), Pass 1
// (`index_item_tree` over root items and trait defaults), Pass 1b
// (`preregister_builtin_atomic_records` and `indexed::declare`), Pass 2
// (`positivity::check`, proof-only recursive data fixed point, and
// `quotient_contracts::formation`), and `preregister_resident_generic_scalar_applications`.
//
// Soundness invariant: reused only when the appended compilation's root item
// handles, arena prefix lengths, and intrinsic table match the snapshot prefix
// exactly and every appended root item is `Item::Use` or `Item::Machine` (no
// new `Data`, `Trait`, `Conformance`, `Domain`, `Const`, or `TypeAlias`). Any
// mismatch falls back immediately to the full un-snapshotted Pass 1/1b/2 path.

use arena::FlatFnvMap;
use prepared_source::side_table::PreparedSideTable;
use semantic_vocabulary::{AtomicCellType, MachineId, ScalarType};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle, StateSignatureHandle, TypeParameter};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::BuildRequestOperation;
use typed_trees::side_table::TypedSideTable;

use super::context::{MachineSource, SideTableContext, TraitDefault, trait_defaults};
use super::declarations::{
    collect_prelude_array_extent_machine_symbols, collect_prelude_non_scalar_math_defs,
    data_references_any_symbol, index_item_tree, is_directly_recursive_proof_data,
    positivity_check_prelude, preregister_builtin_atomic_in_type_ref,
};
use crate::read::families::FamilyRecord;

/// Pre-indexed metadata for one non-generic method of an immutable prelude boundary trait.
pub(super) struct PreludeBoundaryTraitMethod {
    pub(super) sig_handle: StateSignatureHandle,
    pub(super) member_symbol: Option<SymbolId>,
    pub(super) is_generic_method: bool,
    pub(super) mentions_trait_type_params: bool,
    pub(super) installed_selection: bool,
    pub(super) installed_protocol: Option<terminal_check_tables::program::BuildProtocolOperation>,
    pub(super) installed_request: Option<(SymbolId, BuildRequestOperation)>,
}

/// Pre-indexed metadata for one boundary `Item::Trait` in the immutable Build prelude.
pub(super) struct PreludeBoundaryTrait {
    pub(super) handle: ItemHandle,
    pub(super) owner_symbol: Option<SymbolId>,
    pub(super) source_id: SourceId,
    pub(super) has_overloads: bool,
    pub(super) is_generic_trait: bool,
    pub(super) methods: Vec<PreludeBoundaryTraitMethod>,
}

/// Immutable Stage 05 Pass 1 / 1b / 2 declaration snapshot for one `BuildPrelude`.
pub struct BuildPreludeDeclarations {
    prefix_root_handles: Vec<ItemHandle>,
    prefix_item_count: usize,
    prefix_type_ref_count: usize,
    prefix_expression_count: usize,
    prefix_intrinsics: Vec<(SymbolId, IntrinsicDeclaration)>,
    pub(super) defaults: Vec<TraitDefault>,
    pub(super) member_parameters: Vec<((usize, usize, usize), arena::HandleSpan<TypeParameter>)>,
    pub(super) local_alias_items: Vec<ItemHandle>,
    pub(super) domain_root_items: Vec<ItemHandle>,
    pub(super) prelude_boundary_traits: Vec<PreludeBoundaryTrait>,
    pub(super) symbol_item_map: FlatFnvMap<u32, ItemHandle>,
    pub(super) conformance_member_map: FlatFnvMap<u32, (ItemHandle, usize)>,
    pub(super) enclosing_parameter_map: FlatFnvMap<usize, arena::HandleSpan<TypeParameter>>,
    pub(super) domain_bindings: Vec<(u32, ItemHandle)>,
    pub(super) const_item_handles: Vec<ItemHandle>,
    pub(super) callable_signature_bindings: Vec<(u32, StateSignatureHandle)>,
    pub(super) prefix_root_data_items: Vec<(u32, ItemHandle)>,
    pub(super) default_data_items: Vec<(u32, ItemHandle)>,
    pub(super) prefix_root_machine_sources: Vec<(u32, MachineSource)>,
    pub(super) default_machine_sources: Vec<(u32, MachineSource)>,
    pub(super) prefix_root_boundary_items: Vec<(u32, ItemHandle)>,
    pub(super) default_boundary_items: Vec<(u32, ItemHandle)>,
    pub(super) prefix_root_nested_in_conformance: Vec<ItemHandle>,
    pub(super) default_nested_in_conformance: Vec<ItemHandle>,
    pub(super) atomic_records: Vec<(u32, String, AtomicCellType)>,
    pub(super) builtin_atomic_generic_symbols: Vec<u32>,
    pub(super) builtin_unsigned_width_symbols: Vec<u32>,
    pub(super) builtin_signed_width_symbols: Vec<u32>,
    pub(super) indexed_records: Vec<FamilyRecord>,
    pub(super) indexed_names: Vec<String>,
    pub(super) skipped_data_symbols: Vec<u32>,
    pub(super) resident_generic_candidates: Vec<(ScalarType, TypeReferenceHandle)>,
    pub(super) resident_data_field_candidates: Vec<(ScalarType, TypeReferenceHandle)>,
    pub(super) resident_mutable_candidates: Vec<(ScalarType, TypeReferenceHandle)>,
    pub(super) prefix_math_def_count: usize,
    pub(super) prefix_non_scalar_math_defs: Vec<u32>,
    pub(super) prefix_array_extent_symbols: Vec<SymbolId>,
    pub(super) prefix_auto_cleanup_symbols: Vec<u32>,
    pub(super) prefix_public_operator_sources: Vec<MachineSource>,
    pub(super) prefix_private_operator_sources: Vec<(SourceId, MachineSource)>,
    pub(super) prelude_source_ids: Vec<SourceId>,
}

impl BuildPreludeDeclarations {
    /// Pre-indexes an immutable Build prelude prefix for Stage 05 reuse.
    /// Returns `None` if any upstream table is invalid or any Pass 1b/2 check
    /// refuses so the caller fails closed to the full path.
    pub fn prepare(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
    ) -> Option<Self> {
        if !resolved.is_ok() || !typed.is_ok() {
            return None;
        }
        let empty_prepared = PreparedSideTable::default();
        let defaults = trait_defaults(syntax, dense_index, resolved, typed);
        let mut context =
            SideTableContext::new(syntax, dense_index, resolved, typed, &empty_prepared);
        context.defaults = &defaults;

        let prefix_root_handles = syntax.root_item_handles().to_vec();
        let prefix_item_count = syntax.items.item_count();
        let prefix_type_ref_count = dense_index.type_references.len();
        let prefix_expression_count = dense_index.expressions.len();
        let prefix_intrinsics = resolved.intrinsics.clone();

        let mut local_alias_items = Vec::new();
        let mut domain_root_items = Vec::new();
        let mut trait_root_items = Vec::new();
        for &item_handle in &prefix_root_handles {
            match syntax.items.item(item_handle) {
                Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                    let target = if alias.expansion.is_valid() {
                        alias.expansion
                    } else {
                        alias.authored_expansion
                    };
                    if target.is_valid() {
                        local_alias_items.push(item_handle);
                    }
                }
                Item::Domain(_) => domain_root_items.push(item_handle),
                Item::Trait(_) => trait_root_items.push(item_handle),
                _ => {}
            }
        }

        let mut prefix_root_data_items = Vec::new();
        let mut prefix_root_machine_sources = Vec::new();
        let mut prefix_root_boundary_items = Vec::new();
        let mut prefix_root_nested_in_conformance = Vec::new();
        for &item_handle in &prefix_root_handles {
            index_item_tree(
                &mut context,
                item_handle,
                None,
                false,
                &mut prefix_root_data_items,
                &mut prefix_root_machine_sources,
                &mut prefix_root_boundary_items,
                &mut prefix_root_nested_in_conformance,
            );
        }

        let mut default_data_items = Vec::new();
        let mut default_machine_sources = Vec::new();
        let mut default_boundary_items = Vec::new();
        let mut default_nested_in_conformance = Vec::new();
        for default in &defaults {
            if let Some(source) = context.machine_source_for_symbol(default.symbol) {
                default_machine_sources.push((default.symbol, source));
                for nested in default.machine.nested_machines.handles() {
                    index_item_tree(
                        &mut context,
                        nested,
                        Some(default.machine.type_parameters),
                        true,
                        &mut default_data_items,
                        &mut default_machine_sources,
                        &mut default_boundary_items,
                        &mut default_nested_in_conformance,
                    );
                }
            }
        }

        // Pass 1b: builtin atomic shorthand records + intrinsic symbols + value-indexed data.
        let mut atomic_records = Vec::new();
        for (_, type_ref) in dense_index.type_references.handles() {
            if let Some((symbol_id, name, cell)) =
                preregister_builtin_atomic_in_type_ref(&mut context, type_ref)
            {
                atomic_records.push((symbol_id, name, cell));
            }
        }
        for &(owner, kind) in &resolved.intrinsics {
            match kind {
                IntrinsicDeclaration::Atomic => {
                    context.register_builtin_atomic_generic_symbol(owner.raw());
                }
                IntrinsicDeclaration::Unsigned => {
                    context.register_builtin_unsigned_width_symbol(owner.raw());
                }
                IntrinsicDeclaration::Signed => {
                    context.register_builtin_signed_width_symbol(owner.raw());
                }
                _ => {}
            }
        }

        let bootstrap_machine = MachineId::new(1)?;
        let mut all_data_items =
            Vec::with_capacity(prefix_root_data_items.len() + default_data_items.len());
        all_data_items.extend_from_slice(&prefix_root_data_items);
        all_data_items.extend_from_slice(&default_data_items);
        for &(symbol, handle) in &all_data_items {
            if let Item::Data(data) = syntax.items.item(handle) {
                super::indexed::declare(&mut context, bootstrap_machine, symbol, data).ok()?;
            }
        }

        // Pass 2: proof-only recursive inductive data fixed point + quotient formation checks.
        let mut skipped_data_symbols: Vec<u32> = Vec::new();
        for &(symbol_id, item_handle) in &all_data_items {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            let recursive_result =
                positivity_check_prelude(&context, bootstrap_machine, symbol_id, definition)
                    .ok()?;
            if !definition.type_parameters.is_empty() {
                continue;
            }
            let has_universe_witness_field = syntax
                .items
                .data_members(definition.members)
                .iter()
                .any(|member| {
                    let syntax_trees::item::DataMember::Field(field) = member else {
                        return false;
                    };
                    context
                        .type_reference_type(field.type_reference)
                        .and_then(|ty| context.typed.type_pool.row(ty))
                        .is_some_and(|row| {
                            row.kind == typed_trees::side_table::TypeKind::GenericInstance
                                && matches!(
                                    context.resolved.intrinsic(row.data_first),
                                    Some(IntrinsicDeclaration::TypeWitness)
                                )
                        })
                });
            if recursive_result
                || is_directly_recursive_proof_data(&context, symbol_id, definition)
                || has_universe_witness_field
            {
                skipped_data_symbols.push(symbol_id);
            }
        }
        loop {
            let before = skipped_data_symbols.len();
            for &(symbol_id, item_handle) in &all_data_items {
                if skipped_data_symbols.contains(&symbol_id) {
                    continue;
                }
                let Item::Data(definition) = syntax.items.item(item_handle) else {
                    continue;
                };
                if !definition.type_parameters.is_empty() {
                    continue;
                }
                if data_references_any_symbol(&context, definition, &skipped_data_symbols) {
                    skipped_data_symbols.push(symbol_id);
                }
            }
            if skipped_data_symbols.len() == before {
                break;
            }
        }
        for &(symbol_id, item_handle) in &all_data_items {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            if let Some(quotient) = &definition.quotient {
                super::structural_laws::quotient_contracts::formation(
                    &context,
                    bootstrap_machine,
                    symbol_id,
                    definition,
                    quotient,
                    &skipped_data_symbols,
                )
                .ok()?;
            }
        }

        let (
            resident_generic_candidates,
            resident_data_field_candidates,
            resident_mutable_candidates,
        ) = context.collect_resident_generic_scalar_candidates(0, 0, 0);

        // Pre-sort `local_alias_items` by `(source_id, name)` so `from_prelude_snapshot`
        // builds `local_aliases` already sorted without re-sorting on every activation.
        local_alias_items.sort_by_key(|&handle| match syntax.items.item(handle) {
            Item::TypeAlias(alias) => (
                alias.name.source_span().source_id.0,
                alias.name.as_str(syntax),
            ),
            _ => (0, ""),
        });

        // Pre-index all prelude boundary traits and their installed Build protocol /
        // BuildRequestOperations descriptors once so Pass 3c never linearly scans
        // `resolved.call_routes` or `resolved.build_prelude_members` per dep build.
        let mut prelude_boundary_traits = Vec::new();
        for &item_handle in &trait_root_items {
            let Item::Trait(trait_def) = syntax.items.item(item_handle) else {
                continue;
            };
            if !trait_def.is_boundary {
                continue;
            }
            let trait_name = trait_def.name.as_str(syntax);
            let owner_symbol = resolved.item_symbol(dense_index, item_handle);
            let source_id = trait_def.name.source_span().source_id;
            let trait_params = syntax.items.type_parameters(trait_def.type_parameters);
            let is_generic_trait = !trait_params.is_empty();
            let sig_handles = syntax.items.state_signatures(trait_def.machines);
            let has_overloads = sig_handles.len() > 1 && {
                let mut names: Vec<&str> = sig_handles
                    .iter()
                    .map(|&handle| syntax.items.state_signature(handle).name.as_str(syntax))
                    .collect();
                names.sort_unstable();
                names.windows(2).any(|pair| pair[0] == pair[1])
            };
            let mut methods = Vec::with_capacity(sig_handles.len());
            for &sig_handle in sig_handles {
                let state_sig = syntax.items.state_signature(sig_handle);
                let is_generic_method = !state_sig.type_parameters.is_empty();
                let mentions_trait_type_params = is_generic_trait
                    && super::declarations::state_signature_mentions_type_params_prelude(
                        syntax,
                        state_sig,
                        trait_params,
                    );
                let method_name = state_sig.name.as_str(syntax);
                let member_symbol = resolved.boundary_member(sig_handle);
                let installed_selection = trait_name
                    == language_core::build_protocol::SELECTION_PROTOCOL
                    && resolved
                        .build_prelude_members
                        .iter()
                        .any(|&(signature, _)| signature == sig_handle);
                let is_build_prelude_member = resolved
                    .build_prelude_members
                    .iter()
                    .any(|&(signature, _)| signature == sig_handle);
                let installed_protocol = if is_build_prelude_member {
                    terminal_check_tables::program::BuildProtocolOperation::installed(
                        trait_name,
                        method_name,
                    )
                } else {
                    None
                };
                let installed_request = if trait_name == "BuildRequestOperations"
                    && let Some(&(_, symbol)) = resolved
                        .build_prelude_members
                        .iter()
                        .find(|(signature, _)| *signature == sig_handle)
                {
                    let operation = super::build_ops::request_operation(method_name)?;
                    Some((symbol, operation))
                } else {
                    None
                };
                methods.push(PreludeBoundaryTraitMethod {
                    sig_handle,
                    member_symbol,
                    is_generic_method,
                    mentions_trait_type_params,
                    installed_selection,
                    installed_protocol,
                    installed_request,
                });
            }
            prelude_boundary_traits.push(PreludeBoundaryTrait {
                handle: item_handle,
                owner_symbol,
                source_id,
                has_overloads,
                is_generic_trait,
                methods,
            });
        }

        // Pre-index reachability prelude facts (auto-cleanup symbols, monomorphic
        // operator machines, and distinct prelude SourceIds).
        let mut prefix_auto_cleanup_symbols = Vec::new();
        for &item_handle in &prefix_root_handles {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            let Some(policy) = definition.access_policy.as_deref() else {
                continue;
            };
            let Some(plan) = super::access::policy_plan(&context, policy) else {
                continue;
            };
            let Some(cleanup) = plan.auto_cleanup else {
                continue;
            };
            if let Some((sym, _)) = super::access::callable_symbol(&context, cleanup) {
                prefix_auto_cleanup_symbols.push(sym.raw());
            }
        }
        let mut prefix_public_operator_sources = Vec::new();
        let mut prefix_private_operator_sources = Vec::new();
        let mut prelude_source_ids: Vec<SourceId> = Vec::new();
        for &(_, candidate) in prefix_root_machine_sources
            .iter()
            .chain(default_machine_sources.iter())
        {
            if let Some(decl) = context.machine_decl(candidate) {
                prelude_source_ids.push(decl.name.source_span().source_id);
                if decl.type_parameters.is_empty() && decl.spelling.is_some() {
                    if decl.is_public {
                        prefix_public_operator_sources.push(candidate);
                    } else {
                        prefix_private_operator_sources
                            .push((decl.name.source_span().source_id, candidate));
                    }
                }
            }
        }
        for &item_handle in &prefix_root_handles {
            let sid = match syntax.items.item(item_handle) {
                Item::Data(d) => Some(d.name.source_span().source_id),
                Item::Trait(t) => Some(t.name.source_span().source_id),
                Item::Machine(m) => Some(m.name.source_span().source_id),
                Item::Domain(d) => Some(d.name.source_span().source_id),
                _ => None,
            };
            if let Some(sid) = sid {
                prelude_source_ids.push(sid);
            }
        }
        prelude_source_ids.sort_unstable_by_key(|sid| sid.0);
        prelude_source_ids.dedup();

        let domain_bindings = context
            .domain_items
            .iter()
            .map(|&(symbol_id, _, handle)| (symbol_id, handle))
            .collect();
        let mut const_item_handles = Vec::new();
        for &item_handle in &prefix_root_handles {
            collect_const_items_in_tree(syntax, item_handle, &mut const_item_handles);
        }
        let callable_signature_bindings = context.export_callable_signature_bindings();
        let member_parameters = context.member_parameters.to_vec();
        let builtin_atomic_generic_symbols = context.export_builtin_atomic_generic_symbols();
        let builtin_unsigned_width_symbols = context.export_builtin_unsigned_width_symbols();
        let builtin_signed_width_symbols = context.export_builtin_signed_width_symbols();
        let indexed_records = context.indexed.records.clone();
        let indexed_names = context.indexed.names.clone();
        let prefix_math_def_count = resolved.mathematical_definitions.len();
        let prefix_non_scalar_math_defs = collect_prelude_non_scalar_math_defs(&context);
        let prefix_array_extent_symbols = collect_prelude_array_extent_machine_symbols(&context);
        let symbol_item_map = context.take_symbol_item_map();
        let conformance_member_map = context.take_conformance_member_map();
        let enclosing_parameter_map = context.take_enclosing_parameter_map();

        drop(context);

        Some(Self {
            prefix_root_handles,
            prefix_item_count,
            prefix_type_ref_count,
            prefix_expression_count,
            prefix_intrinsics,
            defaults,
            member_parameters,
            local_alias_items,
            domain_root_items,
            prelude_boundary_traits,
            symbol_item_map,
            conformance_member_map,
            enclosing_parameter_map,
            domain_bindings,
            const_item_handles,
            callable_signature_bindings,
            prefix_root_data_items,
            default_data_items,
            prefix_root_machine_sources,
            default_machine_sources,
            prefix_root_boundary_items,
            default_boundary_items,
            prefix_root_nested_in_conformance,
            default_nested_in_conformance,
            atomic_records,
            builtin_atomic_generic_symbols,
            builtin_unsigned_width_symbols,
            builtin_signed_width_symbols,
            indexed_records,
            indexed_names,
            skipped_data_symbols,
            resident_generic_candidates,
            resident_data_field_candidates,
            resident_mutable_candidates,
            prefix_math_def_count,
            prefix_non_scalar_math_defs,
            prefix_array_extent_symbols,
            prefix_auto_cleanup_symbols,
            prefix_public_operator_sources,
            prefix_private_operator_sources,
            prelude_source_ids,
        })
    }

    pub(super) fn prefix_root_count(&self) -> usize {
        self.prefix_root_handles.len()
    }

    pub(super) fn prefix_type_ref_count(&self) -> usize {
        self.prefix_type_ref_count
    }

    pub(super) fn prefix_expression_count(&self) -> usize {
        self.prefix_expression_count
    }

    pub(super) fn prefix_intrinsics_len(&self) -> usize {
        self.prefix_intrinsics.len()
    }

    /// Fail-closed verification that `syntax`, `dense_index`, and `resolved`
    /// extend this prelude prefix strictly by appending `Item::Use` or plain
    /// `Item::Machine` items (without modifying any prelude root, intrinsic, or
    /// arena prefix, and without appending declarations that could alter Pass 1b
    /// or Pass 2).
    pub(super) fn matches_appended_prefix(
        &self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
    ) -> bool {
        let root_handles = syntax.root_item_handles();
        let prefix_len = self.prefix_root_handles.len();
        if root_handles.len() < prefix_len
            || root_handles[..prefix_len] != self.prefix_root_handles[..]
            || syntax.items.item_count() < self.prefix_item_count
            || dense_index.type_references.len() < self.prefix_type_ref_count
            || dense_index.expressions.len() < self.prefix_expression_count
            || resolved.intrinsics.len() < self.prefix_intrinsics.len()
            || resolved.intrinsics[..self.prefix_intrinsics.len()] != self.prefix_intrinsics[..]
        {
            return false;
        }
        // Every appended root item must be `Item::Use` or `Item::Machine` with no
        // nested data/trait/conformance/domain/const/alias items.
        for &handle in &root_handles[prefix_len..] {
            match syntax.items.item(handle) {
                Item::Use(_) => {}
                Item::Machine(machine) => {
                    if !machine_tree_only_machines(syntax, machine) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

fn collect_const_items_in_tree(
    syntax: &SyntaxTrees,
    item_handle: ItemHandle,
    out: &mut Vec<ItemHandle>,
) {
    match syntax.items.item(item_handle) {
        Item::Const(_) => out.push(item_handle),
        Item::Machine(machine) => {
            for nested in machine.nested_machines.handles() {
                collect_const_items_in_tree(syntax, nested, out);
            }
        }
        Item::Conformance(conformance) => {
            for member in syntax.items.conformance_members(conformance.members) {
                let machine = match member {
                    syntax_trees::item::ConformanceMember::Machine(m)
                    | syntax_trees::item::ConformanceMember::TraitDefault { machine: m, .. }
                    | syntax_trees::item::ConformanceMember::Synthesized(m) => Some(m),
                    syntax_trees::item::ConformanceMember::Selection { .. } => None,
                };
                if let Some(machine) = machine {
                    for nested in machine.nested_machines.handles() {
                        collect_const_items_in_tree(syntax, nested, out);
                    }
                }
            }
        }
        Item::Trait(trait_def) => {
            for &sig_handle in syntax.items.state_signatures(trait_def.machines) {
                if let Some(body) = syntax.items.state_signature(sig_handle).default_body {
                    for nested in body.nested_machines.handles() {
                        collect_const_items_in_tree(syntax, nested, out);
                    }
                }
            }
        }
        _ => {}
    }
}

fn machine_tree_only_machines(syntax: &SyntaxTrees, machine: &syntax_trees::item::Machine) -> bool {
    for nested_handle in machine.nested_machines.handles() {
        let Item::Machine(nested) = syntax.items.item(nested_handle) else {
            return false;
        };
        if !machine_tree_only_machines(syntax, nested) {
            return false;
        }
    }
    true
}

/// Checks whether an appended `TypeReferenceHandle` range contributes any
/// `TypeReferenceNode::Named` builtin atomic shorthands and registers them.
pub(super) fn preregister_appended_builtin_atomics(
    context: &mut SideTableContext<'_>,
    snapshot: &BuildPreludeDeclarations,
) {
    for (symbol_id, name, cell) in &snapshot.atomic_records {
        context.register_preindexed_builtin_atomic_record(*symbol_id, name, *cell);
    }
    for &symbol_id in &snapshot.builtin_atomic_generic_symbols {
        context.register_builtin_atomic_generic_symbol(symbol_id);
    }
    for &symbol_id in &snapshot.builtin_unsigned_width_symbols {
        context.register_builtin_unsigned_width_symbol(symbol_id);
    }
    for &symbol_id in &snapshot.builtin_signed_width_symbols {
        context.register_builtin_signed_width_symbol(symbol_id);
    }
    let dense = &context.dense_index.type_references;
    for index in snapshot.prefix_type_ref_count()..dense.len() {
        if let Some(type_ref) = dense.handle_at(index) {
            let _ = preregister_builtin_atomic_in_type_ref(context, type_ref);
        }
    }
    for &(owner, kind) in &context.resolved.intrinsics[snapshot.prefix_intrinsics_len()..] {
        match kind {
            IntrinsicDeclaration::Atomic => {
                context.register_builtin_atomic_generic_symbol(owner.raw());
            }
            IntrinsicDeclaration::Unsigned => {
                context.register_builtin_unsigned_width_symbol(owner.raw());
            }
            IntrinsicDeclaration::Signed => {
                context.register_builtin_signed_width_symbol(owner.raw());
            }
            _ => {}
        }
    }
}

pub(super) fn collect_appended_resident_candidates(
    context: &SideTableContext<'_>,
    snapshot: &BuildPreludeDeclarations,
    machine_id: MachineId,
) -> Vec<(ScalarType, TypeReferenceHandle)> {
    let _ = machine_id;
    let (appended_generic, appended_data, appended_mutable) = context
        .collect_resident_generic_scalar_candidates(
            snapshot.prefix_type_ref_count(),
            snapshot.prefix_root_count(),
            snapshot.prefix_expression_count(),
        );
    let mut candidates = Vec::with_capacity(
        snapshot.resident_generic_candidates.len()
            + appended_generic.len()
            + snapshot.resident_data_field_candidates.len()
            + appended_data.len()
            + snapshot.resident_mutable_candidates.len()
            + appended_mutable.len(),
    );
    candidates.extend_from_slice(&snapshot.resident_generic_candidates);
    candidates.extend(appended_generic);
    candidates.extend_from_slice(&snapshot.resident_data_field_candidates);
    candidates.extend(appended_data);
    candidates.extend_from_slice(&snapshot.resident_mutable_candidates);
    candidates.extend(appended_mutable);
    candidates
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::HandleSpan;
    use source_text::{SourceId, SourceSpan, Span};
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{DataDefinition, DataProperties, Machine};
    use typed_trees::side_table::TypedSideTableCounts;

    fn test_ident(name: &str, source_id: SourceId, offset: usize) -> Identifier {
        Identifier::new(
            name,
            SourceSpan::new(source_id, Span::new(offset, offset + name.len())),
        )
    }

    #[test]
    fn prelude_declarations_matches_appended_machine_and_fails_closed_on_mutations() {
        let mut prelude_syntax = SyntaxTrees::new(SourceId(1));
        let helper = Machine {
            name: test_ident("prelude_helper", SourceId(1), 0),
            ..Machine::default()
        };
        prelude_syntax.push_root_item(Item::Machine(helper));
        let prelude_dense = DenseSyntaxIndex::from_trees(&prelude_syntax);
        let prelude_resolved = ResolvedSideTable::default();
        let prelude_typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: prelude_dense.items.len(),
            expression_count: prelude_dense.expressions.len(),
            statement_count: prelude_dense.statements.len(),
            type_reference_count: prelude_dense.type_references.len(),
            symbol_count: 1,
        });

        let snapshot = BuildPreludeDeclarations::prepare(
            &prelude_syntax,
            &prelude_dense,
            &prelude_resolved,
            &prelude_typed,
        )
        .expect("clean prelude must build declaration snapshot");

        // Positive: appending a plain user machine matches the prefix.
        let mut appended_syntax = prelude_syntax.clone();
        appended_syntax.push_root_item(Item::Machine(Machine {
            name: test_ident("build", SourceId(2), 0),
            ..Machine::default()
        }));
        let appended_dense = DenseSyntaxIndex::from_trees(&appended_syntax);
        assert!(snapshot.matches_appended_prefix(
            &appended_syntax,
            &appended_dense,
            &prelude_resolved,
        ));

        // Negative 1: appending a `data` declaration must fail closed.
        let mut with_data_syntax = prelude_syntax.clone();
        with_data_syntax.push_root_item(Item::Data(DataDefinition {
            name: test_ident("ExtraData", SourceId(2), 0),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
                erased: false,
            },
            quotient: None,
            access_policy: None,
            requires_facts: HandleSpan::empty(),
            members: HandleSpan::empty(),
        }));
        let with_data_dense = DenseSyntaxIndex::from_trees(&with_data_syntax);
        assert!(!snapshot.matches_appended_prefix(
            &with_data_syntax,
            &with_data_dense,
            &prelude_resolved,
        ));

        // Negative 2: mutating the root prefix handle order must fail closed.
        let mut mutated_root = appended_syntax.clone();
        mutated_root.roots.items.swap(0, 1);
        assert!(!snapshot.matches_appended_prefix(
            &mutated_root,
            &appended_dense,
            &prelude_resolved,
        ));

        // Negative 3: shortening or mutating `resolved.intrinsics` prefix must fail closed.
        let mut resolved_with_intrinsic = ResolvedSideTable::default();
        resolved_with_intrinsic
            .intrinsics
            .push((SymbolId::new(1).expect("sym"), IntrinsicDeclaration::Atomic));
        let snapshot_with_intrinsic = BuildPreludeDeclarations::prepare(
            &prelude_syntax,
            &prelude_dense,
            &resolved_with_intrinsic,
            &prelude_typed,
        )
        .expect("prelude with intrinsic must snapshot");
        assert!(!snapshot_with_intrinsic.matches_appended_prefix(
            &appended_syntax,
            &appended_dense,
            &prelude_resolved,
        ));
    }
}

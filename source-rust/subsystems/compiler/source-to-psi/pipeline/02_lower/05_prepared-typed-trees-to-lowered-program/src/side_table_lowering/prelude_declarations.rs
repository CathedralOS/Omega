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

use prepared_source::side_table::PreparedSideTable;
use semantic_vocabulary::{AtomicCellType, MachineId, ScalarType};
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle, StateSignatureHandle, TypeParameter};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::TypedSideTable;

use super::context::{MachineSource, SideTableContext, TraitDefault, trait_defaults};
use super::declarations::{
    collect_prelude_array_extent_machine_symbols, collect_prelude_non_scalar_math_defs,
    data_references_any_symbol, index_item_tree, is_directly_recursive_proof_data,
    positivity_check_prelude, preregister_builtin_atomic_in_type_ref,
};
use crate::read::families::FamilyRecord;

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
    pub(super) trait_root_items: Vec<ItemHandle>,
    pub(super) symbol_item_bindings: Vec<(u32, ItemHandle)>,
    pub(super) conformance_member_bindings: Vec<(u32, ItemHandle, usize)>,
    pub(super) enclosing_parameter_bindings: Vec<(usize, arena::HandleSpan<TypeParameter>)>,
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

        let symbol_item_bindings = context.export_symbol_item_bindings();
        let conformance_member_bindings = context.export_conformance_member_bindings();
        let enclosing_parameter_bindings = context.export_enclosing_parameter_bindings();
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
        let member_parameters = context.member_parameters.clone();
        let builtin_atomic_generic_symbols = context.export_builtin_atomic_generic_symbols();
        let builtin_unsigned_width_symbols = context.export_builtin_unsigned_width_symbols();
        let builtin_signed_width_symbols = context.export_builtin_signed_width_symbols();
        let indexed_records = context.indexed.records.clone();
        let indexed_names = context.indexed.names.clone();
        let prefix_math_def_count = resolved.mathematical_definitions.len();
        let prefix_non_scalar_math_defs = collect_prelude_non_scalar_math_defs(&context);
        let prefix_array_extent_symbols = collect_prelude_array_extent_machine_symbols(&context);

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
            trait_root_items,
            symbol_item_bindings,
            conformance_member_bindings,
            enclosing_parameter_bindings,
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

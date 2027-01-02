// Stage 05 declaration and signature lowering from frozen `SyntaxTrees` and
// Stage 02-04 additive side-tables.
//
// `lower_declarations_and_signatures` drives five ordered passes:
// - Pass 1 / 1b: index all root, nested, conformance, and trait-default items
//   by Stage 02 `SymbolId`, preregister compiler-builtin atomic cells
//   (`AtomicBool`, `AtomicI8`..`AtomicU128`), and declare value-indexed
//   mathematical families (`indexed::declare`).
// - Pass 2: compute the fixed point of proof-only recursive inductive data
//   (such as `Nat` and records depending on it) so they are excluded from
//   runtime `RecordType` layout lowering.
// - Pass 3 / 3b / 3c: topologically lower primary monomorphic `data` records
//   and their `requires` (leaving unused imported data lazy unless it owns a
//   cleanup), compute transitive reachability (`reachability`), and register
//   monomorphic bodyless/boundary machines and `boundary trait` methods into
//   `context.boundaries`.
// - Pass 4 + specialization fixed point: plan `MachineId`s and `Signature`s for
//   every state of every reachable Stage 04 specialization (placing the
//   selected entry at `MachineId(1)`), then iterate generic boundary-method
//   specialization and provider-conformance planning to a fixed point before
//   lowering generic boundary machines and `CallingPolicy` members.
// - Pass 5: wire `dropped by <cleanup>` selections onto their lowered
//   `RecordType`s once all signatures exist, enforcing the single-owned-arg /
//   `Unit`-return cleanup contract.

// Scope boundary: this module declares structural records, boundaries, machine
// plans, and checked signatures, but lowers no executable bodies. Body lowering
// runs afterward in `bodies` against the frozen `IdTable<MachineId, Signature>`
// returned here.

use arena::IdTable;
use prepared_source::side_table::SpecId;
use semantic_vocabulary::{AtomicCellType, MachineId};
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::{ConformanceMember, Item, ItemHandle, Machine, State};
use terminal_check_tables::Checked;
use terminal_check_tables::program::BuildRequestOperation;
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, LoweredRecordMetadata, MachineSource, SideTableContext};
use super::contracts::{
    lower_data_requires, lower_machine_contracts, lower_machine_contracts_read_only,
};
use crate::Unserved;
use crate::body::{
    Borrowed, BorrowedReferent, Ceiling, CrashCeiling, OperationalCeilings, RecordType, Regions,
    Signature, StorageShape, Termination,
};

mod boundary_methods;
mod boundary_specializations;
mod callback_dependencies;
mod data_and_indexing;
#[cfg(test)]
#[path = "tests.rs"]
mod decl_tests;
mod positivity;
mod providers_and_policies;
mod reachability;
mod signatures;

pub(super) use self::boundary_methods::{
    BoundaryTraitMethodOptions, BoundaryTraitMethodOwner, register_boundary_trait_method,
    written_lifetimes,
};
pub(super) use self::data_and_indexing::{
    NominalSource, NominalSourceOwner, needs_static_arguments, qualify_cleanup_owners,
};
pub(super) use self::reachability::{collect_machine_refs_in_expr, operator_supplier};
pub(super) use self::signatures::{
    is_directly_recursive_proof_data, register_specialized_boundary_machine,
};
pub(crate) use self::signatures::{
    policy_for_type_reference_qualified, substitute_generic_param_in_scope,
    substitute_generic_param_type,
};

use self::boundary_methods::*;
use self::boundary_specializations::*;
pub(super) use self::boundary_specializations::{
    resolve_callback_bound_signature, resolve_callback_bound_signature_handle,
};
pub(super) use self::callback_dependencies::CallbackDependencies;
use self::data_and_indexing::*;
pub(super) use self::data_and_indexing::{index_item_tree, lower_monomorphic_data_topological};
pub(super) use self::positivity::check as positivity_check_prelude;

// Runtime reachability already records body references. Contracts also demand
// proof declarations, without making their callees executable.
fn mathematical_roots(
    context: &SideTableContext<'_>,
    machines: &[(u32, MachineSource)],
    reachable: Option<&ReachableProgramInfo>,
) -> Box<[bool]> {
    use syntax_trees::item::ProofFact;
    let items = &context.syntax.items;
    let mut references = Vec::new();
    for &(symbol, source) in machines {
        if reachable.is_some_and(|info| {
            !info.sources.contains_key(source) && !info.symbols.contains_key(symbol)
        }) {
            continue;
        }
        let Some(machine) = context.machine_decl(source) else {
            continue;
        };
        let states = (0..).map_while(|index| context.machine_state(source, index));
        for contracts in
            std::iter::once(machine.contracts).chain(states.map(|state| state.contracts))
        {
            for contract in items.capability_contracts(contracts) {
                for fact in items.proof_facts(contract.facts) {
                    let expression = match fact {
                        ProofFact::Expression(term) => *term,
                        ProofFact::Membership(membership) => membership.value,
                    };
                    collect_machine_refs_in_expr(context, expression, &mut references);
                }
            }
        }
    }
    references.sort_unstable();
    context
        .resolved
        .mathematical_definitions
        .iter()
        .map(|(symbol, _)| {
            reachable.is_some_and(|info| info.symbols.contains_key(symbol.raw()))
                || references.binary_search(&symbol.raw()).is_ok()
        })
        .collect()
}

pub(super) fn collect_prelude_non_scalar_math_defs(context: &SideTableContext<'_>) -> Vec<u32> {
    let mut out = Vec::new();
    for &(known, def_handle) in &context.resolved.mathematical_definitions {
        if math_def_is_non_scalar_predicate(context, def_handle) {
            out.push(known.raw());
        }
    }
    out
}

pub(super) fn collect_prelude_array_extent_machine_symbols(
    context: &SideTableContext<'_>,
) -> Vec<SymbolId> {
    reachability::collect_array_extent_machine_symbols_in_root_items(context)
}

pub(in super::super) fn is_standalone_mathematical_assumption(
    context: &SideTableContext<'_>,
    symbol_id: u32,
    machine_decl: &Machine,
) -> bool {
    if !machine_decl.boundary || !machine_decl.bodyless {
        return false;
    }
    let Some(sources) = context.sources else {
        return false;
    };
    let span = machine_decl.name.source_span();
    let Some(file) = sources.get(span.source_id) else {
        return false;
    };
    if file.origin.is_toolchain() {
        return false;
    }
    if context.resolved.intrinsic(symbol_id).is_some()
        || SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.core_observation(symbol))
            .is_some()
    {
        return false;
    }
    if !machine_decl.service_reaches.is_empty()
        || machine_decl.service_reach_is_installation_bound
        || !machine_decl.invokes.is_empty()
        || machine_decl.suspends
        || machine_decl.blocks
        || !machine_decl.terminates_guarantee
        || !machine_decl.declares_no_crash_route
        || machine_decl.admitted_same_stack_bytes != 0
        || !machine_decl.satisfies.is_empty()
        || machine_decl.attached_data.is_some()
        || machine_decl.spelling.is_some()
        || !machine_decl.lifetime_parameters.is_empty()
    {
        return false;
    }
    let states = context.syntax.items.state_handles(machine_decl.states);
    let first_state = states
        .first()
        .map(|&state_handle| context.syntax.items.state(state_handle));
    let has_result = first_state.is_some_and(|state| state.return_type.is_valid());
    if !has_result {
        return false;
    }
    if let Some(state) = first_state {
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let formal = context.syntax.items.state_parameter(param_handle);
            if formal.is_mutable || formal.is_const {
                return false;
            }
            if formal.type_reference.is_valid()
                && matches!(
                    context
                        .syntax
                        .type_references
                        .type_reference(formal.type_reference),
                    syntax_trees::types::TypeReferenceNode::Reference {
                        access: language_core::ReferenceAccess::Mutable
                            | language_core::ReferenceAccess::WriteOnly,
                        ..
                    }
                )
            {
                return false;
            }
        }
    }
    true
}

pub(super) fn state_signature_mentions_type_params_prelude(
    syntax: &syntax_trees::SyntaxTrees,
    state_signature: &syntax_trees::item::StateSignature,
    trait_parameters: &[syntax_trees::item::TypeParameter],
) -> bool {
    state_signature_mentions_type_params(syntax, state_signature, trait_parameters)
}
use self::providers_and_policies::*;
pub(super) use self::reachability::preregister_builtin_atomic_in_type_ref;
use self::reachability::*;
pub(super) use self::signatures::data_references_any_symbol;
use self::signatures::*;
pub(super) use self::signatures::{MachineSignatureRequest, lower_machine_signature};

fn checked_numeric_body(
    sources: &source_symbol_table::source_inputs::SourceMap,
    expected: language_core::float_operations::CheckedFloatMachine,
    requirement_source: source_text::SourceId,
    source: source_text::SourceId,
    name: &str,
    bodyless: bool,
) -> bool {
    // Build and Product can admit separate copies of the same Core revision.
    // A numeric boundary owns the body from its own declaration unit.
    source == requirement_source
        && !bodyless
        && name == expected.machine
        && sources
            .get(source)
            .is_some_and(|file| file.origin.is_toolchain())
        && sources.bundled_core_file(source) == Some(expected.file)
        && expected.file.core_revision_digest().is_some_and(|digest| {
            sources
                .toolchain_source_identity_digest(source)
                .is_ok_and(|actual| actual == *digest)
        })
}

pub(crate) enum TailPlanOutcome {
    None,
    Hit(std::sync::Arc<super::prelude_declarations::FrozenPreludeTail>),
    Pending(super::prelude_declarations::PendingTailPlanRecord),
}

#[derive(Clone, Copy)]
pub(crate) struct DeclarationLoweringOptions<'a> {
    pub(crate) entry_specialization: Option<SpecId>,
    pub(crate) extra_root_symbols: &'a [u32],
    pub(crate) provider_conformance_symbols: &'a [(u32, bool)],
    pub(crate) calling_policy_specs: &'a [super::SideTableCallingPolicySpec],
    pub(crate) closed_native_specializations: &'a [super::ClosedNativeSpecialization],
    pub(crate) seed_primary_file: bool,
    pub(crate) seed_core_runtime: bool,
    pub(crate) prelude_snapshot: Option<&'a super::prelude_declarations::BuildPreludeDeclarations>,
    pub(crate) allow_frozen_tail: bool,
}

impl Default for DeclarationLoweringOptions<'_> {
    fn default() -> Self {
        Self {
            entry_specialization: None,
            extra_root_symbols: &[],
            provider_conformance_symbols: &[],
            calling_policy_specs: &[],
            closed_native_specializations: &[],
            seed_primary_file: true,
            seed_core_runtime: false,
            prelude_snapshot: None,
            allow_frozen_tail: false,
        }
    }
}

/// Indexes all top-level, nested, and conformance items by their Stage 02 `SymbolId`,
/// lowers the primary record graph and cleanup owners, and builds the multi-state
/// machine specialization plan and `IdTable<MachineId, Signature>`.
pub(crate) fn lower_declarations_and_signatures(
    context: &mut SideTableContext<'_>,
    options: DeclarationLoweringOptions<'_>,
) -> Checked<(IdTable<MachineId, Signature>, TailPlanOutcome)> {
    let DeclarationLoweringOptions {
        entry_specialization,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        closed_native_specializations,
        seed_primary_file,
        seed_core_runtime,
        prelude_snapshot,
        allow_frozen_tail,
    } = options;
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");
    context.explicit_entry_spec = entry_specialization;

    // Pass 1: Index all root items (including nested machines, conformances, boundaries,
    // and domains) by Stage 02 SymbolId.
    let mut data_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut machine_sources: Vec<(u32, MachineSource)> = Vec::new();
    let mut boundary_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut nested_in_conformance: Vec<ItemHandle> = Vec::new();

    let root_items: Vec<ItemHandle> = context.syntax.roots.items.clone();
    let mut skipped_data_symbols: Vec<u32>;

    if let Some(snapshot) = prelude_snapshot {
        context.restore_prelude_pass1_bindings(snapshot);
        data_items
            .reserve(snapshot.prefix_root_data_items.len() + snapshot.default_data_items.len());
        data_items.extend_from_slice(&snapshot.prefix_root_data_items);
        machine_sources.reserve(
            snapshot.prefix_root_machine_sources.len()
                + snapshot.default_machine_sources.len()
                + (root_items.len() - snapshot.prefix_root_count()),
        );
        machine_sources.extend_from_slice(&snapshot.prefix_root_machine_sources);
        boundary_items.reserve(
            snapshot.prefix_root_boundary_items.len() + snapshot.default_boundary_items.len(),
        );
        boundary_items.extend_from_slice(&snapshot.prefix_root_boundary_items);
        nested_in_conformance.reserve(
            snapshot.prefix_root_nested_in_conformance.len()
                + snapshot.default_nested_in_conformance.len(),
        );
        nested_in_conformance.extend_from_slice(&snapshot.prefix_root_nested_in_conformance);

        for &item_handle in &root_items[snapshot.prefix_root_count()..] {
            context.bind_root_machine(item_handle);
            index_item_tree(
                context,
                item_handle,
                None,
                false,
                &mut data_items,
                &mut machine_sources,
                &mut boundary_items,
                &mut nested_in_conformance,
            );
        }
        for (eq_index, equation) in context.equations.iter().enumerate() {
            machine_sources.push((
                equation.symbol.raw(),
                MachineSource::MathematicalEquation { index: eq_index },
            ));
        }
        data_items.extend_from_slice(&snapshot.default_data_items);
        machine_sources.extend_from_slice(&snapshot.default_machine_sources);
        boundary_items.extend_from_slice(&snapshot.default_boundary_items);
        nested_in_conformance.extend_from_slice(&snapshot.default_nested_in_conformance);

        context.callback_dependencies = CallbackDependencies::collect(context);

        super::prelude_declarations::preregister_appended_builtin_atomics(context, snapshot);
        if !snapshot.indexed_records.is_empty() {
            context
                .indexed
                .records
                .extend(snapshot.indexed_records.iter().cloned());
            context
                .indexed
                .names
                .extend(snapshot.indexed_names.iter().cloned());
        }
        skipped_data_symbols = snapshot.skipped_data_symbols.to_vec();
    } else {
        for &item_handle in &root_items {
            context.bind_root_machine(item_handle);
            index_item_tree(
                context,
                item_handle,
                None,
                false,
                &mut data_items,
                &mut machine_sources,
                &mut boundary_items,
                &mut nested_in_conformance,
            );
        }

        for (eq_index, equation) in context.equations.iter().enumerate() {
            machine_sources.push((
                equation.symbol.raw(),
                MachineSource::MathematicalEquation { index: eq_index },
            ));
        }

        for default in context.defaults {
            if let Some(source) = context.machine_source_for_symbol(default.symbol) {
                machine_sources.push((default.symbol, source));
                for nested in default.machine.nested_machines.handles() {
                    index_item_tree(
                        context,
                        nested,
                        Some(default.machine.type_parameters),
                        true,
                        &mut data_items,
                        &mut machine_sources,
                        &mut boundary_items,
                        &mut nested_in_conformance,
                    );
                }
            }
        }

        context.callback_dependencies = CallbackDependencies::collect(context);

        // Pass 1b: Pre-register compiler-builtin shorthand atomic cell types (`AtomicBool`,
        // `AtomicI8`..`AtomicI64`, `AtomicU8`..`AtomicU128`) from all typed references so
        // every placement lowers with canonical `StorageShape::AtomicCell`.
        preregister_builtin_atomic_records(context);
        for &(symbol, handle) in &data_items {
            if let Item::Data(data) = context.syntax.items.item(handle) {
                super::indexed::declare(context, bootstrap_machine, symbol, data)?;
            }
        }

        // Pass 2: Identify proof-only data before selecting runtime roots.
        skipped_data_symbols = Vec::new();
        for &(symbol_id, item_handle) in &data_items {
            let Item::Data(definition) = context.syntax.items.item(item_handle) else {
                continue;
            };
            let recursive_result =
                positivity::check(context, bootstrap_machine, symbol_id, definition)?;
            if !definition.type_parameters.is_empty() {
                continue;
            }
            let field_is_proof_only = |field: &syntax_trees::item::DataField| -> bool {
                if field.mathematical_type.is_some() {
                    return true;
                }
                context
                    .type_reference_type(field.type_reference)
                    .and_then(|ty| context.typed.type_pool.row(ty))
                    .is_some_and(|row| {
                        row.kind == typed_trees::side_table::TypeKind::MathematicalSort
                            || (row.kind == typed_trees::side_table::TypeKind::GenericInstance
                                && matches!(
                                    context.resolved.intrinsic(row.data_first),
                                    Some(
                                        symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness
                                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Strict
                                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::UniverseLevel
                                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Identity
                                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofEmpty
                                    )
                                ))
                    })
            };
            let has_proof_only_field = context
                .syntax
                .items
                .data_members(definition.members)
                .iter()
                .any(|member| match member {
                    syntax_trees::item::DataMember::Field(field) => field_is_proof_only(field),
                    syntax_trees::item::DataMember::Variant(variant) => context
                        .syntax
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .any(field_is_proof_only),
                    syntax_trees::item::DataMember::Retired(_) => false,
                });
            if recursive_result
                || is_directly_recursive_proof_data(context, symbol_id, definition)
                || has_proof_only_field
            {
                skipped_data_symbols.push(symbol_id);
            }
        }
        // Fixed-point: any monomorphic data whose fields depend on a skipped proof-only
        // inductive type (e.g. `core/math/nat.omg`'s `data Division { quotient: Nat; ... }`)
        // is also proof-only and skipped from runtime Terminal Psi layout lowering.
        loop {
            let before = skipped_data_symbols.len();
            for &(symbol_id, item_handle) in &data_items {
                if skipped_data_symbols.contains(&symbol_id) {
                    continue;
                }
                let Item::Data(definition) = context.syntax.items.item(item_handle) else {
                    continue;
                };
                if !definition.type_parameters.is_empty() {
                    continue;
                }
                if data_references_any_symbol(context, definition, &skipped_data_symbols) {
                    skipped_data_symbols.push(symbol_id);
                }
            }
            if skipped_data_symbols.len() == before {
                break;
            }
        }
        for &(symbol_id, item_handle) in &data_items {
            let Item::Data(definition) = context.syntax.items.item(item_handle) else {
                continue;
            };
            if let Some(quotient) = &definition.quotient {
                super::structural_laws::quotient_contracts::formation(
                    context,
                    bootstrap_machine,
                    symbol_id,
                    definition,
                    quotient,
                    &skipped_data_symbols,
                )?;
            }
        }
    }
    let skipped_proof_data = !skipped_data_symbols.is_empty();
    let product_has_user_sources = context.sources.is_some_and(|sources| {
        sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::User
                && file.dependency_scope == source_provenance::DependencyScope::Product
        })
    });
    // A declaration product has explicit roots (or only generic provider conformances /
    // product declarations alongside a Build file) and no executable entry.
    // Do not promote a coincidental main or entry from its source capture, and never
    // fall back to seeding `build.omg` into a Product module.
    let declaration_roots = entry_specialization.is_none()
        && (seed_core_runtime
            || !extra_root_symbols.is_empty()
            || !provider_conformance_symbols.is_empty()
            || (context.publication == terminal_codec::TerminalPublication::Portable
                && product_has_user_sources
                && context
                    .resolved
                    .build_sources
                    .contains(&context.syntax.source_id)));
    let primary_source_id = entry_specialization
        .and_then(|spec| context.prepared.specs.get(spec.zero_based_index()))
        .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
        .and_then(|source| context.machine_decl(source))
        .map(|decl| decl.name.source_span().source_id)
        .or_else(|| {
            let is_excluded_build = |source_id| {
                declaration_roots && context.resolved.build_sources.contains(&source_id)
            };
            let syntax_source_id = context.syntax.source_id;
            let syntax_owns_root = !is_excluded_build(syntax_source_id)
                && root_items.iter().any(|&item_handle| {
                    match context.syntax.items.item(item_handle) {
                        Item::Machine(machine) => {
                            machine.name.source_span().source_id == syntax_source_id
                        }
                        Item::Data(data) => data.name.source_span().source_id == syntax_source_id,
                        _ => false,
                    }
                });
            let item_source = |item_handle| match context.syntax.items.item(item_handle) {
                Item::Machine(machine) => Some(machine.name.source_span().source_id),
                Item::Data(data) => Some(data.name.source_span().source_id),
                Item::Trait(trait_def) if declaration_roots => {
                    Some(trait_def.name.source_span().source_id)
                }
                Item::Conformance(conformance) if declaration_roots => {
                    Some(conformance.trait_name.source_span().source_id)
                }
                _ => None,
            };
            let is_user_product_source = |source_id| {
                context.sources.is_some_and(|sources| {
                    sources.get(source_id).is_some_and(|file| {
                        file.origin == source_admission::SourceOrigin::User
                            && file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                })
            };
            if syntax_owns_root {
                Some(syntax_source_id)
            } else {
                root_items
                    .iter()
                    .find_map(|&item_handle| {
                        let source_id = item_source(item_handle)?;
                        (!is_excluded_build(source_id) && is_user_product_source(source_id))
                            .then_some(source_id)
                    })
                    .or_else(|| {
                        root_items.iter().find_map(|&item_handle| {
                            let source_id = item_source(item_handle)?;
                            (!is_excluded_build(source_id)).then_some(source_id)
                        })
                    })
            }
        });
    let effective_entry = if !declaration_roots && context.prepared.specialization_count() > 0 {
        entry_specialization.or_else(|| {
            for spec_slot in 0..context.prepared.specialization_count() {
                let entry = context.prepared.specs[spec_slot];
                if let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
                    && let Some(decl) = context.machine_decl(source)
                    && matches!(decl.name.as_str(context.syntax), "main" | "entry")
                    && primary_source_id
                        .is_none_or(|primary| decl.name.source_span().source_id == primary)
                {
                    return Some(SpecId::from_zero_based(spec_slot));
                }
            }
            None
        })
    } else {
        None
    };
    let has_multiple_sources = root_items.iter().any(|&item_handle| {
        let sid = match context.syntax.items.item(item_handle) {
            Item::Machine(machine) => Some(machine.name.source_span().source_id),
            Item::Data(data) => Some(data.name.source_span().source_id),
            _ => None,
        };
        sid.is_some() && sid != primary_source_id
    });

    // Pre-register concrete scalar domains used in generic arguments or data fields
    // before Pass 3/4 so earlier machine signatures and later record/body bindings
    // share the exact same `ScalarApplication`.
    if let Some(snapshot) = prelude_snapshot {
        let candidates = super::prelude_declarations::collect_appended_resident_candidates(
            context,
            snapshot,
            bootstrap_machine,
        );
        for (scalar, argument_ref) in candidates {
            let _ = context.resident_qualification(bootstrap_machine, scalar, argument_ref, &[]);
        }
    } else {
        context.preregister_resident_generic_scalar_applications(bootstrap_machine);
    }

    // Pass 3: Declare primary layouts and their dependencies in field order.
    // For an executable, cleanup owners must exist before pass 5. Other
    // imports stay indexed until lower_type needs the record for a signature
    // or body, so unused prelude declarations never acquire a runtime layout.
    let mut visiting_data: Vec<u32> = Vec::new();
    let mut lowered_monomorphic_data: Vec<(u32, ItemHandle)> = Vec::new();
    for &(symbol_id, item_handle) in &data_items {
        if skipped_data_symbols.contains(&symbol_id) {
            continue;
        }
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let is_imported_data = Some(definition.name.source_span().source_id) != primary_source_id;
        if is_imported_data && (declaration_roots || definition.access_policy.is_none()) {
            continue;
        }
        if !reachability::collect_array_extent_machine_symbols_in_data(context, definition)
            .is_empty()
        {
            continue;
        }
        if let Err(error) = lower_monomorphic_data_topological(
            context,
            bootstrap_machine,
            symbol_id,
            item_handle,
            &data_items,
            &skipped_data_symbols,
            &mut visiting_data,
            &mut lowered_monomorphic_data,
        ) {
            if is_imported_data {
                visiting_data.clear();
                skipped_data_symbols.push(symbol_id);
                continue;
            }
            return Err(error);
        }
    }
    for &(symbol_id, item_handle) in &lowered_monomorphic_data {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(record_id) = context.record_for_symbol(symbol_id) else {
            continue;
        };
        let is_imported_data = has_multiple_sources
            && Some(definition.name.source_span().source_id) != primary_source_id;
        let data_requires =
            match lower_data_requires(context, bootstrap_machine, record_id, definition, &[]) {
                Ok(requires) => requires,
                Err(_) if is_imported_data => {
                    context.unbind_record(symbol_id);
                    skipped_data_symbols.push(symbol_id);
                    continue;
                }
                Err(error) => return Err(error),
            };
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.requires = std::sync::Arc::from(data_requires);
        }
    }

    index_selected_provider_methods(context, bootstrap_machine, provider_conformance_symbols)?;
    // A target may require an ordinary Core body for a numeric boundary.
    // Resolve both ends against bundled files before walking the call graph.
    let mut numeric_body_candidates: arena::FlatFnvMap<usize, Vec<(u32, MachineSource)>> =
        arena::FlatFnvMap::new();
    let has_numeric_boundaries = context.sources.is_some()
        && !context.resolved.core_float_operation_sources.is_empty()
        && boundary_items.iter().any(|&(_, handle)| {
            let Item::Machine(boundary) = context.syntax.items.item(handle) else {
                return false;
            };
            context
                .resolved
                .core_float_operation_sources
                .contains(&boundary.name.source_span().source_id)
                && language_core::float_operations::canonical_exact_entry(
                    boundary.name.as_str(context.syntax),
                )
                .is_some()
        });
    if has_numeric_boundaries {
        for &(implementation, source) in &machine_sources {
            let Some(machine) = context.machine_decl(source) else {
                continue;
            };
            let source_id = machine.name.source_span().source_id;
            if machine.bodyless
                || !context
                    .resolved
                    .core_float_operation_sources
                    .contains(&source_id)
            {
                continue;
            }
            if let Some(entries) = numeric_body_candidates.get_mut(source_id.0) {
                entries.push((implementation, source));
            } else {
                numeric_body_candidates.insert(source_id.0, vec![(implementation, source)]);
            }
        }
    }
    for &(requirement, handle) in &boundary_items {
        let Item::Machine(boundary) = context.syntax.items.item(handle) else {
            continue;
        };
        let requirement_source = boundary.name.source_span().source_id;
        if !context
            .resolved
            .core_float_operation_sources
            .contains(&requirement_source)
        {
            continue;
        }
        let Some(operation) = language_core::float_operations::canonical_exact_entry(
            boundary.name.as_str(context.syntax),
        ) else {
            continue;
        };
        let Some(candidates) = numeric_body_candidates.get(requirement_source.0) else {
            continue;
        };
        for target in context.target.numeric_support {
            let Some(language_core::float_operations::NumericOperationSupport::CheckedMachine(
                expected,
            )) = target.support_for_operation(operation.id)
            else {
                continue;
            };
            for &(implementation, source) in candidates {
                let Some(machine) = context.machine_decl(source) else {
                    continue;
                };
                if context.sources.is_some_and(|files| {
                    checked_numeric_body(
                        files,
                        expected,
                        requirement_source,
                        requirement_source,
                        machine.name.as_str(context.syntax),
                        machine.bodyless,
                    )
                }) {
                    let row = super::CheckedNumericImplementation {
                        requirement,
                        implementation,
                        expected,
                    };
                    if !context.checked_numeric.contains(&row) {
                        context.checked_numeric.push(row);
                    }
                }
            }
        }
    }
    // Distribution inventories include core runtime declarations even when
    // no bundled package calls them. Keep imported laws and recursive proof
    // data out of the runtime roots. Ordinary calls still close transitively.
    let mut inventory_roots = Vec::new();
    let runtime_roots = if seed_core_runtime {
        inventory_roots.extend_from_slice(extra_root_symbols);
        for &handle in context.syntax.root_item_handles() {
            if let Item::Machine(machine) = context.syntax.root_item(handle)
                && !machine.boundary
                && !machine.bodyless
                && machine.satisfies.is_empty()
                && machine.type_parameters.is_empty()
                && context
                    .sources
                    .filter(|files| files.source_is_selected(machine.name.source_span().source_id))
                    .and_then(|files| files.get(machine.name.source_span().source_id))
                    .is_some_and(|file| {
                        file.origin == source_admission::SourceOrigin::Toolchain
                            && file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                && let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle)
                && !context.resolved.deferred_body_symbols.contains(&symbol)
                && !machine_references_skipped_data(context, machine, &skipped_data_symbols)
                && !is_mathematical_proof_only_machine(context, machine)
                && !super::structural_laws::has_mathematical_obligation(context, machine)
                && !super::indexed::is_theorem(context, machine)
                && !needs_static_arguments(context, machine)
            {
                inventory_roots.push(symbol.raw());
            }
        }
        inventory_roots.as_slice()
    } else {
        extra_root_symbols
    };
    let reachable_info = if declaration_roots
        || effective_entry.is_some()
        || (has_multiple_sources && primary_source_id.is_some())
    {
        Some(collect_reachable_machine_sources(
            context,
            &machine_sources,
            ReachabilitySeeds {
                entry_spec: effective_entry,
                primary_source_id,
                extra_root_symbols: runtime_roots,
                provider_conformance_symbols,
                calling_policy_specs,
                seed_primary_file: seed_primary_file && !declaration_roots,
                prelude_snapshot,
            },
        ))
    } else {
        None
    };

    if !context.resolved.mathematical_definitions.is_empty() {
        context.required_mathematics =
            mathematical_roots(context, &machine_sources, reachable_info.as_ref());
    }

    // Pass 3b: Register monomorphic bodyless / boundary machine declarations into `context.boundaries`.
    // Generic bodyless declarations (e.g. bundled `core/collections/indexing.omg` primitives)
    // and compiler ranking primitives (e.g. `core/math/nat.omg`'s `Nat::BoundedDistance`) are
    // handled directly as compiler primitives rather than emitted as runtime boundaries.
    let mut satisfied_members = Vec::new();
    for &(symbol_id, item_handle) in &boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        // Sealed observations and fences lower directly to Psi operations.
        // Registering them would demand a second, external implementation.
        if SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.core_observation(symbol))
            .is_some()
            || context.resolved.intrinsic(symbol_id)
                == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AtomicFence)
            || !machine_decl.type_parameters.is_empty()
        {
            continue;
        }
        // Recursive inductives have no runtime ABI. Calls in proof terms
        // retain their declaration and immutable arguments in the law.
        if machine_decl.boundary
            && super::structural_laws::recursive_result(context, machine_decl).is_some()
        {
            continue;
        }
        // Standalone pure result-bearing `boundary machine` assumptions have no
        // provider-search slot and must never diagnose as missing providers.
        if !context.allow_external_chi_boundaries
            && is_standalone_mathematical_assumption(context, symbol_id, machine_decl)
        {
            continue;
        }
        let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
        let is_imported_boundary = has_multiple_sources
            && Some(machine_decl.name.source_span().source_id) != primary_source_id;
        if is_imported_boundary
            && let Some(ref info) = reachable_info
            && !info.symbols.contains_key(symbol_id)
            && !SymbolId::new(symbol_id)
                .and_then(|symbol| context.resolved.machine_overload(symbol))
                .is_some_and(|overload| {
                    context.resolved.machine_overloads.iter().any(|member| {
                        member.group == overload.group
                            && info.symbols.contains_key(member.machine_symbol.raw())
                    })
                })
        {
            continue;
        }
        if !machine_decl.boundary
            && matches!(
                boundary_name.as_str(),
                "Nat::Descending"
                    | "Nat::BoundedDistance"
                    | "Nat::IncreasingTo"
                    | "Descending"
                    | "BoundedDistance"
                    | "IncreasingTo"
            )
        {
            continue;
        }
        let states = context.syntax.items.state_handles(machine_decl.states);
        let first_state = states
            .first()
            .map(|&state_handle| context.syntax.items.state(state_handle));
        let mut signature = lower_machine_signature(
            context,
            MachineSignatureRequest::new(bootstrap_machine, symbol_id, machine_decl, first_state),
        )?;
        // Boundaries require closed crash/reach/invoke ceilings for outcome computation.
        if matches!(signature.crashes, CrashCeiling::Inferred) {
            signature.crashes = CrashCeiling::DeclaredNone;
        }
        // A reachable boundary implementation also needs the declaration it
        // satisfies, even when no call names that trait member directly.
        for clause in context
            .syntax
            .items
            .satisfies_clauses(machine_decl.satisfies)
        {
            if let Some(owner) = context
                .resolved
                .satisfied_trait(clause.trait_name.source_span())
            {
                let member = clause.requirement.as_ref().unwrap_or(&machine_decl.name);
                satisfied_members.push((owner, member.as_str(context.syntax)));
            }
        }
        let is_exit_primitive = boundary_name == "ProcessExitPrimitive"
            && context
                .resolved
                .core_exit_primitive_sources
                .contains(&machine_decl.name.source_span().source_id);
        let boundary_id = context.register_boundary(
            symbol_id,
            None,
            boundary_name,
            signature,
            crate::declare::boundary_sources::BoundaryOrigin::Authored(
                machine_decl.name.source_span(),
            ),
        );
        if let Some(state) = first_state {
            let syntax = context.syntax;
            let lifetime_inputs = boundary_result_lifetime_inputs(
                syntax,
                syntax.items.state_parameters(state.parameters),
                state.return_type,
            );
            if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
                boundary.result_lifetime_inputs = lifetime_inputs;
            }
        }
        if context
            .resolved
            .core_float_operation_sources
            .contains(&machine_decl.name.source_span().source_id)
            && let Some(operation) = language_core::float_operations::canonical_exact_entry(
                machine_decl.name.as_str(context.syntax),
            )
        {
            context.numeric_boundaries.push((boundary_id, operation));
        }
        if is_exit_primitive && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
            boundary.completion = terminal_psi::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            );
        }
        if let Some(intrinsic) = SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.sealed_boundary_intrinsic(symbol))
            && let Some(execution) = checked_boundary_execution_from_intrinsic(intrinsic, None)
            && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
        {
            boundary.execution = Some(execution);
        }
        if machine_decl.terminates_guarantee
            && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
        {
            boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }

    // A declaration product selects Product machines explicitly. Its first
    // syntax file can still be the Build file. Keep names from the other
    // scope out of both ordinary and specialized boundary registration.
    let build_sources = &context.resolved.build_sources;
    let in_scope = |source| {
        if declaration_roots {
            !build_sources.contains(&source)
        } else {
            primary_source_id.is_none_or(|primary| {
                build_sources.contains(&primary) == build_sources.contains(&source)
            })
        }
    };

    // Pass 3c: Register monomorphic `boundary trait` methods into `context.boundaries` so
    // static boundary calls (`Io::acquire(...)`, `Journal::note(...)`, `ProcessExit::exit_process(...)`)
    // resolve with their authored `requires`/`ensures`/`reaches`/`crashes` contracts.
    let prelude_pass3c_done = if let Some(snapshot) = prelude_snapshot {
        // Collect product-recording description operations once from `call_routes`
        // rather than scanning `call_routes` per `BuildBindingOperations` method.
        let mut installed_descriptions: Vec<(
            &'static str,
            language_core::build_operations::BuildOperation,
        )> = Vec::new();
        for entry in &context.resolved.call_routes {
            if let symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(operation) =
                entry.route.kind
                && let Some((protocol, 0)) = operation.product_recording_operation()
            {
                let req_name = protocol.requirement_name();
                if !installed_descriptions
                    .iter()
                    .any(|(existing, _)| *existing == req_name)
                {
                    installed_descriptions.push((req_name, operation));
                }
            }
        }
        let pass3c_target_simple = context.target.native_services.is_empty()
            && context.target.opaque_representations.is_empty()
            && context.target.cpu_feature_policies.is_empty()
            && context.target.numeric_support.is_empty();
        let mut pass3c_selected_methods = Vec::new();
        let mut pass3c_skipped_generic = Vec::new();
        if pass3c_target_simple {
            for (trait_index, trait_entry) in snapshot.prelude_boundary_traits.iter().enumerate() {
                if !in_scope(trait_entry.source_id) {
                    continue;
                }
                let is_imported_trait =
                    has_multiple_sources && Some(trait_entry.source_id) != primary_source_id;
                let reached_service = reachable_info.as_ref().is_some_and(|info| {
                    trait_entry.methods.iter().any(|method| {
                        method.member_symbol.is_some_and(|member| {
                            extra_root_symbols.contains(&member.raw())
                                || info.symbols.contains_key(member.raw())
                        })
                    })
                });
                let selected_service = trait_entry.owner_symbol.is_some_and(|owner| {
                    provider_conformance_symbols
                        .iter()
                        .any(|&(symbol, explicit)| {
                            (explicit || reached_service)
                                && SymbolId::new(symbol).and_then(|provider| {
                                    context.resolved.conformance_trait(provider)
                                }) == Some(owner)
                        })
                });
                let has_selection_method = trait_entry
                    .methods
                    .iter()
                    .any(|method| method.installed_selection);
                if is_imported_trait
                    && !selected_service
                    && !reached_service
                    && !has_selection_method
                    && satisfied_members.is_empty()
                {
                    continue;
                }
                let Item::Trait(trait_def) = context.syntax.items.item(trait_entry.handle) else {
                    continue;
                };
                for (method_index, method) in trait_entry.methods.iter().enumerate() {
                    let skip_generic_trait = trait_entry.is_generic_trait
                        && (declaration_roots
                            || !selected_service
                            || method.mentions_trait_type_params);
                    if skip_generic_trait || method.is_generic_method {
                        if selected_service && let Some(member) = method.member_symbol {
                            pass3c_skipped_generic.push(member);
                        }
                        continue;
                    }
                    let state_sig = context.syntax.items.state_signature(method.sig_handle);
                    let method_name = state_sig.name.as_str(context.syntax);
                    let description = if method.installed_selection {
                        installed_descriptions
                            .iter()
                            .find_map(|&(req_name, operation)| {
                                (req_name == method_name).then_some(operation)
                            })
                    } else {
                        None
                    };
                    let satisfied = trait_entry
                        .owner_symbol
                        .is_some_and(|owner| satisfied_members.contains(&(owner, method_name)));
                    if is_imported_trait
                        && !selected_service
                        && !satisfied
                        && !method.installed_selection
                        && let Some(ref info) = reachable_info
                        && !method.member_symbol.is_some_and(|member| {
                            extra_root_symbols.contains(&member.raw())
                                || info.symbols.contains_key(member.raw())
                        })
                    {
                        continue;
                    }
                    let _ = trait_def;
                    pass3c_selected_methods.push((
                        trait_index,
                        method_index,
                        satisfied,
                        description,
                    ));
                }
            }
        }
        let primary_outside_prelude =
            primary_source_id.is_none_or(|primary| !snapshot.prelude_source_ids.contains(&primary));
        let pass3c_key = (pass3c_target_simple && primary_outside_prelude).then_some(
            super::prelude_declarations::Pass3cFrozenKey {
                address_type: context.target.address_type,
                publication: context.publication,
                has_multiple_sources,
                declaration_roots,
                selected_methods: std::sync::Arc::from(pass3c_selected_methods),
                skipped_generic_members: std::sync::Arc::from(pass3c_skipped_generic),
            },
        );
        let pass3c_reused = pass3c_key
            .as_ref()
            .is_some_and(|key| snapshot.try_restore_pass3c(context, key));
        let pass3c_pre_snapshot = if !pass3c_reused
            && pass3c_key.is_some()
            && context.boundaries.rows.is_empty()
            && context.service_keys.is_empty()
            && context.lowered_requirements.is_empty()
            && context.build_protocols.is_empty()
            && context.build_requests.is_empty()
            && context.description_boundaries.is_empty()
        {
            Some(context.intern_pre_key())
        } else {
            None
        };
        let pass3c_trait_slice: &[super::prelude_declarations::PreludeBoundaryTrait] =
            if pass3c_reused {
                &[]
            } else {
                &snapshot.prelude_boundary_traits
            };
        for trait_entry in pass3c_trait_slice {
            if !in_scope(trait_entry.source_id) {
                continue;
            }
            let is_imported_trait =
                has_multiple_sources && Some(trait_entry.source_id) != primary_source_id;
            let reached_service = reachable_info.as_ref().is_some_and(|info| {
                trait_entry.methods.iter().any(|method| {
                    method.member_symbol.is_some_and(|member| {
                        extra_root_symbols.contains(&member.raw())
                            || info.symbols.contains_key(member.raw())
                    })
                })
            });
            let selected_service = trait_entry.owner_symbol.is_some_and(|owner| {
                provider_conformance_symbols
                    .iter()
                    .any(|&(symbol, explicit)| {
                        (explicit || reached_service)
                            && SymbolId::new(symbol)
                                .and_then(|provider| context.resolved.conformance_trait(provider))
                                == Some(owner)
                    })
            });
            let has_selection_method = trait_entry
                .methods
                .iter()
                .any(|method| method.installed_selection);
            if is_imported_trait
                && !selected_service
                && !reached_service
                && !has_selection_method
                && satisfied_members.is_empty()
            {
                continue;
            }
            let Item::Trait(trait_def) = context.syntax.items.item(trait_entry.handle) else {
                continue;
            };
            let trait_name = trait_def.name.as_str(context.syntax);
            for method in trait_entry.methods.iter() {
                let skip_generic_trait = trait_entry.is_generic_trait
                    && (declaration_roots
                        || !selected_service
                        || method.mentions_trait_type_params);
                if skip_generic_trait || method.is_generic_method {
                    if selected_service && let Some(member) = method.member_symbol {
                        context.selected_generic_members.push(member);
                    }
                    continue;
                }
                let state_sig = context.syntax.items.state_signature(method.sig_handle);
                let method_name = state_sig.name.as_str(context.syntax);
                let description = if method.installed_selection {
                    installed_descriptions
                        .iter()
                        .find_map(|&(req_name, operation)| {
                            (req_name == method_name).then_some(operation)
                        })
                } else {
                    None
                };
                let satisfied = trait_entry
                    .owner_symbol
                    .is_some_and(|owner| satisfied_members.contains(&(owner, method_name)));
                if is_imported_trait
                    && !selected_service
                    && !satisfied
                    && !method.installed_selection
                    && let Some(ref info) = reachable_info
                    && !method.member_symbol.is_some_and(|member| {
                        extra_root_symbols.contains(&member.raw())
                            || info.symbols.contains_key(member.raw())
                    })
                {
                    continue;
                }
                let boundary = register_boundary_trait_method(
                    context,
                    bootstrap_machine,
                    trait_name,
                    method_name,
                    method.sig_handle,
                    BoundaryTraitMethodOptions {
                        request: method.installed_request,
                        description,
                        owner_trait: Some(BoundaryTraitMethodOwner {
                            handle: trait_entry.handle,
                            has_overloads: trait_entry.has_overloads,
                            installed_protocol: Some(method.installed_protocol),
                        }),
                        ..BoundaryTraitMethodOptions::default()
                    },
                );
                if let Some(boundary) = boundary
                    && let Some(owner) = trait_entry.owner_symbol
                {
                    if method.installed_request.is_none()
                        && description.is_none()
                        && let Some(member) = method.member_symbol
                    {
                        context.bind_boundary_member(member, boundary);
                    }
                    let service =
                        context.intern_service_key(super::context::ServiceKey::Declaration(owner));
                    if method.installed_request.is_none()
                        && description.is_none()
                        && !method.installed_selection
                        && !context
                            .build_protocols
                            .iter()
                            .any(|(id, _)| *id == boundary)
                        && let Some(row) = context.boundaries.rows.get_mut(boundary)
                    {
                        row.owning_service = Some(service);
                    }
                    context
                        .lowered_requirements
                        .push(super::LoweredRequirement {
                            constants: Vec::new(),
                            callbacks: Vec::new(),
                            service,
                            requirement: super::BoundaryRequirement {
                                owner,
                                signature: method.sig_handle,
                            }
                            .key(),
                            boundary,
                        });
                }
                if trait_name == "ProcessExit"
                    && method_name == "exit_process"
                    && context
                        .resolved
                        .core_exit_sources
                        .contains(&trait_entry.source_id)
                    && let Some(boundary) =
                        boundary.and_then(|id| context.boundaries.rows.get_mut(id))
                {
                    boundary.completion = terminal_psi::BoundaryCompletion::External(
                        semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                    );
                }
                if let Some(refusal) = context.deferred_boundary_refusal.take() {
                    return Err(refusal);
                }
                if (method.installed_request.is_some() || description.is_some())
                    && boundary.is_none()
                {
                    return Err(Unserved::Declaration(
                        "installed Build boundary could not be lowered",
                    )
                    .at_machine(bootstrap_machine));
                }
            }
        }
        if let (Some(key), Some(pre)) = (pass3c_key, pass3c_pre_snapshot) {
            let post = context.intern_state_snapshot();
            snapshot.record_pass3c(key, pre, post);
        }
        true
    } else {
        false
    };
    let trait_scan_slice: &[ItemHandle] = if prelude_pass3c_done {
        &[]
    } else {
        &root_items
    };
    for item_handle in trait_scan_slice {
        let Item::Trait(trait_def) = context.syntax.items.item(*item_handle) else {
            continue;
        };
        if !trait_def.is_boundary {
            continue;
        }
        if !in_scope(trait_def.name.source_span().source_id) {
            continue;
        }
        let trait_name = trait_def.name.as_str(context.syntax);
        let is_imported_trait = has_multiple_sources
            && Some(trait_def.name.source_span().source_id) != primary_source_id;
        // Keep the complete declaration surface when a default service is
        // reached, without rooting the unused provider bodies.
        let reached_service = reachable_info.as_ref().is_some_and(|info| {
            context
                .syntax
                .items
                .state_signatures(trait_def.machines)
                .iter()
                .any(|&signature| {
                    context
                        .resolved
                        .boundary_member(signature)
                        .is_some_and(|member| {
                            extra_root_symbols.contains(&member.raw())
                                || info.symbols.contains_key(member.raw())
                        })
                })
        });
        let selected_service = context
            .resolved
            .item_symbol(context.dense_index, *item_handle)
            .is_some_and(|owner| {
                provider_conformance_symbols
                    .iter()
                    .any(|&(symbol, explicit)| {
                        (explicit || reached_service)
                            && SymbolId::new(symbol)
                                .and_then(|provider| context.resolved.conformance_trait(provider))
                                == Some(owner)
                    })
            });
        let signature_handles: Vec<syntax_trees::item::StateSignatureHandle> = context
            .syntax
            .items
            .state_signatures(trait_def.machines)
            .to_vec();
        let trait_has_overloads = signature_handles.len() > 1 && {
            let mut names: Vec<&str> = signature_handles
                .iter()
                .map(|&handle| {
                    context
                        .syntax
                        .items
                        .state_signature(handle)
                        .name
                        .as_str(context.syntax)
                })
                .collect();
            names.sort_unstable();
            names.windows(2).any(|pair| pair[0] == pair[1])
        };
        for signature_handle in signature_handles {
            let state_sig = context.syntax.items.state_signature(signature_handle);
            let trait_parameters = context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters);
            let skip_generic_trait = !trait_parameters.is_empty()
                && (declaration_roots
                    || !selected_service
                    || state_signature_mentions_type_params(
                        context.syntax,
                        state_sig,
                        trait_parameters,
                    ));
            if skip_generic_trait || !state_sig.type_parameters.is_empty() {
                if selected_service
                    && let Some(member) = context.resolved.boundary_member(signature_handle)
                {
                    context.selected_generic_members.push(member);
                }
                continue;
            }
            let method_name = state_sig.name.as_str(context.syntax);
            // Generated selection calls have no authored edge to their protocol
            // members. Keep the installed requirements through reachability filtering.
            let installed_selection = trait_name
                == language_core::build_protocol::SELECTION_PROTOCOL
                && context
                    .resolved
                    .build_prelude_members
                    .iter()
                    .any(|&(signature, _)| signature == signature_handle);
            let description = if installed_selection {
                context.resolved.call_routes.iter().find_map(|entry| {
                    let symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(operation) = entry.route.kind else { return None };
                    let (protocol, 0) = operation.product_recording_operation()? else { return None };
                    (method_name == protocol.requirement_name()).then_some(operation)
                })
            } else {
                None
            };
            let member_symbol = context.resolved.boundary_member(signature_handle);
            let satisfied = context
                .resolved
                .item_symbol(context.dense_index, *item_handle)
                .is_some_and(|owner| satisfied_members.contains(&(owner, method_name)));
            if is_imported_trait
                && !selected_service
                && !satisfied
                && !installed_selection
                && let Some(ref info) = reachable_info
                && !member_symbol.is_some_and(|member| {
                    extra_root_symbols.contains(&member.raw())
                        || info.symbols.contains_key(member.raw())
                })
            {
                continue;
            }
            let request = if trait_name == "BuildRequestOperations"
                && let Some(&(_, symbol)) = context
                    .resolved
                    .build_prelude_members
                    .iter()
                    .find(|(signature, _)| *signature == signature_handle)
            {
                let operation =
                    super::build_ops::request_operation(method_name).ok_or_else(|| {
                        Unserved::Declaration("unknown installed Build request")
                            .at_machine(bootstrap_machine)
                    })?;
                Some((symbol, operation))
            } else {
                None
            };
            let boundary = register_boundary_trait_method(
                context,
                bootstrap_machine,
                trait_name,
                method_name,
                signature_handle,
                BoundaryTraitMethodOptions {
                    request,
                    description,
                    owner_trait: Some(BoundaryTraitMethodOwner {
                        handle: *item_handle,
                        has_overloads: trait_has_overloads,
                        installed_protocol: None,
                    }),
                    ..BoundaryTraitMethodOptions::default()
                },
            );
            if let Some(boundary) = boundary
                && let Some(owner) = context
                    .resolved
                    .item_symbol(context.dense_index, *item_handle)
            {
                if request.is_none()
                    && description.is_none()
                    && let Some(member) = member_symbol
                {
                    context.bind_boundary_member(member, boundary);
                }
                let service =
                    context.intern_service_key(super::context::ServiceKey::Declaration(owner));
                if request.is_none()
                    && description.is_none()
                    && !installed_selection
                    && !context
                        .build_protocols
                        .iter()
                        .any(|(id, _)| *id == boundary)
                    && let Some(row) = context.boundaries.rows.get_mut(boundary)
                {
                    row.owning_service = Some(service);
                }
                context
                    .lowered_requirements
                    .push(super::LoweredRequirement {
                        constants: Vec::new(),
                        callbacks: Vec::new(),
                        service,
                        requirement: super::BoundaryRequirement {
                            owner,
                            signature: signature_handle,
                        }
                        .key(),
                        boundary,
                    });
            }
            if trait_name == "ProcessExit"
                && method_name == "exit_process"
                && context
                    .resolved
                    .core_exit_sources
                    .contains(&trait_def.name.source_span().source_id)
                && let Some(boundary) = boundary.and_then(|id| context.boundaries.rows.get_mut(id))
            {
                boundary.completion = terminal_psi::BoundaryCompletion::External(
                    semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                );
            }
            if let Some(refusal) = context.deferred_boundary_refusal.take() {
                return Err(refusal);
            }
            if (request.is_some() || description.is_some()) && boundary.is_none() {
                return Err(
                    Unserved::Declaration("cannot lower installed Build request")
                        .at_machine(bootstrap_machine),
                );
            }
        }
        // Register requirements inherited from ordinary parent traits (e.g.
        // `boundary trait WallClock: ClockOps<NoState> {}` or transitive
        // `boundary trait WallClock: ExtendedClock<NoState> {}`).
        if let Some(owner) = context
            .resolved
            .item_symbol(context.dense_index, *item_handle)
        {
            let mut inherited = Vec::new();
            let mut visited = vec![owner];
            collect_inherited_ordinary_trait_methods(
                context,
                trait_def.parents,
                &[],
                &mut visited,
                &mut inherited,
            );
            for (signature_handle, parent_type_arguments) in inherited {
                let state_sig = context.syntax.items.state_signature(signature_handle);
                let method_name = state_sig.name.as_str(context.syntax).to_owned();
                if state_sig.service_reach_keyword_source_spans.is_empty() {
                    return Err(crate::reject(
                        bootstrap_machine,
                        crate::SourceOrigin::of(trait_def.name.source_span()),
                        format!(
                            "boundary trait `{trait_name}` inherits `{method_name}` without an explicit `reaches` clause"
                        ),
                    ));
                }
                if !state_sig.type_parameters.is_empty() {
                    continue;
                }
                let boundary = register_boundary_trait_method(
                    context,
                    bootstrap_machine,
                    trait_name,
                    &method_name,
                    signature_handle,
                    BoundaryTraitMethodOptions {
                        type_args: &parent_type_arguments,
                        ..BoundaryTraitMethodOptions::default()
                    },
                );
                if let Some(boundary) = boundary {
                    let service =
                        context.intern_service_key(super::context::ServiceKey::Declaration(owner));
                    if let Some(row) = context.boundaries.rows.get_mut(boundary) {
                        row.owning_service = Some(service);
                    }
                    context
                        .lowered_requirements
                        .push(super::LoweredRequirement {
                            constants: Vec::new(),
                            callbacks: Vec::new(),
                            service,
                            requirement: super::BoundaryRequirement {
                                owner,
                                signature: signature_handle,
                            }
                            .key(),
                            boundary,
                        });
                }
            }
        }
    }

    // Pass 4: Plan MachineIds for every state of every registered Stage 04 specialization
    // (or fall back to monomorphic machines if no specializations were pre-registered).
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();

    let mut non_scalar_math_defs: arena::FlatFnvMap<u32, ()> = arena::FlatFnvMap::new();
    let math_def_start = if let Some(snapshot) = prelude_snapshot
        && context.resolved.mathematical_definitions.len() >= snapshot.prefix_math_def_count
    {
        for &raw in snapshot.prefix_non_scalar_math_defs.iter() {
            non_scalar_math_defs.insert(raw, ());
        }
        snapshot.prefix_math_def_count
    } else {
        0
    };
    for &(known, def_handle) in &context.resolved.mathematical_definitions[math_def_start..] {
        if math_def_is_non_scalar_predicate(context, def_handle) {
            non_scalar_math_defs.insert(known.raw(), ());
        }
    }
    let is_quotient_proof_machine = |context: &SideTableContext<'_>, decl: &Machine| -> bool {
        let syntax = context.syntax;
        if has_writable_parameter(syntax, decl) {
            return false;
        }
        let has_math_fact = |contracts_span| {
            syntax
                .items
                .capability_contracts(contracts_span)
                .iter()
                .any(|contract| {
                    syntax.items.proof_facts(contract.facts).iter().any(|fact| {
                        let syntax_trees::item::ProofFact::Expression(expr) = fact else {
                            return false;
                        };
                        let syntax_trees::expression::ExpressionNode::Call(call) =
                            syntax.expressions.expression(*expr)
                        else {
                            return false;
                        };
                        let is_math_def = |expr_handle| {
                            !non_scalar_math_defs.is_empty()
                                && context
                                    .resolved
                                    .expression_symbol(context.dense_index, expr_handle)
                                    .is_some_and(|sym| non_scalar_math_defs.contains_key(sym.raw()))
                        };
                        is_math_def(*expr)
                            || is_math_def(call.callee)
                            || matches!(
                                syntax.expressions.expression(call.callee),
                                syntax_trees::expression::ExpressionNode::Name { members, .. }
                                    if syntax
                                        .expressions
                                        .identifier_path_members(*members)
                                        .last()
                                        .is_some_and(|seg| {
                                            matches!(seg.as_str(syntax), "Identity" | "IsMere")
                                        })
                            )
                    })
                })
        };
        // A mathematical premise alone is a call obligation. A quotient law
        // must also promise a result, which can be ordinary equality even
        // when only the premise names the mathematical relation.
        let promises_law = |contracts| {
            syntax
                .items
                .capability_contracts(contracts)
                .iter()
                .any(|contract| {
                    contract.kind == syntax_trees::item::CapabilityContractKind::Ensures
                })
        };
        let states = syntax.items.state_handles(decl.states);
        states
            .first()
            .is_some_and(|&state| !syntax.items.state(state).return_type.is_valid())
            && (promises_law(decl.contracts)
                || states
                    .iter()
                    .any(|&state| promises_law(syntax.items.state(state).contracts)))
            && (has_math_fact(decl.contracts)
                || states
                    .iter()
                    .any(|&state| has_math_fact(syntax.items.state(state).contracts)))
    };

    // Declaration products can span several user files. An explicitly
    // selected proof remains an obligation regardless of capture order.
    let selected_law = |context: &SideTableContext<'_>, decl: &Machine| {
        declaration_roots
            && extra_root_symbols.iter().any(|&symbol| {
                context
                    .machine_source_for_symbol(symbol)
                    .and_then(|source| context.machine_decl(source))
                    .is_some_and(|root| root.name.source_span() == decl.name.source_span())
            })
            && (super::structural_laws::law_carrier(context, decl).is_some()
                || super::structural_laws::quotient_induct::handles_quotient_law(context, decl)
                || super::structural_laws::is_abstract_trait_law(context, decl))
    };
    let is_imported_proof_machine = |context: &SideTableContext<'_>, decl: &Machine| -> bool {
        !skipped_data_symbols.is_empty()
            && has_multiple_sources
            && Some(decl.name.source_span().source_id) != primary_source_id
            && machine_references_skipped_data(context, decl, &skipped_data_symbols)
            && !selected_law(context, decl)
    };

    // Proof steps are checked in the enclosing law's scope, with the actual

    // arguments of the transition. They have no independent runtime signature.
    let mut proof_steps: arena::FlatFnvMap<(u32, u32), ()> = arena::FlatFnvMap::new();
    if skipped_proof_data || !context.indexed.records.is_empty() {
        for &(_, source) in &machine_sources {
            if let Some(machine) = context.machine_decl(source)
                && !machine.nested_machines.is_empty()
                && ((!context.indexed.records.is_empty()
                    && super::indexed::is_theorem(context, machine))
                    || (skipped_proof_data
                        && (super::structural_laws::law_carrier(context, machine).is_some()
                            || super::structural_laws::quotient_induct::handles_quotient_law(
                                context, machine,
                            )
                            || is_imported_proof_machine(context, machine)
                            || is_mathematical_proof_only_machine(context, machine))))
            {
                for handle in machine.nested_machines.handles() {
                    proof_steps.insert((handle.arena_index(), handle.generation()), ());
                }
            }
        }
    }
    let is_proof_step = |handle: ItemHandle| {
        !proof_steps.is_empty()
            && proof_steps.contains_key((handle.arena_index(), handle.generation()))
    };
    let mut tail_outcome = TailPlanOutcome::None;
    if context.prepared.specialization_count() > 0 {
        let reachable_sources = reachable_info.as_ref().map(|info| &info.sources);
        // A selected entry owns the first machine ID in the published module,
        // followed by non-toolchain peers before toolchain peers (such as entry
        // calling policies), preserving preparation order within each group and
        // using original SpecIds for reachability, state plans and calls.
        let count = context.prepared.specialization_count();
        let selected = entry_specialization
            .map(SpecId::zero_based_index)
            .filter(|&slot| slot < count);
        let is_toolchain_slot = |slot: usize| -> bool {
            let Some(sources) = context.sources else {
                return false;
            };
            let entry = context.prepared.specs[slot];
            context
                .machine_source_for_symbol(entry.declaration_symbol_id)
                .and_then(|source| context.machine_decl(source))
                .and_then(|decl| sources.get(decl.name.source_span().source_id))
                .is_some_and(|file| file.origin.is_toolchain())
        };
        let mut ordered_slots = Vec::with_capacity(reachable_info.as_ref().map_or(count, |info| {
            info.canonical_live_slots.len() + usize::from(selected.is_some())
        }));
        let mut toolchain_slots = Vec::new();
        if let Some(slot) = selected {
            ordered_slots.push(slot);
        }
        let mut push_slot = |slot: usize| {
            if Some(slot) == selected {
                return;
            }
            if is_toolchain_slot(slot) {
                toolchain_slots.push(slot);
            } else {
                ordered_slots.push(slot);
            }
        };
        if let Some(info) = reachable_info.as_ref() {
            for &slot in info.canonical_live_slots.iter() {
                push_slot(slot);
            }
        } else {
            for slot in 0..count {
                push_slot(slot);
            }
        }
        ordered_slots.extend(toolchain_slots);
        let extent_symbols = if let Some(snapshot) = prelude_snapshot {
            snapshot.prefix_array_extent_symbols.to_vec()
        } else {
            reachability::collect_array_extent_machine_symbols_in_root_items(context)
        };
        let _ = &tail_outcome;
        let is_prelude_slot = |snapshot: &super::prelude_declarations::BuildPreludeDeclarations,
                               slot: usize|
         -> bool {
            let entry = context.prepared.specs[slot];
            context
                .machine_source_for_symbol(entry.declaration_symbol_id)
                .and_then(|source| context.machine_decl(source))
                .is_some_and(|decl| {
                    snapshot
                        .prelude_source_ids
                        .binary_search_by_key(&decl.name.source_span().source_id.0, |sid| sid.0)
                        .is_ok()
                })
        };
        let tail_eligible_context = allow_frozen_tail
            && !declaration_roots
            && extra_root_symbols.is_empty()
            && provider_conformance_symbols.is_empty()
            && calling_policy_specs.is_empty()
            && closed_native_specializations.is_empty()
            && context.target.native_services.is_empty()
            && context.target.opaque_representations.is_empty()
            && context.target.cpu_feature_policies.is_empty()
            && context.target.numeric_support.is_empty()
            && ordered_slots.len() > 1
            && selected == Some(ordered_slots[0])
            && prelude_snapshot.is_some_and(|snapshot| {
                ordered_slots[1..]
                    .iter()
                    .all(|&slot| is_toolchain_slot(slot) && is_prelude_slot(snapshot, slot))
            });
        let mut pending_tail_capture: Option<(
            super::prelude_declarations::TailPlanKey,
            super::prelude_declarations::InternPreKey,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            arena::FlatFnvMap<u32, MachineId>,
            arena::FlatFnvMap<u32, MachineId>,
            MachineId,
        )> = None;
        let mut extent_planned = false;
        let pass4_workers = worker_budget::current_workers();
        let mut next_order_pos = 0usize;
        while next_order_pos < ordered_slots.len() {
            let order_pos = next_order_pos;
            next_order_pos += 1;
            if order_pos == 1
                && tail_eligible_context
                && let Some(snapshot) = prelude_snapshot
            {
                let first_machine_id =
                    MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
                let tail_specs: std::sync::Arc<[(u32, std::sync::Arc<[u32]>)]> = ordered_slots[1..]
                    .iter()
                    .filter(|&&slot| {
                        if reachable_info
                            .as_ref()
                            .is_some_and(|info| info.inactive_specs.get(slot) == Some(&true))
                        {
                            return false;
                        }
                        let entry = context.prepared.specs[slot];
                        let Some(source) =
                            context.machine_source_for_symbol(entry.declaration_symbol_id)
                        else {
                            return false;
                        };
                        if let Some(reachable) = reachable_sources
                            && !reachable.contains_key(source)
                        {
                            return false;
                        }
                        !matches!(source, MachineSource::Item(handle) if is_proof_step(handle))
                    })
                    .map(|&slot| {
                        let entry = context.prepared.specs[slot];
                        let arguments = std::sync::Arc::from(
                            context
                                .prepared
                                .specialization_type_args(SpecId::from_zero_based(slot)),
                        );
                        (entry.declaration_symbol_id, arguments)
                    })
                    .collect();
                let live_tail_slots: Vec<usize> = ordered_slots[1..]
                    .iter()
                    .copied()
                    .filter(|&slot| {
                        if reachable_info
                            .as_ref()
                            .is_some_and(|info| info.inactive_specs.get(slot) == Some(&true))
                        {
                            return false;
                        }
                        let entry = context.prepared.specs[slot];
                        let Some(source) =
                            context.machine_source_for_symbol(entry.declaration_symbol_id)
                        else {
                            return false;
                        };
                        if let Some(reachable) = reachable_sources
                            && !reachable.contains_key(source)
                        {
                            return false;
                        }
                        !matches!(source, MachineSource::Item(handle) if is_proof_step(handle))
                    })
                    .collect();
                let key = super::prelude_declarations::TailPlanKey {
                    address_type: context.target.address_type,
                    publication: context.publication,
                    first_machine_id,
                    tail_specs,
                    extent_symbols: std::sync::Arc::from(extent_symbols.as_slice()),
                    has_multiple_sources,
                };
                if !key.tail_specs.is_empty()
                    && let Some(frozen) = snapshot.try_restore_tail_plan(
                        context,
                        &mut signatures,
                        &key,
                        &live_tail_slots,
                    )
                {
                    tail_outcome = TailPlanOutcome::Hit(frozen);
                    break;
                }
                pending_tail_capture = Some((
                    key,
                    context.intern_pre_key(),
                    context.spec_to_machine.len(),
                    context.machine_plans.len(),
                    context.item_to_machine_len(),
                    context.operator_plans_len(),
                    context.trait_issuer_plans.len(),
                    context.exact_shifts.len(),
                    context.erased_private_machines.len(),
                    context.machine_contract_ranges_len(),
                    context.clone_symbol_to_machine(),
                    context.clone_conformance_symbol_to_machine(),
                    first_machine_id,
                ));
            }
            let spec_slot = ordered_slots[order_pos];
            if !extent_planned && Some(spec_slot) != selected {
                extent_planned = true;
                for &extent_sym in &extent_symbols {
                    if let Some(ext_source) = context.machine_source_for_symbol(extent_sym.raw())
                        && context.first_machine_for_source(ext_source).is_none()
                        && let Some(decl) = context.machine_decl(ext_source)
                        && decl.type_parameters.is_empty()
                        && !decl.bodyless
                        && !decl.boundary
                    {
                        let ext_spec = context
                            .prepared
                            .find_monomorphic_specialization(extent_sym.raw());
                        plan_machine_states(
                            context,
                            &mut signatures,
                            ext_source,
                            ext_spec,
                            None,
                            extent_sym.raw(),
                            true,
                        )?;
                    }
                }
            }
            let spec_id = SpecId::from_zero_based(spec_slot);
            let entry = context.prepared.specs[spec_slot];
            let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
            else {
                continue;
            };
            if entry.type_args.is_empty()
                && let Some(existing) = context.first_machine_for_source(source)
            {
                context.bind_spec_machine(spec_id, existing);
                continue;
            }
            if let Some(reachable) = reachable_sources
                && !reachable.contains_key(source)
            {
                continue;
            }
            if reachable_info
                .as_ref()
                .is_some_and(|info| info.inactive_specs.get(spec_slot) == Some(&true))
            {
                continue;
            }
            let spec_type_arguments = context.prepared.specialization_type_args(spec_id);
            if matches!(source, MachineSource::Item(handle) if is_proof_step(handle)) {
                continue;
            }
            if let Some(decl) = context.machine_decl(source) {
                if is_imported_proof_machine(context, decl)
                    || (entry_specialization != Some(spec_id)
                        && is_quotient_proof_machine(context, decl)
                        && !selected_law(context, decl))
                {
                    context.record_erased_private_machine(entry.declaration_symbol_id);
                    continue;
                }
                let is_indexed_theorem = !context.indexed.records.is_empty()
                    && super::indexed::is_theorem(context, decl);
                let is_abstract_law = super::structural_laws::is_abstract_trait_law(context, decl);
                if entry.type_args.is_empty()
                    && !is_indexed_theorem
                    && !is_abstract_law
                    && (needs_static_arguments(context, decl)
                        || context.enclosing_machine_parameters(source).is_some()
                        || machine_has_uninstantiated_generic_param(
                            context,
                            decl,
                            spec_type_arguments,
                        ))
                {
                    continue;
                }
            }
            // Induction is universal in the indices. Its recursive citations
            // and concrete uses share a single theorem contract.
            if !context.indexed.records.is_empty()
                && context
                    .machine_decl(source)
                    .is_some_and(|decl| super::indexed::is_theorem(context, decl))
                && let Some(existing) = context.first_machine_for_source(source)
            {
                context.bind_spec_machine(spec_id, existing);
                continue;
            }
            plan_machine_states(
                context,
                &mut signatures,
                source,
                Some(spec_id),
                None,
                entry.declaration_symbol_id,
                entry.type_args.is_empty(),
            )?;

            // After `order_pos == 1` has executed any tail-plan restore/capture
            // setup and `extent_symbols` have been planned, process the remaining
            // Pass 4 specializations in deterministic read-only parallel waves
            // while preserving exact `MachineId`, intern, and refusal order.
            if pass4_workers > 1
                && order_pos >= 1
                && extent_planned
                && ordered_slots.len().saturating_sub(next_order_pos) >= 64
            {
                const PASS4_WAVE_SLOTS: usize = 512;
                let compiling_plan_entry = context
                    .explicit_entry_spec
                    .and_then(|entry| context.prepared.specialization(entry))
                    .and_then(|entry| {
                        context.machine_source_for_symbol(entry.declaration_symbol_id)
                    })
                    .is_some_and(|entry_source| super::views::is_plan(context, entry_source));
                enum WaveAction {
                    BindSpec {
                        spec_id: SpecId,
                        machine_id: MachineId,
                    },
                    ErasedPrivate(u32),
                    PlannedGroup {
                        first_state_index: usize,
                        state_count: usize,
                        source: MachineSource,
                        spec_id: SpecId,
                        declaration_symbol_id: u32,
                        is_monomorphic: bool,
                    },
                }
                while next_order_pos < ordered_slots.len() {
                    let wave_limit = (next_order_pos + PASS4_WAVE_SLOTS).min(ordered_slots.len());
                    let mut wave_actions: Vec<WaveAction> =
                        Vec::with_capacity(wave_limit - next_order_pos);
                    let mut wave_states: Vec<(LoweredMachinePlan, u32, bool)> =
                        Vec::with_capacity(wave_limit - next_order_pos);
                    let mut wave_first_machine: arena::FlatFnvMap<MachineSource, MachineId> =
                        arena::FlatFnvMap::new();
                    let mut next_machine_raw = (signatures.len() + 1) as u64;
                    let mut serial_stop: Option<usize> = None;

                    while next_order_pos < wave_limit {
                        let spec_slot = ordered_slots[next_order_pos];
                        let spec_id = SpecId::from_zero_based(spec_slot);
                        let entry = context.prepared.specs[spec_slot];
                        let Some(source) =
                            context.machine_source_for_symbol(entry.declaration_symbol_id)
                        else {
                            next_order_pos += 1;
                            continue;
                        };
                        if entry.type_args.is_empty()
                            && let Some(existing) = context
                                .first_machine_for_source(source)
                                .or_else(|| wave_first_machine.get(source).copied())
                        {
                            wave_actions.push(WaveAction::BindSpec {
                                spec_id,
                                machine_id: existing,
                            });
                            next_order_pos += 1;
                            continue;
                        }
                        if let Some(reachable) = reachable_sources
                            && !reachable.contains_key(source)
                        {
                            next_order_pos += 1;
                            continue;
                        }
                        if reachable_info
                            .as_ref()
                            .is_some_and(|info| info.inactive_specs.get(spec_slot) == Some(&true))
                        {
                            next_order_pos += 1;
                            continue;
                        }
                        let spec_type_arguments =
                            context.prepared.specialization_type_args(spec_id);
                        if matches!(source, MachineSource::Item(handle) if is_proof_step(handle)) {
                            next_order_pos += 1;
                            continue;
                        }
                        let Some(decl) = context.machine_decl(source) else {
                            next_order_pos += 1;
                            continue;
                        };
                        if is_imported_proof_machine(context, decl)
                            || (entry_specialization != Some(spec_id)
                                && is_quotient_proof_machine(context, decl)
                                && !selected_law(context, decl)
                                && !(Some(decl.name.source_span().source_id) == primary_source_id
                                    && super::structural_laws::quotient_induct::handles_quotient_law(
                                        context, decl,
                                    )))
                        {
                            wave_actions
                                .push(WaveAction::ErasedPrivate(entry.declaration_symbol_id));
                            next_order_pos += 1;
                            continue;
                        }
                        let is_indexed_theorem = !context.indexed.records.is_empty()
                            && super::indexed::is_theorem(context, decl);
                        let is_abstract_law =
                            super::structural_laws::is_abstract_trait_law(context, decl);
                        if entry.type_args.is_empty()
                            && !is_indexed_theorem
                            && !is_abstract_law
                            && (needs_static_arguments(context, decl)
                                || context.enclosing_machine_parameters(source).is_some()
                                || machine_has_uninstantiated_generic_param(
                                    context,
                                    decl,
                                    spec_type_arguments,
                                ))
                        {
                            next_order_pos += 1;
                            continue;
                        }
                        if is_indexed_theorem
                            && let Some(existing) = context
                                .first_machine_for_source(source)
                                .or_else(|| wave_first_machine.get(source).copied())
                        {
                            wave_actions.push(WaveAction::BindSpec {
                                spec_id,
                                machine_id: existing,
                            });
                            next_order_pos += 1;
                            continue;
                        }
                        if decl.bodyless || decl.boundary {
                            next_order_pos += 1;
                            continue;
                        }
                        if super::structural_laws::quotient_induct::handles_quotient_law(
                            context, decl,
                        ) && super::structural_laws::lower(
                            context,
                            decl,
                            entry.declaration_symbol_id,
                            MachineId::new(next_machine_raw).expect("nonzero machine id"),
                        )? {
                            wave_actions
                                .push(WaveAction::ErasedPrivate(entry.declaration_symbol_id));
                            next_order_pos += 1;
                            continue;
                        }
                        if super::contracts::content::is_projection(context, decl)
                            || (super::views::is_plan(context, source) && !compiling_plan_entry)
                            || is_mathematical_proof_only_machine(context, decl)
                        {
                            wave_actions
                                .push(WaveAction::ErasedPrivate(entry.declaration_symbol_id));
                            next_order_pos += 1;
                            continue;
                        }
                        if is_core_numeric_shift_candidate(context, decl) {
                            serial_stop = Some(next_order_pos);
                            break;
                        }
                        if super::structural_laws::lower(
                            context,
                            decl,
                            entry.declaration_symbol_id,
                            MachineId::new(next_machine_raw).expect("nonzero machine id"),
                        )? {
                            wave_actions
                                .push(WaveAction::ErasedPrivate(entry.declaration_symbol_id));
                            next_order_pos += 1;
                            continue;
                        }
                        let state_count =
                            context.syntax.items.state_handles(decl.states).len().max(1);
                        let first_state_index = wave_states.len();
                        let first_machine_id =
                            MachineId::new(next_machine_raw).expect("nonzero machine id");
                        if (entry.type_args.is_empty() || is_indexed_theorem)
                            && !wave_first_machine.contains_key(source)
                        {
                            wave_first_machine.insert(source, first_machine_id);
                        }
                        for state_index in 0..state_count {
                            let machine_id =
                                MachineId::new(next_machine_raw).expect("nonzero machine id");
                            next_machine_raw += 1;
                            let plan = LoweredMachinePlan {
                                machine_id,
                                spec_id: Some(spec_id),
                                synthetic_spec: None,
                                source,
                                state_index,
                                next_slot_for_source: None,
                            };
                            wave_states.push((
                                plan,
                                entry.declaration_symbol_id,
                                entry.type_args.is_empty(),
                            ));
                        }
                        wave_actions.push(WaveAction::PlannedGroup {
                            first_state_index,
                            state_count,
                            source,
                            spec_id,
                            declaration_symbol_id: entry.declaration_symbol_id,
                            is_monomorphic: entry.type_args.is_empty(),
                        });
                        next_order_pos += 1;
                    }

                    let mut wave_results: Vec<
                        Option<
                            Checked<Option<(Signature, super::contracts::MachineContractOutput)>>,
                        >,
                    > = Vec::new();
                    if wave_states.len() >= 32 {
                        use worker_budget::prelude::*;
                        let context_ref: &SideTableContext<'_> = &*context;
                        let chunk_len = wave_states.len().div_ceil(pass4_workers);
                        let chunks: Vec<
                            Vec<
                                Checked<
                                    Option<(Signature, super::contracts::MachineContractOutput)>,
                                >,
                            >,
                        > = wave_states
                            .par_chunks(chunk_len)
                            .map(|chunk| {
                                chunk
                                    .iter()
                                    .map(|&(plan, decl_sym, _)| {
                                        let decl = context_ref
                                            .machine_decl(plan.source)
                                            .expect("validated wave machine declaration");
                                        let state = context_ref
                                            .machine_state(plan.source, plan.state_index);
                                        let spec_args = plan
                                            .spec_id
                                            .map(|id| {
                                                context_ref.prepared.specialization_type_args(id)
                                            })
                                            .unwrap_or(&[]);
                                        try_lower_planned_machine_state_read_only(
                                            context_ref,
                                            plan,
                                            decl_sym,
                                            decl,
                                            state,
                                            spec_args,
                                        )
                                    })
                                    .collect()
                            })
                            .collect();
                        wave_results.reserve(wave_states.len());
                        for chunk in chunks {
                            for entry in chunk {
                                wave_results.push(Some(entry));
                            }
                        }
                    }

                    for action in wave_actions {
                        match action {
                            WaveAction::BindSpec {
                                spec_id,
                                machine_id,
                            } => {
                                context.bind_spec_machine(spec_id, machine_id);
                            }
                            WaveAction::ErasedPrivate(decl_sym) => {
                                context.record_erased_private_machine(decl_sym);
                            }
                            WaveAction::PlannedGroup {
                                first_state_index,
                                state_count,
                                source,
                                spec_id,
                                declaration_symbol_id,
                                is_monomorphic,
                            } => {
                                let all_ready = !wave_results.is_empty()
                                    && (0..state_count).all(|offset| {
                                        matches!(
                                            wave_results[first_state_index + offset].as_ref(),
                                            Some(Ok(Some(_)))
                                        )
                                    });
                                if all_ready {
                                    for offset in 0..state_count {
                                        let (plan, decl_sym, mono) =
                                            wave_states[first_state_index + offset];
                                        let (signature, contract_output) = wave_results
                                            [first_state_index + offset]
                                            .take()
                                            .expect("ready wave result")
                                            .expect("checked ready result")
                                            .expect("lowered wave state");
                                        commit_planned_machine_state(
                                            context,
                                            &mut signatures,
                                            plan,
                                            decl_sym,
                                            mono,
                                            signature,
                                            Some(contract_output),
                                        );
                                    }
                                } else {
                                    for offset in 0..state_count {
                                        match wave_results
                                            .get_mut(first_state_index + offset)
                                            .and_then(Option::take)
                                        {
                                            Some(Ok(Some(_))) => continue,
                                            Some(Err(refusal)) => return Err(refusal),
                                            Some(Ok(None)) | None => break,
                                        }
                                    }
                                    plan_machine_states(
                                        context,
                                        &mut signatures,
                                        source,
                                        Some(spec_id),
                                        None,
                                        declaration_symbol_id,
                                        is_monomorphic,
                                    )?;
                                }
                            }
                        }
                    }

                    if let Some(stop_pos) = serial_stop {
                        let spec_slot = ordered_slots[stop_pos];
                        let spec_id = SpecId::from_zero_based(spec_slot);
                        let entry = context.prepared.specs[spec_slot];
                        let source = context
                            .machine_source_for_symbol(entry.declaration_symbol_id)
                            .expect("validated serial stop source");
                        plan_machine_states(
                            context,
                            &mut signatures,
                            source,
                            Some(spec_id),
                            None,
                            entry.declaration_symbol_id,
                            entry.type_args.is_empty(),
                        )?;
                        next_order_pos = stop_pos + 1;
                    }
                }
            }
        }
        if let Some((
            key,
            pre,
            spec_count_before,
            plans_before,
            item_before,
            op_before,
            issuer_before,
            shift_before,
            erased_before,
            contract_texts_before,
            sym_before,
            conf_sym_before,
            first_machine_id,
        )) = pending_tail_capture
            && signatures.len() >= first_machine_id.get() as usize
        {
            let last_machine_id =
                MachineId::new(signatures.len() as u64).expect("nonzero machine id");
            let post = context.intern_state_snapshot();
            let bindings = context.tail_binding_snapshot(
                spec_count_before,
                plans_before,
                item_before,
                op_before,
                issuer_before,
                shift_before,
                erased_before,
                contract_texts_before,
                &sym_before,
                &conf_sym_before,
            );
            let mut tail_sigs =
                Vec::with_capacity((last_machine_id.get() - first_machine_id.get() + 1) as usize);
            for raw in first_machine_id.get()..=last_machine_id.get() {
                if let Some(sig) = signatures.get(MachineId::new(raw).expect("nonzero")) {
                    tail_sigs.push(sig.clone());
                }
            }
            let all_plans_in_prelude = prelude_snapshot.is_some_and(|snapshot| {
                bindings.plans.iter().all(|plan| {
                    context.machine_decl(plan.source).is_some_and(|decl| {
                        snapshot
                            .prelude_source_ids
                            .binary_search_by_key(&decl.name.source_span().source_id.0, |sid| sid.0)
                            .is_ok()
                    })
                })
            });
            if all_plans_in_prelude
                && tail_sigs.len() == (last_machine_id.get() - first_machine_id.get() + 1) as usize
                && bindings.plans.len() == tail_sigs.len()
            {
                tail_outcome =
                    TailPlanOutcome::Pending(super::prelude_declarations::PendingTailPlanRecord {
                        key,
                        pre,
                        post,
                        bindings,
                        signatures: std::sync::Arc::from(tail_sigs),
                        first_machine_id,
                        last_machine_id,
                    });
            }
        }
        // Inline members, selected machines and nested helpers may lack a
        // prepared specialization even when a provider reaches them.
        let skip_secondary_pass4 = matches!(tail_outcome, TailPlanOutcome::Hit(_));
        let mut selected_provider_impls: arena::FlatFnvMap<(u32, u32), ()> =
            arena::FlatFnvMap::new();
        for method in &context.selected_provider_methods {
            selected_provider_impls.insert(
                (
                    method.implementation.arena_index(),
                    method.implementation.generation(),
                ),
                (),
            );
        }
        let mut nested_in_conformance_set: arena::FlatFnvMap<(u32, u32), ()> =
            arena::FlatFnvMap::new();
        for &handle in &nested_in_conformance {
            nested_in_conformance_set.insert((handle.arena_index(), handle.generation()), ());
        }
        let secondary_sources: &[(u32, MachineSource)] = if skip_secondary_pass4 {
            &[]
        } else {
            &machine_sources
        };
        for &(symbol_id, source) in secondary_sources {
            if !matches!(source, MachineSource::ConformanceMember { .. })
                && !matches!(source, MachineSource::Item(h) if selected_provider_impls.contains_key((h.arena_index(), h.generation())))
                && !context
                    .checked_numeric
                    .iter()
                    .any(|row| row.implementation == symbol_id)
                && !matches!(source, MachineSource::Item(h) if nested_in_conformance_set.contains_key((h.arena_index(), h.generation())))
            {
                continue;
            }
            if let Some(reachable) = reachable_sources
                && !reachable.contains_key(source)
            {
                continue;
            }
            if context.first_machine_for_source(source).is_some() {
                continue;
            }
            if let Some(decl) = context.machine_decl(source) {
                if is_imported_proof_machine(context, decl) {
                    context.record_erased_private_machine(symbol_id);
                    continue;
                }
                let is_callable_proof =
                    super::structural_laws::is_callable_generic_proof_machine(context, decl)
                        || super::structural_laws::is_abstract_trait_law(context, decl);
                if (!is_callable_proof && needs_static_arguments(context, decl))
                    || matches!(
                        source,
                        MachineSource::ConformanceMember {
                            conformance_item,
                            ..
                        } if matches!(
                            context.syntax.items.item(conformance_item),
                            Item::Conformance(conf) if !conf.type_parameters.is_empty()
                        )
                    )
                    || context.enclosing_machine_parameters(source).is_some()
                    || (!is_callable_proof
                        && machine_has_uninstantiated_generic_param(context, decl, &[]))
                {
                    continue;
                }
            }
            plan_machine_states(
                context,
                &mut signatures,
                source,
                None,
                None,
                symbol_id,
                true,
            )?;
        }
        // Also plan any reachable monomorphic operator machines or data cleanup machines
        // not directly registered in `prepared.specs`.
        for &(symbol_id, source) in secondary_sources {
            if let Some(reachable) = reachable_sources
                && !reachable.contains_key(source)
            {
                continue;
            }
            if context.first_machine_for_source(source).is_some() {
                continue;
            }
            let Some(decl) = context.machine_decl(source) else {
                continue;
            };
            let is_operator = decl.spelling.is_some();
            let is_pending_cleanup = context.pending_cleanups.iter().any(|pending| {
                pending
                    .auto_cleanup
                    .is_some_and(|(cleanup, _)| cleanup.raw() == symbol_id)
            });
            if is_imported_proof_machine(context, decl) {
                context.record_erased_private_machine(symbol_id);
                continue;
            }
            let is_callable_proof =
                super::structural_laws::is_callable_generic_proof_machine(context, decl)
                    || super::structural_laws::is_abstract_trait_law(context, decl);
            let is_proof_law = super::structural_laws::law_carrier(context, decl).is_some();
            let is_primary_monomorphic = seed_primary_file
                && !declaration_roots
                && matches!(source, MachineSource::Item(handle) if !is_proof_step(handle))
                && primary_source_id == Some(decl.name.source_span().source_id)
                && !decl.bodyless
                && !decl.boundary
                && !is_mathematical_proof_only_machine(context, decl)
                && !is_quotient_proof_machine(context, decl)
                && !needs_static_arguments(context, decl);
            if (!is_operator
                && !is_pending_cleanup
                && !is_callable_proof
                && !is_proof_law
                && !is_primary_monomorphic)
                || (!is_callable_proof && !decl.type_parameters.is_empty())
                || context.enclosing_machine_parameters(source).is_some()
                || (!is_callable_proof
                    && machine_has_uninstantiated_generic_param(context, decl, &[]))
            {
                continue;
            }
            plan_machine_states(
                context,
                &mut signatures,
                source,
                None,
                None,
                symbol_id,
                true,
            )?;
        }
    } else {
        for &(symbol_id, source) in &machine_sources {
            if matches!(source, MachineSource::Item(handle) if is_proof_step(handle)) {
                continue;
            }
            if let Some(decl) = context.machine_decl(source) {
                if is_imported_proof_machine(context, decl) {
                    context.record_erased_private_machine(symbol_id);
                    continue;
                }
                let is_callable_proof =
                    super::structural_laws::is_callable_generic_proof_machine(context, decl)
                        || super::structural_laws::is_abstract_trait_law(context, decl);
                if (!is_callable_proof && needs_static_arguments(context, decl))
                    || matches!(
                        source,
                        MachineSource::ConformanceMember {
                            conformance_item,
                            ..
                        } if matches!(
                            context.syntax.items.item(conformance_item),
                            Item::Conformance(conf) if !conf.type_parameters.is_empty()
                        )
                    )
                    || context.enclosing_machine_parameters(source).is_some()
                    || (!is_callable_proof
                        && machine_has_uninstantiated_generic_param(context, decl, &[]))
                {
                    continue;
                }
            }
            plan_machine_states(
                context,
                &mut signatures,
                source,
                None,
                None,
                symbol_id,
                true,
            )?;
        }
    }

    // Check unused user-file pure-type generic machines declaring `[linear]`
    // parameters by instantiating each type parameter with an abstract witness
    // record carrying its declared multiplicity so Stage 06 verifies consumption.
    let template_check_source_id = primary_source_id.or_else(|| {
        context
            .explicit_entry_spec
            .and_then(|spec| context.prepared.specs.get(spec.zero_based_index()))
            .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
            .and_then(|machine_source| context.machine_decl(machine_source))
            .map(|decl| decl.name.source_span().source_id)
    });
    // Fail closed on any uninstantiated generic machine in the audited user
    // files that declares an `Identity` ensures clause outside the supported
    // abstract trait-law and callable generic proof-machine shapes. This runs
    // for both executable and declaration-only (`--check --verify`) checks.
    {
        let mut audited_files = arena::FlatFnvMap::new();
        if let Some(primary) = template_check_source_id
            && !context.resolved.build_sources.contains(&primary)
        {
            audited_files.insert(primary.0, ());
        }
        if let Some(sources) = context.sources {
            for file in sources.files() {
                if file.origin == source_admission::SourceOrigin::User
                    && file.dependency_scope == source_provenance::DependencyScope::Product
                    && !context.resolved.build_sources.contains(&file.source_id)
                {
                    audited_files.insert(file.source_id.0, ());
                }
            }
        }
        for plan in &context.machine_plans {
            if let Some(decl) = context.machine_decl(plan.source) {
                let sid = decl.name.source_span().source_id;
                let is_toolchain = context
                    .sources
                    .and_then(|sources| sources.get(sid))
                    .is_some_and(|file| file.origin.is_toolchain());
                if !is_toolchain && !context.resolved.build_sources.contains(&sid) {
                    audited_files.insert(sid.0, ());
                }
            }
        }
        for &(_symbol_id, source) in &machine_sources {
            if context.first_machine_for_source(source).is_some() {
                continue;
            }
            let MachineSource::Item(handle) = source else {
                continue;
            };
            if is_proof_step(handle) {
                continue;
            }
            let Some(decl) = context.machine_decl(source) else {
                continue;
            };
            let declaration_source_id = decl.name.source_span().source_id;
            if !audited_files.contains_key(declaration_source_id.0)
                || decl.bodyless
                || decl.boundary
                || decl.type_parameters.is_empty()
                || context.enclosing_machine_parameters(source).is_some()
            {
                continue;
            }
            if !super::structural_laws::is_abstract_trait_law(context, decl)
                && !super::structural_laws::is_callable_generic_proof_machine(context, decl)
                && super::structural_laws::has_identity_ensures_clause(context, decl)
            {
                return Err(crate::reject(
                    bootstrap_machine,
                    crate::SourceOrigin::of(decl.name.source_span()),
                    format!(
                        "uninstantiated generic machine `{}` declares an `Identity` ensures contract that cannot be checked abstractly",
                        decl.name.as_str(context.syntax)
                    ),
                ));
            }
        }
    }
    if !declaration_roots {
        // Template planning can only add machines from an already checked file.
        let mut checked_files = arena::FlatFnvMap::new();
        if let Some(primary) = template_check_source_id {
            checked_files.insert(primary.0, ());
        }
        for plan in &context.machine_plans {
            if let Some(decl) = context.machine_decl(plan.source) {
                checked_files.insert(decl.name.source_span().source_id.0, ());
            }
        }
        let template_sources: &[(u32, MachineSource)] =
            if matches!(tail_outcome, TailPlanOutcome::Hit(_)) {
                &[]
            } else {
                &machine_sources
            };
        for &(symbol_id, source) in template_sources {
            if context.first_machine_for_source(source).is_some() {
                continue;
            }
            let MachineSource::Item(handle) = source else {
                continue;
            };
            if is_proof_step(handle) {
                continue;
            }
            let Some(decl) = context.machine_decl(source) else {
                continue;
            };
            let declaration_source_id = decl.name.source_span().source_id;
            if !checked_files.contains_key(declaration_source_id.0)
                || decl.bodyless
                || decl.boundary
                || decl.type_parameters.is_empty()
                || context.enclosing_machine_parameters(source).is_some()
                || is_mathematical_proof_only_machine(context, decl)
                || is_quotient_proof_machine(context, decl)
            {
                continue;
            }
            let type_parameters = context.syntax.items.type_parameters(decl.type_parameters);
            let all_pure_types = type_parameters
                .iter()
                .all(|param| matches!(param.kind, syntax_trees::item::TypeParameterKind::Type));
            let has_linear_parameter = type_parameters
                .iter()
                .any(|param| param.bounds.multiplicity == language_core::Multiplicity::Linear);
            if !all_pure_types || !has_linear_parameter {
                continue;
            }
            let mut witnesses = Vec::with_capacity(type_parameters.len());
            for (parameter_index, param) in type_parameters.iter().enumerate() {
                let multiplicity = match param.bounds.multiplicity {
                    language_core::Multiplicity::Unrestricted => {
                        terminal_psi::StructuralMultiplicity::Unrestricted
                    }
                    language_core::Multiplicity::Affine => {
                        terminal_psi::StructuralMultiplicity::Affine
                    }
                    language_core::Multiplicity::Linear => {
                        terminal_psi::StructuralMultiplicity::Linear
                    }
                };
                let witness_id = context.records.push(RecordType::structural(
                    std::sync::Arc::from(format!(
                        "template_param::{}::{}",
                        decl.name.as_str(context.syntax),
                        param.name.as_str(context.syntax)
                    )),
                    multiplicity,
                    crate::body::StorageShape::Record(std::sync::Arc::from([])),
                ));
                context
                    .record_metadata
                    .push(LoweredRecordMetadata::default());
                witnesses.push((parameter_index, witness_id));
            }
            let prev_witnesses_len = context.active_some_witnesses.len();
            context.active_some_witnesses.extend_from_slice(&witnesses);
            let prev_plans_len = context.machine_plans.len();
            let plan_res = plan_machine_states(
                context,
                &mut signatures,
                source,
                None,
                None,
                symbol_id,
                false,
            );
            context.active_some_witnesses.truncate(prev_witnesses_len);
            plan_res?;
            for planned in &context.machine_plans[prev_plans_len..] {
                context.template_witness_params.extend(witnesses.iter().map(
                    |&(parameter_index, record_id)| {
                        (planned.machine_id, parameter_index, record_id)
                    },
                ));
            }
        }
    }

    // Generic boundary applications belong to planned callers, including
    // specialized provider conformance bodies that call further generic
    // boundary traits. Iterate to a fixed point.
    let mut matching_boundary_slots: arena::FlatFnvMap<MachineSource, Vec<u32>> =
        arena::FlatFnvMap::new();
    let mut files_with_generic_calls: Option<arena::FlatFnvMap<usize, ()>> = None;
    loop {
        let before_boundaries = context.specialized_boundary_methods.len();
        let before_call_sites = context.call_site_boundary_count();
        let before_synthetic = context.synthetic_conformance_specs.len();
        register_specialized_generic_boundary_methods(
            context,
            &signatures,
            bootstrap_machine,
            &root_items,
            in_scope,
            &mut matching_boundary_slots,
            &mut files_with_generic_calls,
        );

        plan_specialized_provider_conformance_members(
            context,
            &mut signatures,
            &machine_sources,
            provider_conformance_symbols,
        )?;
        if context.specialized_boundary_methods.len() == before_boundaries
            && context.call_site_boundary_count() == before_call_sites
            && context.synthetic_conformance_specs.len() == before_synthetic
        {
            break;
        }
    }
    register_specialized_generic_boundary_machines(
        context,
        &signatures,
        bootstrap_machine,
        &root_items,
        &boundary_items,
        in_scope,
    )?;
    for spec in closed_native_specializations {
        if context.specialized_boundary_methods.iter().any(|entry| {
            entry.requirement == spec.requirement
                && entry.const_overrides.as_ref() == spec.const_overrides.as_slice()
        }) {
            continue;
        }
        let Some(owner_item) = context.item_for_symbol(spec.requirement.owner.raw()) else {
            continue;
        };
        let Item::Trait(trait_def) = context.syntax.items.item(owner_item) else {
            continue;
        };
        let trait_name = trait_def.name.as_str(context.syntax).to_owned();
        let state_sig = context
            .syntax
            .items
            .state_signature(spec.requirement.signature);
        let method_name = state_sig.name.as_str(context.syntax).to_owned();
        let total_parameters = trait_def.type_parameters.len() + state_sig.type_parameters.len();
        let mut type_args = vec![0u32; total_parameters];
        for &(slot, value) in &spec.const_overrides {
            if slot < total_parameters
                && let Some(const_ty) = find_interned_const_u64(context.typed, value)
            {
                type_args[slot] = const_ty;
            }
        }
        context.active_const_overrides = spec.const_overrides.clone();
        let prev_type_parameters = context.active_type_parameters.take();
        context.boundary_method = Some(spec.requirement.signature);
        let lowered = register_boundary_trait_method(
            context,
            bootstrap_machine,
            &trait_name,
            &method_name,
            spec.requirement.signature,
            BoundaryTraitMethodOptions {
                type_args: &type_args,
                ..BoundaryTraitMethodOptions::default()
            },
        );
        context.boundary_method = None;
        context.active_type_parameters = prev_type_parameters;
        context.active_const_overrides.clear();
        let Some(id) = lowered else {
            continue;
        };
        let service = context.intern_service_key(super::context::ServiceKey::Declaration(
            spec.requirement.owner,
        ));
        if let Some(row) = context.boundaries.rows.get_mut(id) {
            row.owning_service = Some(service);
        }
        context
            .lowered_requirements
            .push(super::LoweredRequirement {
                constants: Vec::new(),
                callbacks: Vec::new(),
                service,
                requirement: spec.requirement.key(),
                boundary: id,
            });
        context
            .specialized_boundary_methods
            .push(super::context::SpecializedBoundaryMethod {
                requirement: spec.requirement,
                boundary_id: id,
                type_args: std::sync::Arc::from(type_args),
                type_arg_refs: std::sync::Arc::from([]),
                type_arg_domains: std::sync::Arc::from([]),
                const_overrides: std::sync::Arc::from(spec.const_overrides.as_slice()),
            });
    }

    plan_specialized_calling_policy_members(
        context,
        &mut signatures,
        &machine_sources,
        calling_policy_specs,
    )?;

    // Pass 5: Wire `access <Policy>` consumer allowlists and optional
    // `auto_cleanup` selections onto their lowered `RecordType`s after all
    // machine signatures have been lowered, enforcing the spec cleanup
    // signature contract (exactly one owned value of the selected type and
    // Unit return) and requiring `auto_cleanup` to belong to the effective
    // `allow_consumers` intersection.
    let pending_cleanups = std::mem::take(&mut context.pending_cleanups);
    let mut plans_by_source: arena::FlatFnvMap<MachineSource, Vec<(usize, MachineId)>> =
        arena::FlatFnvMap::new();
    if !pending_cleanups.is_empty() {
        for plan in &context.machine_plans {
            if let Some(entries) = plans_by_source.get_mut(plan.source) {
                entries.push((plan.state_index, plan.machine_id));
            } else {
                plans_by_source.insert(plan.source, vec![(plan.state_index, plan.machine_id)]);
            }
        }
    }
    for pending in pending_cleanups {
        let record = pending.record;
        let cleanup_machine = if let Some((symbol, span)) = pending.auto_cleanup {
            let invalid = || {
                crate::reject(
                    bootstrap_machine,
                    crate::SourceOrigin::of(span),
                    "a cleanup machine must take exactly one owned value of the selected type and return Unit",
                )
            };
            let source = context
                .machine_source_for_symbol(symbol.raw())
                .ok_or_else(invalid)?;
            let mut matches = plans_by_source.get(source).into_iter().flatten().filter(
                |&&(state_index, machine_id)| {
                    state_index == 0
                        && signatures.get(machine_id).is_some_and(|signature| {
                            matches!(signature.parameters.as_ref(),
                                [crate::body::ValueType::Record(owner, ..)] if *owner == record)
                                && signature.borrowed.is_empty()
                                && signature.erased.is_empty()
                                && signature.result.is_none()
                        })
                },
            );
            let (Some(&(_, machine_id)), None) = (matches.next(), matches.next()) else {
                return Err(invalid());
            };
            Some(machine_id)
        } else {
            None
        };
        let mut authorized_consumers: Vec<MachineId> = Vec::new();
        for &sym in pending.consumer_symbols.iter() {
            if let Some(source) = context.machine_source_for_symbol(sym.raw()) {
                let sources = super::access::machine_and_nested_sources(context, source);
                for candidate_source in sources {
                    if let Some(entries) = plans_by_source.get(candidate_source) {
                        for &(_, machine_id) in entries {
                            authorized_consumers.push(machine_id);
                        }
                    }
                }
            }
        }
        authorized_consumers.sort_unstable();
        authorized_consumers.dedup();
        if let Some(machine) = cleanup_machine
            && !authorized_consumers.contains(&machine)
        {
            return Err(crate::reject(
                bootstrap_machine,
                crate::SourceOrigin::of(pending.policy_span),
                "auto_cleanup requires an explicit allow_consumers rule authorizing the cleanup machine",
            ));
        }
        let declaration = context.records.get_mut(record).ok_or_else(|| {
            crate::reject(
                bootstrap_machine,
                crate::SourceOrigin::of(pending.policy_span),
                "missing record declaration for access policy",
            )
        })?;
        declaration.cleanup = Some(crate::body::RecordCleanup {
            declaration_identity: declaration.identity.clone(),
            machine: cleanup_machine,
            authorized_consumers: std::sync::Arc::from(authorized_consumers),
        });
    }
    // Primary-file helpers stay checked even when folding has erased their
    // only call. Preserve the exact descriptor selected at that call so the
    // retained indirect operation has a local, checked callable catalog.
    if seed_primary_file {
        for &(callee, position, callback) in &context.prepared.initializer_callbacks {
            let Some(crate::body::ValueType::Scalar(
                semantic_vocabulary::ScalarType::Callable(contract),
                _,
            )) = context
                .machine_for_spec(callee)
                .and_then(|machine| signatures.get(machine))
                .and_then(|signature| signature.parameters.get(position))
            else {
                continue;
            };
            if let Some(target) = context.machine_for_spec(callback)
                && let Some(declaration) = context.prepared.specialization(callback)
                && let Some(source) =
                    context.machine_source_for_symbol(declaration.declaration_symbol_id)
                && let Some(machine) = context.machine_decl(source)
            {
                context.intern_machine_descriptor(
                    target,
                    *contract,
                    machine.name.as_str(context.syntax).to_owned(),
                    None,
                );
            }
        }
    }
    let final_tail_outcome = match tail_outcome {
        TailPlanOutcome::Hit(frozen) => {
            if signatures.len() == frozen.last_machine_id.get() as usize
                && context.machine_plans.len() == frozen.last_machine_id.get() as usize
            {
                TailPlanOutcome::Hit(frozen)
            } else {
                TailPlanOutcome::None
            }
        }
        TailPlanOutcome::Pending(pending) => {
            if signatures.len() == pending.last_machine_id.get() as usize
                && context.machine_plans.len() == pending.last_machine_id.get() as usize
                && context.pending_cleanups.is_empty()
                && context.indexed.records.is_empty()
                && context.theorem_parameters.is_empty()
            {
                TailPlanOutcome::Pending(pending)
            } else {
                TailPlanOutcome::None
            }
        }
        TailPlanOutcome::None => TailPlanOutcome::None,
    };
    Ok((signatures, final_tail_outcome))
}

fn state_signature_mentions_type_params(
    syntax: &syntax_trees::SyntaxTrees,
    signature: &syntax_trees::item::StateSignature,
    type_params: &[syntax_trees::item::TypeParameter],
) -> bool {
    fn type_ref_mentions(
        syntax: &syntax_trees::SyntaxTrees,
        handle: syntax_trees::types::TypeReferenceHandle,
        type_params: &[syntax_trees::item::TypeParameter],
    ) -> bool {
        use syntax_trees::types::TypeReferenceNode;
        if !handle.is_valid() {
            return false;
        }
        match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                let name = ident.as_str(syntax);
                type_params.iter().any(|tp| tp.name.as_str(syntax) == name)
            }
            TypeReferenceNode::Reference { referee, .. } => {
                type_ref_mentions(syntax, *referee, type_params)
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray { element_type, .. } => {
                type_ref_mentions(syntax, *element_type, type_params)
            }
            TypeReferenceNode::Generic { arguments, .. } => syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| type_ref_mentions(syntax, arg, type_params)),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                type_ref_mentions(syntax, *base_type, type_params)
                    || syntax
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .any(|constraint| {
                            syntax
                                .type_references
                                .type_reference_handles(constraint.arguments)
                                .iter()
                                .any(|&arg| type_ref_mentions(syntax, arg, type_params))
                        })
            }
            TypeReferenceNode::StaticSelection(inner)
            | TypeReferenceNode::ConstructorCarrier(inner) => {
                type_ref_mentions(syntax, inner.type_reference, type_params)
            }
            _ => false,
        }
    }

    if type_ref_mentions(syntax, signature.return_type, type_params) {
        return true;
    }
    syntax
        .items
        .state_parameters(signature.parameters)
        .iter()
        .any(|&param| {
            let formal = syntax.items.state_parameter(param);
            type_ref_mentions(syntax, formal.type_reference, type_params)
        })
}

fn collect_inherited_ordinary_trait_methods(
    context: &SideTableContext<'_>,
    parents: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    current_type_arguments: &[u32],
    visited: &mut Vec<SymbolId>,
    out: &mut Vec<(syntax_trees::item::StateSignatureHandle, Vec<u32>)>,
) {
    let parent_refs: Vec<syntax_trees::types::TypeReferenceHandle> = context
        .syntax
        .type_references
        .type_reference_handles(parents)
        .to_vec();
    for parent_ref in parent_refs {
        let Some(parent_symbol) = context
            .resolved
            .type_symbol(context.dense_index, parent_ref)
        else {
            continue;
        };
        if visited.contains(&parent_symbol) {
            continue;
        }
        let Some(parent_item) = context.item_for_symbol(parent_symbol.raw()) else {
            continue;
        };
        let Item::Trait(parent_def) = context.syntax.items.item(parent_item) else {
            continue;
        };
        if parent_def.is_boundary || parent_def.name.as_str(context.syntax) == "Calling" {
            continue;
        }
        visited.push(parent_symbol);
        let parent_arguments: Vec<u32> =
            match context.syntax.type_references.type_reference(parent_ref) {
                syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => context
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .iter()
                    .map(|&arg_ref| {
                        context.type_reference_type(arg_ref).map_or(0, |ty| {
                            substitute_generic_param_type(context, ty, current_type_arguments).raw()
                        })
                    })
                    .collect(),
                _ => Vec::new(),
            };
        for &sig_handle in context.syntax.items.state_signatures(parent_def.machines) {
            if !out.iter().any(|(existing, _)| *existing == sig_handle) {
                out.push((sig_handle, parent_arguments.clone()));
            }
        }
        collect_inherited_ordinary_trait_methods(
            context,
            parent_def.parents,
            &parent_arguments,
            visited,
            out,
        );
    }
}

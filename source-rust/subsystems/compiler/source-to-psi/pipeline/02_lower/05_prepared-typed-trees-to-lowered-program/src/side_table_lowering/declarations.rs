//! Stage 05 declaration and signature lowering directly from frozen `SyntaxTrees`
//! and Stage 02–04 additive side-tables.

use arena::IdTable;
use prepared_source::side_table::SpecId;
use semantic_vocabulary::{AtomicCellType, MachineId};
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::{ConformanceMember, Item, ItemHandle, Machine, State};
use terminal_check_tables::program::BuildRequestOperation;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, LoweredRecordMetadata, MachineSource, SideTableContext};
use super::contracts::{lower_data_requires, lower_machine_contracts};
use crate::body::{
    Borrowed, BorrowedReferent, Ceiling, CrashCeiling, OperationalCeilings, RecordType, Regions,
    Signature, StorageShape, Termination,
};
use crate::{Unserved, refuse};

/// Indexes all top-level, nested, and conformance items by their Stage 02 `SymbolId`,
/// lowers the primary record graph and cleanup owners, and builds
/// the multi-state machine specialization plan and `IdTable<MachineId, Signature>`.
pub(crate) fn lower_declarations_and_signatures(
    context: &mut SideTableContext<'_>,
    entry_specialization: Option<SpecId>,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    seed_primary_file: bool,
) -> Checked<IdTable<MachineId, Signature>> {
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");

    // Pass 1: Index all root items (including nested machines, conformances, boundaries,
    // and domains) by Stage 02 SymbolId.
    let mut data_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut machine_sources: Vec<(u32, MachineSource)> = Vec::new();
    let mut boundary_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut nested_in_generic: Vec<ItemHandle> = Vec::new();
    let mut nested_in_conformance: Vec<ItemHandle> = Vec::new();

    let root_items: Vec<ItemHandle> = context.syntax.roots.items.clone();
    for &item_handle in &root_items {
        index_item_tree(
            context,
            item_handle,
            false,
            false,
            &mut data_items,
            &mut machine_sources,
            &mut boundary_items,
            &mut nested_in_generic,
            &mut nested_in_conformance,
        );
    }

    for default in context.defaults {
        if let Some(source) = context.machine_source_for_symbol(default.symbol) {
            machine_sources.push((default.symbol, source));
            for nested in default.machine.nested_machines.handles() {
                index_item_tree(
                    context,
                    nested,
                    true,
                    true,
                    &mut data_items,
                    &mut machine_sources,
                    &mut boundary_items,
                    &mut nested_in_generic,
                    &mut nested_in_conformance,
                );
            }
        }
    }

    // Pass 1b: Pre-register compiler-builtin shorthand atomic cell types (`AtomicBool`,
    // `AtomicI8`..`AtomicI64`, `AtomicU8`..`AtomicU128`) referenced in user declarations so
    // records containing atomic cell fields lower with canonical `StorageShape::AtomicCell`.
    preregister_builtin_atomic_records(context, &data_items, &machine_sources);
    for &(symbol, handle) in &data_items {
        if let Item::Data(data) = context.syntax.items.item(handle) {
            super::indexed::declare(context, bootstrap_machine, symbol, data)?;
        }
    }

    // Pass 2: Identify proof-only data before selecting runtime roots.
    let mut skipped_data_symbols: Vec<u32> = Vec::new();
    for &(symbol_id, item_handle) in &data_items {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !definition.type_parameters.is_empty() {
            continue;
        }
        if is_directly_recursive_proof_data(context, symbol_id, definition) {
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
    let skipped_proof_data = !skipped_data_symbols.is_empty();
    let primary_source_id = entry_specialization
        .and_then(|spec| context.prepared.specs.get(spec.zero_based_index()))
        .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
        .and_then(|source| context.machine_decl(source))
        .map(|decl| decl.name.source_span().source_id)
        .or_else(|| {
            let syntax_source_id = context.syntax.source_id;
            let syntax_owns_root = root_items
                .iter()
                .any(|&h| match context.syntax.items.item(h) {
                    Item::Machine(m) => m.name.source_span().source_id == syntax_source_id,
                    Item::Data(d) => d.name.source_span().source_id == syntax_source_id,
                    _ => false,
                });
            if syntax_owns_root {
                Some(syntax_source_id)
            } else {
                root_items
                    .iter()
                    .find_map(|&h| match context.syntax.items.item(h) {
                        Item::Machine(m) => Some(m.name.source_span().source_id),
                        Item::Data(d) => Some(d.name.source_span().source_id),
                        _ => None,
                    })
            }
        });
    // A declaration product has explicit roots but no executable entry.
    // Do not promote a coincidental main or entry from its source capture.
    let declaration_roots = entry_specialization.is_none() && !extra_root_symbols.is_empty();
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
    let has_multiple_sources = root_items.iter().any(|&h| {
        let sid = match context.syntax.items.item(h) {
            Item::Machine(m) => Some(m.name.source_span().source_id),
            Item::Data(d) => Some(d.name.source_span().source_id),
            _ => None,
        };
        sid.is_some() && sid != primary_source_id
    });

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
        if is_imported_data && (declaration_roots || definition.cleanup_selection.is_none()) {
            continue;
        }
        if let Err(err) = lower_monomorphic_data_topological(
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
            return Err(err);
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
                Err(err) => return Err(err),
            };
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.requires = data_requires;
        }
    }

    let reachable_info = if declaration_roots
        || effective_entry.is_some()
        || (has_multiple_sources && primary_source_id.is_some())
    {
        Some(collect_reachable_machine_sources(
            context,
            effective_entry,
            primary_source_id,
            &machine_sources,
            extra_root_symbols,
            provider_conformance_symbols,
            seed_primary_file && !declaration_roots,
        ))
    } else {
        None
    };

    // Pass 3b: Register monomorphic bodyless / boundary machine declarations into `context.boundaries`.
    // Generic bodyless declarations (e.g. bundled `core/collections/indexing.omg` primitives)
    // and compiler ranking primitives (e.g. `core/math/nat.omg`'s `Nat::BoundedDistance`) are
    // handled directly as compiler primitives rather than emitted as runtime boundaries.
    for &(symbol_id, item_handle) in &boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        // A sealed observation consumes its operand in Psi. Publishing a
        // provider slot here would demand an unrelated host implementation.
        if SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.core_observation(symbol))
            .is_some()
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
        let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
        let is_imported_boundary = has_multiple_sources
            && Some(machine_decl.name.source_span().source_id) != primary_source_id;
        if is_imported_boundary
            && let Some(ref info) = reachable_info
            && !info.references_boundary_machine(symbol_id, &boundary_name)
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
        let mut signature = match lower_machine_signature(
            context,
            bootstrap_machine,
            None,
            None,
            symbol_id,
            machine_decl,
            first_state,
        ) {
            Ok(signature) => signature,
            Err(err) => {
                if is_imported_boundary
                    && reachable_info
                        .as_ref()
                        .is_some_and(|info| !info.symbols.contains(&symbol_id))
                {
                    continue;
                }
                return Err(err);
            }
        };
        // Boundaries require closed crash/reach/invoke ceilings for outcome computation.
        if matches!(signature.crashes, CrashCeiling::Inferred) {
            signature.crashes = CrashCeiling::DeclaredNone;
        }
        let is_exit_primitive = boundary_name == "ProcessExitPrimitive"
            && context
                .resolved
                .core_exit_primitive_sources
                .contains(&machine_decl.name.source_span().source_id);
        let boundary_id = context.register_boundary(symbol_id, None, boundary_name, signature);
        if is_exit_primitive && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
            boundary.completion = terminal_psi::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            );
        }
        if machine_decl.terminates_guarantee
            && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
        {
            boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }

    // Pass 3c: Register monomorphic `boundary trait` methods into `context.boundaries` so
    // static boundary calls (`Io::acquire(...)`, `Journal::note(...)`, `ProcessExit::exit_process(...)`)
    // resolve with their authored `requires`/`ensures`/`reaches`/`crashes` contracts.
    for item_handle in &root_items {
        let Item::Trait(trait_def) = context.syntax.items.item(*item_handle) else {
            continue;
        };
        if !trait_def.is_boundary || !trait_def.type_parameters.is_empty() {
            continue;
        }
        let trait_name = trait_def.name.as_str(context.syntax).to_owned();
        // The Build and its Product can import distinct instances of the
        // same declaration. A textual method reference only seeds boundaries
        // in the entry scope, preserving the nominal types of that instance.
        let build_sources = &context.resolved.build_sources;
        if primary_source_id.is_some_and(|primary| {
            build_sources.contains(&primary)
                != build_sources.contains(&trait_def.name.source_span().source_id)
        }) {
            continue;
        }
        let is_imported_trait = has_multiple_sources
            && Some(trait_def.name.source_span().source_id) != primary_source_id;
        let sig_handles: Vec<syntax_trees::item::StateSignatureHandle> = context
            .syntax
            .items
            .state_signatures(trait_def.machines)
            .to_vec();
        for sig_handle in sig_handles {
            let state_sig = context.syntax.items.state_signature(sig_handle);
            if !state_sig.type_parameters.is_empty() {
                continue;
            }
            let method_name = state_sig.name.as_str(context.syntax).to_owned();
            let description = if trait_name == language_core::build_protocol::SELECTION_PROTOCOL
                && context
                    .resolved
                    .build_prelude_members
                    .iter()
                    .any(|&(signature, _)| signature == sig_handle)
            {
                context.resolved.call_routes.iter().find_map(|entry| {
                    let symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(operation) = entry.route.kind else { return None };
                    let (protocol, 0) = operation.product_recording_operation()? else { return None };
                    (method_name == protocol.requirement_name()).then_some(operation)
                })
            } else {
                None
            };
            let is_intrinsic_build_binding_protocol = trait_name == "BuildBindingOperations"
                && matches!(
                    method_name.as_str(),
                    "prepare"
                        | "bind"
                        | "bind_description"
                        | "describe_service"
                        | "describe_field"
                        | "describe_parameter"
                );
            if is_imported_trait
                && description.is_none()
                && !is_intrinsic_build_binding_protocol
                && let Some(ref info) = reachable_info
                && !info.references_boundary_trait_method(&trait_name, &method_name)
            {
                continue;
            }
            let request = if trait_name == "BuildRequestOperations"
                && let Some(&(_, symbol)) = context
                    .resolved
                    .build_prelude_members
                    .iter()
                    .find(|(signature, _)| *signature == sig_handle)
            {
                let operation =
                    super::build_ops::request_operation(&method_name).ok_or_else(|| {
                        refuse(
                            bootstrap_machine,
                            Construct::Machine,
                            Unserved::Declaration("unknown installed Build request"),
                        )
                    })?;
                Some((symbol, operation))
            } else {
                None
            };
            let boundary = register_boundary_trait_method(
                context,
                bootstrap_machine,
                &trait_name,
                &method_name,
                sig_handle,
                &[],
                request,
                description,
            );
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
            if (request.is_some() || description.is_some()) && boundary.is_none() {
                return Err(refuse(
                    bootstrap_machine,
                    Construct::Machine,
                    Unserved::Declaration("cannot lower installed Build request"),
                ));
            }
        }
    }

    // Pass 3d: Specialize generic `boundary trait` methods (`Mark::record::<T>`,
    // `CText::length::<4>`, inferred `CText::length(@value.bytes)`) at concrete call sites.
    register_specialized_generic_boundary_methods(context, bootstrap_machine, &root_items);

    // Pass 4: Plan MachineIds for every state of every registered Stage 04 specialization
    // (or fall back to monomorphic machines if no specializations were pre-registered).
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();

    let _ = skipped_proof_data;
    let is_imported_proof_machine = |context: &SideTableContext<'_>, decl: &Machine| -> bool {
        !skipped_data_symbols.is_empty()
            && has_multiple_sources
            && Some(decl.name.source_span().source_id) != primary_source_id
            && machine_references_skipped_data(context, decl, &skipped_data_symbols)
    };

    // The induction reader checks nested steps in the case scope of the theorem.
    // Standalone runtime machines have no binding for the enclosing indices.
    let mut induction_steps = Vec::new();
    if !context.indexed.records.is_empty() {
        for &(_, source) in &machine_sources {
            if let Some(machine) = context.machine_decl(source)
                && super::indexed::is_theorem(context, machine)
            {
                induction_steps.extend(machine.nested_machines.handles());
            }
        }
    }
    if context.prepared.specialization_count() > 0 {
        let reachable_sources = reachable_info.as_ref().map(|info| &info.sources);
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let entry = context.prepared.specs[spec_slot];
            let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
            else {
                continue;
            };
            if let Some(reachable) = reachable_sources
                && !reachable.contains(&source)
            {
                continue;
            }
            if reachable_info
                .as_ref()
                .is_some_and(|info| info.inactive_specs.get(spec_slot) == Some(&true))
            {
                continue;
            }
            let spec_type_args = context.prepared.specialization_type_args(spec_id);
            if matches!(source, MachineSource::Item(handle) if induction_steps.contains(&handle)) {
                continue;
            }
            if let Some(decl) = context.machine_decl(source) {
                if is_imported_proof_machine(context, decl) {
                    continue;
                }
                if entry.type_args.is_empty()
                    && (needs_static_arguments(context, decl)
                        || matches!(source, MachineSource::Item(h) if nested_in_generic.contains(&h))
                        || machine_has_uninstantiated_generic_param(context, decl, spec_type_args))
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
                && let Some(existing) = context
                    .machine_plans
                    .iter()
                    .find(|plan| plan.source == source)
            {
                context.bind_spec_machine(spec_id, existing.machine_id);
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
        }
        // Also plan any reachable monomorphic conformance member machines (and nested
        // machines declared inside conformance members) not directly registered in `prepared.specs`.
        for &(symbol_id, source) in &machine_sources {
            if !matches!(source, MachineSource::ConformanceMember { .. })
                && !matches!(source, MachineSource::Item(h) if nested_in_conformance.contains(&h))
            {
                continue;
            }
            if let Some(reachable) = reachable_sources
                && !reachable.contains(&source)
            {
                continue;
            }
            if context
                .machine_plans
                .iter()
                .any(|plan| plan.source == source)
            {
                continue;
            }
            if let Some(decl) = context.machine_decl(source)
                && (needs_static_arguments(context, decl)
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
                    || matches!(source, MachineSource::Item(h) if nested_in_generic.contains(&h))
                    || is_imported_proof_machine(context, decl)
                    || machine_has_uninstantiated_generic_param(context, decl, &[]))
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
        // Also plan any reachable monomorphic operator machines or data cleanup machines
        // not directly registered in `prepared.specs`.
        for &(symbol_id, source) in &machine_sources {
            if let Some(reachable) = reachable_sources
                && !reachable.contains(&source)
            {
                continue;
            }
            if context
                .machine_plans
                .iter()
                .any(|plan| plan.source == source)
            {
                continue;
            }
            let Some(decl) = context.machine_decl(source) else {
                continue;
            };
            let is_operator = decl.spelling.is_some();
            let decl_name = decl.name.as_str(context.syntax);
            let is_pending_cleanup = context.pending_cleanups.iter().any(|(_, _, sel)| {
                let full_path: String = sel
                    .path
                    .iter()
                    .map(|ident| ident.as_str(context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                full_path == decl_name
                    || sel
                        .path
                        .last()
                        .is_some_and(|last| last.as_str(context.syntax) == decl_name)
            });
            if (!is_operator && !is_pending_cleanup)
                || !decl.type_parameters.is_empty()
                || matches!(source, MachineSource::Item(h) if nested_in_generic.contains(&h))
                || is_imported_proof_machine(context, decl)
                || machine_has_uninstantiated_generic_param(context, decl, &[])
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
            if let Some(decl) = context.machine_decl(source)
                && (needs_static_arguments(context, decl)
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
                    || matches!(source, MachineSource::Item(h) if nested_in_generic.contains(&h))
                    || is_imported_proof_machine(context, decl)
                    || machine_has_uninstantiated_generic_param(context, decl, &[]))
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
    }

    plan_specialized_provider_conformance_members(
        context,
        &mut signatures,
        &machine_sources,
        provider_conformance_symbols,
    )?;

    // Pass 5: Wire `dropped by <cleanup>` selections onto their lowered `RecordType`s
    // after all machine signatures have been lowered, enforcing the spec cleanup signature
    // contract (exactly one owned value of the selected type and Unit return).
    let pending_cleanups = std::mem::take(&mut context.pending_cleanups);
    for (record_id, _owner_symbol, cleanup_selection) in pending_cleanups {
        let full_path: String = cleanup_selection
            .path
            .iter()
            .map(|ident| ident.as_str(context.syntax))
            .collect::<Vec<_>>()
            .join("::");
        let leaf_name = cleanup_selection
            .path
            .last()
            .map(|ident| ident.as_str(context.syntax))
            .unwrap_or("");
        let cleanup_machine = context
            .machine_for_name(&full_path)
            .or_else(|| context.machine_for_name(leaf_name));
        let Some(cleanup_machine_id) = cleanup_machine else {
            continue;
        };
        let Some(signature) = signatures.get(cleanup_machine_id) else {
            continue;
        };
        if !matches!(
            signature.parameters.as_slice(),
            [crate::body::ValueType::Record(owner, ..)] if *owner == record_id
        ) || !signature.borrowed.is_empty()
            || !signature.erased.is_empty()
            || signature.result.is_some()
        {
            return Err(crate::reject(
                cleanup_machine_id,
                crate::SourceOrigin::of(
                    cleanup_selection
                        .path
                        .first()
                        .map(|ident| ident.source_span())
                        .unwrap_or_default(),
                ),
                "a cleanup machine must take exactly one owned value of the selected type and return Unit",
            ));
        }
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.cleanup = Some(crate::body::RecordCleanup {
                declaration_identity: record_row.identity.clone(),
                machine: cleanup_machine_id,
            });
        }
    }

    for &(symbol, item) in &data_items {
        let Item::Data(definition) = context.syntax.items.item(item) else {
            continue;
        };
        let Some(selection) = definition.cleanup_selection.as_deref() else {
            continue;
        };
        let Some(record) = context.record_for_symbol(symbol) else {
            continue;
        };
        let invalid = || {
            refuse(
                bootstrap_machine,
                Construct::Machine,
                Unserved::Declaration(
                    "cleanup needs one owned parameter of the selected type and no result",
                ),
            )
        };
        let name = selection
            .selected_members(context.syntax)
            .last()
            .ok_or_else(invalid)?
            .as_str(context.syntax);
        let mut candidates = context.machine_plans.iter().filter(|plan| {
            context.machine_decl(plan.source).is_some_and(|machine| {
                machine.name.as_str(context.syntax) == name
                    && machine.name.source_span().source_id
                        == definition.name.source_span().source_id
            })
        });
        let Some(target) = candidates.next() else {
            continue;
        };
        let machine = target.machine_id;
        let signature = signatures.get(machine).ok_or_else(invalid)?;
        if candidates.next().is_some()
            || !matches!(signature.parameters.as_slice(),[crate::body::ValueType::Record(owner,..)] if *owner==record)
            || !signature.borrowed.is_empty()
            || !signature.erased.is_empty()
            || signature.result.is_some()
        {
            return Err(invalid());
        }
        let declaration = context.records.get_mut(record).ok_or_else(invalid)?;
        declaration.cleanup = Some(crate::body::RecordCleanup {
            declaration_identity: declaration.identity.clone(),
            machine,
        });
    }
    Ok(signatures)
}

fn plan_specialized_provider_conformance_members(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    machine_sources: &[(u32, MachineSource)],
    provider_conformance_symbols: &[(u32, bool)],
) -> Checked<()> {
    if provider_conformance_symbols.is_empty() || context.specialized_boundary_methods.is_empty() {
        return Ok(());
    }
    let specialized_boundaries = context.specialized_boundary_methods.clone();
    for &(conformance_symbol, _) in provider_conformance_symbols {
        let Some(conformance_item) = context.item_for_symbol(conformance_symbol) else {
            continue;
        };
        let Item::Conformance(conformance) = context.syntax.items.item(conformance_item) else {
            continue;
        };
        let conf_trait_name = conformance.trait_name.as_str(context.syntax);
        let conf_trait_leaf = conf_trait_name
            .rsplit("::")
            .next()
            .unwrap_or(conf_trait_name)
            .to_owned();
        for boundary_spec in &specialized_boundaries {
            if boundary_spec.trait_name != conf_trait_leaf {
                continue;
            }
            let matching_member = machine_sources.iter().copied().find(|&(_, candidate)| {
                matches!(
                    candidate,
                    MachineSource::ConformanceMember {
                        conformance_item: item,
                        ..
                    } if item == conformance_item
                ) && context.machine_decl(candidate).is_some_and(|decl| {
                    decl.name.as_str(context.syntax) == boundary_spec.method_name
                        && !decl.type_parameters.is_empty()
                })
            });
            let Some((member_symbol, member_source)) = matching_member else {
                continue;
            };
            let already_planned = context.machine_plans.iter().any(|plan| {
                plan.source == member_source
                    && plan.synthetic_spec.is_some_and(|idx| {
                        context.synthetic_conformance_specs[idx].boundary_id
                            == boundary_spec.boundary_id
                    })
            });
            if already_planned {
                continue;
            }
            let synth_idx = context.synthetic_conformance_specs.len();
            context
                .synthetic_conformance_specs
                .push(super::context::SyntheticConformanceSpec {
                    type_args: boundary_spec.type_args.clone(),
                    const_overrides: boundary_spec.const_overrides.clone(),
                    boundary_id: boundary_spec.boundary_id,
                });
            let prev_overrides = std::mem::replace(
                &mut context.active_const_overrides,
                boundary_spec.const_overrides.clone(),
            );
            let plan_result = plan_machine_states(
                context,
                signatures,
                member_source,
                None,
                Some(synth_idx),
                member_symbol,
                false,
            );
            context.active_const_overrides = prev_overrides;
            plan_result?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_monomorphic_data_topological(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    symbol_id: u32,
    item_handle: ItemHandle,
    all_data_items: &[(u32, ItemHandle)],
    skipped_data_symbols: &[u32],
    visiting: &mut Vec<u32>,
    lowered: &mut Vec<(u32, ItemHandle)>,
) -> Checked<()> {
    if context.record_for_symbol(symbol_id).is_some()
        || skipped_data_symbols.contains(&symbol_id)
        || visiting.contains(&symbol_id)
    {
        return Ok(());
    }
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return Ok(());
    };
    if !definition.type_parameters.is_empty() {
        return Ok(());
    }
    visiting.push(symbol_id);

    // Collect referenced monomorphic Data symbols from fields/variants and lower them first
    // so every field/array/element type has a strictly smaller StructuralTypeId than this record.
    let mut dep_symbols: Vec<u32> = Vec::new();
    let members = context.syntax.items.data_members(definition.members);
    for member in members {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                collect_data_dep_symbols_in_type_ref(
                    context,
                    field.type_reference,
                    &mut dep_symbols,
                );
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    collect_data_dep_symbols_in_type_ref(
                        context,
                        field.type_reference,
                        &mut dep_symbols,
                    );
                }
            }
            _ => {}
        }
    }
    for dep_sym in dep_symbols {
        if dep_sym == symbol_id {
            continue;
        }
        if let Some(&(_, dep_handle)) = all_data_items.iter().find(|&&(sym, _)| sym == dep_sym) {
            lower_monomorphic_data_topological(
                context,
                bootstrap_machine,
                dep_sym,
                dep_handle,
                all_data_items,
                skipped_data_symbols,
                visiting,
                lowered,
            )?;
        }
    }

    let record_id = context.declare_data_record(bootstrap_machine, symbol_id, definition, &[])?;
    context.bind_symbol_record(symbol_id, record_id);
    visiting.pop();
    lowered.push((symbol_id, item_handle));
    Ok(())
}

fn collect_data_dep_symbols_in_type_ref(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<u32>,
) {
    if !type_ref.is_valid() {
        return;
    }
    if let Some(type_id) = context.type_reference_type(type_ref) {
        collect_data_dep_symbols_in_type_id(context, type_id, out);
    }
}

fn collect_data_dep_symbols_in_type_id(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    out: &mut Vec<u32>,
) {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::Data => {
            if !out.contains(&row.data_first) {
                out.push(row.data_first);
            }
        }
        typed_trees::side_table::TypeKind::Array
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Reference => {
            if let Some(inner) = TypeId::new(row.data_first) {
                collect_data_dep_symbols_in_type_id(context, inner, out);
            }
        }
        typed_trees::side_table::TypeKind::Tuple => {
            let args: Vec<u32> = context
                .typed
                .type_pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            for raw in args {
                if let Some(elem) = TypeId::new(raw) {
                    collect_data_dep_symbols_in_type_id(context, elem, out);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn index_item_tree(
    context: &mut SideTableContext<'_>,
    item_handle: ItemHandle,
    in_generic_scope: bool,
    in_conformance_member: bool,
    data_items: &mut Vec<(u32, ItemHandle)>,
    machine_sources: &mut Vec<(u32, MachineSource)>,
    boundary_items: &mut Vec<(u32, ItemHandle)>,
    nested_in_generic: &mut Vec<ItemHandle>,
    nested_in_conformance: &mut Vec<ItemHandle>,
) {
    let symbol_id = context
        .resolved
        .item_symbol(context.dense_index, item_handle)
        .map(|symbol| symbol.raw())
        .unwrap_or(0);
    if symbol_id != 0 {
        context.bind_symbol_item(symbol_id, item_handle);
    }

    match context.syntax.items.item(item_handle) {
        Item::Data(_) => {
            if symbol_id != 0 {
                data_items.push((symbol_id, item_handle));
            }
        }
        Item::Domain(domain_def) => {
            let domain_name = domain_def.name.as_str(context.syntax).to_owned();
            context.bind_domain(symbol_id, domain_name, item_handle);
        }
        Item::Const(const_def) => {
            let const_name = const_def.name.as_str(context.syntax).to_owned();
            context.bind_const_item(const_name, item_handle);
        }
        Item::TypeAlias(alias) => {
            let expansion = alias.expansion;
            if expansion.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Callable { signature } =
                    context.syntax.type_references.type_reference(expansion)
                && let Some(type_id) = context.type_reference_type(expansion)
            {
                context.bind_callable_signature(type_id, *signature);
            }
        }
        Item::Machine(machine_decl) => {
            if in_generic_scope {
                nested_in_generic.push(item_handle);
            }
            if in_conformance_member {
                nested_in_conformance.push(item_handle);
            }
            if machine_decl.bodyless || machine_decl.boundary {
                boundary_items.push((symbol_id, item_handle));
            } else if symbol_id != 0 || in_conformance_member {
                machine_sources.push((symbol_id, MachineSource::Item(item_handle)));
            }
            let child_generic = in_generic_scope || !machine_decl.type_parameters.is_empty();
            let nested_handles: Vec<ItemHandle> = machine_decl.nested_machines.handles().collect();
            for nested_handle in nested_handles {
                index_item_tree(
                    context,
                    nested_handle,
                    child_generic,
                    in_conformance_member,
                    data_items,
                    machine_sources,
                    boundary_items,
                    nested_in_generic,
                    nested_in_conformance,
                );
            }
        }
        Item::Conformance(conformance) => {
            let member_count = context
                .syntax
                .items
                .conformance_members(conformance.members)
                .len();
            for member_index in 0..member_count {
                let member = &context
                    .syntax
                    .items
                    .conformance_members(conformance.members)[member_index];
                let member_machine = match member {
                    ConformanceMember::Machine(machine_decl)
                    | ConformanceMember::TraitDefault {
                        machine: machine_decl,
                        ..
                    }
                    | ConformanceMember::Synthesized(machine_decl) => Some(machine_decl),
                    ConformanceMember::Selection { .. } => None,
                };
                if let Some(machine_decl) = member_machine {
                    let member_source = MachineSource::ConformanceMember {
                        conformance_item: item_handle,
                        member_index,
                    };
                    let member_symbol = context
                        .resolved
                        .conformance_member_symbol(symbol_id, member_index);
                    if let Some(member) = member_symbol {
                        context.bind_conformance_member(member.raw(), item_handle, member_index);
                    }
                    if symbol_id != 0 && member_count == 1 {
                        context.bind_conformance_member(symbol_id, item_handle, member_index);
                    }
                    let child_generic =
                        in_generic_scope || !machine_decl.type_parameters.is_empty();
                    let nested_handles: Vec<ItemHandle> =
                        machine_decl.nested_machines.handles().collect();
                    for nested_handle in nested_handles {
                        index_item_tree(
                            context,
                            nested_handle,
                            child_generic,
                            true,
                            data_items,
                            machine_sources,
                            boundary_items,
                            nested_in_generic,
                            nested_in_conformance,
                        );
                    }
                    machine_sources.push((
                        member_symbol.map_or(0, |member| member.raw()),
                        member_source,
                    ));
                }
            }
        }
        _ => {}
    }
}

pub(super) fn needs_static_arguments(
    context: &SideTableContext<'_>,
    machine: &syntax_trees::item::Machine,
) -> bool {
    context
        .syntax
        .items
        .type_parameters(machine.type_parameters)
        .iter()
        .any(|parameter| {
            !matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            )
        })
}

/// Retain the declaring source of a nominal cleanup. A standalone file has no
/// admitted package graph, so use its own captured revision and logical path.
pub(super) fn qualify_cleanup_owners(
    context: &mut SideTableContext<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    machine: MachineId,
) -> Checked<()> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let missing = || {
        refuse(
            machine,
            Construct::Machine,
            Unserved::Type("missing nominal cleanup source owner"),
        )
    };
    for &handle in &context.syntax.roots.items {
        let Item::Data(definition) = context.syntax.items.item(handle) else {
            continue;
        };
        if definition.cleanup_selection.is_none() {
            continue;
        }
        let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
            continue;
        };
        let Some(record) = context
            .record_for_symbol(symbol.raw())
            .and_then(|id| context.records.get_mut(id))
        else {
            continue;
        };
        let Some(cleanup) = &mut record.cleanup else {
            continue;
        };
        let source = definition.name.source_span().source_id;
        let file = sources.get(source).ok_or_else(missing)?;
        let owner = if let Some(package) = file.package_identity {
            byte_atom(OwnerForm::Package, &package.digest())
        } else if file.origin.is_toolchain() {
            byte_atom(
                OwnerForm::ToolchainSource,
                &sources
                    .toolchain_source_identity_digest(source)
                    .map_err(|_| missing())?,
            )
        } else {
            byte_atom(
                OwnerForm::Package,
                &sources.content_digest(source).ok_or_else(missing)?,
            )
        };
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(|_| missing())?,
            definition.name.as_str(context.syntax)
        );
        let identity = compound(NameForm::Nominal, [owner, atom(Label::Path, &path)]);
        cleanup.declaration_identity = identity.clone();
        record.identity = identity;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn plan_machine_states(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    source: MachineSource,
    spec_id: Option<SpecId>,
    synthetic_spec: Option<usize>,
    declaration_symbol_id: u32,
    is_monomorphic: bool,
) -> Checked<()> {
    let Some(machine_decl) = context.machine_decl(source) else {
        return Ok(());
    };
    if machine_decl.bodyless || machine_decl.boundary {
        return Ok(());
    }
    if super::contracts::content::is_projection(context, machine_decl)
        || super::views::is_plan(context, source)
    {
        return Ok(());
    }
    let states = context.syntax.items.state_handles(machine_decl.states);
    if super::structural_laws::lower(
        context,
        machine_decl,
        declaration_symbol_id,
        MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id"),
    )? {
        return Ok(());
    }
    let state_count = states.len().max(1);
    let machine_name = machine_decl.name.as_str(context.syntax).to_owned();

    for state_index in 0..state_count {
        let machine_id = MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
        let state = context.machine_state(source, state_index);
        let mut signature = lower_machine_signature(
            context,
            machine_id,
            spec_id,
            synthetic_spec,
            declaration_symbol_id,
            machine_decl,
            state,
        )?;
        if let Some(conformance_item) = source.conformance() {
            validate_conformance_member_crash_ceiling(
                context,
                machine_id,
                conformance_item,
                &machine_name,
                &signature.crashes,
                crate::SourceOrigin::of(machine_decl.name.source_span()),
            )?;
            if let Some(reaches_span) =
                boundary_trait_method_reaches(context, conformance_item, &machine_name)
                && !reaches_span.is_empty()
            {
                let mut services = context.lower_service_reaches(reaches_span);
                match &mut signature.reaches {
                    Ceiling::Authored(existing) => {
                        for service in services {
                            if !existing.contains(&service) {
                                existing.push(service);
                            }
                        }
                    }
                    Ceiling::Inferred => {
                        services.sort_unstable();
                        services.dedup();
                        signature.reaches = Ceiling::Authored(services);
                    }
                }
            }
        }
        let pushed_id = signatures.push(signature);
        debug_assert_eq!(pushed_id, machine_id);

        if state_index == 0 {
            if let Some(spec) = spec_id {
                context.bind_spec_machine(spec, machine_id);
            }
            if is_monomorphic && declaration_symbol_id != 0 {
                context.bind_symbol_machine(declaration_symbol_id, machine_id);
            }
            if is_monomorphic && let MachineSource::Item(item_handle) = source {
                context.bind_item_machine(item_handle, machine_id);
            }
            // Inherited bodies are addressable only through their closed
            // specialization. They do not introduce a free machine name.
            if !matches!(source, MachineSource::TraitDefault { .. }) {
                context.bind_machine_name(machine_name.clone(), machine_id);
            }
            if let MachineSource::ConformanceMember {
                conformance_item, ..
            } = source
            {
                context.bind_method_machine(machine_name.clone(), machine_id);
                if let Item::Conformance(conformance) = context.syntax.items.item(conformance_item)
                    && let Some(ref alias_ident) = conformance.alias
                {
                    let qualifier = alias_ident.as_str(context.syntax).to_owned();
                    if !qualifier.is_empty() {
                        context.bind_qualified_method_machine(
                            qualifier,
                            machine_name.clone(),
                            machine_id,
                        );
                    }
                }
            }
        }
        if let Some(state_node) = state {
            let state_name = state_node.name.as_str(context.syntax).to_owned();
            context.bind_state_machine(source, spec_id, state_name, machine_id);
        }
        context.machine_plans.push(LoweredMachinePlan {
            machine_id,
            spec_id,
            synthetic_spec,
            source,
            state_index,
        });
    }
    Ok(())
}

fn parameter_carrier(context: &SideTableContext<'_>, concrete_type_id: TypeId) -> TypeId {
    // A direct mutable slice parameter carries borrow access on the
    // parameter itself rather than inside the slice type (canonical
    // `ElementView { access: None }` / `BorrowedView { access: None }`),
    // matching `terminal_semantics::view_descriptor_parameter` and
    // native `target-lowering` ABI expectations.
    if context.slice_reference_access(concrete_type_id)
        == Some(language_core::ReferenceAccess::Mutable)
        && let Some(ref_row) = context.typed.type_pool.row(concrete_type_id)
        && let Some(inner_slice_id) = TypeId::new(ref_row.data_first)
    {
        inner_slice_id
    } else {
        concrete_type_id
    }
}

fn lower_machine_signature(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    spec_id: Option<SpecId>,
    synthetic_spec: Option<usize>,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
    state: Option<&State>,
) -> Checked<Signature> {
    let prev_active_tparams = context.active_type_parameters;
    context.active_type_parameters = Some(context.effective_machine_type_parameters(machine_decl));
    let result = lower_machine_signature_inner(
        context,
        machine_id,
        machine_decl,
        declaration_symbol_id,
        state,
        spec_id,
        synthetic_spec,
    );
    context.active_type_parameters = prev_active_tparams;
    result
}

#[allow(clippy::too_many_arguments)]
fn lower_machine_signature_inner(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    declaration_symbol_id: u32,
    state: Option<&State>,
    spec_id: Option<SpecId>,
    synthetic_spec: Option<usize>,
) -> Checked<Signature> {
    let spec_type_args: Vec<u32> = if let Some(id) = spec_id {
        context.prepared.specialization_type_args(id).to_vec()
    } else if let Some(synth_idx) = synthetic_spec {
        context
            .synthetic_conformance_specs
            .get(synth_idx)
            .map(|spec| spec.type_args.clone())
            .unwrap_or_default()
    } else {
        Vec::new()
    };

    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = state {
        let param_handles = context.syntax.items.state_parameters(state.parameters);
        for &param_handle in param_handles {
            let param = context.syntax.items.state_parameter(param_handle);
            if super::indexed::family(context, param.type_reference).is_some() {
                if param.relevance != language_core::BindingRelevance::Erased {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("runtime use of indexed evidence"),
                    ));
                }
                erased.push(parameters.len());
                parameters.push(crate::body::ValueType::plain(
                    semantic_vocabulary::ScalarType::Boolean,
                ));
                continue;
            }
            let raw_type_id = context
                .type_reference_type(param.type_reference)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("parameter missing TypeId in TypedSideTable"),
                    )
                })?;
            let concrete_type_id = resolve_machine_type_param_reference(
                context,
                machine_decl,
                param.type_reference,
                raw_type_id,
                &spec_type_args,
            );
            let parameter_type_id = parameter_carrier(context, concrete_type_id);
            let Some(mut value_type) = context.lower_type_for_reference(
                machine_id,
                param.type_reference,
                parameter_type_id,
                &spec_type_args,
            )?
            else {
                // Zero-sized unit parameter (`()`) carries no runtime storage slot
                // (e.g. reflection compiler primitives `callable(declaration: ())`).
                continue;
            };
            if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(param.type_reference)
            {
                qualification.policy = Some(policy);
            }
            let position = parameters.len();
            let syntax_ref_info = match context
                .syntax
                .type_references
                .type_reference(param.type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    let referent = if matches!(
                        context.syntax.type_references.type_reference(*referee),
                        syntax_trees::types::TypeReferenceNode::Slice { .. }
                    ) {
                        BorrowedReferent::Slice
                    } else {
                        BorrowedReferent::Value
                    };
                    Some((*access, referent))
                }
                _ => None,
            };
            let ref_info = syntax_ref_info.or_else(|| {
                context
                    .reference_access(concrete_type_id)
                    .map(|access| (access, BorrowedReferent::Value))
                    .or_else(|| {
                        context
                            .slice_reference_access(concrete_type_id)
                            .map(|access| (access, BorrowedReferent::Slice))
                    })
            });
            if let Some((access, referent)) = ref_info {
                let home = if referent == BorrowedReferent::Slice {
                    None
                } else {
                    match value_type {
                        crate::body::ValueType::Scalar(scalar, qualification) => {
                            // Recursive transfers locate the borrowed home by structural ID.
                            context.intern_scalar_element_record(scalar, qualification);
                            Some(format!("{scalar:?}"))
                        }
                        crate::body::ValueType::Record(..) | crate::body::ValueType::Rigid(_) => {
                            None
                        }
                    }
                };
                borrowed.push(Borrowed {
                    position,
                    proof_fields: Vec::new(),
                    access,
                    referent,
                    regions: Regions::NONE,
                    home,
                });
            }
            if param.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
        }
        // Append runtime `TypeParameterKind::Value` binders (e.g. `machine read_at<Index: u32>`)
        // as trailing runtime formals so callers pass runtime locals/fields/literals and Stage 06
        // checks `requires`/`ensures` contracts over the exact runtime parameter slot.
        let type_params = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        for type_param in type_params {
            let syntax_trees::item::TypeParameterKind::Value { type_reference } = type_param.kind
            else {
                continue;
            };
            let raw_type_id = context.type_reference_type(type_reference).ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Parameter(
                        "runtime value type parameter missing TypeId in TypedSideTable",
                    ),
                )
            })?;
            let concrete_type_id = resolve_machine_type_param_reference(
                context,
                machine_decl,
                type_reference,
                raw_type_id,
                &spec_type_args,
            );
            if let Some(mut value_type) = context.lower_type_for_reference(
                machine_id,
                type_reference,
                concrete_type_id,
                &spec_type_args,
            )? {
                if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
                    && qualification.policy.is_none()
                    && let Some(policy) = context.policy_for_type_reference(type_reference)
                {
                    qualification.policy = Some(policy);
                }
                parameters.push(value_type);
            }
        }
    } else if declaration_symbol_id != 0
        && let Some(machine_type_id) = context.typed.symbol_type(declaration_symbol_id - 1)
        && let Some(row) = context.typed.type_pool.row(machine_type_id)
        && row.kind == typed_trees::side_table::TypeKind::Machine
    {
        let raw_params: Vec<u32> = context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        for raw_param_ty in raw_params {
            if let Some(param_ty) = TypeId::new(raw_param_ty) {
                let concrete = substitute_generic_param_type(context, param_ty, &spec_type_args);
                if let Some(value_type) =
                    context.lower_type(machine_id, concrete, &spec_type_args)?
                {
                    parameters.push(value_type);
                }
            }
        }
    }

    let result = if let Some(state) = state {
        if state.return_type.is_valid() {
            let raw_return_type =
                context
                    .type_reference_type(state.return_type)
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("machine return type missing TypeId in TypedSideTable"),
                        )
                    })?;
            let concrete = resolve_machine_type_param_reference(
                context,
                machine_decl,
                state.return_type,
                raw_return_type,
                &spec_type_args,
            );
            let mut return_type = context.lower_type_for_reference(
                machine_id,
                state.return_type,
                concrete,
                &spec_type_args,
            )?;
            if let Some(crate::body::ValueType::Scalar(_, ref mut qualification)) = return_type
                && qualification.policy.is_none()
                && let Some(policy) = context.policy_for_type_reference(state.return_type)
            {
                qualification.policy = Some(policy);
            }
            let is_slice_or_ref_record = matches!(
                return_type,
                Some(crate::body::ValueType::Record(rec_id, _, _))
                    if matches!(
                        context.records.get(rec_id).map(|rec| &rec.shape),
                        Some(
                            StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            ) | StorageShape::ElementView { .. }
                                | StorageShape::Reference { .. }
                        )
                    )
            );
            let syntax_return_ref_access = match context
                .syntax
                .type_references
                .type_reference(state.return_type)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } if !matches!(
                    context.syntax.type_references.type_reference(*referee),
                    syntax_trees::types::TypeReferenceNode::Slice { .. }
                ) =>
                {
                    Some(*access)
                }
                _ => None,
            };
            if !is_slice_or_ref_record
                && let Some(referent_ty) = return_type
                && let Some(ref_access) =
                    syntax_return_ref_access.or_else(|| context.reference_access(concrete))
            {
                let structural_access = match ref_access {
                    language_core::ReferenceAccess::Shared => {
                        terminal_psi::StructuralAccess::SharedBorrow
                    }
                    language_core::ReferenceAccess::Mutable => {
                        terminal_psi::StructuralAccess::MutableBorrow
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        terminal_psi::StructuralAccess::WriteOnlyBorrow
                    }
                };
                let ref_record_id =
                    context.intern_reference_record(machine_id, referent_ty, structural_access)?;
                return_type = Some(crate::body::ValueType::Record(
                    ref_record_id,
                    referent_ty.qualification(),
                    Regions::NONE,
                ));
            }
            return_type
        } else {
            None
        }
    } else {
        None
    };

    let crashes = if machine_decl.declares_no_crash_route || machine_decl.is_public {
        CrashCeiling::Authored(Vec::new())
    } else {
        CrashCeiling::Inferred
    };

    let callback_machines: Vec<&Machine> = spec_type_args
        .iter()
        .copied()
        .filter(|&raw_arg| (raw_arg & 0x4000_0000) != 0)
        .filter_map(|tag| super::contracts::find_machine_by_fnv_tag(context, tag))
        .collect();

    let is_nested_spec = spec_id
        .and_then(|spec| context.prepared.specs.get(spec.zero_based_index()))
        .is_some_and(|entry| entry.is_nested);

    let termination = if machine_decl.terminates_guarantee
        || !machine_decl.ranking_subjects.is_empty()
        || (!is_nested_spec
            && machine_decl.nested_machines.is_empty()
            && !callback_machines.is_empty()
            && callback_machines.iter().all(|m| m.terminates_guarantee))
    {
        Termination::Promised
    } else {
        Termination::Silent
    };

    let specialized_suspends = machine_decl.suspends
        && (callback_machines.is_empty() || callback_machines.iter().any(|m| m.suspends));
    let specialized_blocks = machine_decl.blocks
        && (callback_machines.is_empty() || callback_machines.iter().any(|m| m.blocks));
    let has_callback_machines = !callback_machines.is_empty();
    let any_callback_crashes = callback_machines.iter().any(|callback| {
        context
            .syntax
            .items
            .capability_contracts(callback.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    syntax_trees::item::CapabilityContractKind::Crashes { .. }
                )
            })
    });

    // Omission means Never for every machine, including private helpers.
    // A missing refinement clause inherits its base contract separately.
    let operational = OperationalCeilings {
        suspension: Some(specialized_suspends),
        blocking: Some(specialized_blocks),
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    let invokes = if !machine_decl.is_public || !machine_decl.invokes.is_empty() {
        Ceiling::Inferred
    } else {
        Ceiling::Authored(Vec::new())
    };

    // An exported body publishes the reach inferred from its calls. Only an
    // explicit `reaches none` or a closed public declaration fixes an empty row.
    let reaches = if !machine_decl.service_reaches.is_empty() {
        Ceiling::Authored(context.lower_service_reaches(machine_decl.service_reaches))
    } else if !machine_decl.service_reach_keyword_source_spans.is_empty()
        || (machine_decl.is_public && (machine_decl.bodyless || machine_decl.boundary))
    {
        Ceiling::Authored(Vec::new())
    } else {
        Ceiling::Inferred
    };

    let mut signature = Signature {
        operational,
        parameters,
        erased,
        borrowed,
        result,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        crashes,
        reaches,
        invokes,
        termination,
        ranking: None,
    };
    lower_machine_contracts(
        context,
        machine_id,
        &spec_type_args,
        machine_decl,
        state,
        &mut signature,
    )?;
    // When a private generic machine specializes `const Callback` parameter(s) and only
    // declares optional crash routes (`crashes? Abort`, not `must_crash`), narrow to
    // `CrashCeiling::Inferred` if none of the supplied callbacks declare crash routes.
    // Stage 06 still proves the specialized body's actual crash routes fail-closed.
    if !machine_decl.is_public
        && !signature.operational.must_crash
        && has_callback_machines
        && !any_callback_crashes
        && matches!(signature.crashes, CrashCeiling::Authored(ref routes) if !routes.is_empty())
    {
        signature.crashes = CrashCeiling::Inferred;
    }
    Ok(signature)
}

/// Extracts an authored arithmetic policy (`Wrapping`, `Saturating`) from a
/// `TypeReferenceNode::Constrained` annotation, including module-qualified names
/// such as `|numeric_policy|::Wrapping` and `|numeric_policy|::Saturating`.
pub(crate) fn policy_for_type_reference_qualified(
    context: &SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<crate::body::Policy> {
    if !type_reference.is_valid() {
        return None;
    }
    let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } = context
        .syntax
        .type_references
        .type_reference(type_reference)
    else {
        return None;
    };
    context
        .syntax
        .type_references
        .constraints(*constraints)
        .iter()
        .find_map(|constraint| {
            let raw = constraint.name.as_str(context.syntax);
            let leaf = raw.rsplit("::").next().unwrap_or(raw);
            match leaf {
                "Wrapping" => Some(crate::body::Policy::Wrapping),
                "Saturating" => Some(crate::body::Policy::Saturating),
                _ => None,
            }
        })
}

/// Resolves a machine parameter or return `TypeReferenceHandle` against the machine's
/// own declared `type_parameters` and `spec_type_args`.
///
/// Stage 03 currently interns every `TypeKind::GenericParam` with `data_second = 0`
/// (storing the symbol id in `data_first`), so positional indexing by `data_second`
/// aliases every generic parameter (`Context`, `B`, ...) onto `spec_type_args[0]`.
/// Matching the written parameter name against `machine_decl.type_parameters` recovers
/// the exact ordinal for both direct (`Context`) and borrowed (`@Context` / `@mutable Context`)
/// formal references before falling back to `substitute_generic_param_type`.
fn resolve_machine_type_param_reference(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    type_reference: syntax_trees::types::TypeReferenceHandle,
    raw_type_id: TypeId,
    spec_type_args: &[u32],
) -> TypeId {
    if !spec_type_args.is_empty() && type_reference.is_valid() {
        let machine_tparams = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        if !machine_tparams.is_empty() {
            // Default specializations store the applied trait first and the
            // method's own parameters last. A method-local ordinal starts at zero.
            let method_args =
                if context.defaults.iter().any(|entry| {
                    entry.machine.name.source_span() == machine_decl.name.source_span()
                }) {
                    &spec_type_args[spec_type_args.len().saturating_sub(machine_tparams.len())..]
                } else {
                    spec_type_args
                };
            let target_ref = match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => *referee,
                _ => type_reference,
            };
            if let syntax_trees::types::TypeReferenceNode::Named(ident) =
                context.syntax.type_references.type_reference(target_ref)
            {
                let name = ident.as_str(context.syntax);
                if let Some(ordinal) = machine_tparams
                    .iter()
                    .position(|tp| tp.name.as_str(context.syntax) == name)
                    && let Some(&raw_arg) = method_args.get(ordinal)
                    && let Some(arg_type) = TypeId::new(raw_arg)
                {
                    return arg_type;
                }
            }
        }
    }
    substitute_generic_param_type(context, raw_type_id, spec_type_args)
}

/// Substitutes a `TypeKind::GenericParam` row using the specialization's concrete `type_args`
/// when available (0-based parameter ordinal stored in `data_second`).
pub(crate) fn substitute_generic_param_type(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
) -> TypeId {
    if spec_type_args.is_empty() {
        return type_id;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return type_id;
    };
    if row.kind == typed_trees::side_table::TypeKind::GenericParam
        && let Some(&raw_arg) = spec_type_args.get(row.data_second as usize)
        && let Some(arg_type) = TypeId::new(raw_arg)
    {
        return arg_type;
    }
    type_id
}

/// Returns `true` for proof-only directly recursive inductive types (such as `core/math/nat.omg`'s
/// `data Nat { case Zero; case Succ(prev: Nat); }`) that have no runtime Terminal Psi layout.
pub(super) fn is_directly_recursive_proof_data(
    context: &SideTableContext<'_>,
    data_symbol_id: u32,
    definition: &syntax_trees::item::DataDefinition,
) -> bool {
    let data_name = definition.name.as_str(context.syntax);
    let members = context.syntax.items.data_members(definition.members);
    for member in members {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                if type_ref_mentions_self_data(
                    context,
                    field.type_reference,
                    data_symbol_id,
                    data_name,
                ) {
                    return true;
                }
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    if type_ref_mentions_self_data(
                        context,
                        field.type_reference,
                        data_symbol_id,
                        data_name,
                    ) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn type_ref_mentions_self_data(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    data_symbol_id: u32,
    data_name: &str,
) -> bool {
    if !type_ref.is_valid() {
        return false;
    }
    if let Some(type_id) = context.type_reference_type(type_ref)
        && let Some(row) = context.typed.type_pool.row(type_id)
        && row.kind == typed_trees::side_table::TypeKind::Data
        && row.data_first == data_symbol_id
    {
        return true;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            ident.as_str(context.syntax) == data_name
        }
        _ => false,
    }
}

fn data_references_any_symbol(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::DataDefinition,
    symbols: &[u32],
) -> bool {
    if symbols.is_empty() {
        return false;
    }
    let type_ref_hits = |type_ref: syntax_trees::types::TypeReferenceHandle| -> bool {
        if !type_ref.is_valid() {
            return false;
        }
        if let Some(type_id) = context.type_reference_type(type_ref)
            && let Some(row) = context.typed.type_pool.row(type_id)
            && row.kind == typed_trees::side_table::TypeKind::Data
            && symbols.contains(&row.data_first)
        {
            return true;
        }
        false
    };
    for member in context.syntax.items.data_members(definition.members) {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                if type_ref_hits(field.type_reference) {
                    return true;
                }
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    if type_ref_hits(field.type_reference) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Collects all `MachineSource`s transitively reachable from `entry_specialization` so
/// preloaded bundled `core/` proof-only machines (e.g. `core/math/nat.omg` lemmas) are not
/// lowered into the user module.
struct ReachableProgramInfo {
    inactive_specs: Vec<bool>,
    sources: Vec<MachineSource>,
    symbols: Vec<u32>,
    names: Vec<String>,
    qualified: Vec<(String, String)>,
}

impl ReachableProgramInfo {
    fn references_boundary_machine(&self, symbol_id: u32, name: &str) -> bool {
        if symbol_id != 0 && self.symbols.contains(&symbol_id) {
            return true;
        }
        let suffix = format!("::{name}");
        self.names.iter().any(|entry| {
            entry == name || entry.rsplit("::").next() == Some(name) || entry.ends_with(&suffix)
        }) || self.qualified.iter().any(|(qual, member)| {
            member == name || {
                let combined = format!("{qual}::{member}");
                combined == name || combined.ends_with(&suffix)
            }
        })
    }

    fn references_boundary_trait_method(&self, trait_name: &str, method_name: &str) -> bool {
        let qualified = format!("{trait_name}::{method_name}");
        self.qualified.iter().any(|(qual, member)| {
            member == method_name
                && (qual == trait_name || qual.rsplit("::").next() == Some(trait_name))
        }) || self
            .names
            .iter()
            .any(|entry| entry == &qualified || entry.ends_with(&format!("::{qualified}")))
    }
}

/// Only an operator trait bound to the selected const argument can justify
/// an index equality. Reachability and index matching must agree on its owner.
pub(super) fn operator_supplier<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    parameter: &syntax_trees::item::TypeParameter,
    argument: u32,
) -> Option<(ItemHandle, &'syntax syntax_trees::item::TraitDefinition)> {
    if argument & 0xc000_0000 != 0x4000_0000 {
        return None;
    }
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind else {
        return None;
    };
    let syntax_trees::types::TypeReferenceNode::Named(bound) =
        syntax.type_references.type_reference(type_reference)
    else {
        return None;
    };
    let mut definitions = syntax.root_items().filter_map(|item| match item {
        Item::Trait(definition) if definition.name.as_str(syntax) == bound.as_str(syntax) => {
            Some(definition)
        }
        _ => None,
    });
    let definition = definitions.next()?;
    if definitions.next().is_some()
        || !syntax
            .items
            .state_signatures(definition.machines)
            .iter()
            .any(|&method| syntax.items.state_signature(method).spelling.is_some())
    {
        return None;
    }
    let mut conformances = syntax.root_item_handles().iter().copied().filter(|&handle| {
        matches!(syntax.items.item(handle), Item::Conformance(conf)
            if conf.trait_name.as_str(syntax) == definition.name.as_str(syntax)
                && conf.alias.as_ref().is_some_and(|alias| super::contracts::fnv1a_static_tag(alias.as_str(syntax)) == argument))
    });
    let conformance = conformances.next()?;
    conformances
        .next()
        .is_none()
        .then_some((conformance, definition))
}

fn collect_reachable_machine_sources(
    context: &SideTableContext<'_>,
    entry_spec: Option<SpecId>,
    primary_source_id: Option<source_text::SourceId>,
    all_sources: &[(u32, MachineSource)],
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    seed_primary_file: bool,
) -> ReachableProgramInfo {
    let mut reachable: Vec<MachineSource> = Vec::new();
    let mut worklist: Vec<MachineSource> = Vec::new();
    let mut all_symbols: Vec<u32> = Vec::new();
    let mut all_names: Vec<String> = Vec::new();
    let mut all_qualified: Vec<(String, String)> = Vec::new();

    let mut seed_source_id = primary_source_id;
    if let Some(spec) = entry_spec
        && let Some(entry_row) = context.prepared.specs.get(spec.zero_based_index())
        && let Some(entry_source) =
            context.machine_source_for_symbol(entry_row.declaration_symbol_id)
    {
        reachable.push(entry_source);
        worklist.push(entry_source);
        if seed_source_id.is_none()
            && let Some(entry_decl) = context.machine_decl(entry_source)
        {
            seed_source_id = Some(entry_decl.name.source_span().source_id);
        }
        // Also seed any static callback machines passed as FNV-1a tags in `entry_spec`'s
        // type arguments (e.g. `const BOUND = |compact_binary|::scalar_bound::<inspect>()`).
        for &raw_arg in context.prepared.specialization_type_args(spec) {
            if (raw_arg & 0x4000_0000) != 0
                && let Some(cb_decl) = super::contracts::find_machine_by_fnv_tag(context, raw_arg)
            {
                let cb_name = cb_decl.name.as_str(context.syntax);
                let cb_span = cb_decl.name.source_span();
                for &(_, candidate) in all_sources {
                    if let Some(cand_decl) = context.machine_decl(candidate)
                        && cand_decl.name.as_str(context.syntax) == cb_name
                        && cand_decl.name.source_span() == cb_span
                        && !reachable.contains(&candidate)
                    {
                        reachable.push(candidate);
                        worklist.push(candidate);
                    }
                }
            }
        }
    }
    // Seed all machines declared in the primary user file so every authored user machine
    // (including uncalled helpers and negative-test targets without `main`) stays checked.
    // For explicit compile-time entry invocations (`entry_spec.is_some()`), keep reachability
    // rooted strictly at `entry_spec` and its transitive callees/callbacks.
    if seed_primary_file && let Some(entry_source_id) = seed_source_id {
        for &(_, candidate) in all_sources {
            if let Some(cand_decl) = context.machine_decl(candidate)
                && cand_decl.name.source_span().source_id == entry_source_id
                && !reachable.contains(&candidate)
            {
                reachable.push(candidate);
                worklist.push(candidate);
            }
        }
    }
    // Seed any explicitly requested extra root symbols (e.g. target entry calling policies).
    for &extra_symbol in extra_root_symbols {
        if let Some(extra_source) = context.machine_source_for_symbol(extra_symbol)
            && !reachable.contains(&extra_source)
        {
            reachable.push(extra_source);
            worklist.push(extra_source);
        }
    }
    // Explicit providers are roots. A dependency default enters the worklist
    // when its service is used, including from another provider.
    let mut default_items = Vec::new();
    for &(conformance_symbol, explicit) in provider_conformance_symbols {
        if !explicit {
            if let Some(item) = context.item_for_symbol(conformance_symbol) {
                default_items.push(item);
            }
            continue;
        }
        if let Some(item_handle) = context.item_for_symbol(conformance_symbol)
            && matches!(context.syntax.items.item(item_handle), Item::Conformance(_))
        {
            for &(_, candidate) in all_sources {
                if matches!(
                    candidate,
                    MachineSource::ConformanceMember {
                        conformance_item, ..
                    } if conformance_item == item_handle
                ) && !reachable.contains(&candidate)
                {
                    reachable.push(candidate);
                    worklist.push(candidate);
                }
            }
        }
    }
    // Seed monomorphic operator machines (`machine == ...`) and data cleanup machines
    // (`data T dropped by drop_t`) so they are not pruned as unreachable when lowering
    // from an explicit entry specialization.
    let mut cleanup_names: Vec<String> = Vec::new();
    for item in context.syntax.root_items() {
        if let Item::Data(definition) = item
            && let Some(ref cleanup_selection) = definition.cleanup_selection
        {
            let full_path: String = cleanup_selection
                .path
                .iter()
                .map(|ident| ident.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            if !full_path.is_empty() && !cleanup_names.contains(&full_path) {
                cleanup_names.push(full_path);
            }
            if let Some(last) = cleanup_selection.path.last() {
                let leaf = last.as_str(context.syntax).to_owned();
                if !leaf.is_empty() && !cleanup_names.contains(&leaf) {
                    cleanup_names.push(leaf);
                }
            }
        }
    }
    for &(_, candidate) in all_sources {
        if let Some(cand_decl) = context.machine_decl(candidate)
            && cand_decl.type_parameters.is_empty()
            && !reachable.contains(&candidate)
        {
            let is_operator_in_primary = cand_decl.spelling.is_some()
                && seed_source_id.is_none_or(|sid| cand_decl.name.source_span().source_id == sid);
            let cand_name = cand_decl.name.as_str(context.syntax);
            let is_cleanup = cleanup_names.iter().any(|name| name == cand_name);
            if is_operator_in_primary || is_cleanup {
                reachable.push(candidate);
                worklist.push(candidate);
            }
        }
    }

    if reachable.is_empty() {
        return ReachableProgramInfo {
            inactive_specs: Vec::new(),
            sources: all_sources.iter().map(|&(_, src)| src).collect(),
            symbols: Vec::new(),
            names: Vec::new(),
            qualified: Vec::new(),
        };
    }

    let enqueue = |src: MachineSource,
                   reachable: &mut Vec<MachineSource>,
                   worklist: &mut Vec<MachineSource>| {
        if !reachable.contains(&src) {
            reachable.push(src);
            worklist.push(src);
        }
    };

    let count = if default_items.is_empty() {
        0
    } else {
        context.prepared.specialization_count()
    };
    let mut visited = vec![false; count];
    let mut inactive_specs = vec![false; count];
    let mut edges = vec![Vec::new(); count];
    if count > 0 {
        for call in &context.prepared.closed_calls {
            if let prepared_source::side_table::PreparedCallTarget::Machine { spec_id } =
                call.target
            {
                let next = spec_id.zero_based_index();
                edges[call.caller_spec.zero_based_index()].push(next);
                inactive_specs[next] = true;
            }
        }
    }
    while let Some(source) = worklist.pop() {
        let Some(machine_decl) = context.machine_decl(source) else {
            continue;
        };
        // Only follow concrete dispatch edges from a live application. In
        // particular, a shared generic helper may have other specializations
        // for defaults selected by entirely different target packages.
        if !inactive_specs.is_empty() {
            let mut pending = Vec::new();
            for (slot, spec) in context.prepared.specs.iter().enumerate() {
                if (spec.type_args.is_empty() || Some(SpecId::from_zero_based(slot)) == entry_spec)
                    && context.machine_source_for_symbol(spec.declaration_symbol_id) == Some(source)
                {
                    pending.push(slot);
                }
            }
            while let Some(slot) = pending.pop() {
                if std::mem::replace(&mut visited[slot], true) {
                    continue;
                }
                inactive_specs[slot] = false;
                for &next in &edges[slot] {
                    pending.push(next);
                    let symbol = context.prepared.specs[next].declaration_symbol_id;
                    if let Some(target) = context.machine_source_for_symbol(symbol) {
                        enqueue(target, &mut reachable, &mut worklist);
                    }
                }
            }
        }
        // Any static callback machine passed as an FNV-1a tag in a specialization of this
        // reachable machine (e.g. `scalar_bound::<inspect>`, `compact_length_field::<Measure, Write>`)
        // is reachable from this machine.
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let spec_entry = context.prepared.specs[spec_slot];
            if context.machine_source_for_symbol(spec_entry.declaration_symbol_id) != Some(source) {
                continue;
            }
            // A generic call through an implementation binder names a trait
            // requirement in the syntax. Preparation knows the selected member
            // separately for each specialization of the reachable caller.
            if !spec_entry.type_args.is_empty() {
                for local_index in 0..spec_entry.body_expression_count {
                    if let Some(prepared_source::side_table::PreparedCallTarget::Machine {
                        spec_id: target,
                    }) = context.prepared.closed_call_target(spec_id, local_index)
                        && let Some(target) = context.prepared.specialization(target)
                        && let Some(
                            member @ (MachineSource::ConformanceMember { .. }
                            | MachineSource::TraitDefault { .. }),
                        ) = context.machine_source_for_symbol(target.declaration_symbol_id)
                    {
                        enqueue(member, &mut reachable, &mut worklist);
                    }
                }
            }
            let parameters = context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters);
            for (position, &raw_arg) in context
                .prepared
                .specialization_type_args(spec_id)
                .iter()
                .enumerate()
            {
                // Even erased operator calls need the selected supplier's law checked.
                if let Some((selected, _)) = parameters
                    .get(position)
                    .and_then(|parameter| operator_supplier(context.syntax, parameter, raw_arg))
                {
                    for &(_, candidate) in all_sources {
                        if matches!(candidate, MachineSource::ConformanceMember { conformance_item, .. }
                            if conformance_item == selected)
                        {
                            enqueue(candidate, &mut reachable, &mut worklist);
                        }
                    }
                }
                if (raw_arg & 0x4000_0000) != 0
                    && let Some(cb_decl) =
                        super::contracts::find_machine_by_fnv_tag(context, raw_arg)
                {
                    let cb_name = cb_decl.name.as_str(context.syntax);
                    let cb_span = cb_decl.name.source_span();
                    for &(_, candidate) in all_sources {
                        if let Some(cand_decl) = context.machine_decl(candidate)
                            && cand_decl.name.as_str(context.syntax) == cb_name
                            && cand_decl.name.source_span() == cb_span
                        {
                            enqueue(candidate, &mut reachable, &mut worklist);
                        }
                    }
                }
            }
        }
        // Any nested machine declared directly inside a reachable machine is potentially reachable.
        for nested_handle in machine_decl.nested_machines.handles() {
            if matches!(context.syntax.items.item(nested_handle), Item::Machine(_)) {
                enqueue(
                    MachineSource::Item(nested_handle),
                    &mut reachable,
                    &mut worklist,
                );
            }
        }
        let mut referenced_symbols: Vec<u32> = Vec::new();
        let mut referenced_names: Vec<String> = Vec::new();
        let mut referenced_qualified: Vec<(String, String)> = Vec::new();

        for state in (0..).map_while(|index| context.machine_state(source, index)) {
            for &stmt_handle in context.syntax.items.statements(state.statements) {
                collect_machine_refs_in_stmt(
                    context,
                    stmt_handle,
                    &mut referenced_symbols,
                    &mut referenced_names,
                    &mut referenced_qualified,
                );
            }
        }

        for &sym in &referenced_symbols {
            if !all_symbols.contains(&sym) {
                all_symbols.push(sym);
            }
            if let Some(target) = context.machine_source_for_symbol(sym) {
                enqueue(target, &mut reachable, &mut worklist);
            }
        }
        for name in &referenced_names {
            if !all_names.iter().any(|existing| existing == name) {
                all_names.push(name.clone());
            }
        }
        for pair in &referenced_qualified {
            if !all_qualified.iter().any(|existing| existing == pair) {
                all_qualified.push(pair.clone());
            }
        }
        for &(_sym, candidate) in all_sources {
            if reachable.contains(&candidate) {
                continue;
            }
            let Some(cand_decl) = context.machine_decl(candidate) else {
                continue;
            };
            let cand_name = cand_decl.name.as_str(context.syntax);
            let matched = match candidate {
                MachineSource::TraitDefault { .. } => false,
                MachineSource::ConformanceMember {
                    conformance_item, ..
                } => {
                    if let Item::Conformance(conformance) =
                        context.syntax.items.item(conformance_item)
                        && let Some(ref alias) = conformance.alias
                    {
                        let qual = alias.as_str(context.syntax);
                        let service = conformance
                            .trait_name
                            .as_str(context.syntax)
                            .rsplit("::")
                            .next();
                        (default_items.contains(&conformance_item)
                            && referenced_qualified.iter().any(|(owner, member)| {
                                owner.rsplit("::").next() == service && member == cand_name
                            }))
                            || referenced_qualified
                                .iter()
                                .any(|(q, m)| q == qual && m == cand_name)
                    } else {
                        false
                    }
                }
                MachineSource::Item(_) => {
                    let same_file = cand_decl.name.source_span().source_id
                        == machine_decl.name.source_span().source_id;
                    let same_file_match =
                        same_file && referenced_names.iter().any(|name| name == cand_name);
                    let imported_alias_match = !same_file
                        && referenced_qualified
                            .iter()
                            .any(|(q, m)| m == cand_name && q.starts_with('|') && q.ends_with('|'));
                    same_file_match || imported_alias_match
                }
            };
            if matched {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
    }

    ReachableProgramInfo {
        inactive_specs,
        sources: reachable,
        symbols: all_symbols,
        names: all_names,
        qualified: all_qualified,
    }
}

fn collect_machine_refs_in_stmt(
    context: &SideTableContext<'_>,
    stmt_handle: syntax_trees::statement::StatementHandle,
    symbols: &mut Vec<u32>,
    names: &mut Vec<String>,
    qualified: &mut Vec<(String, String)>,
) {
    use syntax_trees::statement::{StatementNode, TransitionGuardNode};
    if !stmt_handle.is_valid() {
        return;
    }
    match context.syntax.statements.statement(stmt_handle) {
        StatementNode::LocalData(local) => {
            collect_machine_refs_in_expr(context, local.initial_value, symbols, names, qualified);
        }
        StatementNode::Assignment(assignment) => {
            collect_machine_refs_in_expr(context, assignment.target, symbols, names, qualified);
            collect_machine_refs_in_expr(context, assignment.value, symbols, names, qualified);
        }
        StatementNode::Call(call) => {
            collect_machine_refs_in_expr(context, call.expression, symbols, names, qualified);
        }
        StatementNode::ProofOutputBindingStatement(proof_stmt) => {
            collect_machine_refs_in_expr(context, proof_stmt.call, symbols, names, qualified);
        }
        StatementNode::Expression(expr) => {
            collect_machine_refs_in_expr(context, *expr, symbols, names, qualified);
        }
        StatementNode::Transition(transition) => {
            if let TransitionGuardNode::When(expr) = transition.guard {
                collect_machine_refs_in_expr(context, expr, symbols, names, qualified);
            }
            if let Some(expr) = context
                .syntax
                .statements
                .transition_target(transition.target)
                .expression()
            {
                collect_machine_refs_in_expr(context, expr, symbols, names, qualified);
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            for &subject in context
                .syntax
                .statements
                .expression_handles(dispatch.subjects)
            {
                collect_machine_refs_in_expr(context, subject, symbols, names, qualified);
            }
            for arm in &dispatch.arms {
                for pattern in &arm.patterns {
                    collect_machine_refs_in_pattern(
                        context,
                        pattern.pattern,
                        symbols,
                        names,
                        qualified,
                    );
                }
                if let TransitionGuardNode::When(expr) = arm.guard {
                    collect_machine_refs_in_expr(context, expr, symbols, names, qualified);
                }
                if let Some(expr) = context
                    .syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()
                {
                    collect_machine_refs_in_expr(context, expr, symbols, names, qualified);
                }
            }
        }
        _ => {}
    }
}

fn collect_machine_refs_in_pattern(
    context: &SideTableContext<'_>,
    pattern: syntax_trees::expression::MatchPattern,
    symbols: &mut Vec<u32>,
    names: &mut Vec<String>,
    qualified: &mut Vec<(String, String)>,
) {
    use syntax_trees::expression::{MatchFieldAction, MatchPattern};
    match pattern {
        MatchPattern::Wildcard => {}
        MatchPattern::Value(value) => {
            collect_machine_refs_in_expr(context, value, symbols, names, qualified);
        }
        MatchPattern::Destructure(pattern) => {
            for field in context.syntax.expressions.match_fields(pattern.fields) {
                if let MatchFieldAction::Equal(value) = field.action {
                    collect_machine_refs_in_expr(context, value, symbols, names, qualified);
                }
            }
            collect_machine_refs_in_expr(context, pattern.guard, symbols, names, qualified);
        }
    }
}

fn collect_machine_refs_in_expr(
    context: &SideTableContext<'_>,
    expr_handle: syntax_trees::expression::ExpressionHandle,
    symbols: &mut Vec<u32>,
    names: &mut Vec<String>,
    qualified: &mut Vec<(String, String)>,
) {
    use syntax_trees::expression::ExpressionNode;
    if !expr_handle.is_valid() {
        return;
    }
    // These routes consume a declaration or feature case directly. There
    // is no executable call to the core signature or to its operand.
    if matches!(
        context
            .resolved
            .call_route_for_expression(context.dense_index, expr_handle)
            .map(|route| route.kind),
        Some(
            symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(_)
                | symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(_)
        )
    ) {
        return;
    }
    if let Some(slot) = context.dense_index.expression_slot(expr_handle)
        && let Some(default) = context.typed.trait_default_call(slot)
    {
        symbols.push(
            prepared_source::side_table::encode_conformance_method_symbol(
                default.conformance_symbol,
                default.member_index as usize,
            ),
        );
    } else if let Some(slot) = context.dense_index.expression_slot(expr_handle)
        && let Some(call_sym) = context.typed.call_target_for_expression(slot)
    {
        symbols.push(call_sym);
    } else if let Some(sym) = context.effective_expression_symbol(None, expr_handle) {
        symbols.push(sym.raw());
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() >= 2 {
                let q = idents[idents.len() - 2].as_str(context.syntax).to_owned();
                let m = idents[idents.len() - 1].as_str(context.syntax).to_owned();
                qualified.push((q, m));
            } else if let Some(first) = idents.first() {
                names.push(first.as_str(context.syntax).to_owned());
            }
        }
        ExpressionNode::Call(call) => {
            if super::build_ops::is_designated_build_call(context.syntax, call) {
                // Designated `Build::*` operations name product declarations as
                // Build metadata (`scoped_execution.md`); never pull product
                // machines into Build-time reachability.
                if let Some(&builder_arg) = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .first()
                {
                    collect_machine_refs_in_expr(context, builder_arg, symbols, names, qualified);
                }
                return;
            }
            let mut record_static_arg = |arg: &syntax_trees::expression::StaticMachineArgument| {
                if let Some(last) = arg.path.last() {
                    let raw = last.as_str(context.syntax);
                    if let Some((qual, leaf)) = raw.rsplit_once("::") {
                        if !leaf.is_empty() {
                            qualified.push((qual.to_owned(), leaf.to_owned()));
                            names.push(leaf.to_owned());
                        }
                    } else if !raw.is_empty() {
                        names.push(raw.to_owned());
                    }
                }
            };
            for arg in &call.machine_arguments {
                record_static_arg(arg);
            }
            if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                for arg in &app.arguments {
                    record_static_arg(arg);
                }
            }
            let target_name = call.target.as_str(context.syntax);
            if !target_name.is_empty() {
                names.push(target_name.to_owned());
                if call.target_is_static
                    && call.receiver.is_valid()
                    && let ExpressionNode::Name { members, .. } =
                        context.syntax.expressions.expression(call.receiver)
                    && let Some(recv_last) = context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                {
                    qualified.push((
                        recv_last.as_str(context.syntax).to_owned(),
                        target_name.to_owned(),
                    ));
                }
            }
            collect_machine_refs_in_expr(context, call.receiver, symbols, names, qualified);
            collect_machine_refs_in_expr(context, call.callee, symbols, names, qualified);
            for &arg in context
                .syntax
                .expressions
                .expression_handles(call.arguments)
            {
                collect_machine_refs_in_expr(context, arg, symbols, names, qualified);
            }
        }
        ExpressionNode::Binary(bin) => {
            collect_machine_refs_in_expr(context, bin.left, symbols, names, qualified);
            collect_machine_refs_in_expr(context, bin.right, symbols, names, qualified);
        }
        ExpressionNode::Unary(unary) => {
            collect_machine_refs_in_expr(context, unary.operand, symbols, names, qualified);
        }
        ExpressionNode::Cast(cast) => {
            if cast.target_type.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Named(ident) = context
                    .syntax
                    .type_references
                    .type_reference(cast.target_type)
            {
                let target_name = ident.as_str(context.syntax);
                if matches!(target_name, "f32" | "f64") {
                    let prefix = if target_name == "f32" { "F32" } else { "F64" };
                    for suffix in [
                        "from_i8", "from_i16", "from_i32", "from_i64", "from_u8", "from_u16",
                        "from_u32", "from_u64", "from_f32", "from_f64",
                    ] {
                        let conversion_name = format!("{prefix}::{suffix}");
                        if !names.contains(&conversion_name) {
                            names.push(conversion_name);
                        }
                    }
                }
            }
            collect_machine_refs_in_expr(context, cast.value, symbols, names, qualified);
        }
        ExpressionNode::Borrow(borrow) => {
            collect_machine_refs_in_expr(context, borrow.target, symbols, names, qualified);
        }
        ExpressionNode::Member(member) => {
            collect_machine_refs_in_expr(context, member.receiver, symbols, names, qualified);
        }
        ExpressionNode::Indexed(indexed) => {
            collect_machine_refs_in_expr(context, indexed.collection, symbols, names, qualified);
            collect_machine_refs_in_expr(context, indexed.index, symbols, names, qualified);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &elem in context.syntax.expressions.expression_handles(*elements) {
                collect_machine_refs_in_expr(context, elem, symbols, names, qualified);
            }
        }
        ExpressionNode::StructLiteral(lit) => {
            for field in context.syntax.expressions.struct_fields(lit.fields) {
                collect_machine_refs_in_expr(context, field.value, symbols, names, qualified);
            }
        }
        ExpressionNode::Block(block) => {
            for &stmt in context.syntax.statements.block_statements(block.statements) {
                collect_machine_refs_in_stmt(context, stmt, symbols, names, qualified);
            }
            collect_machine_refs_in_expr(context, block.tail, symbols, names, qualified);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in context.syntax.expressions.match_captures(*match_expr) {
                let capture = context.syntax.expressions.match_subject(capture_handle);
                collect_machine_refs_in_expr(context, capture.subject, symbols, names, qualified);
            }
            for arm in context.syntax.expressions.match_arms(match_expr.arms) {
                for &pattern in context.syntax.expressions.match_patterns(arm.patterns) {
                    collect_machine_refs_in_pattern(context, pattern, symbols, names, qualified);
                }
                collect_machine_refs_in_expr(context, arm.guard, symbols, names, qualified);
                collect_machine_refs_in_expr(context, arm.value, symbols, names, qualified);
            }
        }
        ExpressionNode::Membership(membership) => {
            collect_machine_refs_in_expr(context, membership.value, symbols, names, qualified);
        }
        ExpressionNode::Range(range) => {
            collect_machine_refs_in_expr(context, range.start, symbols, names, qualified);
            collect_machine_refs_in_expr(context, range.end, symbols, names, qualified);
        }
        _ => {}
    }
}

fn boundary_trait_method_reaches(
    context: &SideTableContext<'_>,
    conformance_item: ItemHandle,
    method_name: &str,
) -> Option<arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>> {
    let Item::Conformance(conformance) = context.syntax.items.item(conformance_item) else {
        return None;
    };
    let target_trait_name = conformance.trait_name.as_str(context.syntax);
    let target_leaf = target_trait_name
        .rsplit("::")
        .next()
        .unwrap_or(target_trait_name);
    for &item_handle in &context.syntax.roots.items {
        let Item::Trait(trait_def) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !trait_def.is_boundary || trait_def.name.as_str(context.syntax) != target_leaf {
            continue;
        }
        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
            let state_sig = context.syntax.items.state_signature(sig_handle);
            if state_sig.name.as_str(context.syntax) == method_name {
                return Some(state_sig.service_reaches);
            }
        }
        return Some(Default::default());
    }
    None
}

fn validate_conformance_member_crash_ceiling(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    conformance_item: ItemHandle,
    method_name: &str,
    member_crashes: &CrashCeiling,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let member_allows_abort = matches!(
        member_crashes,
        CrashCeiling::Authored(routes)
            if routes.iter().any(|bucket| bucket.cause == semantic_vocabulary::CrashCause::Abort)
    );
    if !member_allows_abort {
        return Ok(());
    }
    let Item::Conformance(conformance) = context.syntax.items.item(conformance_item) else {
        return Ok(());
    };
    let target_trait_name = conformance.trait_name.as_str(context.syntax);
    let target_leaf = target_trait_name
        .rsplit("::")
        .next()
        .unwrap_or(target_trait_name);
    for &item_handle in &context.syntax.roots.items {
        let Item::Trait(trait_def) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if trait_def.name.as_str(context.syntax) != target_leaf {
            continue;
        }
        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
            let state_sig = context.syntax.items.state_signature(sig_handle);
            if state_sig.name.as_str(context.syntax) != method_name {
                continue;
            }
            let req_allows_abort = context
                .syntax
                .items
                .capability_contracts(state_sig.contracts)
                .iter()
                .any(|contract| {
                    matches!(
                        contract.kind,
                        syntax_trees::item::CapabilityContractKind::Crashes {
                            cause: syntax_trees::item::CrashCause::Abort,
                            ..
                        }
                    )
                });
            if !req_allows_abort {
                return Err(crate::reject(
                    machine_id,
                    source,
                    "conformance member declares `crashes? Abort` not permitted by its trait requirement",
                ));
            }
        }
    }
    Ok(())
}

fn builtin_atomic_cell_for_name(name: &str) -> Option<AtomicCellType> {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    match name {
        "AtomicBool" => Some(AtomicCellType::Boolean),
        "AtomicI8" => IntegerType::new(IntegerSign::Signed, 8)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI16" => IntegerType::new(IntegerSign::Signed, 16)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI32" => IntegerType::new(IntegerSign::Signed, 32)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI64" => IntegerType::new(IntegerSign::Signed, 64)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU8" => IntegerType::new(IntegerSign::Unsigned, 8)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU16" => IntegerType::new(IntegerSign::Unsigned, 16)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU32" => IntegerType::new(IntegerSign::Unsigned, 32)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU64" => IntegerType::new(IntegerSign::Unsigned, 64)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU128" => IntegerType::new(IntegerSign::Unsigned, 128)
            .ok()
            .map(AtomicCellType::Integer),
        _ => None,
    }
}

fn preregister_builtin_atomic_in_type_ref(
    context: &mut SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    data_items: &[(u32, ItemHandle)],
) {
    if !type_ref.is_valid() {
        return;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            let name = ident.as_str(context.syntax);
            let Some(cell) = builtin_atomic_cell_for_name(name) else {
                return;
            };
            let Some(type_id) = context.type_reference_type(type_ref) else {
                return;
            };
            let Some(row) = context.typed.type_pool.row(type_id) else {
                return;
            };
            if row.kind != typed_trees::side_table::TypeKind::Data {
                return;
            }
            let symbol_id = row.data_first;
            if context.record_for_symbol(symbol_id).is_some()
                || data_items.iter().any(|&(sym, _)| sym == symbol_id)
            {
                return;
            }
            let record_id = context.records.push(RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                cleanup: None,
                identity: name.to_owned(),
                shape: StorageShape::AtomicCell(cell, crate::body::Qualification::NONE),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            });
            context.bind_symbol_record(symbol_id, record_id);
            context.record_metadata.push(LoweredRecordMetadata {
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: Vec::new(),
            });
        }
        syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
            let inner = *referee;
            preregister_builtin_atomic_in_type_ref(context, inner, data_items);
        }
        syntax_trees::types::TypeReferenceNode::Slice { element_type, .. }
        | syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. } => {
            let inner = *element_type;
            preregister_builtin_atomic_in_type_ref(context, inner, data_items);
        }
        _ => {}
    }
}

fn preregister_builtin_atomic_records(
    context: &mut SideTableContext<'_>,
    data_items: &[(u32, ItemHandle)],
    machine_sources: &[(u32, MachineSource)],
) {
    let mut type_refs: Vec<syntax_trees::types::TypeReferenceHandle> = Vec::new();
    for &(_, item_handle) in data_items {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        for member in context.syntax.items.data_members(definition.members) {
            match member {
                syntax_trees::item::DataMember::Field(field) => {
                    type_refs.push(field.type_reference);
                }
                syntax_trees::item::DataMember::Variant(variant) => {
                    for field in context.syntax.items.data_payload_fields(variant.payload) {
                        type_refs.push(field.type_reference);
                    }
                }
                _ => {}
            }
        }
    }
    for &(_, source) in machine_sources {
        let Some(decl) = context.machine_decl(source) else {
            continue;
        };
        for &state_handle in context.syntax.items.state_handles(decl.states) {
            let state = context.syntax.items.state(state_handle);
            for &param_handle in context.syntax.items.state_parameters(state.parameters) {
                type_refs.push(
                    context
                        .syntax
                        .items
                        .state_parameter(param_handle)
                        .type_reference,
                );
            }
            if state.return_type.is_valid() {
                type_refs.push(state.return_type);
            }
        }
    }
    for type_ref in type_refs {
        preregister_builtin_atomic_in_type_ref(context, type_ref, data_items);
    }
    // Also scan generic type references to record builtin generic owner symbols
    // (`Atomic<T>`, `u<N>`, `i<N>`) that have no user `Item::Data` declaration.
    let generic_refs: Vec<(syntax_trees::types::TypeReferenceHandle, String)> = context
        .syntax
        .type_references
        .iter_type_references()
        .filter_map(|(tr_handle, tr_node)| match tr_node {
            syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                let name = base_name.as_str(context.syntax);
                let leaf = name.rsplit("::").next().unwrap_or(name);
                matches!(leaf, "Atomic" | "u" | "i").then(|| (tr_handle, leaf.to_owned()))
            }
            _ => None,
        })
        .collect();
    for (tr_handle, leaf) in generic_refs {
        let Some(type_id) = context.type_reference_type(tr_handle) else {
            continue;
        };
        let Some(row) = context.typed.type_pool.row(type_id) else {
            continue;
        };
        if row.kind != typed_trees::side_table::TypeKind::GenericInstance {
            continue;
        }
        let owner_symbol = row.data_first;
        if context.item_for_symbol(owner_symbol).is_some() {
            continue;
        }
        match leaf.as_str() {
            "Atomic" => context.register_builtin_atomic_generic_symbol(owner_symbol),
            "u" => context.register_builtin_unsigned_width_symbol(owner_symbol),
            "i" => context.register_builtin_signed_width_symbol(owner_symbol),
            _ => {}
        }
    }
}

fn type_id_references_any_symbol(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    symbols: &[u32],
) -> bool {
    type_id_references_any_symbol_depth(context, type_id, symbols, 0)
}

fn type_id_references_any_symbol_depth(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    symbols: &[u32],
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::Data => symbols.contains(&row.data_first),
        typed_trees::side_table::TypeKind::Reference
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Array => {
            TypeId::new(row.data_first).is_some_and(|inner| {
                type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)
            })
        }
        typed_trees::side_table::TypeKind::Tuple => context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)),
        typed_trees::side_table::TypeKind::GenericInstance => {
            symbols.contains(&row.data_first)
                || context
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .iter()
                    .filter_map(|&raw| TypeId::new(raw))
                    .any(|inner| {
                        type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)
                    })
        }
        _ => false,
    }
}

fn machine_references_skipped_data(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    skipped_data_symbols: &[u32],
) -> bool {
    for &state_handle in context.syntax.items.state_handles(machine_decl.states) {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let param = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(param.type_reference)
                && type_id_references_any_symbol(context, ty, skipped_data_symbols)
            {
                return true;
            }
        }
        if state.return_type.is_valid()
            && let Some(ty) = context.type_reference_type(state.return_type)
            && type_id_references_any_symbol(context, ty, skipped_data_symbols)
        {
            return true;
        }
    }
    false
}

fn type_id_has_uninstantiated_generic_param(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
) -> bool {
    type_id_has_uninstantiated_generic_param_depth(context, type_id, spec_type_args, 0)
}

fn type_id_has_uninstantiated_generic_param_depth(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::GenericParam => spec_type_args
            .get(row.data_second as usize)
            .copied()
            .and_then(TypeId::new)
            .is_none(),
        typed_trees::side_table::TypeKind::Reference
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Array => {
            TypeId::new(row.data_first).is_some_and(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            })
        }
        typed_trees::side_table::TypeKind::Tuple => context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            }),
        typed_trees::side_table::TypeKind::GenericInstance => context
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            }),
        _ => false,
    }
}

fn machine_has_uninstantiated_generic_param(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    spec_type_args: &[u32],
) -> bool {
    for &state_handle in context.syntax.items.state_handles(machine_decl.states) {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let param = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(param.type_reference)
                && type_id_has_uninstantiated_generic_param(context, ty, spec_type_args)
            {
                return true;
            }
        }
        if state.return_type.is_valid()
            && let Some(ty) = context.type_reference_type(state.return_type)
            && type_id_has_uninstantiated_generic_param(context, ty, spec_type_args)
        {
            return true;
        }
    }
    false
}

pub(super) fn register_boundary_trait_method(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    trait_name: &str,
    method_name: &str,
    sig_handle: syntax_trees::item::StateSignatureHandle,
    type_args: &[u32],
    request: Option<(SymbolId, BuildRequestOperation)>,
    description: Option<language_core::build_operations::BuildOperation>,
) -> Option<semantic_vocabulary::BoundaryMachineId> {
    let state_sig = context.syntax.items.state_signature(sig_handle);
    let param_handles: Vec<syntax_trees::item::StateParameterHandle> = context
        .syntax
        .items
        .state_parameters(state_sig.parameters)
        .to_vec();
    let ret_ref = state_sig.return_type;
    let reaches_span = state_sig.service_reaches;
    let suspends = state_sig.suspends;
    let blocks = state_sig.blocks;
    let terminates_guarantee = state_sig.terminates_guarantee;
    let mut parameters = Vec::with_capacity(param_handles.len());
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();
    for param_handle in param_handles {
        let param = context.syntax.items.state_parameter(param_handle);
        let raw_ty = context.type_reference_type(param.type_reference)?;
        let Ok(Some(mut value_type)) = context.lower_type_for_reference(
            bootstrap_machine,
            param.type_reference,
            parameter_carrier(context, raw_ty),
            type_args,
        ) else {
            return None;
        };
        if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
            && qualification.policy.is_none()
            && let Some(policy) = context.policy_for_type_reference(param.type_reference)
        {
            qualification.policy = Some(policy);
        }
        let position = parameters.len();
        if param.relevance == language_core::BindingRelevance::Erased {
            erased.push(position);
        }
        let (access, is_slice_ref) =
            if let syntax_trees::types::TypeReferenceNode::Reference {
                access, referee, ..
            } = context
                .syntax
                .type_references
                .type_reference(param.type_reference)
            {
                let is_slice = matches!(
                    context.syntax.type_references.type_reference(*referee),
                    syntax_trees::types::TypeReferenceNode::Slice { .. }
                );
                (Some(*access), is_slice)
            } else {
                (context.reference_access(raw_ty), false)
            };
        if let Some(access) = access {
            let (referent, home) = if is_slice_ref {
                (BorrowedReferent::Slice, None)
            } else {
                let home = match value_type {
                    crate::body::ValueType::Scalar(scalar, _) => Some(format!("{scalar:?}")),
                    _ => None,
                };
                (BorrowedReferent::Value, home)
            };
            borrowed.push(Borrowed {
                position,
                proof_fields: Vec::new(),
                access,
                referent,
                regions: Regions::NONE,
                home,
            });
        }
        parameters.push(value_type);
    }
    let result = if ret_ref.is_valid() {
        match context.type_reference_type(ret_ref).map(|raw_ty| {
            context.lower_type_for_reference(bootstrap_machine, ret_ref, raw_ty, type_args)
        }) {
            Some(Ok(mut val)) => {
                if let Some(crate::body::ValueType::Scalar(_, ref mut qualification)) = val
                    && qualification.policy.is_none()
                    && let Some(policy) = context.policy_for_type_reference(ret_ref)
                {
                    qualification.policy = Some(policy);
                }
                val
            }
            _ => return None,
        }
    } else {
        None
    };
    let reaches = Ceiling::Authored(context.lower_service_reaches(reaches_span));
    let mut signature = Signature {
        operational: OperationalCeilings {
            suspension: Some(suspends),
            blocking: Some(blocks),
            must_suspend: false,
            must_block: false,
            must_crash: false,
        },
        parameters,
        erased,
        borrowed,
        result,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        crashes: CrashCeiling::DeclaredNone,
        reaches,
        invokes: Ceiling::Authored(Vec::new()),
        termination: if terminates_guarantee {
            Termination::Promised
        } else {
            Termination::Silent
        },
        ranking: None,
    };
    if super::contracts::lower_state_signature_contracts(
        context,
        bootstrap_machine,
        type_args,
        sig_handle,
        &mut signature,
    )
    .is_err()
    {
        return None;
    }
    let qualified = if type_args.is_empty() {
        format!("{trait_name}::{method_name}")
    } else {
        format!(
            "{trait_name}::{method_name}#{}",
            context.specialized_boundary_methods.len() + 1
        )
    };
    let boundary_id = if let Some((symbol, operation)) = request {
        let boundary = context.allocate_boundary(&qualified, signature);
        context.build_requests.push((boundary, symbol, operation));
        boundary
    } else if let Some(operation) = description {
        let boundary = context.allocate_boundary(&qualified, signature);
        context.description_boundaries.push((operation, boundary));
        boundary
    } else {
        context.register_boundary(0, None, qualified, signature)
    };
    if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
        boundary.kind = semantic_vocabulary::BoundaryRequirementKind::Trait;
        if type_args.is_empty() && request.is_none() && description.is_none() {
            let signature = context.syntax.items.state_signature(sig_handle);
            let parameters = context
                .syntax
                .items
                .state_parameters(signature.parameters)
                .iter()
                .map(|&handle| context.syntax.items.state_parameter(handle))
                .filter(|parameter| parameter.relevance != language_core::BindingRelevance::Erased)
                .map(|parameter| {
                    super::native_services::declared_type(context.syntax, parameter.type_reference)
                })
                .collect::<Result<Vec<_>, _>>();
            let result = ret_ref
                .is_valid()
                .then(|| super::native_services::declared_type(context.syntax, ret_ref))
                .transpose();
            if let (Ok(parameters), Ok(result)) = (parameters, result) {
                boundary
                    .declaration
                    .set_declared_types(parameters, result.unwrap_or_else(|| "unit".to_owned()));
            }
        }
        if terminates_guarantee {
            boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }
    Some(boundary_id)
}

fn find_interned_const_u64(
    typed: &typed_trees::side_table::TypedSideTable,
    value: u64,
) -> Option<u32> {
    let low = value as u32;
    let high = (value >> 32) as u32;
    typed
        .type_pool
        .rows
        .iter()
        .enumerate()
        .find_map(|(idx, row)| {
            (row.kind == typed_trees::side_table::TypeKind::ConstInteger
                && row.data_first == TypeId::U64.raw()
                && row.data_second == low
                && row.data_third == high)
                .then_some((idx + 1) as u32)
        })
}

fn unwrap_reference_type_id(
    typed: &typed_trees::side_table::TypedSideTable,
    mut ty: TypeId,
) -> TypeId {
    while let Some(row) = typed.type_pool.row(ty) {
        if row.kind == typed_trees::side_table::TypeKind::Reference
            && let Some(inner) = TypeId::new(row.data_first)
        {
            ty = inner;
        } else {
            break;
        }
    }
    ty
}

fn substitute_caller_generic_param(
    typed: &typed_trees::side_table::TypedSideTable,
    ty: TypeId,
    caller_spec_args: &[u32],
) -> TypeId {
    if let Some(row) = typed.type_pool.row(ty)
        && row.kind == typed_trees::side_table::TypeKind::GenericParam
        && let Some(&raw_arg) = caller_spec_args.get(row.data_second as usize)
        && let Some(concrete) = TypeId::new(raw_arg)
    {
        return concrete;
    }
    ty
}

fn register_specialized_generic_boundary_methods(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    root_items: &[ItemHandle],
) {
    let mut generic_methods: Vec<(
        String,
        String,
        syntax_trees::item::StateSignatureHandle,
        usize,
    )> = Vec::new();
    for &item_handle in root_items {
        let Item::Trait(trait_def) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !trait_def.is_boundary {
            continue;
        }
        let trait_name = trait_def.name.as_str(context.syntax).to_owned();
        let trait_param_count = context
            .syntax
            .items
            .type_parameters(trait_def.type_parameters)
            .len();
        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
            let state_sig = context.syntax.items.state_signature(sig_handle);
            let method_param_count = context
                .syntax
                .items
                .type_parameters(state_sig.type_parameters)
                .len();
            let total_params = trait_param_count + method_param_count;
            if total_params == 0 {
                continue;
            }
            generic_methods.push((
                trait_name.clone(),
                state_sig.name.as_str(context.syntax).to_owned(),
                sig_handle,
                total_params,
            ));
        }
    }
    if generic_methods.is_empty() {
        return;
    }

    let candidate_calls: Vec<(syntax_trees::expression::ExpressionHandle, u32, usize)> = context
        .syntax
        .expressions
        .iter_expressions()
        .filter_map(|(expr_handle, expr_node)| {
            let syntax_trees::expression::ExpressionNode::Call(call) = expr_node else {
                return None;
            };
            let expr_slot = context.dense_index.expression_slot(expr_handle)?;
            let (raw_trait, callee_method) = if call.callee.is_valid() {
                let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(call.callee)
                else {
                    return None;
                };
                let path = context.syntax.expressions.identifier_path_members(*members);
                if path.len() < 2 {
                    return None;
                }
                (
                    path[path.len() - 2].as_str(context.syntax),
                    path[path.len() - 1].as_str(context.syntax),
                )
            } else if call.target_is_static
                && call.receiver.is_valid()
                && let syntax_trees::expression::ExpressionNode::TypeExpression(reference) =
                    context.syntax.expressions.expression(call.receiver)
                && let syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } =
                    context.syntax.type_references.type_reference(*reference)
            {
                (
                    base_name.as_str(context.syntax),
                    call.target.as_str(context.syntax),
                )
            } else if call.target_is_static {
                let full = call.target.as_str(context.syntax);
                full.rsplit_once("::")?
            } else {
                return None;
            };
            let callee_trait = raw_trait
                .strip_prefix('|')
                .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                .unwrap_or(raw_trait);
            let method_idx = generic_methods.iter().position(|(t_name, m_name, _, _)| {
                t_name == callee_trait && m_name == callee_method
            })?;
            Some((expr_handle, expr_slot, method_idx))
        })
        .collect();
    if candidate_calls.is_empty() {
        return;
    }

    let spec_list: Vec<Option<SpecId>> = if context.prepared.specialization_count() > 0 {
        (0..context.prepared.specialization_count())
            .map(|slot| Some(SpecId::from_zero_based(slot)))
            .collect()
    } else {
        vec![None]
    };

    let mut registered_specializations: Vec<(
        syntax_trees::item::StateSignatureHandle,
        Vec<u32>,
        Vec<(usize, u64)>,
        semantic_vocabulary::BoundaryMachineId,
    )> = Vec::new();

    for (call_handle, call_slot, method_idx) in candidate_calls {
        let (trait_name, method_name, sig_handle, total_params) =
            generic_methods[method_idx].clone();
        let syntax_trees::expression::ExpressionNode::Call(call) =
            context.syntax.expressions.expression(call_handle).clone()
        else {
            continue;
        };
        let arg_handles: Vec<syntax_trees::expression::ExpressionHandle> = context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let param_handles: Vec<syntax_trees::item::StateParameterHandle> = context
            .syntax
            .items
            .state_parameters(context.syntax.items.state_signature(sig_handle).parameters)
            .to_vec();

        for &spec_opt in &spec_list {
            if let Some(spec_id) = spec_opt
                && let Some(local_idx) = context.prepared.local_expression_index(spec_id, call_slot)
                && let Some(target) = context.prepared.closed_call_target(spec_id, local_idx)
            {
                let has_lowered_machine = match target {
                    prepared_source::side_table::PreparedCallTarget::Machine {
                        spec_id: target_spec,
                        ..
                    } => context
                        .machine_plans
                        .iter()
                        .any(|p| p.spec_id == Some(target_spec)),
                    prepared_source::side_table::PreparedCallTarget::Provider { .. } => false,
                    _ => false,
                };
                if has_lowered_machine {
                    continue;
                }
            }
            let caller_spec_args: Vec<u32> = spec_opt
                .map(|s| context.prepared.specialization_type_args(s).to_vec())
                .unwrap_or_default();

            let mut type_args: Vec<u32> = vec![0; total_params];
            let receiver_args = if call.target_is_static
                && call.receiver.is_valid()
                && let syntax_trees::expression::ExpressionNode::TypeExpression(reference) =
                    context.syntax.expressions.expression(call.receiver)
                && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                    context.syntax.type_references.type_reference(*reference)
            {
                context
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments)
            } else {
                &[]
            };
            if receiver_args.len() > total_params {
                continue;
            }
            for (position, &reference) in receiver_args.iter().enumerate() {
                if let Some(raw) = context.type_reference_type(reference) {
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw, &caller_spec_args);
                    if context.typed.type_pool.kind(concrete)
                        != Some(typed_trees::side_table::TypeKind::GenericParam)
                    {
                        type_args[position] = concrete.raw();
                    }
                }
            }
            let mut const_overrides: Vec<(usize, u64)> = Vec::new();
            let mut satisfied_erased_const: Vec<bool> = vec![false; total_params];

            let explicit_static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
                if !call.machine_arguments.is_empty() {
                    call.machine_arguments.to_vec()
                } else if call.callee.is_valid()
                    && let syntax_trees::expression::ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = context.syntax.expressions.expression(call.callee)
                {
                    app.arguments.to_vec()
                } else {
                    Vec::new()
                };

            let caller_type_param_names: Vec<(String, bool)> = spec_opt
                .and_then(|s| context.prepared.specs.get(s.zero_based_index()))
                .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
                .and_then(|source| context.machine_decl(source))
                .map(|decl| {
                    context
                        .syntax
                        .items
                        .type_parameters(decl.type_parameters)
                        .iter()
                        .map(|tp| {
                            let is_const = matches!(
                                tp.kind,
                                syntax_trees::item::TypeParameterKind::Const { .. }
                            );
                            (tp.name.as_str(context.syntax).to_owned(), is_const)
                        })
                        .collect()
                })
                .unwrap_or_default();

            let decode_caller_const = |caller_raw: u32| -> Option<u64> {
                if let Some(const_id) =
                    prepared_source::side_table::decode_spec_const_value(caller_raw)
                {
                    match context.prepared.const_value(const_id) {
                        Some(prepared_source::side_table::PreparedConstValue::Uint(v)) => Some(v),
                        Some(prepared_source::side_table::PreparedConstValue::Int(v)) if v >= 0 => {
                            Some(v as u64)
                        }
                        _ => None,
                    }
                } else if let Some(cid) = TypeId::new(caller_raw)
                    && let Some(crow) = context.typed.type_pool.row(cid)
                    && crow.kind == typed_trees::side_table::TypeKind::ConstInteger
                {
                    Some(u64::from(crow.data_second) | (u64::from(crow.data_third) << 32))
                } else if (caller_raw & 0x4000_0000) == 0 {
                    Some(u64::from(caller_raw))
                } else {
                    None
                }
            };

            let method_type_params: Vec<bool> = context
                .syntax
                .items
                .type_parameters(
                    context
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .type_parameters,
                )
                .iter()
                .map(|tp| matches!(tp.kind, syntax_trees::item::TypeParameterKind::Const { .. }))
                .collect();

            // 1. Collect explicit static arguments (`Mark::record::<T>`, `CText::length::<4>`,
            // `BoundedValue::bound::<Maximum>`, `CallbackApply::apply::<identity>`).
            for (method_index, static_arg) in explicit_static_args.iter().enumerate() {
                let idx = receiver_args.len() + method_index;
                if idx >= total_params {
                    break;
                }
                let is_const_param = method_type_params
                    .get(method_index)
                    .copied()
                    .unwrap_or(false);
                if let Some(lit) = &static_arg.const_literal
                    && let Some(val) = lit.value_u64()
                {
                    if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                        type_args[idx] = const_ty;
                    }
                    const_overrides.push((idx, val));
                    continue;
                }
                if static_arg.type_reference.is_valid()
                    && let Some(raw_ty) = context.type_reference_type(static_arg.type_reference)
                {
                    if is_const_param
                        && let Some(row) = context.typed.type_pool.row(raw_ty)
                        && row.kind == typed_trees::side_table::TypeKind::GenericParam
                        && let Some(&caller_raw) = caller_spec_args.get(row.data_second as usize)
                        && let Some(val) = decode_caller_const(caller_raw)
                    {
                        if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                            type_args[idx] = const_ty;
                        }
                        const_overrides.push((idx, val));
                        continue;
                    }
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw_ty, &caller_spec_args);
                    if !matches!(
                        context.typed.type_pool.kind(concrete),
                        Some(typed_trees::side_table::TypeKind::GenericParam)
                    ) {
                        type_args[idx] = concrete.raw();
                        continue;
                    }
                }
                // Static argument spelled as a bare identifier/path (`::<Maximum>`, `::<identity>`,
                // `::<Callback>`) or unresolved `Named` type reference.
                let arg_ident_name: Option<&str> = if static_arg.path.len() == 1 {
                    Some(static_arg.path[0].as_str(context.syntax))
                } else if static_arg.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::Named(name) = context
                        .syntax
                        .type_references
                        .type_reference(static_arg.type_reference)
                {
                    Some(name.as_str(context.syntax))
                } else {
                    None
                };
                if let Some(name) = arg_ident_name
                    && let Some(caller_idx) = caller_type_param_names
                        .iter()
                        .position(|(param_name, _)| param_name == name)
                    && let Some(&caller_raw) = caller_spec_args.get(caller_idx)
                {
                    if is_const_param {
                        if let Some(val) = decode_caller_const(caller_raw) {
                            if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                                type_args[idx] = const_ty;
                            }
                            const_overrides.push((idx, val));
                            continue;
                        }
                        if prepared_source::side_table::decode_spec_callable(caller_raw).is_some()
                            || (caller_raw & 0x4000_0000) != 0
                        {
                            type_args[idx] = caller_raw;
                            satisfied_erased_const[idx] = true;
                            continue;
                        }
                    } else if let Some(cid) = TypeId::new(caller_raw)
                        && !matches!(
                            context.typed.type_pool.kind(cid),
                            Some(typed_trees::side_table::TypeKind::GenericParam)
                        )
                    {
                        type_args[idx] = cid.raw();
                        continue;
                    }
                }
                if !is_const_param && let [name] = static_arg.path.as_ref() {
                    let mut declarations = root_items.iter().filter_map(|&handle| {
                        let Item::Data(data) = context.syntax.items.item(handle) else {
                            return None;
                        };
                        if data.name.as_str(context.syntax) != name.as_str(context.syntax)
                            || data.name.source_span().source_id != name.source_span().source_id
                            || !data.type_parameters.is_empty()
                        {
                            return None;
                        }
                        let symbol = context.resolved.item_symbol(context.dense_index, handle)?;
                        context.typed.symbol_type(symbol.zero_based_index() as u32)
                    });
                    if let Some(concrete) = declarations.next()
                        && declarations.next().is_none()
                    {
                        type_args[idx] = concrete.raw();
                        continue;
                    }
                }
                // Non-integer `const` static argument (e.g. callable machine `::<identity>` or
                // forwarded callable parameter `::<Callback>`): encode its FNV-1a callable tag
                // so specialized provider conformance members resolve the concrete callback target.
                if is_const_param
                    && (!static_arg.path.is_empty() || static_arg.type_reference.is_valid())
                {
                    if let Some(leaf_name) = static_arg
                        .path
                        .last()
                        .map(|ident| ident.as_str(context.syntax))
                        .or(arg_ident_name)
                    {
                        let mut hash: u32 = 2_166_136_261;
                        for byte in leaf_name.as_bytes() {
                            hash ^= u32::from(*byte);
                            hash = hash.wrapping_mul(16_777_619);
                        }
                        type_args[idx] = (hash & 0x3fff_ffff) | 0x4000_0000;
                    }
                    satisfied_erased_const[idx] = true;
                }
            }

            // 2. Infer omitted type/const arguments from call actuals (`CText::length(@value.bytes)`).
            for (&param_handle, &actual_expr) in param_handles.iter().zip(arg_handles.iter()) {
                let param = context.syntax.items.state_parameter(param_handle);
                let Some(param_ty) = context.type_reference_type(param.type_reference) else {
                    continue;
                };
                let Some(raw_actual_ty) = context.effective_expression_type(spec_opt, actual_expr)
                else {
                    continue;
                };
                let actual_ty = unwrap_reference_type_id(
                    context.typed,
                    substitute_caller_generic_param(
                        context.typed,
                        raw_actual_ty,
                        &caller_spec_args,
                    ),
                );
                let param_inner = unwrap_reference_type_id(context.typed, param_ty);
                let Some(param_row) = context.typed.type_pool.row(param_inner) else {
                    continue;
                };
                match param_row.kind {
                    typed_trees::side_table::TypeKind::GenericParam => {
                        let idx = param_row.data_second as usize;
                        if idx < total_params
                            && type_args[idx] == 0
                            && !matches!(
                                context.typed.type_pool.kind(actual_ty),
                                Some(typed_trees::side_table::TypeKind::GenericParam)
                            )
                        {
                            type_args[idx] = actual_ty.raw();
                        }
                    }
                    typed_trees::side_table::TypeKind::Array => {
                        if let Some(actual_row) = context.typed.type_pool.row(actual_ty)
                            && actual_row.kind == typed_trees::side_table::TypeKind::Array
                        {
                            if let Some(p_elem) = TypeId::new(param_row.data_first)
                                && let Some(p_elem_row) = context.typed.type_pool.row(p_elem)
                                && p_elem_row.kind
                                    == typed_trees::side_table::TypeKind::GenericParam
                            {
                                let idx = p_elem_row.data_second as usize;
                                if idx < total_params && type_args[idx] == 0 {
                                    type_args[idx] = actual_row.data_first;
                                }
                            }
                            if matches!(
                                context.typed.type_pool.array_extent(param_inner),
                                typed_trees::side_table::FixedArrayExtent::ConstParameter { .. }
                            ) && let typed_trees::side_table::FixedArrayExtent::Literal(len) =
                                context.typed.type_pool.array_extent(actual_ty)
                                && let Some(const_slot) = (0..total_params).find(|&i| {
                                    type_args[i] == 0
                                        && !const_overrides.iter().any(|&(ci, _)| ci == i)
                                })
                            {
                                if let Some(const_ty) = find_interned_const_u64(context.typed, len)
                                {
                                    type_args[const_slot] = const_ty;
                                }
                                const_overrides.push((const_slot, len));
                            }
                        }
                    }
                    _ => {}
                }
            }

            // Fail closed: every generic parameter must be concretely resolved.
            let all_resolved = (0..total_params).all(|idx| {
                type_args[idx] != 0
                    || const_overrides.iter().any(|&(ci, _)| ci == idx)
                    || satisfied_erased_const[idx]
            });
            if !all_resolved {
                continue;
            }

            let boundary_id = if let Some(&(_, _, _, existing)) = registered_specializations
                .iter()
                .find(|(entry_sig, entry_args, entry_consts, _)| {
                    *entry_sig == sig_handle
                        && *entry_args == type_args
                        && *entry_consts == const_overrides
                }) {
                existing
            } else {
                context.active_const_overrides = const_overrides.clone();
                context.boundary_method = Some(sig_handle);
                let lowered = register_boundary_trait_method(
                    context,
                    bootstrap_machine,
                    &trait_name,
                    &method_name,
                    sig_handle,
                    &type_args,
                    None,
                    None,
                );
                context.boundary_method = None;
                context.active_const_overrides.clear();
                let Some(id) = lowered else {
                    continue;
                };
                context.specialized_boundary_methods.push(
                    super::context::SpecializedBoundaryMethod {
                        trait_name: trait_name.clone(),
                        method_name: method_name.clone(),
                        boundary_id: id,
                        type_args: type_args.clone(),
                        const_overrides: const_overrides.clone(),
                    },
                );
                registered_specializations.push((sig_handle, type_args, const_overrides, id));
                id
            };
            context.bind_call_site_boundary(spec_opt, call_slot, boundary_id);
        }
    }
}

#[cfg(test)]
mod decl_tests {
    use super::*;
    use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
    use arena::HandleSpan;
    use prepared_source::side_table::PreparedSideTable;
    use source_text::{SourceId, SourceSpan};
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{
        DataDefinition, DataField, DataMember, DataProperties, DataVariant, StateParameterNode,
    };
    use syntax_trees::statement::StatementNode;
    use typed_trees::side_table::{TypeKind, TypedSideTable, TypedSideTableCounts};

    fn test_ident_in(name: &str, source_id: SourceId) -> Identifier {
        Identifier::new(
            name.to_owned(),
            SourceSpan {
                source_id,
                span: source_text::Span {
                    start: 0,
                    end: name.len(),
                },
            },
        )
    }

    fn test_ident(name: &str) -> Identifier {
        test_ident_in(name, SourceId(1))
    }

    fn data_item(name: Identifier, members: HandleSpan<DataMember>) -> Item {
        Item::Data(DataDefinition {
            name,
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties::default(),
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members,
        })
    }

    #[test]
    fn imported_layouts_follow_fields_and_first_use() {
        use super::super::context::SideTableContext;
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let field_type = syntax.type_references.insert_named(test_ident("Payload"));
        let field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: test_ident("payload"),
                type_reference: field_type,
                ..Default::default()
            }));
        let primary = syntax.push_root_item(data_item(
            test_ident("Packet"),
            HandleSpan::from_parts(field, 1),
        ));
        let payload = syntax.push_root_item(data_item(
            test_ident_in("Payload", SourceId(2)),
            Default::default(),
        ));
        let extra = syntax.push_root_item(data_item(
            test_ident_in("Extra", SourceId(2)),
            Default::default(),
        ));
        let dense = syntax.dense_index();
        let primary_symbol = SymbolId::from_zero_based(1);
        let payload_symbol = SymbolId::from_zero_based(2);
        let extra_symbol = SymbolId::from_zero_based(3);
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        resolved.bind_item_symbol(&dense, primary, primary_symbol);
        resolved.bind_item_symbol(&dense, payload, payload_symbol);
        resolved.bind_item_symbol(&dense, extra, extra_symbol);
        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 4,
        });
        let payload_type = typed.type_pool.intern_data(payload_symbol.raw());
        let extra_type = typed.type_pool.intern_data(extra_symbol.raw());
        typed
            .bind_type_reference_type(dense.type_reference_slot(field_type).unwrap(), payload_type);
        let prepared = PreparedSideTable::new();
        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        lower_declarations_and_signatures(&mut context, None, &[], &[], true).unwrap();
        let dependency = context.record_for_symbol(payload_symbol.raw()).unwrap();
        let owner = context.record_for_symbol(primary_symbol.raw()).unwrap();
        assert!(dependency < owner);
        assert!(context.record_for_symbol(extra_symbol.raw()).is_none());

        let machine = MachineId::new(1).unwrap();
        let first = context.lower_type(machine, extra_type, &[]).unwrap();
        let record = context.record_for_symbol(extra_symbol.raw()).unwrap();
        assert_eq!(first, Some(crate::body::ValueType::record(record)));
        assert_eq!(context.lower_type(machine, extra_type, &[]).unwrap(), first);
        assert_eq!(context.records.len(), 3);
    }

    #[test]
    fn builtin_atomic_names_unit_param_elision_and_skipped_recursive_lemmas_lower_cleanly() {
        assert_eq!(
            builtin_atomic_cell_for_name("AtomicBool"),
            Some(AtomicCellType::Boolean)
        );
        assert!(builtin_atomic_cell_for_name("AtomicU32").is_some());
        assert!(builtin_atomic_cell_for_name("AtomicI64").is_some());
        assert!(builtin_atomic_cell_for_name("NotAtomic").is_none());

        let mut syntax = SyntaxTrees::new(SourceId(1));

        let nat_ref = syntax.type_references.insert_named(test_ident("Nat"));
        let prev_field = syntax.items.append_data_payload_field(DataField {
            name: test_ident("prev"),
            type_reference: nat_ref,
            ..Default::default()
        });
        let zero_case = syntax
            .items
            .append_data_member(DataMember::Variant(DataVariant {
                name: test_ident("Zero"),
                payload: Default::default(),
                ..Default::default()
            }));
        let _succ_case = syntax
            .items
            .append_data_member(DataMember::Variant(DataVariant {
                name: test_ident("Succ"),
                payload: HandleSpan::from_parts(prev_field, 1),
                ..Default::default()
            }));
        let nat_item = syntax.push_root_item(data_item(
            test_ident("Nat"),
            HandleSpan::from_parts(zero_case, 2),
        ));

        let atomic_ref = syntax
            .type_references
            .insert_named(test_ident("AtomicBool"));
        let cell_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: test_ident("value"),
                type_reference: atomic_ref,
                ..Default::default()
            }));
        let cell_item = syntax.push_root_item(data_item(
            test_ident("Cell"),
            HandleSpan::from_parts(cell_field, 1),
        ));

        let nat_ret_ref = syntax.type_references.insert_named(test_ident("Nat"));
        let lemma_state = syntax.items.insert_state(&State {
            name: test_ident_in("zero", SourceId(2)),
            return_type: nat_ret_ref,
            ..Default::default()
        });
        let lemma_state_ref = syntax.items.append_state_handle(lemma_state);
        let lemma_item = syntax.push_root_item(Item::Machine(Machine {
            name: test_ident_in("zero", SourceId(2)),
            states: HandleSpan::from_parts(lemma_state_ref, 1),
            ..Default::default()
        }));

        let unit_ref = syntax.type_references.insert_named(test_ident("()"));
        let u32_ref = syntax.type_references.insert_named(test_ident("u32"));
        let unit_param_node = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: test_ident("declaration"),
                type_reference: unit_ref,
                ..Default::default()
            });
        let unit_param = syntax.items.append_state_parameter_handle(unit_param_node);
        let lit_seven =
            syntax
                .expressions
                .insert(syntax_trees::expression::ExpressionNode::Integer(
                    numeric_literals::IntegerLiteral::from_value(7),
                ));
        let ret_stmt = syntax
            .statements
            .insert(StatementNode::Expression(lit_seven));
        let ret_stmt_ref = syntax.items.append_statement_handle(ret_stmt);
        let helper_state = syntax.items.insert_state(&State {
            name: test_ident("helper"),
            parameters: HandleSpan::from_parts(unit_param, 1),
            return_type: u32_ref,
            statements: HandleSpan::from_parts(ret_stmt_ref, 1),
            ..Default::default()
        });
        let helper_state_ref = syntax.items.append_state_handle(helper_state);
        let helper_item = syntax.push_root_item(Item::Machine(Machine {
            name: test_ident("helper"),
            states: HandleSpan::from_parts(helper_state_ref, 1),
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_nat = SymbolId::from_zero_based(1);
        let sym_cell = SymbolId::from_zero_based(2);
        let sym_atomic = SymbolId::from_zero_based(3);
        let sym_lemma = SymbolId::from_zero_based(4);
        let sym_helper = SymbolId::from_zero_based(5);
        resolved.bind_item_symbol(&dense, nat_item, sym_nat);
        resolved.bind_item_symbol(&dense, cell_item, sym_cell);
        resolved.bind_item_symbol(&dense, lemma_item, sym_lemma);
        resolved.bind_item_symbol(&dense, helper_item, sym_helper);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 8,
        });
        let nat_ty = typed.type_pool.intern(TypeKind::Data, sym_nat.raw(), 0, 0);
        let atomic_ty = typed
            .type_pool
            .intern(TypeKind::Data, sym_atomic.raw(), 0, 0);
        typed.bind_type_reference_type(dense.type_reference_slot(nat_ref).unwrap(), nat_ty);
        typed.bind_type_reference_type(dense.type_reference_slot(nat_ret_ref).unwrap(), nat_ty);
        typed.bind_type_reference_type(dense.type_reference_slot(atomic_ref).unwrap(), atomic_ty);
        typed.bind_type_reference_type(dense.type_reference_slot(unit_ref).unwrap(), TypeId::UNIT);
        typed.bind_type_reference_type(dense.type_reference_slot(u32_ref).unwrap(), TypeId::U32);
        typed.bind_expression_type(dense.expression_slot(lit_seven).unwrap(), TypeId::U32);

        let prepared = PreparedSideTable::new();
        let elaboration = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("should skip Nat lemma, preregister AtomicBool, and elide () parameter");
        assert_eq!(
            elaboration.module.machines.len(),
            1,
            "only runtime `helper` machine should be emitted (Nat lemma skipped)"
        );
    }

    #[test]
    fn resolves_multi_param_generic_borrowed_formal_by_declared_ordinal() {
        use prepared_source::side_table::PreparedSideTable;
        use source_text::SourceId;
        use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
        use syntax_trees::SyntaxTrees;
        use syntax_trees::identifier::Identifier;
        use syntax_trees::item::{
            DataDefinition, DataField, DataMember, Item, Machine, State, StateParameterNode,
            TypeParameter, TypeParameterKind,
        };
        use typed_trees::side_table::{TypeId, TypeKind, TypedSideTable, TypedSideTableCounts};

        use super::super::context::SideTableContext;
        use super::lower_declarations_and_signatures;

        let mut syntax = SyntaxTrees::new(SourceId(1));

        // data Subject { x: u64; }
        let u64_ref_a = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let subj_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: Identifier::generated("x"),
                type_reference: u64_ref_a,
                ..Default::default()
            }));
        let subject_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Subject"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: arena::HandleSpan::from_parts(subj_field, 1),
        }));

        // data Counts { n: u32; }
        let u32_ref_a = syntax
            .type_references
            .insert_named(Identifier::generated("u32"));
        let counts_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: Identifier::generated("n"),
                type_reference: u32_ref_a,
                ..Default::default()
            }));
        let counts_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("Counts"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: arena::HandleSpan::from_parts(counts_field, 1),
        }));

        // machine visit<T, Visitor, Context>(value: @T, context: @mutable Context) {}
        let tp_t = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_v = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Visitor"),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let _tp_ctx = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Context"),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        });
        let t_named = syntax
            .type_references
            .insert_named(Identifier::generated("T"));
        let t_ref = syntax
            .type_references
            .insert_reference(t_named, language_core::ReferenceAccess::Shared);
        let ctx_named = syntax
            .type_references
            .insert_named(Identifier::generated("Context"));
        let ctx_ref = syntax
            .type_references
            .insert_reference(ctx_named, language_core::ReferenceAccess::Mutable);
        let p0 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("value"),
                type_reference: t_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p1 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("context"),
                type_reference: ctx_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p_start = syntax.items.append_state_parameter_handle(p0);
        let _ = syntax.items.append_state_parameter_handle(p1);
        let visit_state = syntax.items.insert_state(&State {
            name: Identifier::generated("visit"),
            parameters: arena::HandleSpan::from_parts(p_start, 2),
            ..Default::default()
        });
        let visit_state_h = syntax.items.append_state_handle(visit_state);
        let visit_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("visit"),
            type_parameters: arena::HandleSpan::from_parts(tp_t, 3),
            states: arena::HandleSpan::from_parts(visit_state_h, 1),
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_subject = SymbolId::from_zero_based(1);
        let sym_counts = SymbolId::from_zero_based(2);
        let sym_visit = SymbolId::from_zero_based(3);
        resolved.bind_item_symbol(&dense, subject_item, sym_subject);
        resolved.bind_item_symbol(&dense, counts_item, sym_counts);
        resolved.bind_item_symbol(&dense, visit_item, sym_visit);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 8,
        });
        let subject_ty = typed
            .type_pool
            .intern(TypeKind::Data, sym_subject.raw(), 0, 0);
        let counts_ty = typed
            .type_pool
            .intern(TypeKind::Data, sym_counts.raw(), 0, 0);
        // Mirror Stage 03: both `T` and `Context` have `data_second = 0` with distinct symbol ids.
        let gp_t = typed.type_pool.intern(TypeKind::GenericParam, 100, 0, 0);
        let gp_ctx = typed.type_pool.intern(TypeKind::GenericParam, 102, 0, 0);
        let ref_gp_t = typed
            .type_pool
            .intern(TypeKind::Reference, gp_t.raw(), 0, 0);
        let ref_gp_ctx = typed
            .type_pool
            .intern(TypeKind::Reference, gp_ctx.raw(), 1, 0);
        typed.bind_type_reference_type(dense.type_reference_slot(u64_ref_a).unwrap(), TypeId::U64);
        typed.bind_type_reference_type(dense.type_reference_slot(u32_ref_a).unwrap(), TypeId::U32);
        typed.bind_type_reference_type(dense.type_reference_slot(t_named).unwrap(), gp_t);
        typed.bind_type_reference_type(dense.type_reference_slot(t_ref).unwrap(), ref_gp_t);
        typed.bind_type_reference_type(dense.type_reference_slot(ctx_named).unwrap(), gp_ctx);
        typed.bind_type_reference_type(dense.type_reference_slot(ctx_ref).unwrap(), ref_gp_ctx);

        let mut prepared = PreparedSideTable::new();
        let spec_id = prepared
            .register_specialization(
                sym_visit.raw(),
                0,
                false,
                &[subject_ty.raw(), 0x4123_4567, counts_ty.raw()],
                0,
                0,
            )
            .expect("register specialization");

        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        let signatures =
            lower_declarations_and_signatures(&mut context, Some(spec_id), &[], &[], true)
                .expect("multi-param generic specialization must lower cleanly");

        let (_, sig) = signatures.iter().next().expect("lowered visit machine");
        assert_eq!(sig.parameters.len(), 2);
        assert_ne!(
            sig.parameters[0], sig.parameters[1],
            "`value: @T` (Subject) and `context: @mutable Context` (Counts) must lower to distinct record types"
        );
        assert_eq!(sig.borrowed.len(), 2);
        assert_eq!(
            sig.borrowed[0].access,
            language_core::ReferenceAccess::Shared
        );
        assert_eq!(
            sig.borrowed[1].access,
            language_core::ReferenceAccess::Mutable
        );
    }

    #[test]
    fn appends_runtime_value_type_parameter_as_trailing_formal() {
        use prepared_source::side_table::PreparedSideTable;
        use source_text::SourceId;
        use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
        use syntax_trees::SyntaxTrees;
        use syntax_trees::identifier::Identifier;
        use syntax_trees::item::{
            Item, Machine, State, StateParameterNode, TypeParameter, TypeParameterKind,
        };
        use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

        use super::super::context::SideTableContext;
        use super::lower_declarations_and_signatures;

        let mut syntax = SyntaxTrees::new(SourceId(1));

        // machine read_at<Index: u32>(limit: u64) -> u32 {}
        let u32_ref = syntax
            .type_references
            .insert_named(Identifier::generated("u32"));
        let u64_ref = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let ret_ref = syntax
            .type_references
            .insert_named(Identifier::generated("u32"));
        let tp_index = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated("Index"),
            kind: TypeParameterKind::Value {
                type_reference: u32_ref,
            },
            bounds: Default::default(),
        });
        let p0 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("limit"),
                type_reference: u64_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p0_list = syntax.items.append_state_parameter_handle(p0);
        let state = syntax.items.insert_state(&State {
            name: Identifier::generated("read_at"),
            parameters: arena::HandleSpan::from_parts(p0_list, 1),
            return_type: ret_ref,
            ..Default::default()
        });
        let state_h = syntax.items.append_state_handle(state);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("read_at"),
            type_parameters: arena::HandleSpan::from_parts(tp_index, 1),
            states: arena::HandleSpan::from_parts(state_h, 1),
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_read_at = SymbolId::from_zero_based(1);
        resolved.bind_item_symbol(&dense, machine_item, sym_read_at);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 4,
        });
        typed.bind_type_reference_type(dense.type_reference_slot(u32_ref).unwrap(), TypeId::U32);
        typed.bind_type_reference_type(dense.type_reference_slot(u64_ref).unwrap(), TypeId::U64);
        typed.bind_type_reference_type(dense.type_reference_slot(ret_ref).unwrap(), TypeId::U32);

        let mut prepared = PreparedSideTable::new();
        let spec_id = prepared
            .register_specialization(sym_read_at.raw(), 0, false, &[0x4123_4567], 0, 0)
            .expect("register specialization");

        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        let signatures =
            lower_declarations_and_signatures(&mut context, Some(spec_id), &[], &[], true)
                .expect("value type parameter machine must lower cleanly");

        let (_, sig) = signatures.iter().next().expect("lowered read_at signature");
        assert_eq!(
            sig.parameters.len(),
            2,
            "runtime value type parameter `Index: u32` must be appended as trailing formal"
        );
        assert_ne!(
            sig.parameters[0], sig.parameters[1],
            "`limit: u64` and trailing `Index: u32` must have distinct scalar types"
        );
    }

    #[test]
    fn collect_machine_refs_prefers_stage03_overload_call_target() {
        use syntax_trees::expression::{ExpressionNode, TableCallExpression};

        // The typed call target takes precedence over the resolved overload group.
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let call_expr =
            syntax
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee: syntax_trees::expression::ExpressionHandle::invalid(),
                    receiver: syntax_trees::expression::ExpressionHandle::invalid(),
                    target: Identifier::generated("add"),
                    target_is_static: false,
                    lifetime_arguments: Box::new([]),
                    machine_arguments: Box::new([]),
                    arguments: arena::HandleSpan::empty(),
                    evidence_arguments: arena::HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                })));
        let plain_expr = syntax.expressions.insert(ExpressionNode::Name {
            members: arena::HandleSpan::empty(),
            application: None,
        });
        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let stage02_two_arg = SymbolId::from_zero_based(10);
        let stage03_three_arg = SymbolId::from_zero_based(11);
        resolved.bind_expression_symbol(&dense, call_expr, stage02_two_arg);
        resolved.bind_expression_symbol(&dense, plain_expr, stage02_two_arg);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 16,
        });
        typed.record_call_target(
            dense.expression_slot(call_expr).unwrap(),
            stage03_three_arg.raw(),
        );
        let prepared = PreparedSideTable::new();
        let context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);

        let mut syms = Vec::new();
        let mut names = Vec::new();
        let mut qualified = Vec::new();
        collect_machine_refs_in_expr(&context, call_expr, &mut syms, &mut names, &mut qualified);
        assert_eq!(syms, vec![stage03_three_arg.raw()]);
        assert!(!syms.contains(&stage02_two_arg.raw()));

        // Negative twin: without a Stage 03 overload override, falls back to Stage 02 symbol.
        syms.clear();
        collect_machine_refs_in_expr(&context, plain_expr, &mut syms, &mut names, &mut qualified);
        assert_eq!(syms, vec![stage02_two_arg.raw()]);
    }

    #[test]
    fn build_prelude_does_not_publish_a_synthetic_service_boundary() {
        use syntax_trees::item::{StateSignature, TraitDefinition};

        // Build::service lowers through prepare and describe_service. Importing
        // the request protocol must not invent a third callable.
        let mut build_syntax = SyntaxTrees::new(SourceId(1));
        let plan_item = build_syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("BuildPlan"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: HandleSpan::empty(),
        }));
        let svc_item = build_syntax.push_root_item(Item::Data(DataDefinition {
            name: Identifier::generated("BoundaryServiceReference"),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: Default::default(),
            quotient: None,
            cleanup_selection: None,
            requires_facts: Default::default(),
            members: HandleSpan::empty(),
        }));
        let plan_ref = build_syntax
            .type_references
            .insert_named(Identifier::generated("BuildPlan"));
        let builder_ref = build_syntax
            .type_references
            .insert_reference(plan_ref, language_core::ReferenceAccess::Shared);
        let prior_ref = build_syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let svc_ref = build_syntax
            .type_references
            .insert_named(Identifier::generated("BoundaryServiceReference"));
        let p0 = build_syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("builder"),
                type_reference: builder_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p1 = build_syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("prior"),
                type_reference: prior_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p2 = build_syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("service"),
                type_reference: svc_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p_start = build_syntax.items.append_state_parameter_handle(p0);
        let _ = build_syntax.items.append_state_parameter_handle(p1);
        let _ = build_syntax.items.append_state_parameter_handle(p2);
        let extend_sig = build_syntax.items.insert_state_signature(&StateSignature {
            name: Identifier::generated("extend_reach"),
            parameters: arena::HandleSpan::from_parts(p_start, 3),
            return_type: prior_ref,
            ..Default::default()
        });
        let sig_h = build_syntax.items.append_state_signature_handle(extend_sig);
        let _trait_item = build_syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            is_public: true,
            name: Identifier::generated("BuildRequestOperations"),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::from_parts(sig_h, 1),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));
        let entry_state = build_syntax.items.insert_state(&State {
            name: Identifier::generated("build"),
            ..Default::default()
        });
        let entry_state_h = build_syntax.items.append_state_handle(entry_state);
        let _entry_machine = build_syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("build"),
            states: HandleSpan::from_parts(entry_state_h, 1),
            ..Default::default()
        }));

        let build_dense = build_syntax.dense_index();
        let mut build_resolved = ResolvedSideTable::from_dense_index(&build_dense);
        let plan_sym = SymbolId::from_zero_based(1);
        let svc_sym = SymbolId::from_zero_based(2);
        build_resolved.bind_item_symbol(&build_dense, plan_item, plan_sym);
        build_resolved.bind_item_symbol(&build_dense, svc_item, svc_sym);

        let mut build_typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: build_dense.items.len(),
            expression_count: build_dense.expressions.len(),
            statement_count: build_dense.statements.len(),
            type_reference_count: build_dense.type_references.len(),
            symbol_count: 8,
        });
        let plan_ty = build_typed.type_pool.intern_data(plan_sym.raw());
        let builder_ty = build_typed
            .type_pool
            .intern_reference(plan_ty, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
        let svc_ty = build_typed.type_pool.intern_data(svc_sym.raw());
        build_typed.bind_type_reference_type(
            build_dense.type_reference_slot(builder_ref).unwrap(),
            builder_ty,
        );
        build_typed.bind_type_reference_type(
            build_dense.type_reference_slot(prior_ref).unwrap(),
            TypeId::U64,
        );
        build_typed
            .bind_type_reference_type(build_dense.type_reference_slot(svc_ref).unwrap(), svc_ty);

        let build_prepared = PreparedSideTable::new();
        let mut build_ctx = SideTableContext::new(
            &build_syntax,
            &build_dense,
            &build_resolved,
            &build_typed,
            &build_prepared,
        );
        let _ = lower_declarations_and_signatures(&mut build_ctx, None, &[], &[], true)
            .expect("build prelude declarations must lower cleanly");
        assert!(build_ctx.boundary_for_name("Build::service").is_none());
        let request = build_ctx
            .boundary_for_name("BuildRequestOperations::extend_reach")
            .expect("the declared requirement remains available");
        assert!(
            build_ctx
                .boundary_for_application(request.get() as u32)
                .is_none(),
            "a coincidentally equal application identifier cannot select a host boundary"
        );
    }

    #[test]
    fn borrowed_slice_parameters_record_slice_referent_and_exclude_owned_arrays() {
        use prepared_source::side_table::PreparedSideTable;
        use source_text::SourceId;
        use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
        use syntax_trees::SyntaxTrees;
        use syntax_trees::identifier::Identifier;
        use syntax_trees::item::{Item, Machine, State, StateParameterNode};
        use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
        use typed_trees::side_table::{
            REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypedSideTable,
            TypedSideTableCounts,
        };

        use super::super::context::SideTableContext;
        use super::lower_declarations_and_signatures;
        use crate::body::BorrowedReferent;

        let mut syntax = SyntaxTrees::new(SourceId(1));

        let elem_ref = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let slice_ref = syntax.type_references.insert(TypeReferenceNode::Slice {
            element_type: elem_ref,
        });
        let shared_slice_ref = syntax.type_references.insert(TypeReferenceNode::Reference {
            access: language_core::ReferenceAccess::Shared,
            referee: slice_ref,
            lifetime: None,
        });
        let mutable_slice_ref = syntax.type_references.insert(TypeReferenceNode::Reference {
            access: language_core::ReferenceAccess::Mutable,
            referee: slice_ref,
            lifetime: None,
        });
        let owned_array_ref = syntax
            .type_references
            .insert(TypeReferenceNode::FixedArray {
                element_type: elem_ref,
                length: FixedArrayLength::Literal(2),
            });

        let p0 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("records"),
                type_reference: shared_slice_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p1 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("scratch"),
                type_reference: mutable_slice_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p2 = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("owned"),
                type_reference: owned_array_ref,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let p0_list = syntax.items.append_state_parameter_handle(p0);
        let _ = syntax.items.append_state_parameter_handle(p1);
        let _ = syntax.items.append_state_parameter_handle(p2);
        let state = syntax.items.insert_state(&State {
            name: Identifier::generated("bound"),
            parameters: arena::HandleSpan::from_parts(p0_list, 3),
            ..Default::default()
        });
        let state_h = syntax.items.append_state_handle(state);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("bound"),
            states: arena::HandleSpan::from_parts(state_h, 1),
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_bound = SymbolId::from_zero_based(1);
        resolved.bind_item_symbol(&dense, machine_item, sym_bound);

        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 4,
        });
        let slice_ty = typed.type_pool.intern_slice(TypeId::U64);
        let shared_slice_ty = typed
            .type_pool
            .intern_reference(slice_ty, REFERENCE_ACCESS_SHARED);
        let mutable_slice_ty = typed
            .type_pool
            .intern_reference(slice_ty, REFERENCE_ACCESS_MUTABLE);
        let owned_array_ty = typed
            .type_pool
            .intern_array(TypeId::U64, typed_trees::FixedArrayExtent::Literal(2))
            .expect("intern fixed array");
        typed.bind_type_reference_type(
            dense.type_reference_slot(shared_slice_ref).unwrap(),
            shared_slice_ty,
        );
        typed.bind_type_reference_type(
            dense.type_reference_slot(mutable_slice_ref).unwrap(),
            mutable_slice_ty,
        );
        typed.bind_type_reference_type(
            dense.type_reference_slot(owned_array_ref).unwrap(),
            owned_array_ty,
        );

        let mut prepared = PreparedSideTable::new();
        let spec_id = prepared
            .register_monomorphic_specialization(sym_bound.raw(), 0, false, 0, 0)
            .expect("register specialization");

        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        let signatures =
            lower_declarations_and_signatures(&mut context, Some(spec_id), &[], &[], true)
                .expect("borrowed slice signature must lower cleanly");

        let (_, sig) = signatures.iter().next().expect("lowered bound signature");
        assert_eq!(sig.parameters.len(), 3);
        assert_eq!(
            sig.borrowed.len(),
            2,
            "shared and mutable slice formals must be borrowed while owned fixed arrays are not"
        );
        assert_eq!(sig.borrowed[0].position, 0);
        assert_eq!(
            sig.borrowed[0].access,
            language_core::ReferenceAccess::Shared
        );
        assert_eq!(sig.borrowed[0].referent, BorrowedReferent::Slice);
        assert_eq!(sig.borrowed[1].position, 1);
        assert_eq!(
            sig.borrowed[1].access,
            language_core::ReferenceAccess::Mutable
        );
        assert_eq!(sig.borrowed[1].referent, BorrowedReferent::Slice);
    }

    #[test]
    fn imported_entry_machine_does_not_prune_primary_source_machines_without_main() {
        use prepared_source::side_table::PreparedSideTable;
        use source_text::{SourceId, SourceSpan};
        use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
        use syntax_trees::SyntaxTrees;
        use syntax_trees::identifier::Identifier;
        use syntax_trees::item::{Item, Machine, State};
        use typed_trees::side_table::{TypedSideTable, TypedSideTableCounts};

        use super::super::context::SideTableContext;
        use super::lower_declarations_and_signatures;

        let mut syntax = SyntaxTrees::new(SourceId(1));

        // Primary user file (SourceId(1)) has only `write_past_top` (no `main`/`entry`).
        let user_ident = Identifier::new(
            "write_past_top",
            SourceSpan::new(SourceId(1), source_text::Span::new(0, 14)),
        );
        let user_state = syntax.items.insert_state(&State {
            name: user_ident.clone(),
            ..Default::default()
        });
        let user_state_h = syntax.items.append_state_handle(user_state);
        let user_item = syntax.push_root_item(Item::Machine(Machine {
            name: user_ident,
            states: arena::HandleSpan::from_parts(user_state_h, 1),
            ..Default::default()
        }));

        // Imported/toolchain file (SourceId(2)) has a machine named `entry`.
        let imported_ident = Identifier::new(
            "entry",
            SourceSpan::new(SourceId(2), source_text::Span::new(0, 5)),
        );
        let imported_state = syntax.items.insert_state(&State {
            name: imported_ident.clone(),
            ..Default::default()
        });
        let imported_state_h = syntax.items.append_state_handle(imported_state);
        let imported_item = syntax.push_root_item(Item::Machine(Machine {
            name: imported_ident,
            states: arena::HandleSpan::from_parts(imported_state_h, 1),
            ..Default::default()
        }));

        let dense = syntax.dense_index();
        let mut resolved = ResolvedSideTable::from_dense_index(&dense);
        let sym_user = SymbolId::from_zero_based(1);
        let sym_imported = SymbolId::from_zero_based(2);
        resolved.bind_item_symbol(&dense, user_item, sym_user);
        resolved.bind_item_symbol(&dense, imported_item, sym_imported);

        let typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: dense.items.len(),
            expression_count: dense.expressions.len(),
            statement_count: dense.statements.len(),
            type_reference_count: dense.type_references.len(),
            symbol_count: 4,
        });

        let mut prepared = PreparedSideTable::new();
        prepared
            .register_monomorphic_specialization(sym_user.raw(), 0, false, 0, 0)
            .expect("register user spec");
        prepared
            .register_monomorphic_specialization(sym_imported.raw(), 0, false, 0, 0)
            .expect("register imported spec");

        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        let signatures = lower_declarations_and_signatures(&mut context, None, &[], &[], true)
            .expect("primary source machine without main must lower cleanly");

        assert_eq!(
            signatures.len(),
            1,
            "only the primary source machine must be planned; imported `entry` must not hijack reachability"
        );
        assert!(
            context.machine_for_symbol(sym_user.raw()).is_some(),
            "primary source machine `write_past_top` must not be pruned"
        );
        assert!(
            context.machine_for_symbol(sym_imported.raw()).is_none(),
            "unreferenced imported `entry` machine must not hijack entry selection"
        );
    }
}

//! Stage 05 declaration and signature lowering directly from frozen `SyntaxTrees`
//! and Stage 02–04 additive side-tables.

use arena::IdTable;
use prepared_source::side_table::SpecId;
use semantic_vocabulary::MachineId;
use syntax_trees::item::{ConformanceMember, Item, ItemHandle, Machine, State};
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, LoweredRecordMetadata, MachineSource, SideTableContext};
use super::contracts::{lower_data_requires, lower_machine_contracts};
use crate::body::{
    Borrowed, BorrowedReferent, Ceiling, CrashCeiling, OperationalCeilings, RecordType, Regions,
    Signature, Termination, source_multiplicity,
};
use crate::{Unserved, refuse};

/// Indexes all top-level, nested, and conformance items by their Stage 02 `SymbolId`,
/// lowers every monomorphic `Item::Data` declaration into `context.records`, and builds
/// the multi-state machine specialization plan and `IdTable<MachineId, Signature>`.
pub(crate) fn lower_declarations_and_signatures(
    context: &mut SideTableContext<'_>,
    entry_specialization: Option<SpecId>,
) -> Checked<IdTable<MachineId, Signature>> {
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");

    // Pass 1: Index all root items (including nested machines, conformances, boundaries,
    // and domains) by Stage 02 SymbolId.
    let mut data_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut machine_sources: Vec<(u32, MachineSource)> = Vec::new();
    let mut boundary_items: Vec<(u32, ItemHandle)> = Vec::new();

    let root_items: Vec<ItemHandle> = context.syntax.roots.items.clone();
    for &item_handle in &root_items {
        index_item_tree(
            context,
            item_handle,
            &mut data_items,
            &mut machine_sources,
            &mut boundary_items,
        );
    }

    // Pass 2: Reserve StructuralTypeId slots for all monomorphic Data declarations so
    // self-referential or forward-referenced record/sum fields resolve cleanly. Generic
    // Data templates are instantiated on demand via `TypeKind::GenericInstance`.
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
    // Pass 2 & 3: Lower all monomorphic Data declarations in topological order so every
    // field/element/array type receives a smaller `StructuralTypeId` than its owning record
    // (Terminal Psi requires acyclic topological StructuralTypeId ordering).
    let mut visiting_data: Vec<u32> = Vec::new();
    let mut lowered_monomorphic_data: Vec<(u32, ItemHandle)> = Vec::new();
    for &(symbol_id, item_handle) in &data_items {
        if skipped_data_symbols.contains(&symbol_id) {
            continue;
        }
        lower_monomorphic_data_topological(
            context,
            bootstrap_machine,
            symbol_id,
            item_handle,
            &data_items,
            &skipped_data_symbols,
            &mut visiting_data,
            &mut lowered_monomorphic_data,
        )?;
    }
    for &(symbol_id, item_handle) in &lowered_monomorphic_data {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(record_id) = context.record_for_symbol(symbol_id) else {
            continue;
        };
        let data_requires =
            lower_data_requires(context, bootstrap_machine, record_id, definition, &[])?;
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.requires = data_requires;
        }
    }

    // Pass 3b: Register monomorphic bodyless / boundary machine declarations into `context.boundaries`.
    // Generic bodyless declarations (e.g. bundled `core/collections/indexing.omg` primitives)
    // and compiler ranking primitives (e.g. `core/math/nat.omg`'s `Nat::BoundedDistance`) are
    // handled directly as compiler primitives rather than emitted as runtime boundaries.
    for &(symbol_id, item_handle) in &boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !machine_decl.type_parameters.is_empty() {
            continue;
        }
        if !machine_decl.boundary
            && matches!(
                machine_decl.name.as_str(context.syntax),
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
            bootstrap_machine,
            None,
            symbol_id,
            machine_decl,
            first_state,
        )?;
        // Boundaries require closed crash/reach/invoke ceilings for outcome computation.
        if matches!(signature.crashes, CrashCeiling::Inferred) {
            signature.crashes = CrashCeiling::DeclaredNone;
        }
        let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
        context.register_boundary(symbol_id, None, boundary_name, signature);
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
            let param_handles: Vec<syntax_trees::item::StateParameterHandle> = context
                .syntax
                .items
                .state_parameters(state_sig.parameters)
                .to_vec();
            let ret_ref = state_sig.return_type;
            let reaches_span = state_sig.service_reaches;
            let suspends = state_sig.suspends;
            let blocks = state_sig.blocks;
            let mut parameters = Vec::with_capacity(param_handles.len());
            let mut erased = Vec::new();
            let mut borrowed = Vec::new();
            let mut ok = true;
            for param_handle in param_handles {
                let param = context.syntax.items.state_parameter(param_handle);
                let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                    ok = false;
                    break;
                };
                let Ok(Some(value_type)) = context.lower_type(bootstrap_machine, raw_ty, &[])
                else {
                    ok = false;
                    break;
                };
                let position = parameters.len();
                if param.relevance == language_core::BindingRelevance::Erased {
                    erased.push(position);
                }
                let access = if let syntax_trees::types::TypeReferenceNode::Reference {
                    access,
                    referee,
                    ..
                } = context
                    .syntax
                    .type_references
                    .type_reference(param.type_reference)
                {
                    if matches!(
                        context.syntax.type_references.type_reference(*referee),
                        syntax_trees::types::TypeReferenceNode::Slice { .. }
                    ) {
                        None
                    } else {
                        Some(*access)
                    }
                } else {
                    context.reference_access(raw_ty)
                };
                if let Some(access) = access {
                    let home = match value_type {
                        crate::body::ValueType::Scalar(scalar, _) => Some(format!("{scalar:?}")),
                        _ => None,
                    };
                    borrowed.push(Borrowed {
                        position,
                        proof_fields: Vec::new(),
                        access,
                        referent: BorrowedReferent::Value,
                        regions: Regions::NONE,
                        home,
                    });
                }
                parameters.push(value_type);
            }
            if !ok {
                continue;
            }
            let result = if ret_ref.is_valid() {
                match context
                    .type_reference_type(ret_ref)
                    .map(|raw_ty| context.lower_type(bootstrap_machine, raw_ty, &[]))
                {
                    Some(Ok(val)) => val,
                    _ => continue,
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
                termination: Termination::Promised,
                ranking: None,
            };
            if super::contracts::lower_state_signature_contracts(
                context,
                bootstrap_machine,
                &[],
                sig_handle,
                &mut signature,
            )
            .is_err()
            {
                continue;
            }
            let qualified = format!("{trait_name}::{method_name}");
            context.register_boundary(0, None, qualified, signature);
        }
    }

    // Pass 4: Plan MachineIds for every state of every registered Stage 04 specialization
    // (or fall back to monomorphic machines if no specializations were pre-registered).
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();

    if context.prepared.specialization_count() > 0 {
        let effective_entry = entry_specialization.or_else(|| {
            if !skipped_proof_data {
                return None;
            }
            for spec_slot in 0..context.prepared.specialization_count() {
                let entry = context.prepared.specs[spec_slot];
                if let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
                    && let Some(decl) = context.machine_decl(source)
                    && matches!(decl.name.as_str(context.syntax), "main" | "entry")
                {
                    return Some(SpecId::from_zero_based(spec_slot));
                }
            }
            None
        });
        let reachable_sources = effective_entry.map(|entry_spec| {
            collect_reachable_machine_sources(context, entry_spec, &machine_sources)
        });
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let entry = context.prepared.specs[spec_slot];
            let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
            else {
                continue;
            };
            if let Some(ref reachable) = reachable_sources
                && !reachable.contains(&source)
            {
                continue;
            }
            if entry.type_args.is_empty()
                && context
                    .machine_decl(source)
                    .is_some_and(|decl| !decl.type_parameters.is_empty())
            {
                continue;
            }
            plan_machine_states(
                context,
                &mut signatures,
                source,
                Some(spec_id),
                entry.declaration_symbol_id,
                entry.type_args.is_empty(),
            )?;
        }
        // Also plan any reachable monomorphic conformance member machines not directly registered in
        // `prepared.specs` (e.g. `UnitCombine::combine` referenced as a callable value).
        for &(symbol_id, source) in &machine_sources {
            if !matches!(source, MachineSource::ConformanceMember { .. }) {
                continue;
            }
            if let Some(ref reachable) = reachable_sources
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
            if context
                .machine_decl(source)
                .is_some_and(|decl| !decl.type_parameters.is_empty())
            {
                continue;
            }
            plan_machine_states(context, &mut signatures, source, None, symbol_id, true)?;
        }
    } else {
        for &(symbol_id, source) in &machine_sources {
            if context
                .machine_decl(source)
                .is_some_and(|decl| !decl.type_parameters.is_empty())
            {
                continue;
            }
            plan_machine_states(context, &mut signatures, source, None, symbol_id, true)?;
        }
    }

    Ok(signatures)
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

    let (shape, field_names, case_names, case_field_names) =
        context.lower_data_shape(bootstrap_machine, definition, &[])?;
    let record_name = definition.name.as_str(context.syntax).to_owned();
    let record_id = context.records.push(RecordType {
        multiplicity: source_multiplicity(definition.properties.multiplicity),
        cleanup: None,
        identity: record_name,
        shape,
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: !definition.lifetime_parameters.is_empty(),
        erased: Vec::new(),
    });
    context.bind_symbol_record(symbol_id, record_id);
    context.record_metadata.push(LoweredRecordMetadata {
        field_names,
        case_names,
        case_field_names,
    });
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

fn index_item_tree(
    context: &mut SideTableContext<'_>,
    item_handle: ItemHandle,
    data_items: &mut Vec<(u32, ItemHandle)>,
    machine_sources: &mut Vec<(u32, MachineSource)>,
    boundary_items: &mut Vec<(u32, ItemHandle)>,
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
            if machine_decl.bodyless || machine_decl.boundary {
                boundary_items.push((symbol_id, item_handle));
            } else if symbol_id != 0 {
                machine_sources.push((symbol_id, MachineSource::Item(item_handle)));
            }
            let nested_handles: Vec<ItemHandle> = machine_decl.nested_machines.handles().collect();
            for nested_handle in nested_handles {
                index_item_tree(
                    context,
                    nested_handle,
                    data_items,
                    machine_sources,
                    boundary_items,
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
                    if symbol_id != 0 && member_count == 1 {
                        context.bind_conformance_member(symbol_id, item_handle, member_index);
                    }
                    let nested_handles: Vec<ItemHandle> =
                        machine_decl.nested_machines.handles().collect();
                    for nested_handle in nested_handles {
                        index_item_tree(
                            context,
                            nested_handle,
                            data_items,
                            machine_sources,
                            boundary_items,
                        );
                    }
                    machine_sources.push((0, member_source));
                }
            }
        }
        _ => {}
    }
}

fn plan_machine_states(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    source: MachineSource,
    spec_id: Option<SpecId>,
    declaration_symbol_id: u32,
    is_monomorphic: bool,
) -> Checked<()> {
    let Some(machine_decl) = context.machine_decl(source) else {
        return Ok(());
    };
    if machine_decl.bodyless || machine_decl.boundary {
        return Ok(());
    }
    let states = context.syntax.items.state_handles(machine_decl.states);
    let state_count = states.len().max(1);
    let machine_name = machine_decl.name.as_str(context.syntax).to_owned();

    for state_index in 0..state_count {
        let machine_id = MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
        let state = states
            .get(state_index)
            .map(|&state_handle| context.syntax.items.state(state_handle));
        let signature = lower_machine_signature(
            context,
            machine_id,
            spec_id,
            declaration_symbol_id,
            machine_decl,
            state,
        )?;
        let pushed_id = signatures.push(signature);
        debug_assert_eq!(pushed_id, machine_id);

        if state_index == 0 {
            if let Some(spec) = spec_id {
                context.bind_spec_machine(spec, machine_id);
            }
            if is_monomorphic && declaration_symbol_id != 0 {
                context.bind_symbol_machine(declaration_symbol_id, machine_id);
            }
            context.bind_machine_name(machine_name.clone(), machine_id);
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
            source,
            state_index,
        });
    }
    Ok(())
}

fn lower_machine_signature(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    spec_id: Option<SpecId>,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
    state: Option<&State>,
) -> Checked<Signature> {
    let spec_type_args: Vec<u32> = spec_id
        .map(|id| context.prepared.specialization_type_args(id).to_vec())
        .unwrap_or_default();

    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = state {
        let param_handles = context.syntax.items.state_parameters(state.parameters);
        for (position, &param_handle) in param_handles.iter().enumerate() {
            let param = context.syntax.items.state_parameter(param_handle);
            let raw_type_id = context
                .type_reference_type(param.type_reference)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("parameter missing TypeId in TypedSideTable"),
                    )
                })?;
            let concrete_type_id =
                substitute_generic_param_type(context, raw_type_id, &spec_type_args);
            let value_type = context
                .lower_type(machine_id, concrete_type_id, &spec_type_args)?
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("unit parameter type not supported"),
                    )
                })?;
            let syntax_ref_access = match context
                .syntax
                .type_references
                .type_reference(param.type_reference)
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
            if let Some(access) =
                syntax_ref_access.or_else(|| context.reference_access(concrete_type_id))
            {
                let home = match value_type {
                    crate::body::ValueType::Scalar(scalar, _) => Some(format!("{scalar:?}")),
                    crate::body::ValueType::Record(..) | crate::body::ValueType::Rigid(_) => None,
                };
                borrowed.push(Borrowed {
                    position,
                    proof_fields: Vec::new(),
                    access,
                    referent: BorrowedReferent::Value,
                    regions: Regions::NONE,
                    home,
                });
            }
            if param.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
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
            let concrete = substitute_generic_param_type(context, raw_return_type, &spec_type_args);
            context.lower_type(machine_id, concrete, &spec_type_args)?
        } else {
            None
        }
    } else {
        None
    };

    let crashes = if machine_decl.declares_no_crash_route {
        CrashCeiling::Authored(Vec::new())
    } else {
        CrashCeiling::Inferred
    };

    let termination =
        if machine_decl.terminates_guarantee || !machine_decl.ranking_subjects.is_empty() {
            Termination::Promised
        } else {
            Termination::Silent
        };

    let operational = OperationalCeilings {
        suspension: if machine_decl.suspends {
            Some(true)
        } else if machine_decl.is_public {
            Some(false)
        } else {
            None
        },
        blocking: if machine_decl.blocks {
            Some(true)
        } else if machine_decl.is_public {
            Some(false)
        } else {
            None
        },
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    let invokes = if !machine_decl.is_public || !machine_decl.invokes.is_empty() {
        Ceiling::Inferred
    } else {
        Ceiling::Authored(Vec::new())
    };

    let reaches = if !machine_decl.service_reaches.is_empty() {
        Ceiling::Authored(context.lower_service_reaches(machine_decl.service_reaches))
    } else if !machine_decl.service_reach_keyword_source_spans.is_empty() || machine_decl.is_public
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
    Ok(signature)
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
fn is_directly_recursive_proof_data(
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
fn collect_reachable_machine_sources(
    context: &SideTableContext<'_>,
    entry_spec: SpecId,
    all_sources: &[(u32, MachineSource)],
) -> Vec<MachineSource> {
    let mut reachable: Vec<MachineSource> = Vec::new();
    let mut worklist: Vec<MachineSource> = Vec::new();

    if let Some(entry_row) = context.prepared.specs.get(entry_spec.zero_based_index())
        && let Some(entry_source) =
            context.machine_source_for_symbol(entry_row.declaration_symbol_id)
    {
        reachable.push(entry_source);
        worklist.push(entry_source);
    } else {
        return all_sources.iter().map(|&(_, src)| src).collect();
    }

    let enqueue = |src: MachineSource,
                   reachable: &mut Vec<MachineSource>,
                   worklist: &mut Vec<MachineSource>| {
        if !reachable.contains(&src) {
            reachable.push(src);
            worklist.push(src);
        }
    };

    while let Some(source) = worklist.pop() {
        let Some(machine_decl) = context.machine_decl(source) else {
            continue;
        };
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

        for &state_handle in context.syntax.items.state_handles(machine_decl.states) {
            let state = context.syntax.items.state(state_handle);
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

        for sym in referenced_symbols {
            if let Some(target) = context.machine_source_for_symbol(sym) {
                enqueue(target, &mut reachable, &mut worklist);
            }
        }
        for &(sym, candidate) in all_sources {
            if reachable.contains(&candidate) {
                continue;
            }
            let Some(cand_decl) = context.machine_decl(candidate) else {
                continue;
            };
            let cand_name = cand_decl.name.as_str(context.syntax);
            let matched = match candidate {
                MachineSource::ConformanceMember {
                    conformance_item, ..
                } => {
                    if let Item::Conformance(conformance) =
                        context.syntax.items.item(conformance_item)
                        && let Some(ref alias) = conformance.alias
                    {
                        let qual = alias.as_str(context.syntax);
                        referenced_qualified
                            .iter()
                            .any(|(q, m)| q == qual && m == cand_name)
                    } else {
                        false
                    }
                }
                MachineSource::Item(_) => {
                    (sym != 0 && referenced_names.iter().any(|name| name == cand_name))
                        || referenced_names.iter().any(|name| name == cand_name)
                }
            };
            if matched {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
    }

    reachable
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
    if let Some(sym) = context.effective_expression_symbol(None, expr_handle) {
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
            let target_name = call.target.as_str(context.syntax);
            if !target_name.is_empty() {
                names.push(target_name.to_owned());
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

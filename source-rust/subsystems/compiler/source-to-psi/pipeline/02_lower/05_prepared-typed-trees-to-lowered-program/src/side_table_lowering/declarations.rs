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
    Signature, StorageShape, Termination, source_multiplicity,
};
use crate::{Unserved, refuse};

/// Indexes all top-level, nested, and conformance items by their Stage 02 `SymbolId`,
/// lowers every monomorphic `Item::Data` declaration into `context.records`, and builds
/// the multi-state machine specialization plan and `IdTable<MachineId, Signature>`.
pub(crate) fn lower_declarations_and_signatures(
    context: &mut SideTableContext<'_>,
) -> Checked<IdTable<MachineId, Signature>> {
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");

    // Pass 1: Index all root items (including nested machines, conformances, boundaries,
    // and domains) by Stage 02 SymbolId.
    let mut data_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut machine_sources: Vec<(u32, MachineSource)> = Vec::new();
    let mut boundary_items: Vec<(u32, ItemHandle)> = Vec::new();

    let root_items: Vec<ItemHandle> = context.syntax.roots.items.clone();
    for item_handle in root_items {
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
    let mut monomorphic_data: Vec<(u32, ItemHandle)> = Vec::new();
    for &(symbol_id, item_handle) in &data_items {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !definition.type_parameters.is_empty() {
            continue;
        }
        let record_name = definition.name.as_str(context.syntax).to_owned();
        let placeholder = RecordType {
            multiplicity: source_multiplicity(definition.properties.multiplicity),
            cleanup: None,
            identity: record_name,
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: !definition.lifetime_parameters.is_empty(),
            erased: Vec::new(),
        };
        let record_id = context.records.push(placeholder);
        context.bind_symbol_record(symbol_id, record_id);
        context.record_metadata.push(LoweredRecordMetadata {
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: Vec::new(),
        });
        monomorphic_data.push((symbol_id, item_handle));
    }

    // Pass 3: Populate fields and sum cases for each monomorphic Data declaration.
    for &(symbol_id, item_handle) in &monomorphic_data {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(record_id) = context.record_for_symbol(symbol_id) else {
            continue;
        };
        let (shape, field_names, case_names, case_field_names) =
            context.lower_data_shape(bootstrap_machine, definition, &[])?;
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.shape = shape;
        }
        if let Some(metadata) = context.record_metadata.get_mut(record_id) {
            metadata.field_names = field_names;
            metadata.case_names = case_names;
            metadata.case_field_names = case_field_names;
        }
        let data_requires =
            lower_data_requires(context, bootstrap_machine, record_id, definition, &[])?;
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.requires = data_requires;
        }
    }

    // Pass 3b: Register bodyless / boundary machine declarations into `context.boundaries`.
    for &(symbol_id, item_handle) in &boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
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

    // Pass 4: Plan MachineIds for every state of every registered Stage 04 specialization
    // (or fall back to monomorphic machines if no specializations were pre-registered).
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();

    if context.prepared.specialization_count() > 0 {
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let entry = context.prepared.specs[spec_slot];
            let Some(source) = context.machine_source_for_symbol(entry.declaration_symbol_id)
            else {
                continue;
            };
            plan_machine_states(
                context,
                &mut signatures,
                source,
                Some(spec_id),
                entry.declaration_symbol_id,
                entry.type_args.is_empty(),
            )?;
        }
    } else {
        for &(symbol_id, source) in &machine_sources {
            plan_machine_states(context, &mut signatures, source, None, symbol_id, true)?;
        }
    }

    Ok(signatures)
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
            if let Some(access) = context.reference_access(concrete_type_id) {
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
        reaches: Ceiling::Authored(Vec::new()),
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

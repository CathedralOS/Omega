// Open finite-structural const generic checks, boundary-trait provider callback
// checks, and primary-file `Item::Const` standing `data requires` checks (passes 1e and 2).

use super::*;
use crate::body::{RecordType, Signature, StorageShape, ValueType};
use arena::IdTable;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::{CapabilityContractKind, Item, TypeParameterKind};
use syntax_trees::types::TypeReferenceNode;

pub(super) fn lower_open_enum_const_and_provider_forms(
    scope: &DeclarationFormsScope<'_>,
    forms: &mut Vec<terminal_check_tables::compilation::GenericForms>,
) {
    let input = &scope.input;
    let target = scope.target;
    let root_items = scope.root_items;
    let primary_generic_machines = scope.primary_generic_machines;

    // 1e. Open generic declaration checks for finite structural `const` parameters
    // (`machine choose<const Plan: Storage>() -> u32 ensures ...`) so checking one closed
    // specialization never discharges the generic body across all cases of `Storage`, and
    // for boundary-trait provider members with callback binders so a provider cannot call
    // its worker outside the trait's public callback contract.
    {
        let entry_id = MachineId::new(1).expect("nonzero machine id");
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let has_ensures = input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
                .any(|c| matches!(c.kind, CapabilityContractKind::Ensures));
            if !has_ensures {
                continue;
            }
            let type_parameters = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_parameters.is_empty()
                || !type_parameters
                    .iter()
                    .all(|tp| matches!(tp.kind, TypeParameterKind::Const { .. }))
            {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            for &root_h in root_items {
                if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                    context.bind_symbol_item(sym.raw(), root_h);
                }
            }
            let mut enum_const_parameters: Vec<(Option<u32>, String, ValueType)> = Vec::new();
            let mut all_finite_enums = true;
            for tp in type_parameters {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_finite_enums = false;
                    break;
                };
                let Some(ty_id) = context.type_reference_type(type_reference) else {
                    all_finite_enums = false;
                    break;
                };
                let Some(row) = input.typed.type_pool.row(ty_id) else {
                    all_finite_enums = false;
                    break;
                };
                if row.kind != typed_trees::TypeKind::Data {
                    all_finite_enums = false;
                    break;
                }
                let is_nullary_sum = context.item_for_symbol(row.data_first).is_some_and(|h| {
                    matches!(input.syntax.items.item(h), Item::Data(data)
                    if data.type_parameters.is_empty() && {
                        let members = input.syntax.items.data_members(data.members);
                        !members.is_empty()
                            && members.iter().all(|m| {
                                matches!(
                                    m,
                                    syntax_trees::item::DataMember::Variant(v)
                                        if v.payload.is_empty()
                                )
                            })
                    })
                });
                if !is_nullary_sum {
                    all_finite_enums = false;
                    break;
                }
                let Ok(Some(val_ty)) =
                    context.lower_type_for_reference(entry_id, type_reference, ty_id, &[])
                else {
                    all_finite_enums = false;
                    break;
                };
                let sym = input
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .map(SymbolId::raw);
                enum_const_parameters.push((sym, tp.name.as_str(input.syntax).to_owned(), val_ty));
            }
            if !all_finite_enums || enum_const_parameters.is_empty() {
                continue;
            }
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let parameter = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) = context
                    .type_reference_type(parameter.type_reference)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(entry_id, parameter.type_reference, ty, &[])
                            .ok()
                            .flatten()
                    })
                else {
                    params_ok = false;
                    break;
                };
                parameters.push(param_ty);
                formal_names.push(parameter.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let mut extra_formals = Vec::with_capacity(enum_const_parameters.len());
            for (sym, name, val_ty) in enum_const_parameters {
                parameters.push(val_ty);
                formal_names.push(name.clone());
                extra_formals.push((sym, name));
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Ok(ret) = context
                    .type_reference_type(entry_state.return_type)
                    .map(|ty| {
                        context.lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                    })
                    .transpose()
                else {
                    continue;
                };
                ret.flatten()
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = std::sync::Arc::from(parameters);
            signature.result = result_type;
            let _ = contracts::lower_machine_contracts(
                &mut context,
                None,
                contracts::MachineContractTarget {
                    machine_id: entry_id,
                    conformance: None,
                    spec_type_args: &[],
                    machine_decl: machine_def,
                    state: Some(&entry_state),
                },
                &mut signature,
            );
            // Only emit when at least one contract clause lowered onto `signature`.
            let dummy_spec = vec![typed_trees::TypeId::U32.raw(); type_parameters.len()];
            if signature.ensures.is_empty() {
                let _ = contracts::lower_machine_contracts(
                    &mut context,
                    None,
                    contracts::MachineContractTarget {
                        machine_id: entry_id,
                        conformance: None,
                        spec_type_args: &dummy_spec,
                        machine_decl: machine_def,
                        state: Some(&entry_state),
                    },
                    &mut signature,
                );
            }
            if signature.ensures.is_empty() {
                continue;
            }
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                bodies::OpenGenericLayoutTarget {
                    machine_id: entry_id,
                    source: context::MachineSource::Item(handle),
                    state: &entry_state,
                    spec_type_args: &[],
                },
                &extra_formals,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                &mut check_bodies,
                &mut signatures,
                crate::elaboration::SideTableProgramOptions {
                    entry: Some(entry_id),
                    records: Some(&context.records),
                    callables: Some(&context.callables),
                    nominal: &context.nominal,
                    ..Default::default()
                },
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(
                entry_id,
                &mut elaboration,
                crate::elaboration::FinishSideTableStorageOptions::default(),
            )
            .is_err()
            {
                continue;
            }
            if !publish_layout_observation_scalar_applications(
                &context.layout_observations,
                &mut elaboration.module,
            ) {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: Box::from(machine_def.name.as_str(input.syntax)),
                declared: Some(machine_def.name.source_span()),
                state: Box::from("entry"),
                formals: formal_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_index = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_index),
                name: Box::from(machine_def.name.as_str(input.syntax)),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }

        // Open check for boundary-trait provider conformance members whose trait requirement
        // declares a callback binder with authored contracts (`requires` / `ensures`): check the
        // provider member's body using the trait's public callback contract so a provider cannot
        // weaken its binder and call the worker outside the public contract.
        for (idx, &conf_handle) in root_items.iter().enumerate() {
            let Item::Conformance(conformance) = input.syntax.items.item(conf_handle) else {
                continue;
            };
            let conf_source = conformance
                .alias
                .as_ref()
                .unwrap_or(&conformance.trait_name)
                .source_span()
                .source_id;
            if !scope.is_primary_source(conf_source) {
                continue;
            }
            let Some(conf_sym) = input.resolved.item_symbol(input.dense_index, conf_handle) else {
                continue;
            };
            let Some(trait_sym) = input.resolved.conformance_trait(conf_sym) else {
                continue;
            };
            let Some(trait_def) = root_items.iter().find_map(|&item| {
                if input.resolved.item_symbol(input.dense_index, item) != Some(trait_sym) {
                    return None;
                }
                match input.syntax.items.item(item) {
                    Item::Trait(trait_def) if trait_def.is_boundary => Some(trait_def),
                    _ => None,
                }
            }) else {
                continue;
            };
            let trait_sigs = input.syntax.items.state_signatures(trait_def.machines);
            for (member_index, member) in input
                .syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                let syntax_trees::item::ConformanceMember::Machine(member_machine) = member else {
                    continue;
                };
                let member_name = member_machine.name.as_str(input.syntax);
                let Some(&trait_sig_handle) = trait_sigs.iter().find(|&&sig_h| {
                    input
                        .syntax
                        .items
                        .state_signature(sig_h)
                        .name
                        .as_str(input.syntax)
                        == member_name
                }) else {
                    continue;
                };
                let trait_signature = input.syntax.items.state_signature(trait_sig_handle);
                let trait_tparams = input
                    .syntax
                    .items
                    .type_parameters(trait_signature.type_parameters);
                let member_tparams = input
                    .syntax
                    .items
                    .type_parameters(member_machine.type_parameters);
                if trait_tparams.len() != member_tparams.len() || trait_tparams.is_empty() {
                    continue;
                }
                let state_handles = input.syntax.items.state_handles(member_machine.states);
                if state_handles.len() != 1 {
                    continue;
                }
                let entry_state = input.syntax.items.state(state_handles[0]).clone();
                let mut context = SideTableContext::new(
                    input.syntax,
                    input.dense_index,
                    input.resolved,
                    input.typed,
                    input.prepared,
                );
                context.target = target;
                context.active_type_parameters = Some(member_machine.type_parameters);
                for &root_h in root_items {
                    if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                        context.bind_symbol_item(sym.raw(), root_h);
                    }
                }
                let spec_arguments: Vec<u32> = member_tparams
                    .iter()
                    .map(|tp| match tp.kind {
                        TypeParameterKind::Type => typed_trees::TypeId::U32.raw(),
                        _ => typed_trees::TypeId::U32.raw(),
                    })
                    .collect();
                let mut callback_formals: Vec<(Option<u32>, String, ValueType)> = Vec::new();
                for (trait_tp, member_tp) in trait_tparams.iter().zip(member_tparams.iter()) {
                    let TypeParameterKind::Const {
                        type_reference: trait_cb_ref,
                    } = trait_tp.kind
                    else {
                        continue;
                    };
                    let cb_sig_handle =
                        match input.syntax.type_references.type_reference(trait_cb_ref) {
                            TypeReferenceNode::Callable { signature } => Some(*signature),
                            TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                                input
                                    .resolved
                                    .type_symbol(input.dense_index, trait_cb_ref)
                                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                                    .and_then(|item| match input.syntax.items.item(item) {
                                        Item::TypeAlias(alias) => {
                                            let exp = if alias.expansion.is_valid() {
                                                alias.expansion
                                            } else {
                                                alias.authored_expansion
                                            };
                                            match input.syntax.type_references.type_reference(exp) {
                                                TypeReferenceNode::Callable { signature } => {
                                                    Some(*signature)
                                                }
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    })
                            }
                            _ => None,
                        };
                    let Some(sig_handle) = cb_sig_handle else {
                        continue;
                    };
                    if input
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .contracts
                        .is_empty()
                    {
                        continue;
                    }
                    let lowered_from_ref = context
                        .type_reference_type(trait_cb_ref)
                        .and_then(|cb_ty_id| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    trait_cb_ref,
                                    cb_ty_id,
                                    &spec_arguments,
                                )
                                .ok()
                                .flatten()
                        })
                        .filter(|val_ty| match val_ty {
                            ValueType::Scalar(ScalarType::Callable(contract_id), _) => context
                                .callables
                                .contracts
                                .get(*contract_id)
                                .is_some_and(|contract| !contract.signature.requires.is_empty()),
                            _ => false,
                        });
                    let callback_value_type = if let Some(val_ty) = lowered_from_ref {
                        val_ty
                    } else {
                        let state_sig = input.syntax.items.state_signature(sig_handle);
                        let mut cb_params = Vec::new();
                        let mut cb_ok = true;
                        for &param_handle in
                            input.syntax.items.state_parameters(state_sig.parameters)
                        {
                            let parameter = input.syntax.items.state_parameter(param_handle);
                            if parameter.relevance == language_core::BindingRelevance::Erased {
                                continue;
                            }
                            let param_ty = context
                                .type_reference_type(parameter.type_reference)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            parameter.type_reference,
                                            ty,
                                            &spec_arguments,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(
                                            entry_id,
                                            typed_trees::TypeId::U32,
                                            &spec_arguments,
                                        )
                                        .ok()
                                        .flatten()
                                });
                            if let Some(vt) = param_ty {
                                cb_params.push(vt);
                            } else {
                                cb_ok = false;
                                break;
                            }
                        }
                        if !cb_ok {
                            continue;
                        }
                        let cb_result = if state_sig.return_type.is_valid() {
                            context
                                .type_reference_type(state_sig.return_type)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            state_sig.return_type,
                                            ty,
                                            &spec_arguments,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(
                                            entry_id,
                                            typed_trees::TypeId::U32,
                                            &spec_arguments,
                                        )
                                        .ok()
                                        .flatten()
                                })
                        } else {
                            None
                        };
                        let mut contract_sig = Signature::unread();
                        contract_sig.parameters = std::sync::Arc::from(cb_params);
                        contract_sig.result = cb_result;
                        contract_sig.operational.suspension = Some(false);
                        contract_sig.operational.blocking = Some(false);
                        contract_sig.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                        contract_sig.reaches = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.invokes = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.termination = crate::body::Termination::Promised;
                        let Ok(requires_origins) = contracts::lower_state_signature_contracts(
                            &mut context,
                            contracts::StateSignatureContractTarget {
                                signatures: None,
                                type_param_names: &[],
                                machine_id: entry_id,
                                spec_type_args: &spec_arguments,
                                state_sig_handle: sig_handle,
                            },
                            &mut contract_sig,
                            None,
                        ) else {
                            continue;
                        };
                        if contract_sig.requires.is_empty() {
                            continue;
                        }
                        let contract_id = context.intern_callable_contract(
                            format!("trait_cb#{idx}_{member_index}"),
                            contract_sig,
                            requires_origins,
                            Vec::new(),
                        );
                        context
                            .contract_signatures
                            .insert(contract_id.get(), sig_handle);
                        ValueType::plain(ScalarType::Callable(contract_id))
                    };
                    let member_sym = input
                        .resolved
                        .parameter_symbol(member_tp.name.source_span())
                        .map(SymbolId::raw);
                    callback_formals.push((
                        member_sym,
                        member_tp.name.as_str(input.syntax).to_owned(),
                        callback_value_type,
                    ));
                }
                if callback_formals.is_empty() {
                    continue;
                }
                let mut parameters = Vec::new();
                let mut formal_names = Vec::new();
                let mut params_ok = true;
                for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                    let parameter = input.syntax.items.state_parameter(param_handle);
                    let Some(param_ty) = context
                        .type_reference_type(parameter.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    parameter.type_reference,
                                    ty,
                                    &spec_arguments,
                                )
                                .ok()
                                .flatten()
                        })
                    else {
                        params_ok = false;
                        break;
                    };
                    parameters.push(param_ty);
                    formal_names.push(parameter.name.as_str(input.syntax).to_owned());
                }
                if !params_ok {
                    continue;
                }
                let base_param_count = parameters.len();
                let mut extra_formals = Vec::with_capacity(callback_formals.len());
                for (sym, name, val_ty) in callback_formals {
                    parameters.push(val_ty);
                    formal_names.push(name.clone());
                    extra_formals.push((sym, name));
                }
                let callback_invocations: Vec<terminal_psi::TerminalCallableInvocation> =
                    (base_param_count..parameters.len())
                        .map(|param_index| {
                            terminal_psi::TerminalCallableInvocation::Parameter(param_index as u32)
                        })
                        .collect();
                let result_type = if entry_state.return_type.is_valid() {
                    let Ok(ret) = context
                        .type_reference_type(entry_state.return_type)
                        .map(|ty| {
                            context.lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_arguments,
                            )
                        })
                        .transpose()
                    else {
                        continue;
                    };
                    ret.flatten()
                } else {
                    None
                };
                let mut signature = Signature::unread();
                signature.parameters = std::sync::Arc::from(parameters);
                signature.result = result_type;
                signature.operational.suspension = Some(false);
                signature.operational.blocking = Some(false);
                signature.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                signature.reaches = crate::body::Ceiling::Authored(Vec::new());
                signature.invokes = crate::body::Ceiling::Inferred;
                signature.termination = crate::body::Termination::Promised;
                let mut contract_spec_arguments = Vec::with_capacity(
                    input
                        .syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                        .len()
                        + spec_arguments.len(),
                );
                for conf_tp in input
                    .syntax
                    .items
                    .type_parameters(conformance.type_parameters)
                {
                    let _ = conf_tp;
                    contract_spec_arguments.push(typed_trees::TypeId::U32.raw());
                }
                contract_spec_arguments.extend_from_slice(&spec_arguments);
                if contracts::lower_machine_contracts(
                    &mut context,
                    None,
                    contracts::MachineContractTarget {
                        machine_id: entry_id,
                        conformance: Some(conf_handle),
                        spec_type_args: &contract_spec_arguments,
                        machine_decl: member_machine,
                        state: Some(&entry_state),
                    },
                    &mut signature,
                )
                .is_err()
                {
                    continue;
                }
                let mut signatures = IdTable::default();
                signatures.push(signature);
                let Ok(body) = bodies::lower_open_generic_layout_body(
                    &mut context,
                    &signatures,
                    bodies::OpenGenericLayoutTarget {
                        machine_id: entry_id,
                        source: context::MachineSource::ConformanceMember {
                            conformance_item: conf_handle,
                            member_index,
                        },
                        state: &entry_state,
                        spec_type_args: &spec_arguments,
                    },
                    &extra_formals,
                    Vec::new(),
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    &mut check_bodies,
                    &mut signatures,
                    crate::elaboration::SideTableProgramOptions {
                        entry: Some(entry_id),
                        records: Some(&context.records),
                        callables: Some(&context.callables),
                        nominal: &context.nominal,
                        ..Default::default()
                    },
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(
                    entry_id,
                    &mut elaboration,
                    crate::elaboration::FinishSideTableStorageOptions::default(),
                )
                .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    member_name,
                    "entry",
                );
                // The synthetic open-check form materializes static callback
                // binders as trailing parameters, so allow invoking only those
                // callback parameters in this synthetic envelope.
                if let Some(Some(machine_envelope)) = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelopes
                    .first_mut()
                {
                    machine_envelope.envelope.invocations = callback_invocations;
                }
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(terminal_check_tables::names::MachineNames {
                    machine: Box::from(member_name),
                    declared: Some(member_machine.name.source_span()),
                    state: Box::from("entry"),
                    formals: formal_names
                        .into_iter()
                        .map(String::into_boxed_str)
                        .collect(),
                    ..Default::default()
                });
                elaboration.names = names;
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(
                        conf_sym.raw().wrapping_add(idx as u32 + 1),
                    ),
                    name: Box::from(member_name),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }
}

pub(super) fn lower_const_standing_requires_forms(
    scope: &DeclarationFormsScope<'_>,
    has_primary_const: bool,
    has_data_with_requires: bool,
    forms: &mut Vec<terminal_check_tables::compilation::GenericForms>,
) -> Checked<()> {
    let input = &scope.input;
    let target = scope.target;
    let root_items = scope.root_items;
    let entry_id = scope.entry_id;

    // 2. Primary-file `Item::Const` standing `data requires` checks.
    if has_primary_const && has_data_with_requires {
        let mut context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        context.target = target;
        if lower_declarations_and_signatures(
            &mut context,
            DeclarationLoweringOptions {
                entry_specialization: input.entry_specialization,
                ..Default::default()
            },
        )
        .is_ok()
        {
            fn record_has_standing_requires(
                records: &IdTable<StructuralTypeId, RecordType>,
                record_id: StructuralTypeId,
                visited: &mut Vec<StructuralTypeId>,
            ) -> bool {
                if visited.contains(&record_id) {
                    return false;
                }
                visited.push(record_id);
                let Some(record) = records.get(record_id) else {
                    return false;
                };
                if !record.requires.is_empty() {
                    return true;
                }
                match &record.shape {
                StorageShape::Record(fields) => fields.iter().any(|field| {
                    matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                }),
                StorageShape::FixedArray { element, .. } => {
                    record_has_standing_requires(records, *element, visited)
                }
                StorageShape::Sum(cases) => cases.iter().any(|case| {
                    case.fields.iter().any(|field| {
                        matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                    })
                }),
                _ => false,
            }
            }

            let const_items: Vec<(usize, syntax_trees::item::ItemHandle)> = root_items
                .iter()
                .enumerate()
                .filter_map(|(idx, &handle)| match input.syntax.items.item(handle) {
                    Item::Const(const_def)
                        if scope.is_primary_source(const_def.name.source_span().source_id) =>
                    {
                        Some((idx, handle))
                    }
                    _ => None,
                })
                .collect();

            for (idx, handle) in const_items {
                let Item::Const(const_def) = input.syntax.items.item(handle) else {
                    continue;
                };
                let value_expr = const_def.value();
                if !value_expr.is_valid() {
                    continue;
                }
                let const_type = context
                    .type_reference_type(const_def.type_reference)
                    .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    .or_else(|| {
                        context
                            .effective_expression_type(None, value_expr)
                            .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    });
                let Some(const_value_type) = const_type else {
                    continue;
                };
                let ValueType::Record(record_id, _, _) = const_value_type else {
                    continue;
                };
                let mut visited = Vec::new();
                if !record_has_standing_requires(&context.records, record_id, &mut visited) {
                    continue;
                }

                let mut signatures = IdTable::default();
                let mut const_sig = Signature::unread();
                const_sig.result = Some(const_value_type);
                signatures.push(const_sig);
                let Ok(body) = bodies::lower_const_initializer_body(
                    &mut context,
                    &signatures,
                    entry_id,
                    handle,
                    value_expr,
                    const_value_type,
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    &mut check_bodies,
                    &mut signatures,
                    crate::elaboration::SideTableProgramOptions {
                        entry: Some(entry_id),
                        records: Some(&context.records),
                        nominal: &context.nominal,
                        ..Default::default()
                    },
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(
                    entry_id,
                    &mut elaboration,
                    crate::elaboration::FinishSideTableStorageOptions::default(),
                )
                .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    const_def.name.as_str(input.syntax),
                    "const",
                );
                let machine_names = terminal_check_tables::names::MachineNames {
                    machine: Box::from(const_def.name.as_str(input.syntax)),
                    declared: Some(const_def.name.source_span()),
                    state: Box::from("const"),
                    ..Default::default()
                };
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(machine_names);
                elaboration.names = names;
                for group in context.clause_calls.chunk_by(|a, b| a.0 == b.0) {
                    let machine_id = group[0].0;
                    if let Some(machine) = elaboration.module.machine(machine_id) {
                        elaboration.clause_applications.push(
                            terminal_check_tables::program::ClauseApplications {
                                diagnostic: machine_id,
                                inputs: machine.parameters.clone(),
                                places: machine.structural_parameters.clone(),
                                result: machine.result.clone(),
                                calls: group.iter().map(|(_, call)| call.clone()).collect(),
                            },
                        );
                    }
                }
                context.populate_elaboration_boundary_diagnostics(&mut elaboration);

                let symbol_idx = input
                    .resolved
                    .item_symbol(input.dense_index, handle)
                    .map_or(idx as u32 + 1, |s| s.raw());
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                    name: Box::from(const_def.name.as_str(input.syntax)),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }

    Ok(())
}

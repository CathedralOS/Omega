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
        let mut symbol_items_cache: Option<Vec<(u32, syntax_trees::item::ItemHandle)>> = None;
        let lookup_symbol_item =
            |cache: &mut Option<Vec<(u32, syntax_trees::item::ItemHandle)>>,
             symbol_raw: u32|
             -> Option<syntax_trees::item::ItemHandle> {
                let table = cache.get_or_insert_with(|| {
                    let mut rows: Vec<(u32, syntax_trees::item::ItemHandle)> = root_items
                        .iter()
                        .filter_map(|&item_handle| {
                            let sym = input.resolved.item_symbol(input.dense_index, item_handle)?;
                            Some((sym.raw(), item_handle))
                        })
                        .collect();
                    rows.sort_unstable_by_key(|&(sym, _)| sym);
                    rows
                });
                table
                    .binary_search_by_key(&symbol_raw, |&(sym, _)| sym)
                    .ok()
                    .map(|position| table[position].1)
            };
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
            // Hoist the finite nullary-sum check before allocating `SideTableContext`
            // and binding all `root_items` so non-enum const-generic machines skip cheaply.
            let all_const_params_are_nullary_enums = type_parameters.iter().all(|tp| {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    return false;
                };
                let Some(type_ref_slot) = input.dense_index.type_reference_slot(type_reference)
                else {
                    return false;
                };
                let Some(ty_id) = input.typed.type_reference_type(type_ref_slot) else {
                    return false;
                };
                let Some(row) = input.typed.type_pool.row(ty_id) else {
                    return false;
                };
                if row.kind != typed_trees::TypeKind::Data {
                    return false;
                }
                lookup_symbol_item(&mut symbol_items_cache, row.data_first).is_some_and(
                    |data_handle| {
                        matches!(input.syntax.items.item(data_handle), Item::Data(data)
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
                    },
                )
            });
            if !all_const_params_are_nullary_enums {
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
            let Some(trait_item) = lookup_symbol_item(&mut symbol_items_cache, trait_sym.raw())
            else {
                continue;
            };
            let Item::Trait(trait_def) = input.syntax.items.item(trait_item) else {
                continue;
            };
            if !trait_def.is_boundary {
                continue;
            }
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
                // Hoist callback-binder presence check before constructing `SideTableContext`
                // and binding all `root_items` so non-callback generic provider members skip cheaply.
                let has_contracted_callback_binder = trait_tparams.iter().any(|trait_tp| {
                    let TypeParameterKind::Const {
                        type_reference: trait_cb_ref,
                    } = trait_tp.kind
                    else {
                        return false;
                    };
                    let cb_sig_handle = match input
                        .syntax
                        .type_references
                        .type_reference(trait_cb_ref)
                    {
                        TypeReferenceNode::Callable { signature } => Some(*signature),
                        TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => input
                            .resolved
                            .type_symbol(input.dense_index, trait_cb_ref)
                            .and_then(|sym| lookup_symbol_item(&mut symbol_items_cache, sym.raw()))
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
                                        TypeReferenceNode::Named(_)
                                        | TypeReferenceNode::Generic { .. }
                                        | TypeReferenceNode::Reference { .. }
                                        | TypeReferenceNode::Constrained { .. }
                                        | TypeReferenceNode::FixedArray { .. }
                                        | TypeReferenceNode::Slice { .. }
                                        | TypeReferenceNode::StaticSelection(_)
                                        | TypeReferenceNode::ConstructorCarrier(_)
                                        | TypeReferenceNode::ConstExpression(_)
                                        | TypeReferenceNode::SomeOpening(_)
                                        | TypeReferenceNode::Unit => None,
                                    }
                                }
                                Item::Capability(_)
                                | Item::Conformance(_)
                                | Item::Const(_)
                                | Item::Data(_)
                                | Item::Domain(_)
                                | Item::Machine(_)
                                | Item::Measure(_)
                                | Item::Package(_)
                                | Item::Trait(_)
                                | Item::Use(_) => None,
                            }),
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => None,
                    };
                    cb_sig_handle.is_some_and(|sig_handle| {
                        !input
                            .syntax
                            .items
                            .state_signature(sig_handle)
                            .contracts
                            .is_empty()
                    })
                });
                if !has_contracted_callback_binder {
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

fn data_symbol_may_have_standing_requires(
    input: &SideTableLoweringInput<'_>,
    data_by_symbol: &[(u32, syntax_trees::item::ItemHandle)],
    symbol_raw: u32,
    visited_types: &mut Vec<typed_trees::TypeId>,
    visited_data_symbols: &mut Vec<u32>,
) -> bool {
    if visited_data_symbols.contains(&symbol_raw) {
        return false;
    }
    visited_data_symbols.push(symbol_raw);
    let Ok(position) = data_by_symbol.binary_search_by_key(&symbol_raw, |&(sym, _)| sym) else {
        // Fail closed when a referenced `Data` symbol is not present in root items
        // (for example, a nested `data` declaration) so standing `requires` are never skipped.
        return true;
    };
    let Item::Data(data_def) = input.syntax.items.item(data_by_symbol[position].1) else {
        return true;
    };
    if !data_def.requires_facts.is_empty() {
        return true;
    }
    for member in input.syntax.items.data_members(data_def.members) {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                let Some(slot) = input.dense_index.type_reference_slot(field.type_reference) else {
                    return true;
                };
                let Some(field_type) = input.typed.type_reference_type(slot) else {
                    return true;
                };
                if type_may_have_standing_requires(
                    input,
                    data_by_symbol,
                    field_type,
                    visited_types,
                    visited_data_symbols,
                ) {
                    return true;
                }
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                if !variant.requires_facts.is_empty() {
                    return true;
                }
                for field in input.syntax.items.data_payload_fields(variant.payload) {
                    let Some(slot) = input.dense_index.type_reference_slot(field.type_reference)
                    else {
                        return true;
                    };
                    let Some(field_type) = input.typed.type_reference_type(slot) else {
                        return true;
                    };
                    if type_may_have_standing_requires(
                        input,
                        data_by_symbol,
                        field_type,
                        visited_types,
                        visited_data_symbols,
                    ) {
                        return true;
                    }
                }
            }
            syntax_trees::item::DataMember::Retired(_) => {}
        }
    }
    false
}

fn type_may_have_standing_requires(
    input: &SideTableLoweringInput<'_>,
    data_by_symbol: &[(u32, syntax_trees::item::ItemHandle)],
    type_id: typed_trees::TypeId,
    visited_types: &mut Vec<typed_trees::TypeId>,
    visited_data_symbols: &mut Vec<u32>,
) -> bool {
    use typed_trees::TypeKind;
    if visited_types.contains(&type_id) {
        return false;
    }
    visited_types.push(type_id);
    let Some(row) = input.typed.type_pool.row(type_id) else {
        return true;
    };
    match row.kind {
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => false,
        TypeKind::Array => {
            let Some(element_type) = typed_trees::TypeId::new(row.data_first) else {
                return true;
            };
            type_may_have_standing_requires(
                input,
                data_by_symbol,
                element_type,
                visited_types,
                visited_data_symbols,
            )
        }
        TypeKind::Tuple => input
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .any(|&raw_arg| {
                let Some(element_type) = typed_trees::TypeId::new(raw_arg) else {
                    return true;
                };
                type_may_have_standing_requires(
                    input,
                    data_by_symbol,
                    element_type,
                    visited_types,
                    visited_data_symbols,
                )
            }),
        TypeKind::Data => data_symbol_may_have_standing_requires(
            input,
            data_by_symbol,
            row.data_first,
            visited_types,
            visited_data_symbols,
        ),
        TypeKind::GenericInstance => {
            if data_symbol_may_have_standing_requires(
                input,
                data_by_symbol,
                row.data_first,
                visited_types,
                visited_data_symbols,
            ) {
                return true;
            }
            input
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .any(|&raw_arg| {
                    // Only inspect arguments that refer to rows in `type_pool` (const-encoded
                    // arguments cannot name `Data` types with standing `requires`).
                    typed_trees::TypeId::new(raw_arg)
                        .filter(|&arg_type| input.typed.type_pool.row(arg_type).is_some())
                        .is_some_and(|arg_type| {
                            type_may_have_standing_requires(
                                input,
                                data_by_symbol,
                                arg_type,
                                visited_types,
                                visited_data_symbols,
                            )
                        })
                })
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
        let const_items: Vec<(usize, syntax_trees::item::ItemHandle)> = root_items
            .iter()
            .enumerate()
            .filter_map(|(idx, &handle)| match input.syntax.items.item(handle) {
                Item::Const(const_def)
                    if scope.is_primary_source(const_def.name.source_span().source_id)
                        && const_def.value().is_valid() =>
                {
                    Some((idx, handle))
                }
                Item::Const(_)
                | Item::Capability(_)
                | Item::Conformance(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => None,
            })
            .collect();
        if const_items.is_empty() {
            return Ok(());
        }
        let mut data_by_symbol: Vec<(u32, syntax_trees::item::ItemHandle)> = root_items
            .iter()
            .filter_map(|&item_handle| match input.syntax.items.item(item_handle) {
                Item::Data(_) => input
                    .resolved
                    .item_symbol(input.dense_index, item_handle)
                    .map(|sym| (sym.raw(), item_handle)),
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => None,
            })
            .collect();
        data_by_symbol.sort_unstable_by_key(|&(sym, _)| sym);

        // Pre-filter directly on `typed.type_pool` + frozen `syntax` so we skip
        // whole-program `lower_declarations_and_signatures` whenever zero primary
        // `const` items transitively reference a `Data` declaration with standing `requires`.
        let mut visited_types = Vec::new();
        let mut visited_data_symbols = Vec::new();
        let any_const_needs_requires_check = const_items.iter().any(|&(_, handle)| {
            let Item::Const(const_def) = input.syntax.items.item(handle) else {
                return false;
            };
            let annotated_type = input
                .dense_index
                .type_reference_slot(const_def.type_reference)
                .and_then(|slot| input.typed.type_reference_type(slot));
            let value_type = input
                .dense_index
                .expression_slot(const_def.value())
                .and_then(|slot| input.typed.expression_type(slot));
            let check = |ty: typed_trees::TypeId,
                         visited_types: &mut Vec<typed_trees::TypeId>,
                         visited_data_symbols: &mut Vec<u32>| {
                visited_types.clear();
                visited_data_symbols.clear();
                type_may_have_standing_requires(
                    input,
                    &data_by_symbol,
                    ty,
                    visited_types,
                    visited_data_symbols,
                )
            };
            annotated_type
                .is_some_and(|ty| check(ty, &mut visited_types, &mut visited_data_symbols))
                || value_type
                    .is_some_and(|ty| check(ty, &mut visited_types, &mut visited_data_symbols))
        });
        if !any_const_needs_requires_check {
            return Ok(());
        }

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

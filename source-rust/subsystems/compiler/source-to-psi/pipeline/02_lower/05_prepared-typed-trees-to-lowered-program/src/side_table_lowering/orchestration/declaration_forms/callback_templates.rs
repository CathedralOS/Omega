// Open static-callback generic template declaration-form checks (pass 1d-callbacks).

use super::*;
use crate::SourceOrigin;
use crate::body::{Body, Signature, ValueType};
use arena::IdTable;
use semantic_vocabulary::ScalarType;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::{Item, TypeParameterKind};

fn resolve_callback_bound_signature_handle_read_only(
    input: &SideTableLoweringInput<'_>,
    symbol_items: &[(u32, syntax_trees::item::ItemHandle)],
    type_reference: syntax_trees::types::TypeReferenceHandle,
    depth: usize,
) -> Option<syntax_trees::item::StateSignatureHandle> {
    if !type_reference.is_valid() || depth > 32 {
        return None;
    }
    match input.syntax.type_references.type_reference(type_reference) {
        syntax_trees::types::TypeReferenceNode::Callable { signature } => Some(*signature),
        syntax_trees::types::TypeReferenceNode::Named(_)
        | syntax_trees::types::TypeReferenceNode::Generic { .. }
        | syntax_trees::types::TypeReferenceNode::StaticSelection(_) => {
            let symbol = input
                .resolved
                .type_symbol(input.dense_index, type_reference)?;
            if let Some((owner, ordinal)) = input.resolved.trait_method(symbol) {
                let trait_pos = symbol_items
                    .binary_search_by_key(&owner.raw(), |&(sym, _)| sym)
                    .ok()?;
                let Item::Trait(definition) = input.syntax.items.item(symbol_items[trait_pos].1)
                else {
                    return None;
                };
                return input
                    .syntax
                    .items
                    .state_signatures(definition.machines)
                    .get(ordinal as usize)
                    .copied();
            }
            let item_pos = symbol_items
                .binary_search_by_key(&symbol.raw(), |&(sym, _)| sym)
                .ok()?;
            let target = match input.syntax.items.item(symbol_items[item_pos].1) {
                Item::Data(data) => data.generic_instance?,
                Item::TypeAlias(alias) if alias.expansion.is_valid() => alias.expansion,
                Item::TypeAlias(alias) => alias.authored_expansion,
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::Use(_) => return None,
            };
            resolve_callback_bound_signature_handle_read_only(
                input,
                symbol_items,
                target,
                depth + 1,
            )
        }
        syntax_trees::types::TypeReferenceNode::Reference { .. }
        | syntax_trees::types::TypeReferenceNode::Constrained { .. }
        | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
        | syntax_trees::types::TypeReferenceNode::Slice { .. }
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
        | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
        | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
        | syntax_trees::types::TypeReferenceNode::Unit => None,
    }
}

pub(super) fn lower_open_callback_template_forms(
    scope: &DeclarationFormsScope<'_>,
    forms: &mut Vec<terminal_check_tables::compilation::GenericForms>,
) {
    let input = &scope.input;
    let target = scope.target;
    let primary_generic_machines = scope.primary_generic_machines;
    let entry_id = scope.entry_id;

    // 1d. Open static-callback generic template checks (requirements, ensures,
    // crash ceilings, and opaque `F::ensures(...)` result relations).
    if !primary_generic_machines.is_empty() {
        let mut symbol_items_cache: Option<Vec<(u32, syntax_trees::item::ItemHandle)>> = None;
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            if machine_def.bodyless || machine_def.boundary {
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
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            // Hoist callback-binder check BEFORE allocating `SideTableContext`,
            // indexing all `root_items`, and lowering every primary monomorphic `Data` item.
            let symbol_items = symbol_items_cache.get_or_insert_with(|| {
                let mut rows: Vec<(u32, syntax_trees::item::ItemHandle)> = input
                    .syntax
                    .roots
                    .items
                    .iter()
                    .filter_map(|&root_item| {
                        let sym = input.resolved.item_symbol(input.dense_index, root_item)?;
                        Some((sym.raw(), root_item))
                    })
                    .collect();
                rows.sort_unstable_by_key(|&(sym, _)| sym);
                rows
            });
            let mut all_callback_binders = true;
            for tp in type_parameters {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_callback_binders = false;
                    break;
                };
                if input
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .is_none()
                    || resolve_callback_bound_signature_handle_read_only(
                        input,
                        symbol_items,
                        type_reference,
                        0,
                    )
                    .is_none()
                {
                    all_callback_binders = false;
                    break;
                }
            }
            if !all_callback_binders {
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
            let mut data_items = Vec::new();
            let mut machine_sources = Vec::new();
            let mut boundary_items = Vec::new();
            let mut nested_in_conformance = Vec::new();
            for &root_item in &input.syntax.roots.items {
                context.bind_root_machine(root_item);
                declarations::index_item_tree(
                    &mut context,
                    root_item,
                    None,
                    false,
                    &mut data_items,
                    &mut machine_sources,
                    &mut boundary_items,
                    &mut nested_in_conformance,
                );
            }
            let mut visiting_data = Vec::new();
            let mut lowered_monomorphic_data = Vec::new();
            for &(symbol_id, data_handle) in &data_items {
                let Item::Data(data_def) = input.syntax.items.item(data_handle) else {
                    continue;
                };
                if !data_def.type_parameters.is_empty()
                    || data_def.generic_instance.is_some()
                    || !scope.is_primary_source(data_def.name.source_span().source_id)
                {
                    continue;
                }
                let _ = declarations::lower_monomorphic_data_topological(
                    &mut context,
                    entry_id,
                    symbol_id,
                    data_handle,
                    &data_items,
                    &[],
                    &mut visiting_data,
                    &mut lowered_monomorphic_data,
                );
                visiting_data.clear();
            }

            let mut binder_entries: Vec<(
                SymbolId,
                String,
                syntax_trees::item::StateSignatureHandle,
            )> = Vec::with_capacity(type_parameters.len());
            let mut resolved_all_binders = true;
            for tp in type_parameters {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    resolved_all_binders = false;
                    break;
                };
                let Some(param_sym) = input.resolved.parameter_symbol(tp.name.source_span()) else {
                    resolved_all_binders = false;
                    break;
                };
                let Some(sig_handle) =
                    declarations::resolve_callback_bound_signature_handle(&context, type_reference)
                else {
                    resolved_all_binders = false;
                    break;
                };
                binder_entries.push((
                    param_sym,
                    tp.name.as_str(input.syntax).to_owned(),
                    sig_handle,
                ));
            }
            if !resolved_all_binders || binder_entries.is_empty() {
                continue;
            }

            // Build abstract requirement signatures for each static callback binder
            // (`MachineId(2)`, `MachineId(3)`, ...), keeping `MachineId(1)` for the
            // open generic template itself.
            let mut requirement_ids: Vec<MachineId> = Vec::with_capacity(binder_entries.len());
            let mut requirement_sigs: Vec<(SymbolId, String, Signature)> =
                Vec::with_capacity(binder_entries.len());
            let mut binders_ok = true;
            for (binder_offset, (param_sym, binder_name, sig_handle)) in
                binder_entries.iter().enumerate()
            {
                let req_id = MachineId::new((binder_offset as u64) + 2)
                    .expect("nonzero requirement machine id");
                let state_signature = input.syntax.items.state_signature(*sig_handle).clone();
                let parameter_handles = input
                    .syntax
                    .items
                    .state_parameters(state_signature.parameters)
                    .to_vec();
                let mut parameters = Vec::with_capacity(parameter_handles.len());
                let mut erased = Vec::new();
                let mut borrowed = Vec::new();
                let mut sig_ok = true;
                for parameter_handle in parameter_handles {
                    let param = input.syntax.items.state_parameter(parameter_handle);
                    let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                        sig_ok = false;
                        break;
                    };
                    let Ok(Some(value_type)) =
                        context.lower_parameter_carrier(req_id, param.type_reference, raw_ty, &[])
                    else {
                        sig_ok = false;
                        break;
                    };
                    let position = parameters.len();
                    if param.relevance == language_core::BindingRelevance::Erased {
                        erased.push(position);
                    }
                    let (access, is_slice_ref) =
                        if let syntax_trees::types::TypeReferenceNode::Reference {
                            access,
                            referee,
                            ..
                        } = input
                            .syntax
                            .type_references
                            .type_reference(param.type_reference)
                        {
                            let is_slice = matches!(
                                input.syntax.type_references.type_reference(*referee),
                                syntax_trees::types::TypeReferenceNode::Slice { .. }
                            );
                            (Some(*access), is_slice)
                        } else {
                            (context.reference_access(raw_ty), false)
                        };
                    if let Some(access) = access {
                        let proof_fields =
                            if param.relevance == language_core::BindingRelevance::Erased {
                                if access != language_core::ReferenceAccess::Shared {
                                    sig_ok = false;
                                    break;
                                }
                                match value_type {
                                    ValueType::Scalar(scalar, _) => {
                                        std::sync::Arc::from([(None, scalar)])
                                    }
                                    ValueType::Record(..) => {
                                        sig_ok = false;
                                        break;
                                    }
                                }
                            } else {
                                std::sync::Arc::from([])
                            };
                        let (referent, home) = if is_slice_ref {
                            (crate::body::BorrowedReferent::Slice, None)
                        } else {
                            let home = match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    context.intern_scalar_element_record(scalar, qualification);
                                    Some(context.scalar_home_identity(scalar, qualification))
                                }
                                _ => None,
                            };
                            (crate::body::BorrowedReferent::Value, home)
                        };
                        borrowed.push(crate::body::Borrowed {
                            position,
                            proof_fields,
                            access,
                            referent,
                            regions: crate::body::Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
                if !sig_ok {
                    binders_ok = false;
                    break;
                }
                let result = if state_signature.return_type.is_valid() {
                    let Some(ret_ty) = context.type_reference_type(state_signature.return_type)
                    else {
                        binders_ok = false;
                        break;
                    };
                    let Ok(lowered) = context.lower_type_for_reference(
                        req_id,
                        state_signature.return_type,
                        ret_ty,
                        &[],
                    ) else {
                        binders_ok = false;
                        break;
                    };
                    lowered
                } else {
                    None
                };
                let reaches = if !state_signature.service_reaches.is_empty() {
                    crate::body::Ceiling::Authored(
                        context.lower_service_reaches(state_signature.service_reaches),
                    )
                } else if !state_signature
                    .service_reach_keyword_source_spans
                    .is_empty()
                {
                    crate::body::Ceiling::Authored(Vec::new())
                } else {
                    crate::body::Ceiling::Inferred
                };
                let mut req_sig = crate::body::Signature {
                    operational: crate::body::OperationalCeilings {
                        suspension: Some(state_signature.suspends),
                        blocking: Some(state_signature.blocks),
                        must_suspend: state_signature.suspend_modality
                            == language_core::OperationalModality::Must,
                        must_block: state_signature.block_modality
                            == language_core::OperationalModality::Must,
                        must_crash: false,
                    },
                    parameters: std::sync::Arc::from(parameters),
                    erased: std::sync::Arc::from(erased),
                    borrowed: std::sync::Arc::from(borrowed),
                    result,
                    membership_requires: std::sync::Arc::from([]),
                    membership_ensures: std::sync::Arc::from([]),
                    termination_premises: std::sync::Arc::from([]),
                    content_ensures: std::sync::Arc::from([]),
                    requires: std::sync::Arc::from([]),
                    ensures: std::sync::Arc::from([]),
                    crashes: crate::body::CrashCeiling::DeclaredNone,
                    reaches,
                    invokes: crate::body::Ceiling::Authored(Vec::new()),
                    // On an open callback template, termination premises on a `terminates?`
                    // callback are discharged at each specialization site via
                    // `CallbackDependencies::has_unmet_termination_premise`; treating the
                    // abstract binder as terminating here keeps template checking focused
                    // on fixed non-terminating calls and logical/crash contracts.
                    termination: crate::body::Termination::Promised,
                    ranking: None,
                };
                if contracts::lower_state_signature_contracts(
                    &mut context,
                    contracts::StateSignatureContractTarget {
                        signatures: None,
                        type_param_names: &[],
                        machine_id: req_id,
                        spec_type_args: &[],
                        state_sig_handle: *sig_handle,
                    },
                    &mut req_sig,
                    None,
                )
                .is_err()
                {
                    binders_ok = false;
                    break;
                }
                requirement_ids.push(req_id);
                requirement_sigs.push((*param_sym, binder_name.clone(), req_sig.clone()));
                context
                    .open_callback_binders
                    .push((*param_sym, req_id, req_sig));
            }
            if !binders_ok {
                continue;
            }

            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let owner_symbol = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            let owner_sig = match declarations::lower_machine_signature(
                &mut context,
                declarations::MachineSignatureRequest::new(
                    entry_id,
                    owner_symbol,
                    machine_def,
                    Some(&entry_state),
                ),
            ) {
                Ok(sig) => sig,
                Err(refusal) => {
                    if refusal
                        .detail
                        .contains("callback result relation over mutable")
                    {
                        forms.push(terminal_check_tables::compilation::GenericForms {
                            template: symbols::SymbolHandle::from_arena_index(owner_symbol),
                            name: Box::from(machine_def.name.as_str(input.syntax)),
                            forms: Err(refusal),
                            applies: Some(Vec::new()),
                        });
                    }
                    continue;
                }
            };
            let mut signatures = IdTable::default();
            signatures.push(owner_sig);
            for (_, _, req_sig) in &requirement_sigs {
                signatures.push(req_sig.clone());
            }

            let (requires_texts, ensures_texts) = context.take_machine_contract_texts(entry_id);
            let formal_names: Vec<Box<str>> = input
                .syntax
                .items
                .state_parameters(entry_state.parameters)
                .iter()
                .map(|&parameter_handle| {
                    Box::from(
                        input
                            .syntax
                            .items
                            .state_parameter(parameter_handle)
                            .name
                            .as_str(input.syntax),
                    )
                })
                .collect();
            let mut owner_names = terminal_check_tables::names::MachineNames {
                machine: Box::from(machine_def.name.as_str(input.syntax)),
                declared: Some(machine_def.name.source_span()),
                state: Box::from("entry"),
                formals: formal_names,
                requires: requires_texts,
                ensures: ensures_texts,
                ..Default::default()
            };
            let Ok(owner_body) = bodies::lower_open_generic_callback_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &mut owner_names,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(owner_body);
            for (_, _, req_sig) in &requirement_sigs {
                check_bodies.push(Body {
                    assembly_target_requirement: Default::default(),
                    assembly_verbatim: false,
                    slots: req_sig.parameters.clone(),
                    statements: std::sync::Arc::from([]),
                    has_selected_call: false,
                });
            }

            let mut planned_declarations = Vec::with_capacity(1 + requirement_sigs.len());
            planned_declarations.push(PlannedDeclaration {
                member_path: None,
                machine: entry_id,
                origin: Some(SourceOrigin::Authored(machine_def.name.source_span())),
                name: std::sync::Arc::from(machine_def.name.as_str(input.syntax)),
                state: std::sync::Arc::from("entry"),
                scalar: None,
                nominal: None,
            });
            for (offset, (_, binder_name, _)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                planned_declarations.push(PlannedDeclaration {
                    member_path: None,
                    machine: req_id,
                    origin: None,
                    name: std::sync::Arc::from(binder_name.as_str()),
                    state: std::sync::Arc::from("entry"),
                    scalar: None,
                    nominal: None,
                });
            }

            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                &mut check_bodies,
                &mut signatures,
                crate::elaboration::SideTableProgramOptions {
                    declarations: &mut planned_declarations,
                    domains: &context.scalar_applications,
                    records: Some(&context.records),
                    requirements: &requirement_ids,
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
            // Register any services referenced by the open template or its binder
            // requirements (e.g. `reaches Clock`) so Stage 06's envelope validator
            // finds every `ServiceId` in `module.interfaces.services`.
            if !context.service_keys.is_empty() {
                let mut svc_identities =
                    std::mem::take(&mut elaboration.module.identities).into_builder();
                for (index, key) in context.service_keys.iter().enumerate() {
                    let svc_id = semantic_vocabulary::ServiceId::new((index as u64) + 1)
                        .expect("nonzero service id");
                    let name = match key {
                        context::ServiceKey::Declaration(owner)
                        | context::ServiceKey::Applied(owner, _) => context
                            .item_for_symbol(owner.raw())
                            .and_then(|item| match input.syntax.items.item(item) {
                                Item::Trait(trait_def) => {
                                    Some(trait_def.name.as_str(input.syntax).to_owned())
                                }
                                _ => None,
                            })
                            .unwrap_or_else(|| format!("service#{}", svc_id.get())),
                        context::ServiceKey::Intrinsic(intrinsic) => intrinsic.name().to_owned(),
                        context::ServiceKey::Unresolved(_) => format!("service#{}", svc_id.get()),
                    };
                    let identity = svc_identities.intern(&name);
                    elaboration
                        .module
                        .interfaces
                        .services
                        .push(terminal_psi::ServiceDeclaration {
                            id: svc_id,
                            identity,
                            parents: Vec::new(),
                        });
                }
                elaboration.module.identities = svc_identities.build();
            }
            // Attach opaque callback result-relation equations (`F::ensures(args..., result)`)
            // as `AppliedOperation` rows on `entry_id` so every call to `F` establishes
            // `F::ensures(actuals..., call_result)` in Stage 06.
            let mut applied_ops = Vec::new();
            for (offset, (binder_sym, _, req_sig)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                if req_sig.borrowed.iter().any(|b| b.access.is_exclusive()) {
                    continue;
                }
                let formal_values = req_sig.formal_values();
                let mut values = Vec::new();
                let mut runtime_scalar_count = 0u64;
                let mut place_count = 0u64;
                let mut ok = true;
                for (position, &ty) in req_sig.parameters.iter().enumerate() {
                    if req_sig.is_erased(position) {
                        let ValueType::Scalar(scalar_type, _) = ty else {
                            ok = false;
                            break;
                        };
                        let Some(value) = formal_values.get(position).copied().flatten() else {
                            ok = false;
                            break;
                        };
                        values.push(semantic_vocabulary::ClauseValue {
                            carrier: semantic_vocabulary::ClauseCarrier::Scalar(scalar_type),
                            operand: semantic_vocabulary::ClauseOperand::Scalar(
                                semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                            ),
                        });
                    } else if req_sig.borrowed(position).is_some() {
                        let Ok(record) = contracts::callback_subject_record_type(
                            &context, entry_id, req_sig, position, ty,
                        ) else {
                            ok = false;
                            break;
                        };
                        place_count += 1;
                        let place =
                            semantic_vocabulary::PlaceId::new(place_count).expect("nonzero place");
                        values.push(semantic_vocabulary::ClauseValue {
                            carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                            operand: semantic_vocabulary::ClauseOperand::Input(
                                semantic_vocabulary::StructuralCaseSubject::new(place, Vec::new()),
                            ),
                        });
                    } else {
                        match ty {
                            ValueType::Scalar(scalar_type, _) => {
                                runtime_scalar_count += 1;
                                let Some(value) = formal_values.get(position).copied().flatten()
                                else {
                                    ok = false;
                                    break;
                                };
                                debug_assert_eq!(value.get(), runtime_scalar_count);
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(
                                        scalar_type,
                                    ),
                                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                                        semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                    ),
                                });
                            }
                            ValueType::Record(record, _, _) => {
                                place_count += 1;
                                let place = semantic_vocabulary::PlaceId::new(place_count)
                                    .expect("nonzero place");
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                    operand: semantic_vocabulary::ClauseOperand::Input(
                                        semantic_vocabulary::StructuralCaseSubject::new(
                                            place,
                                            Vec::new(),
                                        ),
                                    ),
                                });
                            }
                        }
                    }
                }
                if !ok {
                    continue;
                }
                if let Some(result_ty) = req_sig.result {
                    match result_ty {
                        ValueType::Scalar(scalar_type, _) => {
                            let value = semantic_vocabulary::ValueId::new(runtime_scalar_count + 1)
                                .expect("nonzero result value");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Scalar(scalar_type),
                                operand: semantic_vocabulary::ClauseOperand::Scalar(
                                    semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                ),
                            });
                        }
                        ValueType::Record(record, _, _) => {
                            let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                                .expect("nonzero result place");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                operand: semantic_vocabulary::ClauseOperand::Input(
                                    semantic_vocabulary::StructuralCaseSubject::new(
                                        place,
                                        Vec::new(),
                                    ),
                                ),
                            });
                        }
                    }
                }
                let Ok(arg_count) = u32::try_from(values.len()) else {
                    continue;
                };
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    operand: semantic_vocabulary::ClauseOperand::Application {
                        declaration: contracts::callback_result_relation_declaration(*binder_sym),
                        arguments: (0..arg_count).collect(),
                    },
                });
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                        semantic_vocabulary::ScalarTerm::Boolean(true),
                    ),
                });
                applied_ops.push(terminal_check_tables::AppliedOperation {
                    callee: req_id,
                    site: None,
                    statement: semantic_vocabulary::Proposition::DeclarationIdentity(
                        semantic_vocabulary::ClauseIdentity {
                            values,
                            left: arg_count,
                            right: arg_count + 1,
                        },
                    ),
                });
            }
            if let Some(owner_tables) = elaboration.tables.machines.get_mut(entry_id) {
                owner_tables.applied_operations.extend(applied_ops);
            }
            // Populate machine envelopes and static_reach_parameters so Stage 06
            // admits silent callback termination premises on open templates.
            let mut envelopes = Vec::with_capacity(elaboration.module.machines.len());
            for machine in &elaboration.module.machines {
                let termination = if machine.contract.termination
                    == semantic_vocabulary::Termination::Terminates
                {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                };
                envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
                    machine: machine.id,
                    envelope: terminal_psi::TerminalCallableEnvelope {
                        service_reach: machine.published_service_ceiling.clone(),
                        invocations: machine
                            .published_synchronous_entries
                            .iter()
                            .copied()
                            .map(terminal_psi::TerminalCallableInvocation::Service)
                            .collect(),
                        suspends: machine.published_may_suspend,
                        blocks: machine.published_may_block,
                        termination,
                    },
                }));
            }
            elaboration.module.execution.callables.machine_envelopes = envelopes;

            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(owner_names);
            for (_, binder_name, _) in &requirement_sigs {
                names.push(terminal_check_tables::names::MachineNames {
                    machine: Box::from(binder_name.as_str()),
                    state: Box::from("entry"),
                    ..Default::default()
                });
            }
            elaboration.names = names;
            context.populate_elaboration_boundary_diagnostics(&mut elaboration);

            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(owner_symbol),
                name: Box::from(machine_def.name.as_str(input.syntax)),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }
}

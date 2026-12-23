// Parallel wavefront specialization closure for Stage 04 (`close_specializations`).
//
// In typical programs ~97% of specializations are already seeded at depth 1 before
// `close_specializations` starts, and ~98% are monomorphic (`type_args` empty).
// Walking each frozen template body (`collect_machine_expressions`), filtering and
// folding pure literal constants (`Pass A`), filling the per-specialization dense
// `types`/`symbols`/`coercions` slices, and resolving direct monomorphic / selection
// call targets (`Pass B`) are read-only over frozen inputs.
//
// Each `worker_budget` chunk writes into flat `arena::Arena` logs plus three
// contiguous `u32` column buffers (returned as a tuple so no struct holds a bare
// `Vec`). Once the wave completes, the main thread reserves `sum(body_expression_count)`
// once and replays every slice copy, const fold, resolved call, and deferred
// call/generic specialization in exact LIFO discovery order.

use super::*;
use arena::Arena;
use typed_trees::side_table::CoercionKind;

pub(super) const PARALLEL_SPEC_THRESHOLD: usize = 64;

#[derive(Clone, Copy, Default)]
pub(super) enum WaveSpecAction {
    #[default]
    Skip,
    RunSerial,
    Prepared,
}

#[derive(Clone, Copy, Default)]
pub(super) struct WaveSpecHeader {
    spec_id: u32,
    action: WaveSpecAction,
    body_expression_base: u32,
    body_expression_count: u32,
    slices_offset: u32,
    const_start: u32,
    const_len: u32,
    call_start: u32,
    call_len: u32,
    declaration_symbol_id: u32,
}

#[derive(Clone, Copy, Default)]
pub(super) enum WaveConstOp {
    #[default]
    None,
    Pure {
        local_index: u32,
        value: PreparedConstValue,
    },
    Eval {
        local_index: u32,
        expression: ExpressionHandle,
        global_slot: u32,
    },
}

#[derive(Clone, Copy, Default)]
pub(super) enum WaveCallOp {
    #[default]
    None,
    Resolved {
        local_index: u32,
        target: PreparedCallTarget,
        bump_conformance: bool,
    },
    DeferredCall {
        local_index: u32,
        global_slot: u32,
        expression: ExpressionHandle,
        specialized_symbol: u32,
    },
    DeferredNameApp {
        local_index: u32,
        global_slot: u32,
        expression: ExpressionHandle,
        specialized_symbol: u32,
    },
}

pub(super) type WaveChunkResult = (
    Arena<WaveSpecHeader>,
    Vec<u32>,
    Vec<u32>,
    Vec<u32>,
    Arena<WaveConstOp>,
    Arena<WaveCallOp>,
);

const UNASSIGNED_LOOKUP: u32 = u32::MAX;

/// Precomputes all currently queued monomorphic specializations in parallel
/// across `worker_budget` workers without altering LIFO pop order.
///
/// Returns `(chunk_outputs, lookup)` where `lookup[spec_id.zero_based_index()]`
/// stores `(chunk_index, header_index)` or `(u32::MAX, u32::MAX)` when the spec
/// must run through the serial path. Replaying hits inside the exact original
/// LIFO `worklist.pop()` loop preserves 100% bit-exact `SpecId`, `ConstValueId`,
/// and `ClosedCallEntry` order.
#[allow(clippy::too_many_arguments)]
pub(super) fn precompute_seeded_specs(
    inputs: PreparationInputs<'_>,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    coercions: &[Option<CoercionKind>],
    coercion_base: usize,
    has_trait_defaults: bool,
    pending_specs: &[SpecId],
    worker_count: usize,
) -> (Vec<Option<WaveChunkResult>>, Vec<(u32, u32)>) {
    let chunk_count = worker_count.min(pending_specs.len()).max(1);
    let base_chunk = pending_specs.len() / chunk_count;
    let remainder = pending_specs.len() % chunk_count;
    let mut ranges: Vec<std::ops::Range<usize>> = Vec::with_capacity(chunk_count);
    let mut cursor = 0usize;
    for chunk_index in 0..chunk_count {
        let length = base_chunk + usize::from(chunk_index < remainder);
        if length == 0 {
            continue;
        }
        ranges.push(cursor..cursor + length);
        cursor += length;
    }

    let prepared_ref: &PreparedSideTable = &*prepared;
    let mut chunk_outputs: Vec<Option<WaveChunkResult>> = (0..ranges.len()).map(|_| None).collect();

    worker_budget::scope(|scope| {
        for (range, output_slot) in ranges.iter().zip(chunk_outputs.iter_mut()) {
            let chunk = &pending_specs[range.clone()];
            scope.spawn(move |_| {
                *output_slot = Some(prepare_wave_chunk(
                    inputs,
                    index,
                    prepared_ref,
                    coercions,
                    coercion_base,
                    has_trait_defaults,
                    chunk,
                ));
            });
        }
    });

    // Reserve exact total backing capacity once and build the O(1) lookup table.
    let mut total_new_slots = 0usize;
    let mut lookup = vec![(UNASSIGNED_LOOKUP, UNASSIGNED_LOOKUP); prepared.specialization_count()];
    for (chunk_index, chunk_opt) in chunk_outputs.iter().enumerate() {
        let Some(chunk) = chunk_opt else {
            continue;
        };
        for (header_index, header) in chunk.0.storage_view().items.iter().enumerate() {
            let Some(spec_id) = SpecId::new(header.spec_id) else {
                continue;
            };
            let slot = spec_id.zero_based_index();
            if slot < lookup.len() {
                lookup[slot] = (chunk_index as u32, header_index as u32);
            }
            if matches!(header.action, WaveSpecAction::Prepared)
                && prepared
                    .specialization(spec_id)
                    .is_some_and(|entry| entry.body_expression_count == 0)
            {
                total_new_slots += header.body_expression_count as usize;
            }
        }
    }
    if total_new_slots > 0 {
        prepared.spec_expr_types.reserve(total_new_slots);
        prepared.spec_expr_symbols.reserve(total_new_slots);
        prepared.spec_expr_coercions.reserve(total_new_slots);
        prepared.spec_expr_consts.reserve(total_new_slots);
    }
    (chunk_outputs, lookup)
}

/// Replays one precomputed specialization in exact LIFO pop order.
/// Returns `true` if handled (`Skip` or `Prepared`), or `false` if the caller
/// must execute `close_single_specialization_serial`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_replay_precomputed<'a>(
    inputs: PreparationInputs<'a>,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut SpecializationWorklist,
    has_trait_defaults: bool,
    caller_spec: SpecId,
    chunk_outputs: &[Option<WaveChunkResult>],
    lookup: &[(u32, u32)],
    scratch: &mut CloseScratch<'a>,
) -> bool {
    let Some(&(chunk_index, header_index)) = lookup.get(caller_spec.zero_based_index()) else {
        return false;
    };
    if chunk_index == UNASSIGNED_LOOKUP {
        return false;
    }
    let Some(Some(chunk)) = chunk_outputs.get(chunk_index as usize) else {
        return false;
    };
    let (headers, chunk_types, chunk_symbols, chunk_coercions, const_ops, call_ops) = chunk;
    let Some(header) = headers.storage_view().items.get(header_index as usize) else {
        return false;
    };
    match header.action {
        WaveSpecAction::Skip => true,
        WaveSpecAction::RunSerial => false,
        WaveSpecAction::Prepared => {
            let syntax = inputs.syntax;
            let const_slice = const_ops.storage_view().items;
            let call_slice = call_ops.storage_view().items;
            let Some(spec_header) = prepared.initialize_specialization_body_span(
                caller_spec,
                header.body_expression_base,
                header.body_expression_count,
            ) else {
                return true;
            };
            let spec_base = spec_header.body_expression_base;
            let spec_count = spec_header.body_expression_count;
            let count_usize = header.body_expression_count as usize;
            let slices_start = header.slices_offset as usize;
            let slices_end = slices_start + count_usize;

            let types_offset = spec_header.specialized_types.offset as usize;
            let symbols_offset = spec_header.specialized_symbols.offset as usize;
            let coercions_offset = spec_header.specialized_coercions.offset as usize;
            let consts_offset = spec_header.specialized_consts.offset as usize;

            prepared.spec_expr_types[types_offset..types_offset + count_usize]
                .copy_from_slice(&chunk_types[slices_start..slices_end]);
            prepared.spec_expr_symbols[symbols_offset..symbols_offset + count_usize]
                .copy_from_slice(&chunk_symbols[slices_start..slices_end]);
            prepared.spec_expr_coercions[coercions_offset..coercions_offset + count_usize]
                .copy_from_slice(&chunk_coercions[slices_start..slices_end]);

            let const_start = header.const_start as usize;
            let const_end = const_start + header.const_len as usize;
            if const_start < const_end {
                let indexed_inputs = inputs.with_index(index);
                for &op in &const_slice[const_start..const_end] {
                    match op {
                        WaveConstOp::None => {}
                        WaveConstOp::Pure { local_index, value } => {
                            let const_id = prepared.push_const_value(value);
                            prepared.spec_expr_consts[consts_offset + local_index as usize] =
                                const_id.raw();
                            prepared.metrics.const_folded_count =
                                prepared.metrics.const_folded_count.saturating_add(1);
                        }
                        WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        } => {
                            let expr_node = syntax.expressions.expression(expression);
                            if let Some(const_id) = fold_body_expression_const(
                                indexed_inputs,
                                prepared,
                                expression,
                                global_slot,
                                expr_node,
                                spec_base,
                                spec_count,
                                consts_offset,
                                header.declaration_symbol_id,
                                &[],
                            ) {
                                prepared.spec_expr_consts[consts_offset + local_index as usize] =
                                    const_id.raw();
                            }
                        }
                    }
                }
            }

            let call_start = header.call_start as usize;
            let call_end = call_start + header.call_len as usize;
            if call_start < call_end {
                let mut deferred_context_ready = false;
                let mut caller_conformance_owner = 0u32;
                let mut template_record_opt: Option<MachineTemplateRecord> = None;
                let mut machine_opt: Option<&Machine> = None;

                for &op in &call_slice[call_start..call_end] {
                    match op {
                        WaveCallOp::None => {}
                        WaveCallOp::Resolved {
                            local_index,
                            target,
                            bump_conformance,
                        } => {
                            if bump_conformance {
                                prepared.metrics.conformance_checks_count =
                                    prepared.metrics.conformance_checks_count.saturating_add(1);
                            }
                            prepared.record_closed_call(caller_spec, local_index, target);
                        }
                        WaveCallOp::DeferredCall {
                            local_index,
                            global_slot,
                            expression,
                            specialized_symbol,
                        } => {
                            if !deferred_context_ready {
                                deferred_context_ready = true;
                                caller_conformance_owner =
                                    caller_conformance_owner_for(prepared, &spec_header);
                                template_record_opt =
                                    index.machine_by_symbol(spec_header.declaration_symbol_id);
                                machine_opt = template_record_opt
                                    .and_then(|record| index.machine_syntax(syntax, record));
                                if let (Some(template_record), Some(machine)) =
                                    (template_record_opt, machine_opt)
                                {
                                    let enclosing_conf_params =
                                        enclosing_conf_params_for(syntax, index, template_record);
                                    let machine_type_params =
                                        syntax.items.type_parameters(machine.type_parameters);
                                    scratch.3.clear();
                                    scratch.3.extend_from_slice(enclosing_conf_params);
                                    scratch.3.extend_from_slice(machine_type_params);
                                } else {
                                    scratch.3.clear();
                                }
                                scratch.1.clear();
                                scratch.0.clear();
                            }
                            let (Some(template_record), Some(machine)) =
                                (template_record_opt, machine_opt)
                            else {
                                continue;
                            };
                            let ExpressionNode::Call(call) =
                                syntax.expressions.expression(expression)
                            else {
                                continue;
                            };
                            close_call_site(
                                inputs,
                                index,
                                prepared,
                                worklist,
                                has_trait_defaults,
                                caller_spec,
                                &spec_header,
                                caller_conformance_owner,
                                template_record,
                                machine,
                                expression,
                                global_slot,
                                local_index,
                                call,
                                specialized_symbol,
                                scratch,
                            );
                        }
                        WaveCallOp::DeferredNameApp {
                            local_index,
                            global_slot,
                            expression,
                            specialized_symbol,
                        } => {
                            if !deferred_context_ready {
                                deferred_context_ready = true;
                                caller_conformance_owner =
                                    caller_conformance_owner_for(prepared, &spec_header);
                                template_record_opt =
                                    index.machine_by_symbol(spec_header.declaration_symbol_id);
                                machine_opt = template_record_opt
                                    .and_then(|record| index.machine_syntax(syntax, record));
                                if let (Some(template_record), Some(machine)) =
                                    (template_record_opt, machine_opt)
                                {
                                    let enclosing_conf_params =
                                        enclosing_conf_params_for(syntax, index, template_record);
                                    let machine_type_params =
                                        syntax.items.type_parameters(machine.type_parameters);
                                    scratch.3.clear();
                                    scratch.3.extend_from_slice(enclosing_conf_params);
                                    scratch.3.extend_from_slice(machine_type_params);
                                } else {
                                    scratch.3.clear();
                                }
                                scratch.1.clear();
                                scratch.0.clear();
                            }
                            let ExpressionNode::Name {
                                members,
                                application: Some(app),
                            } = syntax.expressions.expression(expression)
                            else {
                                continue;
                            };
                            close_name_application(
                                inputs,
                                index,
                                prepared,
                                worklist,
                                caller_spec,
                                &spec_header,
                                global_slot,
                                local_index,
                                *members,
                                app,
                                specialized_symbol,
                                scratch,
                            );
                        }
                    }
                }
            }
            true
        }
    }
}

fn prepare_wave_chunk(
    inputs: PreparationInputs<'_>,
    index: &DeclarationIndex,
    prepared: &PreparedSideTable,
    coercions: &[Option<CoercionKind>],
    coercion_base: usize,
    has_trait_defaults: bool,
    specs: &[SpecId],
) -> WaveChunkResult {
    let PreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
    } = inputs;
    let estimated_exprs = specs.len() * 48;
    let mut headers: Arena<WaveSpecHeader> = Arena::with_capacity(specs.len());
    let mut out_types: Vec<u32> = Vec::with_capacity(estimated_exprs);
    let mut out_symbols: Vec<u32> = Vec::with_capacity(estimated_exprs);
    let mut out_coercions: Vec<u32> = Vec::with_capacity(estimated_exprs);
    let mut const_ops: Arena<WaveConstOp> = Arena::with_capacity(specs.len() * 8);
    let mut call_ops: Arena<WaveCallOp> = Arena::with_capacity(specs.len() * 6);

    let mut machine_expressions: Vec<(ExpressionHandle, u32, &ExpressionNode)> = Vec::new();
    let mut local_const_stamp: Vec<u32> = Vec::new();
    let mut stamp_epoch: u32 = 1;
    let inherited_defaults_empty = typed.inherited_conformance_defaults.is_empty();

    for &caller_spec in specs {
        let Some(spec_header) = prepared.specialization(caller_spec) else {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::Skip,
                ..WaveSpecHeader::default()
            });
            continue;
        };
        if !prepared.specialization_type_args(caller_spec).is_empty() {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::RunSerial,
                ..WaveSpecHeader::default()
            });
            continue;
        }
        let Some(template_record) = index.machine_by_symbol(spec_header.declaration_symbol_id)
        else {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::Skip,
                ..WaveSpecHeader::default()
            });
            continue;
        };
        let Some(machine) = index.machine_syntax(syntax, template_record) else {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::Skip,
                ..WaveSpecHeader::default()
            });
            continue;
        };

        let default_body = match template_record.body_source {
            MachineBodySource::TraitDefault { signature, .. } => {
                syntax.items.state_signature(signature).default_body
            }
            MachineBodySource::RootItem(_) | MachineBodySource::ConformanceMember { .. } => None,
        };
        machine_expressions.clear();
        let mut minimum_slot = u32::MAX;
        let mut maximum_slot = 0u32;
        collect_machine_expressions(
            syntax,
            dense_index,
            machine,
            default_body,
            None::<&fn(ExpressionHandle) -> Option<bool>>,
            &mut machine_expressions,
            &mut minimum_slot,
            &mut maximum_slot,
        );
        if machine_expressions.is_empty() {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::Skip,
                ..WaveSpecHeader::default()
            });
            continue;
        }
        if spec_header.body_expression_count != 0 {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::RunSerial,
                ..WaveSpecHeader::default()
            });
            continue;
        }

        let spec_base = minimum_slot;
        let spec_count = maximum_slot - minimum_slot + 1;
        let count_usize = spec_count as usize;
        let Ok(slices_offset) = u32::try_from(out_types.len()) else {
            headers.append(WaveSpecHeader {
                spec_id: caller_spec.raw(),
                action: WaveSpecAction::RunSerial,
                ..WaveSpecHeader::default()
            });
            continue;
        };
        out_types.resize(out_types.len() + count_usize, 0);
        out_symbols.resize(out_symbols.len() + count_usize, 0);
        out_coercions.resize(out_coercions.len() + count_usize, 0);

        let types_slice =
            &mut out_types[slices_offset as usize..slices_offset as usize + count_usize];
        let symbols_slice =
            &mut out_symbols[slices_offset as usize..slices_offset as usize + count_usize];
        let coercions_slice =
            &mut out_coercions[slices_offset as usize..slices_offset as usize + count_usize];

        // Pass A (reverse pre-order): fold pure literals and stamp constness using
        // a 2-value epoch (`pure_stamp` vs `eval_stamp`) so runtime expressions are
        // skipped in O(1) without clearing `local_const_stamp` between specs.
        stamp_epoch = stamp_epoch.wrapping_add(1);
        if stamp_epoch == 0 || stamp_epoch >= (u32::MAX / 2) - 1 {
            local_const_stamp.fill(0);
            stamp_epoch = 1;
        }
        let pure_stamp = stamp_epoch * 2;
        let eval_stamp = pure_stamp + 1;
        if local_const_stamp.len() < count_usize {
            local_const_stamp.resize(count_usize, 0);
        }

        let const_start = const_ops.len() as u32;
        for &(expression, global_slot, expr_node) in machine_expressions.iter().rev() {
            let Some(local_index) = global_slot
                .checked_sub(spec_base)
                .filter(|&local| local < spec_count)
            else {
                continue;
            };
            let local_usize = local_index as usize;
            match expr_node {
                ExpressionNode::Match(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::String(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::StructLiteral(_) => {}

                ExpressionNode::Boolean(value) => {
                    local_const_stamp[local_usize] = pure_stamp;
                    const_ops.append(WaveConstOp::Pure {
                        local_index,
                        value: PreparedConstValue::Bool(*value),
                    });
                }

                ExpressionNode::Integer(literal) => {
                    let expr_type = typed.expression_type(global_slot);
                    let is_signed = expr_type.is_some_and(|type_id| {
                        unwrap_carrier_type_row(type_id, typed)
                            .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 1)
                    });
                    if is_signed || literal.is_negative() {
                        if let Some(signed_value) = literal.value_i64() {
                            local_const_stamp[local_usize] = pure_stamp;
                            const_ops.append(WaveConstOp::Pure {
                                local_index,
                                value: PreparedConstValue::Int(signed_value),
                            });
                        } else {
                            local_const_stamp[local_usize] = eval_stamp;
                            const_ops.append(WaveConstOp::Eval {
                                local_index,
                                expression,
                                global_slot,
                            });
                        }
                    } else if let Some(unsigned_value) = literal.value_u64() {
                        local_const_stamp[local_usize] = pure_stamp;
                        const_ops.append(WaveConstOp::Pure {
                            local_index,
                            value: PreparedConstValue::Uint(unsigned_value),
                        });
                    } else {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Float(spelling) => {
                    if let Some(literal) = spelling.literal(syntax)
                        && let Some(format) = literal.landing().or_else(|| {
                            let ty = typed.expression_type(global_slot)?;
                            let row = typed.type_pool.row(ty)?;
                            match (row.kind, row.data_first) {
                                (TypeKind::Float, 32) => Some(numeric_literals::FloatFormat::F32),
                                (TypeKind::Float, 64) => Some(numeric_literals::FloatFormat::F64),
                                _ => None,
                            }
                        })
                    {
                        local_const_stamp[local_usize] = pure_stamp;
                        const_ops.append(WaveConstOp::Pure {
                            local_index,
                            value: PreparedConstValue::FloatBits(
                                literal.with_landing(format).landed_f64().to_bits(),
                            ),
                        });
                    }
                }

                ExpressionNode::UndeterminedNaN(_) => {
                    local_const_stamp[local_usize] = eval_stamp;
                    const_ops.append(WaveConstOp::Eval {
                        local_index,
                        expression,
                        global_slot,
                    });
                }

                ExpressionNode::ZeroValue(type_ref) => {
                    let target_type = dense_index
                        .type_reference_slot(*type_ref)
                        .and_then(|slot| typed.type_reference_type(slot))
                        .or_else(|| typed.expression_type(global_slot));
                    if let Some(value) =
                        target_type.and_then(|type_id| zero_value_const(type_id, typed))
                    {
                        local_const_stamp[local_usize] = pure_stamp;
                        const_ops.append(WaveConstOp::Pure { local_index, value });
                    }
                }

                ExpressionNode::Block(block) => {
                    if block.statements.is_empty()
                        && block.tail.is_valid()
                        && let Some(tail_stamp) = child_const_stamp(
                            dense_index,
                            spec_base,
                            spec_count,
                            &local_const_stamp,
                            block.tail,
                        )
                        && tail_stamp >= pure_stamp
                    {
                        local_const_stamp[local_usize] = tail_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Name { .. } => {
                    let Some(target_symbol) =
                        resolved_expression_symbol_by_slot(resolved, global_slot)
                    else {
                        continue;
                    };
                    let Some(symbol) = SymbolId::new(target_symbol) else {
                        continue;
                    };
                    if index.const_by_symbol(target_symbol).is_some() {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                        continue;
                    }
                    let could_be_variant = match typed
                        .expression_type(global_slot)
                        .and_then(|ty| typed.type_pool.kind(ty))
                    {
                        None | Some(TypeKind::Data | TypeKind::GenericInstance) => true,
                        Some(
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
                            | TypeKind::Array
                            | TypeKind::Tuple
                            | TypeKind::Machine
                            | TypeKind::MathematicalSort
                            | TypeKind::MathematicalInteger
                            | TypeKind::PolicyInteger
                            | TypeKind::ConstInteger,
                        ) => false,
                    };
                    if could_be_variant && resolved.variant_owner(symbol).is_some() {
                        local_const_stamp[local_usize] = pure_stamp;
                        const_ops.append(WaveConstOp::Pure {
                            local_index,
                            value: PreparedConstValue::NullaryCase {
                                symbol_id: target_symbol,
                            },
                        });
                    }
                }

                ExpressionNode::Unary(unary) => {
                    if let Some(op_stamp) = child_const_stamp(
                        dense_index,
                        spec_base,
                        spec_count,
                        &local_const_stamp,
                        unary.operand,
                    ) && op_stamp >= pure_stamp
                    {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Cast(cast_handle) => {
                    let cast = syntax.expressions.cast(*cast_handle);
                    if let Some(inner_stamp) = child_const_stamp(
                        dense_index,
                        spec_base,
                        spec_count,
                        &local_const_stamp,
                        cast.value,
                    ) && inner_stamp >= pure_stamp
                    {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Binary(binary) => {
                    let left_stamp = child_const_stamp(
                        dense_index,
                        spec_base,
                        spec_count,
                        &local_const_stamp,
                        binary.left,
                    )
                    .unwrap_or(0);
                    let right_stamp = child_const_stamp(
                        dense_index,
                        spec_base,
                        spec_count,
                        &local_const_stamp,
                        binary.right,
                    )
                    .unwrap_or(0);
                    if (left_stamp >= pure_stamp && right_stamp >= pure_stamp)
                        || left_stamp == eval_stamp
                        || right_stamp == eval_stamp
                    {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Indexed(indexed) => {
                    if let Some(idx_stamp) = child_const_stamp(
                        dense_index,
                        spec_base,
                        spec_count,
                        &local_const_stamp,
                        indexed.index,
                    ) && idx_stamp >= pure_stamp
                    {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }

                ExpressionNode::Member(member_handle) => {
                    let member = syntax.expressions.member(*member_handle);
                    if member.receiver.is_valid() {
                        let maybe_const = match syntax.expressions.expression(member.receiver) {
                            ExpressionNode::StructLiteral(_) => true,
                            ExpressionNode::Name { .. } => resolved
                                .expression_symbol(dense_index, member.receiver)
                                .is_some_and(|symbol| {
                                    index.const_by_symbol(symbol.raw()).is_some()
                                }),
                            ExpressionNode::Match(_)
                            | ExpressionNode::Block(_)
                            | ExpressionNode::SavedSubject(_)
                            | ExpressionNode::ArrayLiteral(_)
                            | ExpressionNode::Atomic(_)
                            | ExpressionNode::Binary(_)
                            | ExpressionNode::Boolean(_)
                            | ExpressionNode::Cast(_)
                            | ExpressionNode::Call(_)
                            | ExpressionNode::Float(_)
                            | ExpressionNode::UndeterminedNaN(_)
                            | ExpressionNode::Indexed(_)
                            | ExpressionNode::Integer(_)
                            | ExpressionNode::Membership(_)
                            | ExpressionNode::Member(_)
                            | ExpressionNode::Borrow(_)
                            | ExpressionNode::Range(_)
                            | ExpressionNode::RequirementBinding(_)
                            | ExpressionNode::String(_)
                            | ExpressionNode::Unary(_)
                            | ExpressionNode::TypeExpression(_)
                            | ExpressionNode::ZeroValue(_) => false,
                        };
                        if maybe_const {
                            local_const_stamp[local_usize] = eval_stamp;
                            const_ops.append(WaveConstOp::Eval {
                                local_index,
                                expression,
                                global_slot,
                            });
                        }
                    }
                }

                ExpressionNode::Call(call) => {
                    if call.arguments.is_empty()
                        && matches!(
                            resolved
                                .call_route_for_slot(global_slot)
                                .map(|route| route.kind),
                            Some(CallRouteKind::DataLayout(_))
                        )
                    {
                        local_const_stamp[local_usize] = eval_stamp;
                        const_ops.append(WaveConstOp::Eval {
                            local_index,
                            expression,
                            global_slot,
                        });
                    }
                }
            }
        }
        let const_len = (const_ops.len() as u32) - const_start;

        // Pass B (forward pre-order): fill dense slices and resolve fast-path calls.
        let call_start = call_ops.len() as u32;
        for &(expression, global_slot, expr_node) in &machine_expressions {
            let Some(local_index) = global_slot
                .checked_sub(spec_base)
                .filter(|&local| local < spec_count)
            else {
                continue;
            };
            let local_usize = local_index as usize;

            if let Some(raw_type) = typed.expression_type(global_slot) {
                types_slice[local_usize] = raw_type.raw();
            }

            let specialized_symbol = if matches!(expr_node, ExpressionNode::Call(_)) {
                typed
                    .call_target_for_expression(global_slot)
                    .or_else(|| resolved_expression_symbol_by_slot(resolved, global_slot))
                    .unwrap_or(NONE_SENTINEL)
            } else {
                resolved_expression_symbol_by_slot(resolved, global_slot).unwrap_or(NONE_SENTINEL)
            };
            if specialized_symbol != NONE_SENTINEL {
                symbols_slice[local_usize] = specialized_symbol;
            }

            if let Some(offset) = (global_slot as usize).checked_sub(coercion_base)
                && let Some(Some(kind)) = coercions.get(offset)
            {
                coercions_slice[local_usize] = *kind as u32;
            }

            if let ExpressionNode::Call(call) = expr_node {
                if let Some(route) = resolved.call_route_for_slot(global_slot)
                    && route.is_selection()
                {
                    call_ops.append(WaveCallOp::Resolved {
                        local_index,
                        target: PreparedCallTarget::Selection {
                            request_id: u32::from(route.operation),
                        },
                        bump_conformance: false,
                    });
                    continue;
                }

                let direct_template = if specialized_symbol != NONE_SENTINEL {
                    index.machine_by_symbol(specialized_symbol)
                } else {
                    None
                };
                let has_trait_default_here = has_trait_defaults
                    && (typed.trait_default_call(global_slot).is_some()
                        || (direct_template.is_none()
                            && !inherited_defaults_empty
                            && !call.receiver.is_valid()
                            && call.callee.is_valid()));
                if has_trait_default_here {
                    call_ops.append(WaveCallOp::DeferredCall {
                        local_index,
                        global_slot,
                        expression,
                        specialized_symbol,
                    });
                    continue;
                }

                let callee_symbol_id = if specialized_symbol != NONE_SENTINEL {
                    specialized_symbol
                } else {
                    call.callee
                        .is_valid()
                        .then(|| resolved.expression_symbol(dense_index, call.callee))
                        .flatten()
                        .map_or(NONE_SENTINEL, |symbol| symbol.raw())
                };
                let explicit_static_args_empty = call.machine_arguments.is_empty()
                    && !(call.callee.is_valid()
                        && matches!(
                            syntax.expressions.expression(call.callee),
                            ExpressionNode::Name {
                                application: Some(_),
                                ..
                            }
                        ));
                let resolved_template = if callee_symbol_id == specialized_symbol {
                    direct_template
                } else if callee_symbol_id != NONE_SENTINEL {
                    index.machine_by_symbol(callee_symbol_id)
                } else {
                    None
                };
                if callee_symbol_id != NONE_SENTINEL
                    && explicit_static_args_empty
                    && let Some(callee_template) = resolved_template
                    && !callee_template.is_bodyless
                    && callee_template.generic_param_count == 0
                    && callee_template.enclosing_generic_param_count == 0
                    && let Some(callee_spec_id) = callee_template.monomorphic_spec_id
                    && !(callee_template.is_nested
                        && matches!(callee_template.body_source, MachineBodySource::RootItem(_))
                        && (matches!(
                            template_record.body_source,
                            MachineBodySource::TraitDefault { .. }
                                | MachineBodySource::ConformanceMember { .. }
                        ) || spec_header.enclosing_method.is_some()))
                {
                    call_ops.append(WaveCallOp::Resolved {
                        local_index,
                        target: PreparedCallTarget::Machine {
                            spec_id: callee_spec_id,
                        },
                        bump_conformance: matches!(
                            callee_template.body_source,
                            MachineBodySource::ConformanceMember { .. }
                        ),
                    });
                } else {
                    call_ops.append(WaveCallOp::DeferredCall {
                        local_index,
                        global_slot,
                        expression,
                        specialized_symbol,
                    });
                }
            } else if let ExpressionNode::Name {
                application: Some(app),
                ..
            } = expr_node
                && !app.arguments.is_empty()
            {
                call_ops.append(WaveCallOp::DeferredNameApp {
                    local_index,
                    global_slot,
                    expression,
                    specialized_symbol,
                });
            }
        }
        let call_len = (call_ops.len() as u32) - call_start;

        headers.append(WaveSpecHeader {
            spec_id: caller_spec.raw(),
            action: WaveSpecAction::Prepared,
            body_expression_base: spec_base,
            body_expression_count: spec_count,
            slices_offset,
            const_start,
            const_len,
            call_start,
            call_len,
            declaration_symbol_id: spec_header.declaration_symbol_id,
        });
    }

    (
        headers,
        out_types,
        out_symbols,
        out_coercions,
        const_ops,
        call_ops,
    )
}

#[inline]
fn child_const_stamp(
    dense_index: &DenseSyntaxIndex,
    spec_base: u32,
    spec_count: u32,
    stamps: &[u32],
    child: ExpressionHandle,
) -> Option<u32> {
    if !child.is_valid() {
        return None;
    }
    let child_slot = dense_index.expression_slot(child)?;
    let local = child_slot.checked_sub(spec_base)?;
    if local >= spec_count {
        return None;
    }
    Some(stamps[local as usize])
}

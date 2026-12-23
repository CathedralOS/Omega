// Stage 04 additive zero-copy preparation pass populating `PreparedSideTable` over frozen
// `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable)`.
//
// We never clone `SyntaxTrees` per specialization. Instead, `prepare_syntax_side_table_with_adapters`
// builds a flat `DeclarationIndex` and drives five ordered passes using sorted `Vec`s (O(log K)
// binary search, zero `HashMap` / `BTreeMap`):
// 1. Pass 1 (`record_provider_bindings`): install explicit Build/Product provider overrides
//    alongside capability, boundary, conformance, and domain bindings.
// 2. Pass 1.5 (`validate_conformance_implementation_binders`): check conformance binder
//    arguments against trait parameter bounds (failing closed with `ConformanceMismatch`).
// 3. Called extents (`prepare_called_extents`) + Pass 2 (`evaluate_all_constants` and contract
//    `DataLayout` call routes): settle call-computed fixed-array lengths first so no enclosing
//    constant caches a layout query on an unsettled record, then fold constants with explicit
//    `ConstEvalState` cycle detection and checked arithmetic.
// 4. Pass 2.5 (`prepare_domain_predicates`): prepare domain schemas and fold constant
//    subexpressions inside domain predicates, tracking fold outcomes by expression slot.
// 5. Pass 3 (seeding + `close_specializations`): seed the LIFO `SpecializationWorklist` with
//    finite-callable conformance rows, monomorphic and value-parameter-only machines,
//    `FixedLayout::plan` conformances referenced by closed `LayoutStorage<Value, Policy>` types,
//    constant-initializer calls, explicit `SpecializationRequest`s, and `CallableAdapterRequest`s,
//    then close transitive generic call sites up to `MAX_SPECIALIZATION_DEPTH` per discovery path.

// Scope boundary: this module computes static preparation tables (provider bindings, folded
// constants, domain predicates, and specialization closure). It does not execute non-foldable
// pure compile-time machines through the interpreter (see `compile_time_invocations::side_table`)
// and does not lower to Terminal Psi (Stage 05).

// Provenance: mirrors `source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/prepare_syntax.omg`
// and `wiki/drafts/designs/compiler_pipeline_architecture.md`. Unit tests live in the sibling
// `tests` child module (`src/side_table_preparation/tests.rs`).

use language_core::data_layout_queries::DataLayoutQueryKind;
use numeric_literals::EvaluatedConstant;
use numerics::arithmetic::ArithmeticDomain;
use prepared_source::side_table::PreparedPayload;
use prepared_source::side_table::{
    ConstEvalState, ConstValueId, NONE_SENTINEL, PrepareRefusal, PrepareRefusalKind,
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, ProviderBindingEntry,
    ProviderBindingKind, SpecId, decode_spec_const_value, encode_spec_const_value,
};
use symbol_resolved_trees::side_table::{CallRouteKind, ResolvedSideTable, SymbolId};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument, UnaryOperator,
};
use syntax_trees::item::{
    ConformanceMember, DataMember, Item, ItemHandle, Machine, MachineParameterContract, ProofFact,
    TypeParameter, TypeParameterKind,
};
use syntax_trees::statement::{StatementNode, TransitionGuardNode};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::visit::visit_expression_tree;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

mod build_prelude;
pub use build_prelude::{PreparedBuildPrelude, prepare_appended_build_entry};
mod const_eval;
mod const_ops;
mod declaration_index;
mod layout_queries;
mod parallel_close;
mod providers_and_binders;
mod specialization;
mod static_arguments;
mod view_policies;

#[cfg(test)]
mod tests;

pub use const_eval::complete_dependent_constants;

use const_eval::*;
use const_ops::*;
use declaration_index::*;
use providers_and_binders::*;
use specialization::*;
use static_arguments::*;

/// Bound recursive instantiation along a discovery path. Independent roots
/// and siblings do not consume each other's depth budget.
const MAX_SPECIALIZATION_DEPTH: usize = 16_384;

struct SpecializationWorklist {
    // Parallel LIFO columns avoid padding each 4-byte `SpecId` to 8 bytes alongside its `u16` depth.
    pending: Vec<SpecId>, // Dense specialization IDs awaiting call-site closure.
    depths: Vec<u16>, // Discovery-path depth for each entry in `pending`; siblings do not share budget.
    child_depth: u16, // Depth stamped onto children pushed while closing the most recently popped specialization.
}

impl SpecializationWorklist {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            pending: Vec::with_capacity(capacity),
            depths: Vec::with_capacity(capacity),
            child_depth: 1,
        }
    }

    fn push(&mut self, id: SpecId) {
        self.pending.push(id);
        self.depths.push(self.child_depth);
    }

    fn pop(&mut self) -> Option<Result<SpecId, PrepareRefusal>> {
        const { assert!(MAX_SPECIALIZATION_DEPTH < u16::MAX as usize) };
        let id = self.pending.pop()?;
        let depth = self
            .depths
            .pop()
            .expect("each pending specialization has a depth");
        if usize::from(depth) > MAX_SPECIALIZATION_DEPTH {
            return Some(Err(PrepareRefusal {
                kind: PrepareRefusalKind::SpecializationDepthLimit,
                span_start: 0,
                span_end: 0,
                related_symbol_id: NONE_SENTINEL,
                specialization: Some(id),
            }));
        }
        self.child_depth = depth + 1;
        Some(Ok(id))
    }

    fn pending_specs(&self) -> &[SpecId] {
        &self.pending
    }
}

/// Explicit root specialization demand supplied to Stage 04 preparation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializationRequest {
    pub declaration_symbol_id: u32,
    pub type_args: Vec<u32>, // Raw `TypeId` or encoded const/callable static arguments matching `generic_param_count`.
}

/// Explicit provider binding supplied by Build/Product selection to Stage 04 preparation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExplicitProviderBinding {
    pub requirement_symbol_id: u32,
    pub provider_symbol_id: u32,
    pub kind: ProviderBindingKind,
}

/// Explicit callable-adapter specialization demand (`adapter::<target>()`) where
/// `target_symbol_id` names a monomorphic machine already seeded in Pass 3.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallableAdapterRequest {
    pub adapter_symbol_id: u32,
    pub target_symbol_id: u32,
}

/// Options controlling additive Stage 04 preparation (`specialization_requests`
/// and Build/Product `explicit_provider_bindings`).
#[derive(Debug, Clone, Default)]
pub struct PreparationOptions<'a> {
    pub specialization_requests: &'a [SpecializationRequest],
    pub explicit_provider_bindings: &'a [ExplicitProviderBinding],
}

/// Prepares an additive zero-copy [`PreparedSideTable`] directly over frozen
/// syntax, resolved, and typed side-tables without cloning any syntax nodes.
pub fn prepare_syntax_side_table(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
) -> PreparedSideTable {
    prepare_syntax_side_table_with_options(
        syntax,
        dense_index,
        resolved,
        typed,
        PreparationOptions::default(),
    )
}

/// Prepares an additive zero-copy [`PreparedSideTable`] with additional explicit
/// root [`SpecializationRequest`] demands.
pub fn prepare_syntax_side_table_with_requests(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    requests: &[SpecializationRequest],
) -> PreparedSideTable {
    prepare_syntax_side_table_with_options(
        syntax,
        dense_index,
        resolved,
        typed,
        PreparationOptions {
            specialization_requests: requests,
            explicit_provider_bindings: &[],
        },
    )
}

/// Prepares an additive zero-copy [`PreparedSideTable`] with explicit
/// specialization demands and Build/Product provider bindings.
pub fn prepare_syntax_side_table_with_options(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    options: PreparationOptions<'_>,
) -> PreparedSideTable {
    prepare_syntax_side_table_with_adapters(syntax, dense_index, resolved, typed, options, &[])
}

/// Prepares an additive zero-copy [`PreparedSideTable`] with explicit
/// specialization demands, Build/Product provider bindings, and callable-adapter
/// specializations (`adapter::<target>()`).
pub fn prepare_syntax_side_table_with_adapters(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    options: PreparationOptions<'_>,
    callable_adapters: &[CallableAdapterRequest],
) -> PreparedSideTable {
    prepare_indexed(
        syntax,
        dense_index,
        resolved,
        typed,
        options,
        callable_adapters,
    )
    .0
}

fn prepare_indexed(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    options: PreparationOptions<'_>,
    callable_adapters: &[CallableAdapterRequest],
) -> (PreparedSideTable, DeclarationIndex) {
    let requests = options.specialization_requests;
    let mut index = DeclarationIndex::build(syntax, dense_index, resolved, typed);
    let mut prepared = PreparedSideTable::with_capacity(
        index
            .machines
            .len()
            .saturating_add(requests.len())
            .saturating_add(callable_adapters.len()),
        index.machines.len().saturating_mul(2),
        dense_index.table_counts().expression_count,
    );

    // Pass 1: Record provider bindings from explicit Build overrides, capabilities,
    // boundary traits/machines, conformances, and domain declarations.
    record_provider_bindings(
        &index,
        syntax,
        dense_index,
        resolved,
        options.explicit_provider_bindings,
        &mut prepared,
    );

    // Pass 1.5: Validate conformance implementation binder arguments against target
    // trait parameter bounds (fail closed with `ConformanceMismatch`).
    validate_conformance_implementation_binders(
        ResolvedTraits {
            syntax,
            dense_index,
            resolved,
            declarations: &index,
        },
        &mut prepared,
    );

    // Settle selected array lengths before any enclosing constant can
    // cache a query on the containing record.
    prepare_called_extents(
        syntax,
        dense_index,
        resolved,
        typed,
        &index,
        options.explicit_provider_bindings,
        &mut prepared,
    );

    // Pass 2: Evaluate compile-time constants with cycle detection and checked arithmetic.
    evaluate_all_constants(syntax, dense_index, resolved, typed, &index, &mut prepared);

    // Contracts can observe a layout without a machine body to visit.
    // Use the sparse resolved calls and the same memoized evaluator as
    // constant initializers and specialized bodies.
    for entry in &resolved.call_routes {
        if matches!(entry.route.kind, CallRouteKind::DataLayout(_))
            && let Some(expression) = dense_index
                .expressions
                .handle_at(entry.expression_slot as usize)
        {
            let _ = evaluate_const_expression(
                IndexedPreparationInputs {
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index: &index,
                },
                &mut prepared,
                expression,
                false,
                0,
            );
        }
    }

    // Pass 2.5: Prepare domain schemas and fold constant expressions inside domain predicates.
    prepare_domain_predicates(syntax, dense_index, resolved, typed, &index, &mut prepared);

    // Pass 3: Seed monomorphic machines and explicit specialization requests, then close
    // generic call sites on a flat worklist without cloning SyntaxTrees.
    let mut worklist = SpecializationWorklist::with_capacity(index.machines.len() + requests.len());
    for item in syntax.root_items() {
        let Item::TypeAlias(alias) = item else {
            continue;
        };
        if !alias.expansion.is_valid() {
            continue;
        }
        let TypeReferenceNode::Callable { signature } =
            syntax.type_references.type_reference(alias.expansion)
        else {
            continue;
        };
        let signature = syntax.items.state_signature(*signature);
        let Some(values) = finite_arguments(
            syntax,
            syntax.items.type_parameters(signature.type_parameters),
            syntax.items.capability_contracts(signature.contracts),
        ) else {
            continue;
        };
        let Some(ty) = dense_index
            .type_reference_slot(alias.expansion)
            .and_then(|slot| typed.type_reference_type(slot))
        else {
            continue;
        };
        for value in values {
            let argument =
                encode_spec_const_value(prepared.push_const_value(PreparedConstValue::Uint(value)));
            prepared
                .finite_callable_rows
                .push((ty.raw(), value, argument));
        }
    }
    let deferred_symbols: Vec<u32> = if resolved.deferred_body_symbols.is_empty() {
        Vec::new()
    } else {
        let mut symbols: Vec<u32> = resolved
            .deferred_body_symbols
            .iter()
            .map(|sym| sym.raw())
            .collect();
        symbols.sort_unstable();
        symbols
    };
    for machine_pos in 0..index.machines.len() {
        let record = index.machines[machine_pos];
        if !deferred_symbols.is_empty() && deferred_symbols.binary_search(&record.symbol_id).is_ok()
        {
            continue;
        }
        if !prepared.finite_callable_rows.is_empty()
            && record.generic_param_count == 1
            && !record.is_bodyless
            && matches!(
                record.body_source,
                MachineBodySource::ConformanceMember { .. }
            )
            && let Some(machine) = index.machine_syntax(syntax, record)
            && let Some(values) = finite_arguments(
                syntax,
                syntax.items.type_parameters(machine.type_parameters),
                syntax.items.capability_contracts(machine.contracts),
            )
        {
            for value in values {
                let Some(&(_, _, argument)) = prepared
                    .finite_callable_rows
                    .iter()
                    .find(|(_, width, _)| *width == value)
                else {
                    continue;
                };
                let previous = prepared.specialization_count();
                if let Some(spec_id) = prepared.register_specialization(
                    record.symbol_id,
                    record.declaration_index,
                    record.is_nested,
                    &[argument],
                    0,
                    0,
                ) && previous < prepared.specialization_count()
                {
                    worklist.push(spec_id);
                }
            }
        }
        // Value parameters travel as ordinary trailing formals. A provider
        // with no static parameters also needs its nested calls closed.
        let runtime_only = record.generic_param_count > 0
            && index.machine_syntax(syntax, record).is_some_and(|machine| {
                let parameters = syntax.items.type_parameters(machine.type_parameters);
                parameters.len() == record.generic_param_count
                    && parameters
                        .iter()
                        .all(|parameter| matches!(parameter.kind, TypeParameterKind::Value { .. }))
            });
        if (record.generic_param_count == 0 || runtime_only)
            && record.enclosing_generic_param_count == 0
            && !record.is_bodyless
            && let Some(spec_id) = prepared.register_monomorphic_specialization(
                record.symbol_id,
                record.declaration_index,
                record.is_nested,
                0,
                0,
            )
        {
            if record.generic_param_count == 0 {
                index.machines[machine_pos].monomorphic_spec_id = Some(spec_id);
            }
            worklist.push(spec_id);
        }
    }

    // Seed generic `FixedLayout::plan` conformance machines referenced by closed
    // `LayoutStorage<Value, Policy>` applications so compile-time layout
    // evaluation has prepared specializations (including transitive helpers).
    if !resolved.layout_storage_symbols.is_empty() {
        for row_index in 0..typed.type_pool.rows.len() {
            let row = typed.type_pool.rows[row_index];
            if row.kind != TypeKind::GenericInstance
                || !resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|sym| sym.raw() == row.data_first)
            {
                continue;
            }
            let args = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            let &[_, policy_raw] = args else {
                continue;
            };
            let Some(policy_ty) = TypeId::new(policy_raw) else {
                continue;
            };
            let Some(policy_row) = typed.type_pool.row(policy_ty) else {
                continue;
            };
            if policy_row.kind != TypeKind::GenericInstance {
                continue;
            }
            let conformance_symbol = policy_row.data_first;
            let raw_policy_args = typed
                .type_pool
                .arguments_slice(policy_row.data_second, policy_row.data_third);
            let mut encoded_args = Vec::with_capacity(raw_policy_args.len());
            let mut has_unresolved_param = false;
            for &raw_arg in raw_policy_args {
                if let Some(arg_ty) = TypeId::new(raw_arg) {
                    if let Some(arg_row) = typed.type_pool.row(arg_ty)
                        && arg_row.kind == TypeKind::GenericParam
                    {
                        has_unresolved_param = true;
                        break;
                    }
                    if let Some(const_u64) = typed.type_pool.const_u64_value(arg_ty) {
                        let cid = prepared.push_const_value(PreparedConstValue::Uint(const_u64));
                        encoded_args.push(encode_spec_const_value(cid));
                        continue;
                    }
                }
                encoded_args.push(raw_arg);
            }
            if has_unresolved_param {
                continue;
            }
            let Some(plan_record) = index.machines.iter().find(|record| {
                let MachineBodySource::ConformanceMember {
                    conformance_item, ..
                } = record.body_source
                else {
                    return false;
                };
                if resolved
                    .item_symbol(dense_index, conformance_item)
                    .map(|sym| sym.raw())
                    != Some(conformance_symbol)
                {
                    return false;
                }
                index
                    .machine_syntax(syntax, **record)
                    .is_some_and(|machine| machine.name.as_str(syntax) == "plan")
            }) else {
                continue;
            };
            let previous = prepared.specialization_count();
            if let Some(spec_id) = prepared.register_specialization(
                plan_record.symbol_id,
                plan_record.declaration_index,
                plan_record.is_nested,
                &encoded_args,
                0,
                0,
            ) && previous < prepared.specialization_count()
            {
                worklist.push(spec_id);
            }
        }
    }

    // A constant has no caller specialization. Every call in its initializer
    // retains its own application, including calls nested in aggregate elements.
    let mut close_initializer_call = |expression, constant_symbol| {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            return;
        };
        let Some(callee_symbol_id) = resolved
            .expression_symbol(dense_index, expression)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| resolved.expression_symbol(dense_index, call.callee))
                    .flatten()
            })
            .map(|symbol| symbol.raw())
        else {
            return;
        };
        let Some(callee_template) = index.machine_by_symbol(callee_symbol_id) else {
            return;
        };
        if callee_template.is_bodyless {
            return;
        }
        let Some(slot) = dense_index.expression_slot(expression) else {
            return;
        };
        let explicit_static_args: &[StaticMachineArgument] = if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = syntax.expressions.expression(call.callee)
        {
            &application.arguments
        } else {
            &[]
        };
        if explicit_static_args.len() != callee_template.generic_param_count {
            return;
        }
        let record_call = |prepared: &mut PreparedSideTable, callee| {
            prepared.record_initializer_call(constant_symbol, slot, callee);
            let offset = usize::from(call.receiver.is_valid() && !call.target_is_static);
            for (position, &argument) in syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .enumerate()
            {
                if let ExpressionNode::Name { .. } = syntax.expressions.expression(argument)
                    && let Some(symbol) = resolved.expression_symbol(dense_index, argument)
                    && let Some(target) = prepared.find_monomorphic_specialization(symbol.raw())
                {
                    prepared.record_initializer_callback(
                        constant_symbol,
                        callee,
                        offset + position,
                        target,
                    );
                }
            }
        };
        if explicit_static_args.is_empty() {
            if let Some(target) = prepared.find_monomorphic_specialization(callee_symbol_id) {
                record_call(&mut prepared, target);
            }
            return;
        }
        let mut const_call_type_args = Vec::with_capacity(explicit_static_args.len());
        collect_static_call_args(
            IndexedPreparationInputs {
                syntax,
                dense_index,
                resolved,
                typed,
                index: &index,
            },
            &mut prepared,
            StaticCallArguments {
                arguments: explicit_static_args,
                call_slot: Some(slot),
            },
            ActiveSpecializationScope {
                caller_type_params: &[],
                active_spec_args: &[],
                spec_const_env: &[],
                owner_symbol_id: constant_symbol,
            },
            &mut const_call_type_args,
        );
        if const_call_type_args.len() == callee_template.generic_param_count {
            let existing_count = prepared.specialization_count();
            if let Some(spec_id) = prepared.register_specialization(
                callee_template.symbol_id,
                callee_template.declaration_index,
                callee_template.is_nested,
                &const_call_type_args,
                0,
                0,
            ) {
                record_call(&mut prepared, spec_id);
                if prepared.specialization_count() > existing_count {
                    worklist.push(spec_id);
                }
            }
        }
    };
    for &const_record in &index.consts {
        visit_expression_tree(syntax, const_record.initializer, &mut |expression| {
            close_initializer_call(expression, const_record.symbol_id);
        });
    }
    prepared.finish_initializer_calls();

    for request in requests {
        if let Some(record) = index.machine_by_symbol(request.declaration_symbol_id) {
            if record.generic_param_count != request.type_args.len() {
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::StaticArityMismatch,
                    span_start: 0,
                    span_end: 0,
                    related_symbol_id: request.declaration_symbol_id,
                    specialization: None,
                });
                continue;
            }
            let existing_count = prepared.specialization_count();
            if let Some(spec_id) = prepared.register_specialization(
                record.symbol_id,
                record.declaration_index,
                record.is_nested,
                &request.type_args,
                0,
                0,
            ) && prepared.specialization_count() > existing_count
            {
                worklist.push(spec_id);
            }
        } else {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::UnresolvedCallTarget,
                span_start: 0,
                span_end: 0,
                related_symbol_id: request.declaration_symbol_id,
                specialization: None,
            });
        }
    }

    for adapter_request in callable_adapters {
        let Some(adapter_record) = index.machine_by_symbol(adapter_request.adapter_symbol_id)
        else {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::UnresolvedCallTarget,
                span_start: 0,
                span_end: 0,
                related_symbol_id: adapter_request.adapter_symbol_id,
                specialization: None,
            });
            continue;
        };
        if adapter_record.generic_param_count != 1 {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::StaticArityMismatch,
                span_start: 0,
                span_end: 0,
                related_symbol_id: adapter_request.adapter_symbol_id,
                specialization: None,
            });
            continue;
        }
        let Some(target_spec) = prepared.specs.iter().enumerate().find_map(|(slot, spec)| {
            (!spec.is_nested
                && spec.declaration_symbol_id == adapter_request.target_symbol_id
                && spec.type_args.is_empty())
            .then(|| SpecId::from_zero_based(slot))
        }) else {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::UnresolvedCallTarget,
                span_start: 0,
                span_end: 0,
                related_symbol_id: adapter_request.target_symbol_id,
                specialization: None,
            });
            continue;
        };
        let encoded = [prepared_source::side_table::encode_spec_callable(
            target_spec,
        )];
        let existing_count = prepared.specialization_count();
        if let Some(spec_id) = prepared.register_specialization(
            adapter_record.symbol_id,
            adapter_record.declaration_index,
            adapter_record.is_nested,
            &encoded,
            0,
            0,
        ) && prepared.specialization_count() > existing_count
        {
            worklist.push(spec_id);
        }
    }
    close_specializations(
        PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
        },
        &mut index,
        &mut prepared,
        &mut worklist,
        0,
        0,
    );

    view_policies::settle(
        PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
        },
        &index,
        &mut prepared,
    );
    (prepared, index)
}

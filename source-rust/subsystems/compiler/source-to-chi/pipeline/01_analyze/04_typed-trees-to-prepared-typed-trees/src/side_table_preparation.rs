// Stage 04 additive zero-copy preparation pass populating `PreparedSideTable` over frozen
// `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable)`.
//
// We never clone `SyntaxTrees` per specialization. Instead, `prepare_syntax_side_table_with_options`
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

mod applications;
use applications::TypeRows;
mod build_prelude;
pub use build_prelude::{PreparedBuildPrelude, prepare_appended_build_entry};
mod const_eval;
mod const_ops;
mod declaration_index;
mod layout_queries;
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
    extend_types: bool,
    applications: Option<applications::NewApplications>,
    pending: Vec<SpecId>, // Dense specialization IDs awaiting call-site closure.
    depths: Vec<u16>, // Discovery-path depth for each entry in `pending`; siblings do not share budget.
    child_depth: u16, // Depth stamped onto children pushed while closing the most recently popped specialization.
}

impl SpecializationWorklist {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            extend_types: false,
            applications: None,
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

/// Options controlling additive Stage 04 preparation (`specialization_requests`,
/// Build/Product `explicit_provider_bindings`, and `callable_adapters`).
#[derive(Debug, Clone, Default)]
pub struct PreparationOptions<'a> {
    pub specialization_requests: &'a [SpecializationRequest],
    pub explicit_provider_bindings: &'a [ExplicitProviderBinding],
    pub callable_adapters: &'a [CallableAdapterRequest],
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

/// Prepares an additive zero-copy [`PreparedSideTable`] with explicit
/// specialization demands, Build/Product provider bindings, and callable-adapter
/// specializations (`adapter::<target>()`).
pub fn prepare_syntax_side_table_with_options(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    options: PreparationOptions<'_>,
) -> PreparedSideTable {
    prepare_indexed(
        syntax,
        dense_index,
        resolved,
        TypeRows::Frozen(typed),
        options,
    )
    .0
}

/// Closing calls in a product can demand concrete record types which
/// occur nowhere in the source. Keep the original type IDs and append
/// each wave's applications before preparing its children.
pub fn prepare_product_side_table(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &mut TypedSideTable,
    options: PreparationOptions<'_>,
) -> PreparedSideTable {
    prepare_indexed(
        syntax,
        dense_index,
        resolved,
        TypeRows::Product(typed),
        options,
    )
    .0
}

fn prepare_indexed(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    mut rows: TypeRows<'_>,
    options: PreparationOptions<'_>,
) -> (PreparedSideTable, DeclarationIndex) {
    let typed = rows.table();
    let requests = options.specialization_requests;
    let callable_adapters = options.callable_adapters;
    let mut index = DeclarationIndex::build(syntax, dense_index, resolved, typed);
    let mut prepared = PreparedSideTable::with_capacity(
        index
            .machines
            .len()
            .saturating_add(requests.len())
            .saturating_add(callable_adapters.len()),
        requests
            .iter()
            .map(|request| request.type_args.len())
            .sum::<usize>()
            + callable_adapters.len(),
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
    let mut finite_work = Vec::new();
    let mut finite_values = Vec::new();
    for (_, &handle) in index.aliases.iter() {
        let item = syntax.root_item(handle);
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
            &mut finite_work,
            &mut finite_values,
        ) else {
            continue;
        };
        let Some(ty) = dense_index
            .type_reference_slot(alias.expansion)
            .and_then(|slot| typed.type_reference_type(slot))
        else {
            continue;
        };
        for &value in values {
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
        if !deferred_symbols.is_empty()
            && (deferred_symbols.binary_search(&record.symbol_id).is_ok()
                || matches!(
                    record.body_source,
                    MachineBodySource::ConformanceMember {
                        conformance_item, ..
                    } if resolved
                        .item_symbol(dense_index, conformance_item)
                        .is_some_and(|sym| deferred_symbols.binary_search(&sym.raw()).is_ok())
                ))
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
                &mut finite_work,
                &mut finite_values,
            )
        {
            for &value in values {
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
            && !matches!(
                record.body_source,
                MachineBodySource::MathematicalEquation { .. }
            )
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
        let mut plans = vec![None; resolved.item_syms.len() + 1];
        for record in &index.machines {
            if let MachineBodySource::ConformanceMember {
                conformance_item, ..
            } = record.body_source
                && let Some(symbol) = resolved.item_symbol(dense_index, conformance_item)
                && index
                    .machine_syntax(syntax, *record)
                    .is_some_and(|machine| machine.name.as_str(syntax) == "plan")
            {
                let slot = symbol.raw() as usize;
                if slot >= plans.len() {
                    plans.resize(slot + 1, None);
                }
                plans[slot].get_or_insert(record);
            }
        }
        let mut encoded_arguments = Vec::new();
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
            let arguments = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            let &[_, policy_raw] = arguments else {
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
            let raw_policy_arguments = typed
                .type_pool
                .arguments_slice(policy_row.data_second, policy_row.data_third);
            encoded_arguments.clear();
            let mut has_unresolved_parameter = false;
            for &raw_arg in raw_policy_arguments {
                if let Some(arg_ty) = TypeId::new(raw_arg) {
                    if let Some(arg_row) = typed.type_pool.row(arg_ty)
                        && arg_row.kind == TypeKind::GenericParam
                    {
                        has_unresolved_parameter = true;
                        break;
                    }
                    if let Some(const_u64) = typed.type_pool.const_u64_value(arg_ty) {
                        let cid = prepared.push_const_value(PreparedConstValue::Uint(const_u64));
                        encoded_arguments.push(encode_spec_const_value(cid));
                        continue;
                    }
                }
                encoded_arguments.push(raw_arg);
            }
            if has_unresolved_parameter {
                continue;
            }
            let Some(plan_record) = plans.get(conformance_symbol as usize).copied().flatten()
            else {
                continue;
            };
            let previous = prepared.specialization_count();
            if let Some(spec_id) = prepared.register_specialization(
                plan_record.symbol_id,
                plan_record.declaration_index,
                plan_record.is_nested,
                &encoded_arguments,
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
    let mut const_call_type_args = Vec::new();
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
        let explicit_static_arguments: &[StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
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
        if explicit_static_arguments.len() != callee_template.generic_param_count {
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
        if explicit_static_arguments.is_empty() {
            if let Some(target) = prepared.find_monomorphic_specialization(callee_symbol_id) {
                record_call(&mut prepared, target);
            }
            return;
        }
        const_call_type_args.clear();
        collect_static_call_args(
            IndexedPreparationInputs {
                syntax,
                dense_index,
                resolved,
                typed,
                index: &index,
            },
            &mut CallTable::Commit(&mut prepared, &mut worklist),
            StaticCallArguments {
                arguments: explicit_static_arguments,
                call_slot: Some(slot),
            },
            ActiveSpecializationScope {
                caller_type_params: &[],
                active_spec_args: &[],
                spec_const_env: &[],
                owner_symbol_id: constant_symbol,
            },
            &mut const_call_type_args,
        )
        .expect("committing static arguments permits writes");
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
        let Some(target_spec) = prepared
            .find_monomorphic_specialization(adapter_request.target_symbol_id)
            .filter(|&id| {
                prepared
                    .specialization(id)
                    .is_some_and(|spec| !spec.is_nested)
            })
        else {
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
        syntax,
        dense_index,
        resolved,
        &mut rows,
        &mut index,
        &mut prepared,
        &mut worklist,
    );

    let typed = rows.table();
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

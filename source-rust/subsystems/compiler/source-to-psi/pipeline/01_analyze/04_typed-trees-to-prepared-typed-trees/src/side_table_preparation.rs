//! Additive zero-copy Stage 04 preparation pass populating [`PreparedSideTable`]
//! over frozen `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable)`.
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/prepare_syntax.omg`
//! and `wiki/drafts/designs/compiler_pipeline_architecture.md`:
//! - Never clones `SyntaxTrees` per specialization.
//! - Evaluates compile-time constants with explicit cycle tracking (`ConstEvalState`)
//!   and checked arithmetic (`ConstOverflow`, `DivisionByZero`, `ConstCycle`).
//! - Discovers and closes monomorphic and generic specializations via a flat
//!   worklist, populating per-specialization dense slices keyed by
//!   `(SpecId, local_expression_index)` and sorted `closed_calls` / `provider_bindings`.
//! - Uses flat sorted `Vec`s with O(log K) binary search and zero `HashMap`/`BTreeMap`.

use numeric_literals::EvaluatedConstant;
use prepared_source::side_table::{
    ConstEvalState, ConstValueId, NONE_SENTINEL, PrepareRefusal, PrepareRefusalKind,
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, ProviderBindingEntry,
    ProviderBindingKind, SpecId,
};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, UnaryOperator,
};
use syntax_trees::item::{ConformanceMember, Item, ItemHandle, Machine};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionGuardNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{TypeId, TypeKind, TypedSideTable};

#[cfg(test)]
mod tests;

/// Upper bound on specialization worklist iterations to prevent runaway
/// recursive generic instantiation (fail closed with `SpecializationDepthLimit`).
const MAX_SPECIALIZATION_ITERATIONS: usize = 16_384;

/// Explicit root specialization demand supplied to Stage 04 preparation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializationRequest {
    pub declaration_symbol_id: u32,
    pub type_args: Vec<u32>,
}

/// Prepares an additive zero-copy [`PreparedSideTable`] directly over frozen
/// syntax, resolved, and typed side-tables without cloning any syntax nodes.
pub fn prepare_syntax_side_table(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
) -> PreparedSideTable {
    prepare_syntax_side_table_with_requests(syntax, dense_index, resolved, typed, &[])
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
    let mut index = DeclarationIndex::build(syntax, dense_index, resolved);
    let mut prepared = PreparedSideTable::with_capacity(
        index.machines.len().saturating_add(requests.len()),
        index.machines.len().saturating_mul(2),
        dense_index.table_counts().expression_count,
    );

    // Pass 1: Record provider bindings from capabilities, boundary machines, and conformances.
    record_provider_bindings(syntax, dense_index, resolved, &mut prepared);

    // Pass 2: Evaluate compile-time constants with cycle detection and checked arithmetic.
    evaluate_all_constants(syntax, dense_index, resolved, typed, &index, &mut prepared);

    // Pass 3: Seed monomorphic machines and explicit specialization requests, then close
    // generic call sites on a flat worklist without cloning SyntaxTrees.
    let mut worklist: Vec<SpecId> = Vec::with_capacity(index.machines.len() + requests.len());
    for record in &index.machines {
        if record.generic_param_count == 0
            && !record.is_bodyless
            && let Some(spec_id) = prepared.register_monomorphic_specialization(
                record.symbol_id,
                record.declaration_index,
                record.is_nested,
                record.body_expression_base,
                record.body_expression_count,
            )
        {
            worklist.push(spec_id);
        }
    }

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
                record.body_expression_base,
                record.body_expression_count,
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

    close_specializations(
        syntax,
        dense_index,
        resolved,
        typed,
        &mut index,
        &mut prepared,
        &mut worklist,
    );

    prepared
}

// =============================================================================
// Read-only declaration index (flat sorted Vecs, zero HashMap/BTreeMap)
// =============================================================================

#[derive(Debug, Clone, Copy)]
struct ConstDeclRecord {
    symbol_id: u32,
    initializer: ExpressionHandle,
}

#[derive(Debug, Clone, Copy)]
struct MachineTemplateRecord {
    symbol_id: u32,
    declaration_index: u32,
    item_handle: ItemHandle,
    is_nested: bool,
    is_bodyless: bool,
    generic_param_count: usize,
    body_expression_base: u32,
    body_expression_count: u32,
}

#[derive(Debug, Default)]
struct DeclarationIndex {
    consts: Vec<ConstDeclRecord>,
    machines: Vec<MachineTemplateRecord>,
}

impl DeclarationIndex {
    fn build(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
    ) -> Self {
        let mut index = Self::default();
        for &item_handle in &syntax.roots.items {
            index.index_item(syntax, dense_index, resolved, item_handle, false);
        }
        index.consts.sort_unstable_by_key(|record| record.symbol_id);
        index
            .machines
            .sort_unstable_by_key(|record| record.symbol_id);
        index
    }

    fn index_item(
        &mut self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        item_handle: ItemHandle,
        is_nested: bool,
    ) {
        let Some(item_slot) = dense_index.item_slot(item_handle) else {
            return;
        };
        let symbol_id = resolved
            .item_symbol(dense_index, item_handle)
            .map_or(NONE_SENTINEL, |symbol| symbol.raw());

        match syntax.items.item(item_handle) {
            Item::Const(constant) => {
                if symbol_id != NONE_SENTINEL {
                    self.consts.push(ConstDeclRecord {
                        symbol_id,
                        initializer: constant.value(),
                    });
                }
            }
            Item::Machine(machine) => {
                if symbol_id != NONE_SENTINEL {
                    let (body_expression_base, body_expression_count) =
                        compute_machine_expression_span(syntax, dense_index, machine);
                    let generic_param_count =
                        syntax.items.type_parameters(machine.type_parameters).len();
                    self.machines.push(MachineTemplateRecord {
                        symbol_id,
                        declaration_index: item_slot,
                        item_handle,
                        is_nested,
                        is_bodyless: machine.bodyless || machine.boundary,
                        generic_param_count,
                        body_expression_base,
                        body_expression_count,
                    });
                }
                for nested_handle in machine.nested_machines.handles() {
                    self.index_item(syntax, dense_index, resolved, nested_handle, true);
                }
            }
            _ => {}
        }
    }

    #[inline]
    fn const_by_symbol(&self, symbol_id: u32) -> Option<ConstDeclRecord> {
        let position = self
            .consts
            .binary_search_by_key(&symbol_id, |record| record.symbol_id)
            .ok()?;
        Some(self.consts[position])
    }

    #[inline]
    fn machine_by_symbol(&self, symbol_id: u32) -> Option<MachineTemplateRecord> {
        let position = self
            .machines
            .binary_search_by_key(&symbol_id, |record| record.symbol_id)
            .ok()?;
        Some(self.machines[position])
    }
}

/// Computes the dense `[base, base + count)` expression slot range spanned by a
/// machine's states without cloning any syntax nodes.
fn compute_machine_expression_span(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    machine: &Machine,
) -> (u32, u32) {
    let mut minimum_slot: Option<u32> = None;
    let mut maximum_slot: Option<u32> = None;

    visit_machine_expressions(syntax, machine, &mut |expression| {
        if let Some(slot) = dense_index.expression_slot(expression) {
            minimum_slot = Some(minimum_slot.map_or(slot, |current| current.min(slot)));
            maximum_slot = Some(maximum_slot.map_or(slot, |current| current.max(slot)));
        }
    });

    match (minimum_slot, maximum_slot) {
        (Some(start), Some(end)) => (start, end - start + 1),
        _ => (0, 0),
    }
}

// =============================================================================
// Pass 1: Provider bindings
// =============================================================================

fn record_provider_bindings(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &mut PreparedSideTable,
) {
    let mut next_binding_slot: u32 = 0;

    for &item_handle in &syntax.roots.items {
        let Some(item_symbol) = resolved.item_symbol(dense_index, item_handle) else {
            continue;
        };
        let symbol_id = item_symbol.raw();
        match syntax.items.item(item_handle) {
            Item::Capability(_) => {
                if prepared.record_provider_binding(ProviderBindingEntry {
                    requirement_symbol_id: symbol_id,
                    specialization: None,
                    provider_symbol_id: symbol_id,
                    kind: ProviderBindingKind::Capability,
                    binding_slot: next_binding_slot,
                }) {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Machine(machine) if machine.bodyless || machine.boundary => {
                let kind = if machine.boundary {
                    ProviderBindingKind::BoundaryRequirement
                } else {
                    ProviderBindingKind::ExternMachine
                };
                if prepared.record_provider_binding(ProviderBindingEntry {
                    requirement_symbol_id: symbol_id,
                    specialization: None,
                    provider_symbol_id: symbol_id,
                    kind,
                    binding_slot: next_binding_slot,
                }) {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Conformance(conformance) => {
                for member in syntax.items.conformance_members(conformance.members) {
                    let kind = match member {
                        ConformanceMember::Machine(_)
                        | ConformanceMember::TraitDefault { .. }
                        | ConformanceMember::Synthesized(_)
                        | ConformanceMember::Selection { .. } => ProviderBindingKind::Capability,
                    };
                    if prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind,
                        binding_slot: next_binding_slot,
                    }) {
                        next_binding_slot = next_binding_slot.saturating_add(1);
                    }
                    prepared.metrics.conformance_checks_count =
                        prepared.metrics.conformance_checks_count.saturating_add(1);
                }
            }
            _ => {}
        }
    }
}

// =============================================================================
// Pass 2: Compile-time constant evaluation
// =============================================================================

fn evaluate_all_constants(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
) {
    for &record in &index.consts {
        let _ = evaluate_const_symbol(
            syntax,
            dense_index,
            resolved,
            typed,
            index,
            prepared,
            record.symbol_id,
        );
    }
}

fn evaluate_const_symbol(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    symbol_id: u32,
) -> Option<ConstValueId> {
    if symbol_id == NONE_SENTINEL {
        return None;
    }
    match prepared.const_eval_state(symbol_id) {
        ConstEvalState::Evaluated => return prepared.symbol_const_id(symbol_id),
        ConstEvalState::InProgress => {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::ConstCycle,
                span_start: 0,
                span_end: 0,
                related_symbol_id: symbol_id,
                specialization: None,
            });
            return None;
        }
        ConstEvalState::Unvisited => {}
    }

    let record = index.const_by_symbol(symbol_id)?;
    prepared.set_const_eval_state(symbol_id, ConstEvalState::InProgress);
    let value_id = evaluate_const_expression(
        syntax,
        dense_index,
        resolved,
        typed,
        index,
        prepared,
        record.initializer,
        true,
        symbol_id,
    );
    prepared.set_const_eval_state(symbol_id, ConstEvalState::Evaluated);
    if let Some(value_id) = value_id {
        prepared.record_symbol_const(symbol_id, value_id);
    }
    value_id
}

#[allow(clippy::too_many_arguments)]
fn evaluate_const_expression(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    require_const: bool,
    owner_symbol_id: u32,
) -> Option<ConstValueId> {
    if !expression.is_valid() {
        return None;
    }
    let expression_slot = dense_index.expression_slot(expression)?;
    if let Some(existing) = prepared.expression_const_id(expression_slot) {
        return Some(existing);
    }
    let source_span = syntax.expressions.source_span(expression);
    let span_start = source_span.span.start as u64;
    let span_end = source_span.span.end as u64;

    let folded_value: Option<PreparedConstValue> = match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => Some(PreparedConstValue::Bool(*value)),
        ExpressionNode::Integer(literal) => {
            let expr_type = typed.expression_type(expression_slot);
            let is_signed = expr_type.is_some_and(|type_id| {
                typed
                    .type_pool
                    .row(type_id)
                    .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 1)
            });
            if is_signed || literal.is_negative() {
                if let Some(signed_value) = literal.value_i64() {
                    Some(PreparedConstValue::Int(signed_value))
                } else {
                    if require_const {
                        prepared.record_refusal(PrepareRefusal {
                            kind: PrepareRefusalKind::ConstOverflow,
                            span_start,
                            span_end,
                            related_symbol_id: owner_symbol_id,
                            specialization: None,
                        });
                    }
                    None
                }
            } else if let Some(unsigned_value) = literal.value_u64() {
                Some(PreparedConstValue::Uint(unsigned_value))
            } else {
                if require_const {
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                }
                None
            }
        }
        ExpressionNode::Float(spelling) => {
            let bits = spelling
                .as_str(syntax)
                .parse::<f64>()
                .ok()
                .map(f64::to_bits);
            bits.map(PreparedConstValue::FloatBits)
        }
        ExpressionNode::UndeterminedNaN(format) => {
            let value_id =
                prepared.push_evaluated_constant(EvaluatedConstant::UndeterminedNaN(*format));
            prepared.record_expression_const(expression_slot, value_id);
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::Name { .. } => {
            let target_symbol = resolved
                .expression_symbol(dense_index, expression)
                .map(|symbol| symbol.raw())
                .unwrap_or(NONE_SENTINEL);
            if target_symbol == NONE_SENTINEL {
                None
            } else if index.const_by_symbol(target_symbol).is_some() {
                let value_id = evaluate_const_symbol(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    target_symbol,
                )?;
                prepared.record_expression_const(expression_slot, value_id);
                return Some(value_id);
            } else {
                Some(PreparedConstValue::NullaryCase {
                    symbol_id: target_symbol,
                })
            }
        }
        ExpressionNode::Unary(unary) => {
            let operand_id = evaluate_const_expression(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                unary.operand,
                require_const,
                owner_symbol_id,
            )?;
            let operand_value = prepared.const_value(operand_id)?;
            match (unary.operator, operand_value) {
                (UnaryOperator::LogicalNot, PreparedConstValue::Bool(flag)) => {
                    Some(PreparedConstValue::Bool(!flag))
                }
                (UnaryOperator::BitwiseNot, PreparedConstValue::Uint(value)) => {
                    Some(PreparedConstValue::Uint(!value))
                }
                (UnaryOperator::BitwiseNot, PreparedConstValue::Int(value)) => {
                    Some(PreparedConstValue::Int(!value))
                }
                _ => None,
            }
        }
        ExpressionNode::Binary(binary) => {
            let left_id = evaluate_const_expression(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                binary.left,
                require_const,
                owner_symbol_id,
            )?;
            let right_id = evaluate_const_expression(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                binary.right,
                require_const,
                owner_symbol_id,
            )?;
            let left_value = prepared.const_value(left_id)?;
            let right_value = prepared.const_value(right_id)?;
            evaluate_binary_const(
                binary.operator,
                left_value,
                right_value,
                span_start,
                span_end,
                owner_symbol_id,
                require_const,
                prepared,
            )
        }
        ExpressionNode::Cast(cast) => {
            let inner_id = evaluate_const_expression(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                cast.value,
                require_const,
                owner_symbol_id,
            )?;
            let inner_value = prepared.const_value(inner_id)?;
            let target_type = dense_index
                .type_reference_slot(cast.target_type)
                .and_then(|slot| typed.type_reference_type(slot));
            evaluate_cast_const(inner_value, target_type, typed)
        }
        _ => {
            if require_const {
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            None
        }
    };

    let value = folded_value?;
    let value_id = prepared.push_const_value(value);
    prepared.record_expression_const(expression_slot, value_id);
    prepared.metrics.const_folded_count = prepared.metrics.const_folded_count.saturating_add(1);
    Some(value_id)
}

#[allow(clippy::too_many_arguments)]
fn evaluate_binary_const(
    operator: BinaryOperator,
    left: PreparedConstValue,
    right: PreparedConstValue,
    span_start: u64,
    span_end: u64,
    owner_symbol_id: u32,
    require_const: bool,
    prepared: &mut PreparedSideTable,
) -> Option<PreparedConstValue> {
    match (left, right) {
        (PreparedConstValue::Uint(lhs), PreparedConstValue::Uint(rhs)) => match operator {
            BinaryOperator::Add => match lhs.checked_add(rhs) {
                Some(result) => Some(PreparedConstValue::Uint(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Subtract => match lhs.checked_sub(rhs) {
                Some(result) => Some(PreparedConstValue::Uint(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Multiply => match lhs.checked_mul(rhs) {
                Some(result) => Some(PreparedConstValue::Uint(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Divide => match lhs.checked_div(rhs) {
                Some(result) => Some(PreparedConstValue::Uint(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::DivisionByZero,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Modulo => match lhs.checked_rem(rhs) {
                Some(result) => Some(PreparedConstValue::Uint(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::DivisionByZero,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::BitwiseAnd => Some(PreparedConstValue::Uint(lhs & rhs)),
            BinaryOperator::BitwiseOr => Some(PreparedConstValue::Uint(lhs | rhs)),
            BinaryOperator::BitwiseXor => Some(PreparedConstValue::Uint(lhs ^ rhs)),
            BinaryOperator::ShiftLeft => u32::try_from(rhs)
                .ok()
                .and_then(|shift| lhs.checked_shl(shift))
                .map(PreparedConstValue::Uint),
            BinaryOperator::ShiftRight => u32::try_from(rhs)
                .ok()
                .and_then(|shift| lhs.checked_shr(shift))
                .map(PreparedConstValue::Uint),
            BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
            BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
            BinaryOperator::Less => Some(PreparedConstValue::Bool(lhs < rhs)),
            BinaryOperator::LessOrEqual => Some(PreparedConstValue::Bool(lhs <= rhs)),
            BinaryOperator::Greater => Some(PreparedConstValue::Bool(lhs > rhs)),
            BinaryOperator::GreaterOrEqual => Some(PreparedConstValue::Bool(lhs >= rhs)),
            BinaryOperator::And | BinaryOperator::Or => None,
        },
        (PreparedConstValue::Int(lhs), PreparedConstValue::Int(rhs)) => match operator {
            BinaryOperator::Add => match lhs.checked_add(rhs) {
                Some(result) => Some(PreparedConstValue::Int(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Subtract => match lhs.checked_sub(rhs) {
                Some(result) => Some(PreparedConstValue::Int(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Multiply => match lhs.checked_mul(rhs) {
                Some(result) => Some(PreparedConstValue::Int(result)),
                None => {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                }
            },
            BinaryOperator::Divide => {
                if rhs == 0 {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::DivisionByZero,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                } else {
                    match lhs.checked_div(rhs) {
                        Some(result) => Some(PreparedConstValue::Int(result)),
                        None => {
                            record_const_refusal_if_required(
                                require_const,
                                PrepareRefusalKind::ConstOverflow,
                                span_start,
                                span_end,
                                owner_symbol_id,
                                prepared,
                            );
                            None
                        }
                    }
                }
            }
            BinaryOperator::Modulo => {
                if rhs == 0 {
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::DivisionByZero,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                    None
                } else {
                    lhs.checked_rem(rhs).map(PreparedConstValue::Int)
                }
            }
            BinaryOperator::BitwiseAnd => Some(PreparedConstValue::Int(lhs & rhs)),
            BinaryOperator::BitwiseOr => Some(PreparedConstValue::Int(lhs | rhs)),
            BinaryOperator::BitwiseXor => Some(PreparedConstValue::Int(lhs ^ rhs)),
            BinaryOperator::ShiftLeft => u32::try_from(rhs)
                .ok()
                .and_then(|shift| lhs.checked_shl(shift))
                .map(PreparedConstValue::Int),
            BinaryOperator::ShiftRight => u32::try_from(rhs)
                .ok()
                .and_then(|shift| lhs.checked_shr(shift))
                .map(PreparedConstValue::Int),
            BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
            BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
            BinaryOperator::Less => Some(PreparedConstValue::Bool(lhs < rhs)),
            BinaryOperator::LessOrEqual => Some(PreparedConstValue::Bool(lhs <= rhs)),
            BinaryOperator::Greater => Some(PreparedConstValue::Bool(lhs > rhs)),
            BinaryOperator::GreaterOrEqual => Some(PreparedConstValue::Bool(lhs >= rhs)),
            BinaryOperator::And | BinaryOperator::Or => None,
        },
        (PreparedConstValue::Bool(lhs), PreparedConstValue::Bool(rhs)) => match operator {
            BinaryOperator::And => Some(PreparedConstValue::Bool(lhs && rhs)),
            BinaryOperator::Or => Some(PreparedConstValue::Bool(lhs || rhs)),
            BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
            BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
            _ => None,
        },
        _ => None,
    }
}

fn evaluate_cast_const(
    value: PreparedConstValue,
    target_type: Option<TypeId>,
    typed: &TypedSideTable,
) -> Option<PreparedConstValue> {
    let target_type = target_type?;
    let row = typed.type_pool.row(target_type)?;
    match (row.kind, value) {
        (TypeKind::Int, PreparedConstValue::Uint(unsigned_value)) => {
            if row.data_first == 1 {
                i64::try_from(unsigned_value)
                    .ok()
                    .map(PreparedConstValue::Int)
            } else {
                Some(PreparedConstValue::Uint(unsigned_value))
            }
        }
        (TypeKind::Int, PreparedConstValue::Int(signed_value)) => {
            if row.data_first == 0 {
                u64::try_from(signed_value)
                    .ok()
                    .map(PreparedConstValue::Uint)
            } else {
                Some(PreparedConstValue::Int(signed_value))
            }
        }
        (TypeKind::Bool, PreparedConstValue::Bool(flag)) => Some(PreparedConstValue::Bool(flag)),
        _ => None,
    }
}

#[inline]
fn record_const_refusal_if_required(
    require_const: bool,
    kind: PrepareRefusalKind,
    span_start: u64,
    span_end: u64,
    related_symbol_id: u32,
    prepared: &mut PreparedSideTable,
) {
    if require_const {
        prepared.record_refusal(PrepareRefusal {
            kind,
            span_start,
            span_end,
            related_symbol_id,
            specialization: None,
        });
    }
}

// =============================================================================
// Pass 3: Specialization closure & per-specialization dense slice population
// =============================================================================

fn close_specializations(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &mut DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut Vec<SpecId>,
) {
    let mut processed_iterations: usize = 0;
    let mut active_spec_args: Vec<u32> = Vec::new();
    let mut call_type_args: Vec<u32> = Vec::new();

    while let Some(caller_spec) = worklist.pop() {
        processed_iterations += 1;
        if processed_iterations > MAX_SPECIALIZATION_ITERATIONS {
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::SpecializationDepthLimit,
                span_start: 0,
                span_end: 0,
                related_symbol_id: NONE_SENTINEL,
                specialization: Some(caller_spec),
            });
            break;
        }

        let Some(spec_header) = prepared.specialization(caller_spec).copied() else {
            continue;
        };
        let Some(template_record) = index.machine_by_symbol(spec_header.declaration_symbol_id)
        else {
            continue;
        };
        let Item::Machine(machine) = syntax.items.item(template_record.item_handle) else {
            continue;
        };

        // Copy active specialization type arguments into a reused scratch buffer so
        // `prepared` can be mutated freely while visiting the frozen body.
        active_spec_args.clear();
        active_spec_args.extend_from_slice(prepared.specialization_type_args(caller_spec));

        // Walk every expression in the frozen template body without cloning SyntaxTrees.
        visit_machine_expressions(syntax, machine, &mut |expression| {
            let Some(global_slot) = dense_index.expression_slot(expression) else {
                return;
            };
            let Some(local_index) = prepared.local_expression_index(caller_spec, global_slot)
            else {
                return;
            };

            // 1. Specialized type (substitute GenericParam when present).
            if let Some(raw_type_id) = typed.expression_type(global_slot) {
                let substituted = substitute_type_id(raw_type_id, typed, &active_spec_args);
                prepared.set_specialized_type(caller_spec, local_index, substituted);
            }

            // 2. Specialized resolved symbol (overloaded call target or resolved expr symbol).
            if let Some(symbol_id) = typed.call_target_for_expression(global_slot).or_else(|| {
                resolved
                    .expression_symbol(dense_index, expression)
                    .map(|symbol| symbol.raw())
            }) {
                prepared.set_specialized_symbol(caller_spec, local_index, symbol_id);
            }

            // 3. Specialized coercion.
            if let Some(coercion) = typed.coercion_for_expression(global_slot) {
                prepared.set_specialized_coercion(caller_spec, local_index, coercion.kind as u32);
            }

            // 4. Specialized constant value.
            if let Some(const_id) = prepared.expression_const_id(global_slot).or_else(|| {
                evaluate_const_expression(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    expression,
                    false,
                    spec_header.declaration_symbol_id,
                )
            }) {
                prepared.set_specialized_const(caller_spec, local_index, const_id);
            }

            // 5. Call site target closure and generic specialization discovery.
            if let ExpressionNode::Call(call) = syntax.expressions.expression(expression) {
                let source_span = syntax.expressions.source_span(expression);
                let span_start = source_span.span.start as u64;
                let span_end = source_span.span.end as u64;

                if let Some(route) = resolved.call_route_for_expression(dense_index, expression)
                    && route.is_selection()
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Selection {
                            request_id: u32::from(route.operation),
                        },
                    );
                    return;
                }

                let callee_symbol_id = typed
                    .call_target_for_expression(global_slot)
                    .or_else(|| {
                        resolved
                            .expression_symbol(dense_index, expression)
                            .map(|symbol| symbol.raw())
                    })
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| resolved.expression_symbol(dense_index, call.callee))
                            .flatten()
                            .map(|symbol| symbol.raw())
                    })
                    .unwrap_or(NONE_SENTINEL);

                if callee_symbol_id == NONE_SENTINEL {
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::UnresolvedCallTarget,
                        span_start,
                        span_end,
                        related_symbol_id: spec_header.declaration_symbol_id,
                        specialization: Some(caller_spec),
                    });
                    return;
                }

                // Collect explicit static type arguments for generic call sites.
                call_type_args.clear();
                for static_arg in &call.machine_arguments {
                    if static_arg.type_reference.is_valid()
                        && let Some(type_ref_slot) =
                            dense_index.type_reference_slot(static_arg.type_reference)
                        && let Some(arg_type) = typed.type_reference_type(type_ref_slot)
                    {
                        let concrete_arg = substitute_type_id(arg_type, typed, &active_spec_args);
                        call_type_args.push(concrete_arg);
                    }
                }

                if let Some(callee_template) = index.machine_by_symbol(callee_symbol_id) {
                    if callee_template.is_bodyless {
                        prepared.record_closed_call(
                            caller_spec,
                            local_index,
                            PreparedCallTarget::Boundary {
                                application_id: callee_symbol_id,
                            },
                        );
                    } else if callee_template.generic_param_count != call_type_args.len() {
                        prepared.record_refusal(PrepareRefusal {
                            kind: PrepareRefusalKind::StaticArityMismatch,
                            span_start,
                            span_end,
                            related_symbol_id: callee_symbol_id,
                            specialization: Some(caller_spec),
                        });
                    } else {
                        let before_count = prepared.specialization_count();
                        if let Some(callee_spec_id) = prepared.register_specialization(
                            callee_template.symbol_id,
                            callee_template.declaration_index,
                            callee_template.is_nested,
                            &call_type_args,
                            callee_template.body_expression_base,
                            callee_template.body_expression_count,
                        ) {
                            if prepared.specialization_count() > before_count {
                                worklist.push(callee_spec_id);
                            }
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Machine {
                                    spec_id: callee_spec_id,
                                },
                            );
                        }
                    }
                } else if let Some(binding) = prepared
                    .provider_binding(callee_symbol_id, Some(caller_spec))
                    .or_else(|| prepared.provider_binding(callee_symbol_id, None))
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Provider {
                            binding_index: binding.binding_slot,
                        },
                    );
                } else {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Boundary {
                            application_id: callee_symbol_id,
                        },
                    );
                }
            }
        });
    }
}

/// Substitutes a `TypeId` when it refers to a 1-based positional `GenericParam`
/// in `spec_args`.
#[inline]
fn substitute_type_id(type_id: TypeId, typed: &TypedSideTable, spec_args: &[u32]) -> u32 {
    if let Some(row) = typed.type_pool.row(type_id)
        && row.kind == TypeKind::GenericParam
        && let Some(ordinal) = row.data_first.checked_sub(1)
        && let Some(&concrete_type_id) = spec_args.get(ordinal as usize)
        && concrete_type_id != NONE_SENTINEL
    {
        return concrete_type_id;
    }
    type_id.raw()
}

// =============================================================================
// Read-only frozen SyntaxTrees traversal helpers
// =============================================================================

fn visit_machine_expressions(
    syntax: &SyntaxTrees,
    machine: &Machine,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            visit_statement_expressions(syntax, statement_handle, visit);
        }
    }
}

fn visit_statement_expressions(
    syntax: &SyntaxTrees,
    statement_handle: StatementHandle,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::Expression(expression) => visit_expression_tree(syntax, *expression, visit),
        StatementNode::Assignment(assignment) => {
            visit_expression_tree(syntax, assignment.target, visit);
            visit_expression_tree(syntax, assignment.value, visit);
        }
        StatementNode::Call(call) => visit_expression_tree(syntax, call.expression, visit),
        StatementNode::LocalData(local) => {
            visit_expression_tree(syntax, local.initial_value, visit);
        }
        StatementNode::AssemblyFact(fact) => {
            visit_expression_tree(syntax, fact.expression, visit);
        }
        StatementNode::ProofOutputBindingStatement(binding) => {
            visit_expression_tree(syntax, binding.call, visit);
        }
        StatementNode::RootBinding(binding) => {
            visit_expression_tree(syntax, binding.receiver, visit);
            visit_expression_tree(syntax, binding.implementation_operand, visit);
        }
        StatementNode::Transition(transition) => {
            for pattern in syntax.statements.transition_patterns(transition.patterns) {
                visit_expression_tree(syntax, pattern.subject, visit);
                visit_expression_tree(syntax, pattern.pattern.head, visit);
                for field in syntax.expressions.match_fields(pattern.pattern.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        visit_expression_tree(syntax, value, visit);
                    }
                }
                visit_expression_tree(syntax, pattern.pattern.guard, visit);
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                visit_expression_tree(syntax, guard, visit);
            }
            for target_handle in transition.targets() {
                if let Some(target_expression) = syntax
                    .statements
                    .transition_target(target_handle)
                    .expression()
                {
                    visit_expression_tree(syntax, target_expression, visit);
                }
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            dispatch.visit_operands(syntax, |operand| {
                visit_expression_tree(syntax, operand, visit);
            });
        }
        StatementNode::Assembly(_) | StatementNode::AuthoredAssembly(_) => {}
    }
}

fn visit_expression_tree(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if !expression.is_valid() {
        return;
    }
    visit(expression);
    match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
        ExpressionNode::Unary(unary) => {
            visit_expression_tree(syntax, unary.operand, visit);
        }
        ExpressionNode::Binary(binary) => {
            visit_expression_tree(syntax, binary.left, visit);
            visit_expression_tree(syntax, binary.right, visit);
        }
        ExpressionNode::Cast(cast) => {
            visit_expression_tree(syntax, cast.value, visit);
        }
        ExpressionNode::Borrow(borrow) => {
            visit_expression_tree(syntax, borrow.target, visit);
        }
        ExpressionNode::Indexed(indexed) => {
            visit_expression_tree(syntax, indexed.collection, visit);
            visit_expression_tree(syntax, indexed.index, visit);
        }
        ExpressionNode::Range(range) => {
            visit_expression_tree(syntax, range.start, visit);
            visit_expression_tree(syntax, range.end, visit);
        }
        ExpressionNode::Membership(membership) => {
            visit_expression_tree(syntax, membership.value, visit);
        }
        ExpressionNode::Member(member) => {
            visit_expression_tree(syntax, member.receiver, visit);
        }
        ExpressionNode::Atomic(atomic) => {
            visit_expression_tree(syntax, atomic.value, visit);
            visit_expression_tree(syntax, atomic.result, visit);
        }
        ExpressionNode::RequirementBinding(binding) => {
            visit_expression_tree(syntax, binding.machine, visit);
        }
        ExpressionNode::SavedSubject(saved) => {
            visit_expression_tree(syntax, saved.pattern_head, visit);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in syntax.expressions.expression_handles(*elements) {
                visit_expression_tree(syntax, element, visit);
            }
        }
        ExpressionNode::StructLiteral(literal) => {
            for field in syntax.expressions.struct_fields(literal.fields) {
                visit_expression_tree(syntax, field.value, visit);
            }
        }
        ExpressionNode::Call(call) => {
            visit_expression_tree(syntax, call.callee, visit);
            visit_expression_tree(syntax, call.receiver, visit);
            for &argument in syntax.expressions.expression_handles(call.arguments) {
                visit_expression_tree(syntax, argument, visit);
            }
        }
        ExpressionNode::Block(block) => {
            for &statement in syntax.statements.block_statements(block.statements) {
                visit_statement_expressions(syntax, statement, visit);
            }
            visit_expression_tree(syntax, block.tail, visit);
        }
        ExpressionNode::Match(dispatch) => {
            for &capture_handle in syntax.expressions.match_captures(*dispatch) {
                let subject = syntax.expressions.match_subject(capture_handle).subject;
                visit_expression_tree(syntax, subject, visit);
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for pattern in syntax.expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            visit_expression_tree(syntax, *value, visit);
                        }
                        MatchPattern::Destructure(destructure) => {
                            visit_expression_tree(syntax, destructure.head, visit);
                            for field in syntax.expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action {
                                    visit_expression_tree(syntax, value, visit);
                                }
                            }
                            visit_expression_tree(syntax, destructure.guard, visit);
                        }
                    }
                }
                visit_expression_tree(syntax, arm.guard, visit);
                visit_expression_tree(syntax, arm.value, visit);
            }
        }
    }
}

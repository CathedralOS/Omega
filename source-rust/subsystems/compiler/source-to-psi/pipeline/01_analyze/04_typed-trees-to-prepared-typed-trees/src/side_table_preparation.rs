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

use language_core::data_layout_queries::DataLayoutQueryKind;
use numeric_literals::EvaluatedConstant;
use numerics::arithmetic::ArithmeticDomain;
use numerics::integer_carrier::FixedInteger;
use prepared_source::side_table::{
    ConstEvalState, ConstValueId, NONE_SENTINEL, PrepareRefusal, PrepareRefusalKind,
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, ProviderBindingEntry,
    ProviderBindingKind, SpecId, decode_spec_const_value, encode_spec_const_value,
};
use symbol_resolved_trees::side_table::{CallRouteKind, ResolvedSideTable};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
    StaticMachineArgument, UnaryOperator,
};
use syntax_trees::item::{
    ConformanceMember, DataMember, Item, ItemHandle, Machine, MachineParameterContract, ProofFact,
    TypeParameter, TypeParameterKind,
};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionGuardNode};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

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
        syntax,
        dense_index,
        resolved,
        options.explicit_provider_bindings,
        &mut prepared,
    );

    // Pass 1.5: Validate conformance implementation binder arguments against target
    // trait parameter bounds (fail closed with `ConformanceMismatch`).
    validate_conformance_implementation_binders(syntax, dense_index, resolved, &mut prepared);

    // Pass 2: Evaluate compile-time constants with cycle detection and checked arithmetic.
    evaluate_all_constants(syntax, dense_index, resolved, typed, &index, &mut prepared);

    prepare_called_extents(
        syntax,
        dense_index,
        resolved,
        typed,
        &index,
        options.explicit_provider_bindings,
        &mut prepared,
    );

    // Pass 2.5: Prepare domain schemas and fold constant expressions inside domain predicates.
    let mut non_const_exprs = vec![0u64; dense_index.table_counts().expression_count.div_ceil(64)];
    prepare_domain_predicates(
        syntax,
        dense_index,
        resolved,
        typed,
        &index,
        &mut prepared,
        &mut non_const_exprs,
    );

    // Pass 3: Seed monomorphic machines and explicit specialization requests, then close
    // generic call sites on a flat worklist without cloning SyntaxTrees.
    let mut worklist: Vec<SpecId> = Vec::with_capacity(index.machines.len() + requests.len());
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
    for record in &index.machines {
        if !prepared.finite_callable_rows.is_empty()
            && record.generic_param_count == 1
            && !record.is_bodyless
            && matches!(
                record.body_source,
                MachineBodySource::ConformanceMember { .. }
            )
            && let Some(machine) = index.machine_syntax(syntax, *record)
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
            && index
                .machine_syntax(syntax, *record)
                .is_some_and(|machine| {
                    let parameters = syntax.items.type_parameters(machine.type_parameters);
                    parameters.len() == record.generic_param_count
                        && parameters.iter().all(|parameter| {
                            matches!(parameter.kind, TypeParameterKind::Value { .. })
                        })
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
            worklist.push(spec_id);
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
            explicit_static_args,
            Some(slot),
            syntax,
            dense_index,
            resolved,
            typed,
            &index,
            &mut prepared,
            &[],
            &[],
            &[],
            constant_symbol,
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
        syntax,
        dense_index,
        resolved,
        typed,
        &mut index,
        &mut prepared,
        &mut worklist,
        &mut non_const_exprs,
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
enum MachineBodySource {
    RootItem(ItemHandle),
    TraitDefault {
        trait_item: ItemHandle,
        signature: syntax_trees::item::StateSignatureHandle,
        header: usize,
    },
    ConformanceMember {
        conformance_item: ItemHandle,
        member_index: usize,
    },
}

#[derive(Debug, Clone, Copy)]
struct MachineTemplateRecord {
    symbol_id: u32,
    declaration_index: u32,
    body_source: MachineBodySource,
    is_nested: bool,
    is_bodyless: bool,
    generic_param_count: usize,
    enclosing_generic_param_count: usize,
    enclosing_type_params_start: u32,
    enclosing_type_params_len: u32,
}

#[derive(Debug, Clone, Copy)]
struct ConformanceMethodRecord {
    method_symbol_id: u32,
    conformance_symbol_id: u32,
    receiver_type_id: u32,
    conformance_item: ItemHandle,
    member_index: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuildFacetKind {
    BuildLog,
    BuildDeclarations,
    BuildTests,
    TestGroupSettings,
    RequiredOutput,
    ProductTypeSchema,
    ProductProviderRef,
    Optimizations,
}

impl BuildFacetKind {
    fn from_data_name(name: &str) -> Option<Self> {
        Some(match name {
            "BuildLog" => Self::BuildLog,
            "BuildDeclarations" => Self::BuildDeclarations,
            "BuildTests" => Self::BuildTests,
            "TestGroupSettings" => Self::TestGroupSettings,
            "RequiredOutput" => Self::RequiredOutput,
            "ProductTypeSchema" => Self::ProductTypeSchema,
            "ProductProviderRef" => Self::ProductProviderRef,
            "Optimizations" => Self::Optimizations,
            _ => return None,
        })
    }

    fn allows_method(self, method_name: &str) -> bool {
        match self {
            Self::BuildLog => method_name == "write_line",
            Self::BuildDeclarations => matches!(method_name, "entry" | "schema" | "provider"),
            Self::BuildTests => method_name == "group",
            Self::TestGroupSettings => matches!(
                method_name,
                "engine"
                    | "tag"
                    | "stdin"
                    | "stdout"
                    | "stderr"
                    | "file"
                    | "directory"
                    | "private_filesystem"
            ),
            Self::RequiredOutput | Self::ProductTypeSchema | Self::ProductProviderRef => {
                method_name == "path"
            }
            Self::Optimizations => matches!(method_name, "enable" | "emit_report"),
        }
    }
}

#[derive(Debug, Default)]
struct DeclarationIndex {
    consts: Vec<ConstDeclRecord>,
    machines: Vec<MachineTemplateRecord>,
    default_headers: Vec<Machine>,
    enclosing_type_params: Vec<TypeParameter>,
    conformance_methods: Vec<ConformanceMethodRecord>,
    data_items: Vec<(u32, ItemHandle)>,
    trait_items: Vec<(u32, ItemHandle)>,
    fixed_array_extent_calls: Vec<ExpressionHandle>,
    atomic_type_symbols: Vec<u32>,
    build_facet_type_symbols: Vec<(u32, BuildFacetKind)>,
}

/// Deterministic high-bit namespace tag for synthesized conformance-member machine IDs
/// that do not carry their own root `ItemHandle` symbol.
#[inline]
fn synthesized_conformance_method_symbol(conformance_symbol_id: u32, member_index: usize) -> u32 {
    prepared_source::side_table::encode_conformance_method_symbol(
        conformance_symbol_id,
        member_index,
    )
}

fn conformance_member_machine(
    syntax: &SyntaxTrees,
    conformance_item: ItemHandle,
    member_index: usize,
) -> Option<&Machine> {
    let Item::Conformance(conformance) = syntax.items.item(conformance_item) else {
        return None;
    };
    let member = syntax
        .items
        .conformance_members(conformance.members)
        .get(member_index)?;
    match member {
        ConformanceMember::Machine(machine)
        | ConformanceMember::TraitDefault { machine, .. }
        | ConformanceMember::Synthesized(machine) => Some(machine),
        ConformanceMember::Selection { .. } => None,
    }
}

impl DeclarationIndex {
    fn build(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
    ) -> Self {
        let mut index = Self::default();
        for &item_handle in &syntax.roots.items {
            index.index_item(
                syntax,
                dense_index,
                resolved,
                typed,
                item_handle,
                false,
                0,
                &[],
            );
        }
        for (type_ref_handle, node) in syntax.type_references.iter_type_references() {
            match node {
                TypeReferenceNode::Named(ident) => {
                    if is_builtin_atomic_type_name(ident.as_str(syntax))
                        && let Some(symbol) = resolved.type_symbol(dense_index, type_ref_handle)
                    {
                        index.atomic_type_symbols.push(symbol.raw());
                    }
                }
                TypeReferenceNode::Generic { base_name, .. } => {
                    if is_builtin_atomic_type_name(base_name.as_str(syntax))
                        && let Some(symbol) = resolved.type_symbol(dense_index, type_ref_handle)
                    {
                        index.atomic_type_symbols.push(symbol.raw());
                    }
                }
                TypeReferenceNode::FixedArray {
                    length: FixedArrayLength::Expression(length),
                    ..
                } => {
                    if let TypeReferenceNode::ConstExpression(expression) =
                        syntax.type_references.type_reference(*length)
                        && matches!(
                            syntax.expressions.expression(*expression),
                            ExpressionNode::Call(_)
                        )
                    {
                        index.fixed_array_extent_calls.push(*expression);
                    }
                }
                _ => {}
            }
        }
        index
            .trait_items
            .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
        for call in &typed.trait_default_calls {
            let symbol_id = synthesized_conformance_method_symbol(
                call.conformance_symbol,
                call.member_index as usize,
            );
            if prepared_source::side_table::decode_conformance_method_symbol(symbol_id)
                != Some((call.conformance_symbol, call.member_index as usize))
                || index
                    .machines
                    .iter()
                    .any(|template| template.symbol_id == symbol_id)
            {
                continue;
            }
            let Some(application) = typed.type_pool.row(call.trait_application) else {
                continue;
            };
            let Some(trait_item) = index.trait_by_symbol(application.data_first) else {
                continue;
            };
            let Item::Trait(definition) = syntax.items.item(trait_item) else {
                continue;
            };
            let Some(&signature) = syntax
                .items
                .state_signatures(definition.machines)
                .get(call.signature_index as usize)
            else {
                continue;
            };
            let declaration = syntax.items.state_signature(signature);
            let Some(body) = declaration.default_body else {
                continue;
            };
            let Some(declaration_index) = dense_index.item_slot(trait_item) else {
                continue;
            };
            let header = index.default_headers.len();
            index.default_headers.push(Machine {
                name: declaration.name.clone(),
                type_parameters: declaration.type_parameters,
                conformance_bounds: declaration.conformance_bounds.clone(),
                nested_machines: body.nested_machines,
                ..Machine::default()
            });
            let trait_params = syntax.items.type_parameters(definition.type_parameters);
            let method_params = syntax.items.type_parameters(declaration.type_parameters);
            index.machines.push(MachineTemplateRecord {
                symbol_id,
                declaration_index,
                body_source: MachineBodySource::TraitDefault {
                    trait_item,
                    signature,
                    header,
                },
                is_nested: true,
                is_bodyless: false,
                generic_param_count: trait_params.len() + method_params.len(),
                enclosing_generic_param_count: 0,
                enclosing_type_params_start: 0,
                enclosing_type_params_len: 0,
            });
            if !body.nested_machines.is_empty() {
                let mut enclosing = Vec::with_capacity(trait_params.len() + method_params.len());
                enclosing.extend_from_slice(trait_params);
                enclosing.extend_from_slice(method_params);
                for nested in body.nested_machines.handles() {
                    index.index_item(
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        nested,
                        true,
                        enclosing.len(),
                        &enclosing,
                    );
                }
            }
        }
        index.consts.sort_unstable_by_key(|record| record.symbol_id);
        index
            .machines
            .sort_unstable_by_key(|record| record.symbol_id);
        index.conformance_methods.sort_unstable_by_key(|record| {
            (
                record.receiver_type_id,
                record.conformance_symbol_id,
                record.member_index,
            )
        });
        index
            .data_items
            .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
        index.atomic_type_symbols.sort_unstable();
        index.atomic_type_symbols.dedup();
        index
            .build_facet_type_symbols
            .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
        index
            .build_facet_type_symbols
            .dedup_by_key(|(symbol_id, _)| *symbol_id);
        index
    }

    #[allow(clippy::too_many_arguments)]
    fn index_item(
        &mut self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
        item_handle: ItemHandle,
        is_nested: bool,
        enclosing_generic_param_count: usize,
        enclosing_params: &[TypeParameter],
    ) {
        let Some(item_slot) = dense_index.item_slot(item_handle) else {
            return;
        };
        let symbol_id = resolved
            .item_symbol(dense_index, item_handle)
            .map_or(NONE_SENTINEL, |symbol| symbol.raw());

        match syntax.items.item(item_handle) {
            Item::Data(data) => {
                if symbol_id != NONE_SENTINEL {
                    self.data_items.push((symbol_id, item_handle));
                    if let Some(facet) = BuildFacetKind::from_data_name(data.name.as_str(syntax)) {
                        self.build_facet_type_symbols.push((symbol_id, facet));
                    }
                }
            }
            Item::Trait(_) => {
                if symbol_id != NONE_SENTINEL {
                    self.trait_items.push((symbol_id, item_handle));
                }
            }
            Item::Const(constant) => {
                if symbol_id != NONE_SENTINEL {
                    self.consts.push(ConstDeclRecord {
                        symbol_id,
                        initializer: constant.value(),
                    });
                }
            }
            Item::Machine(machine) => {
                let own_params = syntax.items.type_parameters(machine.type_parameters);
                let generic_param_count = own_params.len();
                if symbol_id != NONE_SENTINEL {
                    let enclosing_type_params_start = self.enclosing_type_params.len() as u32;
                    let enclosing_type_params_len = enclosing_params.len() as u32;
                    if !enclosing_params.is_empty() {
                        self.enclosing_type_params
                            .extend_from_slice(enclosing_params);
                    }
                    self.machines.push(MachineTemplateRecord {
                        symbol_id,
                        declaration_index: item_slot,
                        body_source: MachineBodySource::RootItem(item_handle),
                        is_nested,
                        is_bodyless: machine.bodyless || machine.boundary,
                        generic_param_count,
                        enclosing_generic_param_count,
                        enclosing_type_params_start,
                        enclosing_type_params_len,
                    });
                }
                if !machine.nested_machines.is_empty() {
                    let child_enclosing = enclosing_generic_param_count + generic_param_count;
                    let mut child_params =
                        Vec::with_capacity(enclosing_params.len() + own_params.len());
                    child_params.extend_from_slice(enclosing_params);
                    child_params.extend_from_slice(own_params);
                    for nested_handle in machine.nested_machines.handles() {
                        self.index_item(
                            syntax,
                            dense_index,
                            resolved,
                            typed,
                            nested_handle,
                            true,
                            child_enclosing,
                            &child_params,
                        );
                    }
                }
            }
            Item::Conformance(conformance) => {
                if symbol_id == NONE_SENTINEL {
                    return;
                }
                let receiver_type_id = syntax
                    .type_references
                    .type_reference_handles(conformance.trait_arguments)
                    .first()
                    .and_then(|&type_ref| dense_index.type_reference_slot(type_ref))
                    .and_then(|slot| typed.type_reference_type(slot))
                    .map_or(NONE_SENTINEL, |type_id| type_id.raw());
                let conf_params = syntax.items.type_parameters(conformance.type_parameters);
                let conformance_type_param_count = conf_params.len();

                for (member_index, member) in syntax
                    .items
                    .conformance_members(conformance.members)
                    .iter()
                    .enumerate()
                {
                    let machine = match member {
                        ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) => machine,
                        ConformanceMember::Selection { .. } => continue,
                    };
                    let method_symbol_id = resolved
                        .conformance_member_symbol(symbol_id, member_index)
                        .map_or_else(
                            || synthesized_conformance_method_symbol(symbol_id, member_index),
                            |member| member.raw(),
                        );
                    let method_params = syntax.items.type_parameters(machine.type_parameters);
                    let method_param_count = method_params.len();
                    self.machines.push(MachineTemplateRecord {
                        symbol_id: method_symbol_id,
                        declaration_index: item_slot,
                        body_source: MachineBodySource::ConformanceMember {
                            conformance_item: item_handle,
                            member_index,
                        },
                        is_nested: true,
                        is_bodyless: machine.bodyless || machine.boundary,
                        generic_param_count: conformance_type_param_count + method_param_count,
                        enclosing_generic_param_count: 0,
                        enclosing_type_params_start: 0,
                        enclosing_type_params_len: 0,
                    });
                    if !machine.nested_machines.is_empty() {
                        let child_enclosing = conformance_type_param_count + method_param_count;
                        let mut child_params =
                            Vec::with_capacity(conf_params.len() + method_params.len());
                        child_params.extend_from_slice(conf_params);
                        child_params.extend_from_slice(method_params);
                        for nested_handle in machine.nested_machines.handles() {
                            self.index_item(
                                syntax,
                                dense_index,
                                resolved,
                                typed,
                                nested_handle,
                                true,
                                child_enclosing,
                                &child_params,
                            );
                        }
                    }
                    self.conformance_methods.push(ConformanceMethodRecord {
                        method_symbol_id,
                        conformance_symbol_id: symbol_id,
                        receiver_type_id,
                        conformance_item: item_handle,
                        member_index,
                    });
                }
            }
            _ => {}
        }
    }

    #[inline]
    fn trait_by_symbol(&self, symbol_id: u32) -> Option<ItemHandle> {
        let position = self
            .trait_items
            .binary_search_by_key(&symbol_id, |&(id, _)| id)
            .ok()?;
        Some(self.trait_items[position].1)
    }

    #[inline]
    fn data_items_for_symbol(&self, symbol_id: u32) -> &[(u32, ItemHandle)] {
        let start = self.data_items.partition_point(|&(id, _)| id < symbol_id);
        let end = self.data_items.partition_point(|&(id, _)| id <= symbol_id);
        &self.data_items[start..end]
    }

    #[inline]
    fn is_atomic_type_symbol(&self, symbol_id: u32) -> bool {
        symbol_id != NONE_SENTINEL && self.atomic_type_symbols.binary_search(&symbol_id).is_ok()
    }

    #[inline]
    fn is_build_facet_method(&self, symbol_id: u32, method_name: &str) -> bool {
        if symbol_id == NONE_SENTINEL {
            return false;
        }
        self.build_facet_type_symbols
            .binary_search_by_key(&symbol_id, |&(id, _)| id)
            .ok()
            .is_some_and(|position| {
                self.build_facet_type_symbols[position]
                    .1
                    .allows_method(method_name)
            })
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

    fn find_conformance_method(
        &self,
        syntax: &SyntaxTrees,
        receiver_type_id: u32,
        method_name: &str,
    ) -> Option<MachineTemplateRecord> {
        if receiver_type_id == NONE_SENTINEL || method_name.is_empty() {
            return None;
        }
        let start = self
            .conformance_methods
            .partition_point(|record| record.receiver_type_id < receiver_type_id);
        let end = self
            .conformance_methods
            .partition_point(|record| record.receiver_type_id <= receiver_type_id);
        for record in &self.conformance_methods[start..end] {
            if let Some(machine) =
                conformance_member_machine(syntax, record.conformance_item, record.member_index)
                && machine.name.as_str(syntax) == method_name
            {
                return self.machine_by_symbol(record.method_symbol_id);
            }
        }
        None
    }

    fn find_conformance_method_by_name(
        &self,
        syntax: &SyntaxTrees,
        conformance_name: &str,
        method_name: &str,
    ) -> Option<(MachineTemplateRecord, ItemHandle)> {
        if conformance_name.is_empty() || method_name.is_empty() {
            return None;
        }
        for record in &self.conformance_methods {
            let Item::Conformance(conformance) = syntax.items.item(record.conformance_item) else {
                continue;
            };
            let alias_matches = conformance
                .alias
                .as_ref()
                .is_some_and(|alias| alias.as_str(syntax) == conformance_name);
            if alias_matches
                && let Some(machine) =
                    conformance_member_machine(syntax, record.conformance_item, record.member_index)
                && machine.name.as_str(syntax) == method_name
                && let Some(template) = self.machine_by_symbol(record.method_symbol_id)
            {
                return Some((template, record.conformance_item));
            }
        }
        None
    }

    fn find_conformance_method_for_argument(
        &self,
        syntax: &SyntaxTrees,
        typed: &TypedSideTable,
        raw_tag: u32,
        method_name: &str,
    ) -> Option<(MachineTemplateRecord, ItemHandle)> {
        if let Some(descriptor) =
            TypeId::new(raw_tag).and_then(|argument| typed.type_pool.row(argument))
            && descriptor.kind == TypeKind::Data
        {
            let member = self.conformance_methods.iter().find(|record| {
                record.conformance_symbol_id == descriptor.data_first
                    && conformance_member_machine(
                        syntax,
                        record.conformance_item,
                        record.member_index,
                    )
                    .is_some_and(|machine| machine.name.as_str(syntax) == method_name)
            })?;
            return Some((
                self.machine_by_symbol(member.method_symbol_id)?,
                member.conformance_item,
            ));
        }
        if (raw_tag & 0x4000_0000) == 0 || method_name.is_empty() {
            return None;
        }
        // Unqualified aliases can still be represented by the legacy tag.
        for record in &self.conformance_methods {
            let Item::Conformance(conformance) = syntax.items.item(record.conformance_item) else {
                continue;
            };
            let Some(alias) = conformance.alias.as_ref() else {
                continue;
            };
            let name = alias.as_str(syntax);
            let mut hash: u32 = 2_166_136_261;
            for byte in name.as_bytes() {
                hash ^= u32::from(*byte);
                hash = hash.wrapping_mul(16_777_619);
            }
            if ((hash & 0x3fff_ffff) | 0x4000_0000) == raw_tag
                && let Some(machine) =
                    conformance_member_machine(syntax, record.conformance_item, record.member_index)
                && machine.name.as_str(syntax) == method_name
                && let Some(template) = self.machine_by_symbol(record.method_symbol_id)
            {
                return Some((template, record.conformance_item));
            }
        }
        None
    }

    fn machine_syntax<'a>(
        &'a self,
        syntax: &'a SyntaxTrees,
        record: MachineTemplateRecord,
    ) -> Option<&'a Machine> {
        match record.body_source {
            MachineBodySource::TraitDefault { header, .. } => self.default_headers.get(header),
            MachineBodySource::RootItem(item_handle) => {
                let Item::Machine(machine) = syntax.items.item(item_handle) else {
                    return None;
                };
                Some(machine)
            }
            MachineBodySource::ConformanceMember {
                conformance_item,
                member_index,
            } => conformance_member_machine(syntax, conformance_item, member_index),
        }
    }
}

// A closed disjunction of constant equalities enumerates the ABI rows of
// a finite callable family. Other predicates remain ordinary obligations.
fn finite_arguments(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    contracts: &[syntax_trees::item::CapabilityContract],
) -> Option<Vec<u64>> {
    let [parameter] = parameters else { return None };
    if !matches!(parameter.kind, TypeParameterKind::Const { .. }) {
        return None;
    }
    let name = parameter.name.as_str(syntax);
    let mut facts = contracts
        .iter()
        .filter(|contract| contract.kind == syntax_trees::item::CapabilityContractKind::Requires)
        .flat_map(|contract| syntax.items.proof_facts(contract.facts));
    let ProofFact::Expression(root) = facts.next()? else {
        return None;
    };
    if facts.next().is_some() {
        return None;
    }
    let mut work = vec![*root];
    let mut values = Vec::new();
    while let Some(handle) = work.pop() {
        let ExpressionNode::Binary(binary) = syntax.expressions.expression(handle) else {
            return None;
        };
        match binary.operator {
            BinaryOperator::Or => {
                work.push(binary.right);
                work.push(binary.left);
            }
            BinaryOperator::Equal => {
                let (members, literal) = match (
                    syntax.expressions.expression(binary.left),
                    syntax.expressions.expression(binary.right),
                ) {
                    (ExpressionNode::Name { members, .. }, ExpressionNode::Integer(literal))
                    | (ExpressionNode::Integer(literal), ExpressionNode::Name { members, .. }) => {
                        (members, literal)
                    }
                    _ => return None,
                };
                let [formal] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                if formal.as_str(syntax) != name {
                    return None;
                }
                values.push(literal.value_u64()?);
            }
            _ => return None,
        }
    }
    values.sort_unstable();
    values.dedup();
    Some(values)
}

// =============================================================================
// Pass 1: Provider bindings
// =============================================================================

fn record_provider_bindings(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    explicit_bindings: &[ExplicitProviderBinding],
    prepared: &mut PreparedSideTable,
) {
    let mut next_binding_slot: u32 = 0;

    // Build/Product explicit provider bindings take highest priority.
    for binding in explicit_bindings {
        if prepared.record_provider_binding(ProviderBindingEntry {
            requirement_symbol_id: binding.requirement_symbol_id,
            specialization: None,
            provider_symbol_id: binding.provider_symbol_id,
            kind: binding.kind,
            binding_slot: next_binding_slot,
        }) {
            next_binding_slot = next_binding_slot.saturating_add(1);
        }
    }

    for &item_handle in &syntax.roots.items {
        let Some(item_symbol) = resolved.item_symbol(dense_index, item_handle) else {
            continue;
        };
        let symbol_id = item_symbol.raw();
        match syntax.items.item(item_handle) {
            Item::Capability(_) => {
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind: ProviderBindingKind::Capability,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Trait(trait_def) if trait_def.is_boundary => {
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind: ProviderBindingKind::BoundaryRequirement,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Machine(machine) if machine.bodyless || machine.boundary => {
                let kind = if machine.boundary {
                    ProviderBindingKind::BoundaryRequirement
                } else {
                    ProviderBindingKind::ExternMachine
                };
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Conformance(conformance) => {
                // Bind each trait argument's resolved symbol (when present) to this conformance
                // provider if no explicit Build override already bound it.
                for &trait_arg in syntax
                    .type_references
                    .type_reference_handles(conformance.trait_arguments)
                {
                    if let Some(requirement_sym) = resolved.type_symbol(dense_index, trait_arg) {
                        let req_id = requirement_sym.raw();
                        if prepared.provider_binding(req_id, None).is_none()
                            && prepared.record_provider_binding(ProviderBindingEntry {
                                requirement_symbol_id: req_id,
                                specialization: None,
                                provider_symbol_id: symbol_id,
                                kind: ProviderBindingKind::Capability,
                                binding_slot: next_binding_slot,
                            })
                        {
                            next_binding_slot = next_binding_slot.saturating_add(1);
                        }
                    }
                }
                for member in syntax.items.conformance_members(conformance.members) {
                    let kind = match member {
                        ConformanceMember::Machine(_)
                        | ConformanceMember::TraitDefault { .. }
                        | ConformanceMember::Synthesized(_)
                        | ConformanceMember::Selection { .. } => ProviderBindingKind::Capability,
                    };
                    if prepared.provider_binding(symbol_id, None).is_none()
                        && prepared.record_provider_binding(ProviderBindingEntry {
                            requirement_symbol_id: symbol_id,
                            specialization: None,
                            provider_symbol_id: symbol_id,
                            kind,
                            binding_slot: next_binding_slot,
                        })
                    {
                        next_binding_slot = next_binding_slot.saturating_add(1);
                    }
                    prepared.metrics.conformance_checks_count =
                        prepared.metrics.conformance_checks_count.saturating_add(1);
                }
            }
            Item::Domain(_) => {
                prepared.metrics.domain_checks_count =
                    prepared.metrics.domain_checks_count.saturating_add(1);
            }
            _ => {}
        }
    }
}

// =============================================================================
// Pass 1.5: Conformance implementation binder & nominal callback contract checks
// =============================================================================

fn unqualified_name(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

fn names_match_allowing_module_prefix(left: &str, right: &str) -> bool {
    left == right
        || ((left.contains("::") != right.contains("::"))
            && unqualified_name(left) == unqualified_name(right))
}

fn type_ref_base_name(
    syntax: &SyntaxTrees,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<&str> {
    if !type_reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
        TypeReferenceNode::Generic { base_name, .. } => Some(base_name.as_str(syntax)),
        TypeReferenceNode::StaticSelection(static_arg) => {
            if static_arg.path.len() == 1 {
                Some(static_arg.path[0].as_str(syntax))
            } else if static_arg.path.is_empty() && static_arg.type_reference.is_valid() {
                type_ref_base_name(syntax, static_arg.type_reference)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn nominal_requirement_for_type_param<'a>(
    syntax: &'a SyntaxTrees,
    param: &'a TypeParameter,
) -> Option<(&'a str, &'a str)> {
    match &param.kind {
        TypeParameterKind::Machine {
            contract: Some(MachineParameterContract::Nominal { requirement, .. }),
        } => {
            let segments = syntax.items.identifier_path_members(*requirement);
            if segments.len() >= 2 {
                Some((
                    segments[segments.len() - 2].as_str(syntax),
                    segments[segments.len() - 1].as_str(syntax),
                ))
            } else {
                None
            }
        }
        TypeParameterKind::Const { type_reference } if type_reference.is_valid() => {
            match syntax.type_references.type_reference(*type_reference) {
                TypeReferenceNode::Named(ident) => {
                    let (trait_name, member_name) = ident.as_str(syntax).rsplit_once("::")?;
                    find_trait_definition(syntax, trait_name).map(|_| (trait_name, member_name))
                }
                TypeReferenceNode::StaticSelection(static_arg) => {
                    let mut prev: Option<&str> = None;
                    let mut last: Option<&str> = None;
                    for member in static_arg.selected_members(syntax) {
                        prev = last;
                        last = Some(member.as_str(syntax));
                    }
                    let (Some(trait_name), Some(member_name)) = (prev, last) else {
                        return None;
                    };
                    find_trait_definition(syntax, trait_name).map(|_| (trait_name, member_name))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn find_trait_definition<'a>(
    syntax: &'a SyntaxTrees,
    trait_name: &str,
) -> Option<&'a syntax_trees::item::TraitDefinition> {
    syntax
        .roots
        .items
        .iter()
        .find_map(|&item_handle| match syntax.items.item(item_handle) {
            Item::Trait(trait_def)
                if names_match_allowing_module_prefix(
                    trait_def.name.as_str(syntax),
                    trait_name,
                ) =>
            {
                Some(trait_def)
            }
            _ => None,
        })
}

fn trait_inherits_or_equals(syntax: &SyntaxTrees, child_trait: &str, target_trait: &str) -> bool {
    trait_inherits_or_equals_bounded(syntax, child_trait, target_trait, 0)
}

fn trait_inherits_or_equals_bounded(
    syntax: &SyntaxTrees,
    child_trait: &str,
    target_trait: &str,
    depth: usize,
) -> bool {
    if names_match_allowing_module_prefix(child_trait, target_trait) {
        return true;
    }
    if depth >= 32 {
        return false;
    }
    let Some(trait_def) = find_trait_definition(syntax, child_trait) else {
        return false;
    };
    for &parent_ref in syntax
        .type_references
        .type_reference_handles(trait_def.parents)
    {
        if let Some(parent_name) = type_ref_base_name(syntax, parent_ref)
            && trait_inherits_or_equals_bounded(syntax, parent_name, target_trait, depth + 1)
        {
            return true;
        }
    }
    if let Some(refines_ref) = trait_def.refines
        && let Some(refined_name) = type_ref_base_name(syntax, refines_ref)
        && trait_inherits_or_equals_bounded(syntax, refined_name, target_trait, depth + 1)
    {
        return true;
    }
    false
}

/// Returns true when `refining_trait` is a transparent refinement (`trait A = B { ... }`)
/// of `base_trait`, so implementations of `base_trait` are eligible candidates for `refining_trait`
/// (with refinement effect/contract clauses checked in Stage 06).
fn trait_refines_base(syntax: &SyntaxTrees, refining_trait: &str, base_trait: &str) -> bool {
    let mut current_name = refining_trait;
    for _ in 0..32 {
        let Some(trait_def) = find_trait_definition(syntax, current_name) else {
            return false;
        };
        let Some(refines_ref) = trait_def.refines else {
            return false;
        };
        let Some(refined_name) = type_ref_base_name(syntax, refines_ref) else {
            return false;
        };
        if trait_inherits_or_equals(syntax, base_trait, refined_name) {
            return true;
        }
        current_name = refined_name;
    }
    false
}

fn trait_satisfies_requirement(
    syntax: &SyntaxTrees,
    implemented_trait: &str,
    required_trait: &str,
) -> bool {
    trait_inherits_or_equals(syntax, implemented_trait, required_trait)
        || trait_refines_base(syntax, required_trait, implemented_trait)
}

fn has_any_conformance_alias(syntax: &SyntaxTrees, alias_name: &str) -> bool {
    syntax
        .roots
        .items
        .iter()
        .any(|&item_handle| match syntax.items.item(item_handle) {
            Item::Conformance(conformance) => conformance.alias.as_ref().is_some_and(|alias| {
                names_match_allowing_module_prefix(alias.as_str(syntax), alias_name)
            }),
            _ => false,
        })
}

fn conformance_alias_satisfies_trait(
    syntax: &SyntaxTrees,
    alias_name: &str,
    required_trait: &str,
) -> bool {
    syntax
        .roots
        .items
        .iter()
        .any(|&item_handle| match syntax.items.item(item_handle) {
            Item::Conformance(conformance)
                if conformance.alias.as_ref().is_some_and(|alias| {
                    names_match_allowing_module_prefix(alias.as_str(syntax), alias_name)
                }) =>
            {
                trait_satisfies_requirement(
                    syntax,
                    conformance.trait_name.as_str(syntax),
                    required_trait,
                )
            }
            _ => false,
        })
}

fn required_traits_for_type_param<'a>(
    syntax: &'a SyntaxTrees,
    param: &TypeParameter,
    conformance_bounds: &'a [syntax_trees::item::GenericConformanceBound],
    out: &mut Vec<&'a str>,
) {
    out.clear();
    let param_name = param.name.as_str(syntax);
    for bound in conformance_bounds {
        if bound.binder.as_str(syntax) == param_name {
            out.push(bound.trait_name.as_str(syntax));
        }
    }
    if let TypeParameterKind::Const { type_reference } = param.kind
        && let Some(type_name) = type_ref_base_name(syntax, type_reference)
        && find_trait_definition(syntax, type_name).is_some()
        && !out.contains(&type_name)
    {
        out.push(type_name);
    }
}

fn validate_conformance_implementation_binders(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &mut PreparedSideTable,
) {
    let mut required_traits: Vec<&str> = Vec::new();
    for &item_handle in &syntax.roots.items {
        let Item::Conformance(conformance) = syntax.items.item(item_handle) else {
            continue;
        };
        let trait_args = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        if trait_args.is_empty() {
            continue;
        }
        let Some(trait_def) = find_trait_definition(syntax, conformance.trait_name.as_str(syntax))
        else {
            continue;
        };
        let trait_params = syntax.items.type_parameters(trait_def.type_parameters);
        let conformance_type_params = syntax.items.type_parameters(conformance.type_parameters);
        let conformance_symbol_id = resolved
            .item_symbol(dense_index, item_handle)
            .map(|symbol| symbol.raw())
            .unwrap_or(NONE_SENTINEL);

        for (param_index, trait_param) in trait_params.iter().enumerate() {
            required_traits_for_type_param(
                syntax,
                trait_param,
                &trait_def.conformance_bounds,
                &mut required_traits,
            );
            if required_traits.is_empty() {
                continue;
            }
            let Some(&arg_type_ref) = trait_args.get(param_index) else {
                continue;
            };
            let Some(arg_name) = type_ref_base_name(syntax, arg_type_ref) else {
                continue;
            };
            if conformance_type_params
                .iter()
                .any(|conformance_param| conformance_param.name.as_str(syntax) == arg_name)
            {
                continue;
            }
            if !has_any_conformance_alias(syntax, arg_name) {
                continue;
            }
            let satisfies_all = required_traits
                .iter()
                .all(|&req_trait| conformance_alias_satisfies_trait(syntax, arg_name, req_trait));
            if !satisfies_all {
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::ConformanceMismatch,
                    span_start: 0,
                    span_end: 0,
                    related_symbol_id: conformance_symbol_id,
                    specialization: None,
                });
            }
        }
    }
}

fn single_static_arg_name<'a>(
    syntax: &'a SyntaxTrees,
    static_arg: &'a StaticMachineArgument,
) -> Option<&'a str> {
    if static_arg.path.len() == 1 {
        return Some(static_arg.path[0].as_str(syntax));
    }
    if static_arg.path.is_empty() {
        return type_ref_base_name(syntax, static_arg.type_reference);
    }
    None
}

fn find_machine_by_name<'a>(
    syntax: &'a SyntaxTrees,
    enclosing_machine: &'a Machine,
    machine_name: &str,
) -> Option<&'a Machine> {
    for nested_handle in enclosing_machine.nested_machines.handles() {
        if let Item::Machine(nested_machine) = syntax.items.item(nested_handle)
            && nested_machine.name.as_str(syntax) == machine_name
        {
            return Some(nested_machine);
        }
    }
    syntax
        .roots
        .items
        .iter()
        .find_map(|&item_handle| match syntax.items.item(item_handle) {
            Item::Machine(machine) if machine.name.as_str(syntax) == machine_name => Some(machine),
            _ => None,
        })
}

fn machine_satisfies_nominal_requirement(
    syntax: &SyntaxTrees,
    candidate_machine: &Machine,
    required_trait: &str,
    required_member: &str,
) -> bool {
    syntax
        .items
        .satisfies_clauses(candidate_machine.satisfies)
        .iter()
        .any(|clause| {
            let trait_matches = trait_satisfies_requirement(
                syntax,
                clause.trait_name.as_str(syntax),
                required_trait,
            );
            let member_matches = match clause.requirement.as_ref() {
                Some(requirement_ident) => requirement_ident.as_str(syntax) == required_member,
                None => candidate_machine.name.as_str(syntax) == required_member,
            };
            trait_matches && member_matches
        })
}

fn caller_type_param_satisfies_trait(
    syntax: &SyntaxTrees,
    caller_type_params: &[TypeParameter],
    caller_machine: &Machine,
    param_name: &str,
    required_trait: &str,
) -> bool {
    let Some(caller_param) = caller_type_params
        .iter()
        .find(|param| param.name.as_str(syntax) == param_name)
    else {
        return false;
    };
    let mut bounds: Vec<&str> = Vec::new();
    required_traits_for_type_param(
        syntax,
        caller_param,
        &caller_machine.conformance_bounds,
        &mut bounds,
    );
    bounds
        .iter()
        .any(|&bound_trait| trait_satisfies_requirement(syntax, bound_trait, required_trait))
}

struct ResolvedTraits<'a> {
    syntax: &'a SyntaxTrees,
    dense_index: &'a DenseSyntaxIndex,
    resolved: &'a ResolvedSideTable,
    declarations: &'a DeclarationIndex,
}

impl ResolvedTraits<'_> {
    fn definition(&self, symbol: u32) -> Option<&syntax_trees::item::TraitDefinition> {
        let item = self.declarations.trait_by_symbol(symbol)?;
        let Item::Trait(definition) = self.syntax.items.item(item) else {
            return None;
        };
        Some(definition)
    }

    fn symbol(&self, reference: TypeReferenceHandle) -> Option<u32> {
        Some(
            self.resolved
                .type_symbol(self.dense_index, reference)?
                .raw(),
        )
    }

    fn bound(&self, parameter: &TypeParameter) -> Option<u32> {
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return None;
        };
        let symbol = self.symbol(type_reference)?;
        self.declarations.trait_by_symbol(symbol)?;
        Some(symbol)
    }

    // Follow declared parent and transparent refinement links by identity.
    // A second file may declare a distinct trait with the same name.
    fn satisfies(&self, supplied: u32, required: u32) -> bool {
        if supplied == required {
            return true;
        }
        let mut pending = vec![(supplied, required)];
        let mut cursor = 0;
        while let Some(&(implementation, requirement)) = pending.get(cursor) {
            cursor += 1;
            if implementation == requirement {
                return true;
            }
            if let Some(definition) = self.definition(implementation) {
                let parents = self
                    .syntax
                    .type_references
                    .type_reference_handles(definition.parents);
                for parent in parents.iter().copied().chain(definition.refines) {
                    if let Some(symbol) = self.symbol(parent)
                        && !pending.contains(&(symbol, requirement))
                    {
                        pending.push((symbol, requirement));
                    }
                }
            }
            if let Some(base) = self
                .definition(requirement)
                .and_then(|definition| definition.refines)
                && let Some(symbol) = self.symbol(base)
                && !pending.contains(&(implementation, symbol))
            {
                pending.push((implementation, symbol));
            }
        }
        false
    }
}

fn validate_call_static_binder_contracts(
    traits: ResolvedTraits<'_>,
    caller_machine: &Machine,
    caller_type_params: &[TypeParameter],
    callee_machine: &Machine,
    static_args: &[StaticMachineArgument],
) -> Option<PrepareRefusalKind> {
    if static_args.is_empty() {
        return None;
    }
    let syntax = traits.syntax;
    let callee_type_params = syntax.items.type_parameters(callee_machine.type_parameters);
    let mut required_traits: Vec<&str> = Vec::new();
    for (param_index, callee_param) in callee_type_params.iter().enumerate() {
        let Some(static_arg) = static_args.get(param_index) else {
            break;
        };
        if let Some((required_trait, required_member)) =
            nominal_requirement_for_type_param(syntax, callee_param)
        {
            if static_arg.path.len() >= 2 {
                let prefix = static_arg.path[static_arg.path.len() - 2].as_str(syntax);
                let member = static_arg.path[static_arg.path.len() - 1].as_str(syntax);
                let qualified_ok = member == required_member
                    && (names_match_allowing_module_prefix(prefix, required_trait)
                        || conformance_alias_satisfies_trait(syntax, prefix, required_trait)
                        || caller_type_param_satisfies_trait(
                            syntax,
                            caller_type_params,
                            caller_machine,
                            prefix,
                            required_trait,
                        ));
                if !qualified_ok {
                    let resolved_machine_ok = find_machine_by_name(syntax, caller_machine, member)
                        .is_some_and(|candidate| {
                            machine_satisfies_nominal_requirement(
                                syntax,
                                candidate,
                                required_trait,
                                required_member,
                            )
                        });
                    if !resolved_machine_ok && has_any_conformance_alias(syntax, prefix) {
                        return Some(PrepareRefusalKind::BinderContract);
                    }
                }
            } else if let Some(arg_name) = single_static_arg_name(syntax, static_arg) {
                if let Some(caller_param) = caller_type_params
                    .iter()
                    .find(|param| param.name.as_str(syntax) == arg_name)
                {
                    if let Some((caller_trait, caller_member)) =
                        nominal_requirement_for_type_param(syntax, caller_param)
                        && (caller_member != required_member
                            || !trait_satisfies_requirement(syntax, caller_trait, required_trait))
                    {
                        return Some(PrepareRefusalKind::BinderContract);
                    }
                } else if let Some(arg_machine) =
                    find_machine_by_name(syntax, caller_machine, arg_name)
                    && !machine_satisfies_nominal_requirement(
                        syntax,
                        arg_machine,
                        required_trait,
                        required_member,
                    )
                {
                    return Some(PrepareRefusalKind::BinderContract);
                }
            }
            continue;
        }

        if let [name] = static_arg.path.as_ref()
            && let Some(required) = traits.bound(callee_param)
            && let Some(implemented) = traits
                .resolved
                .static_conformance_argument(name.source_span())
                .map(|(_, implemented)| implemented.raw())
                .or_else(|| {
                    caller_type_params
                        .iter()
                        .find(|parameter| parameter.name.as_str(syntax) == name.as_str(syntax))
                        .and_then(|parameter| traits.bound(parameter))
                })
            && !traits.satisfies(implemented, required)
        {
            return Some(PrepareRefusalKind::ConformanceMismatch);
        }
        required_traits_for_type_param(
            syntax,
            callee_param,
            &callee_machine.conformance_bounds,
            &mut required_traits,
        );
        if !required_traits.is_empty()
            && let Some(arg_name) = single_static_arg_name(syntax, static_arg)
            && !caller_type_params
                .iter()
                .any(|param| param.name.as_str(syntax) == arg_name)
            && has_any_conformance_alias(syntax, arg_name)
            && !required_traits
                .iter()
                .all(|&req_trait| conformance_alias_satisfies_trait(syntax, arg_name, req_trait))
        {
            return Some(PrepareRefusalKind::ConformanceMismatch);
        }
    }
    if let Some(refusal) = validate_reflection_visitor_field_contracts(
        syntax,
        caller_machine,
        callee_machine,
        static_args,
    ) {
        return Some(refusal);
    }
    None
}

/// Registers `Visitor::<FieldType>` specializations for reflection field-visitation
/// primitives, including each applied sum payload type,
/// so Stage 05 can expand each call directly into typed visitor calls in declaration order.
#[allow(clippy::too_many_arguments)]
fn seed_reflection_visitor_specializations(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    callee_machine: &Machine,
    expression_slot: u32,
    subject_type: Option<u32>,
    explicit_static_args: &[StaticMachineArgument],
    prepared: &mut PreparedSideTable,
    worklist: &mut Vec<SpecId>,
) {
    let (include_erased, active_case) = match callee_machine.name.as_str(syntax) {
        "inspect_record_fields" => (true, false),
        "visit_runtime_fields" | "visit_runtime_fields_mut" => (false, false),
        "visit_active_fields" | "visit_active_fields_mut" => (false, true),
        _ => return,
    };
    let Some(subject_name) = explicit_static_args
        .first()
        .and_then(|arg| single_static_arg_name(syntax, arg))
    else {
        return;
    };
    let Some(subject_data) = syntax.roots.items.iter().find_map(|&item_handle| {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            return None;
        };
        (data.name.as_str(syntax) == subject_name).then_some(data)
    }) else {
        return;
    };
    let members = syntax.items.data_members(subject_data.members);
    if members
        .iter()
        .any(|member| matches!(member, DataMember::Variant(_)))
        != active_case
    {
        return;
    }
    let subject_arguments = subject_type
        .and_then(TypeId::new)
        .and_then(|subject| typed.type_pool.row(subject))
        .filter(|row| row.kind == TypeKind::GenericInstance)
        .map_or(&[][..], |row| {
            typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
        });
    let Some(visitor_template) = typed
        .visitors(expression_slot)
        .and_then(|binding| index.machine_by_symbol(binding.field_symbol))
    else {
        return;
    };
    if visitor_template.is_bodyless {
        return;
    }
    // Avoid closing impossible specializations. The full case proof is
    // checked against the applied record in Stage 05 before omitting an arm.
    let explicitly_empty = |field: &syntax_trees::item::DataField| {
        let Some(raw) = dense_index
            .type_reference_slot(field.type_reference)
            .and_then(|slot| typed.type_reference_type(slot))
        else {
            return false;
        };
        let Some(concrete) = TypeId::new(substitute_type_id(raw, typed, subject_arguments)) else {
            return false;
        };
        if concrete == TypeId::NEVER {
            return true;
        }
        let Some(row) = typed.type_pool.row(concrete) else {
            return false;
        };
        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) &&
            index.data_items_for_symbol(row.data_first).iter().any(|&(_, handle)| {
                let Item::Data(data) = syntax.items.item(handle) else {return false;};
                syntax.items.proof_facts(data.requires_facts).iter().any(|fact|
                    matches!(fact, ProofFact::Expression(expression) if matches!(syntax.expressions.expression(*expression), ExpressionNode::Boolean(false))))
            })
    };
    let fields = members.iter().flat_map(|member| match member {
        DataMember::Field(field) => std::slice::from_ref(field),
        DataMember::Variant(variant) => {
            let payload = syntax.items.data_payload_fields(variant.payload);
            if payload.iter().any(explicitly_empty) {
                &[][..]
            } else {
                payload
            }
        }
        _ => &[],
    });
    for field in fields {
        if !include_erased && field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(field_slot) = dense_index.type_reference_slot(field.type_reference) else {
            continue;
        };
        let Some(field_ty) = typed.type_reference_type(field_slot) else {
            continue;
        };
        let visitor_args: Vec<u32> = match visitor_template.generic_param_count {
            0 => Vec::new(),
            1 => vec![substitute_type_id(field_ty, typed, subject_arguments)],
            _ => continue,
        };
        let before_count = prepared.specialization_count();
        if let Some(visitor_spec_id) = prepared.register_specialization(
            visitor_template.symbol_id,
            visitor_template.declaration_index,
            visitor_template.is_nested,
            &visitor_args,
            0,
            0,
        ) && prepared.specialization_count() > before_count
        {
            worklist.push(visitor_spec_id);
        }
    }
}

/// Validates that a reflection field-visitation primitive's visitor callback accepts every
/// visited field type of the subject record (`inspect_record_fields` visits all fields
/// including erased; `visit_runtime_fields` / `visit_runtime_fields_mut` visit non-erased
/// fields). Fails closed with `PrepareRefusalKind::BinderContract` if any visited field
/// violates a type-equality `requires` clause on the visitor's first type parameter `Kind`.
fn validate_reflection_visitor_field_contracts(
    syntax: &SyntaxTrees,
    caller_machine: &Machine,
    callee_machine: &Machine,
    static_args: &[StaticMachineArgument],
) -> Option<PrepareRefusalKind> {
    let include_erased = match callee_machine.name.as_str(syntax) {
        "inspect_record_fields" => true,
        "visit_runtime_fields" | "visit_runtime_fields_mut" => false,
        _ => return None,
    };
    let subject_name = static_args
        .first()
        .and_then(|arg| single_static_arg_name(syntax, arg))?;
    let visitor_name = static_args
        .get(1)
        .and_then(|arg| arg.path.last().map(|ident| ident.as_str(syntax)))?;
    let subject_data = syntax.roots.items.iter().find_map(|&item_handle| {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            return None;
        };
        (data.name.as_str(syntax) == subject_name).then_some(data)
    })?;
    let visitor_machine = find_machine_by_name(syntax, caller_machine, visitor_name)?;
    let kind_name = syntax
        .items
        .type_parameters(visitor_machine.type_parameters)
        .first()?
        .name
        .as_str(syntax);
    let contracts = syntax.items.capability_contracts(visitor_machine.contracts);
    if contracts.is_empty() {
        return None;
    }

    for member in syntax.items.data_members(subject_data.members) {
        let DataMember::Field(field) = member else {
            continue;
        };
        if !include_erased && field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(field_type_name) = written_type_head_name(syntax, field.type_reference) else {
            continue;
        };
        for contract in contracts {
            if contract.kind != syntax_trees::item::CapabilityContractKind::Requires {
                continue;
            }
            for fact in syntax.items.proof_facts(contract.facts) {
                let ProofFact::Expression(expr) = fact else {
                    continue;
                };
                if eval_type_param_requires_expr(syntax, *expr, kind_name, field_type_name, 0)
                    == Some(false)
                {
                    return Some(PrepareRefusalKind::BinderContract);
                }
            }
        }
    }
    None
}

fn written_type_head_name(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
) -> Option<&str> {
    if !type_reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
        TypeReferenceNode::Generic { base_name, .. } => Some(base_name.as_str(syntax)),
        TypeReferenceNode::StaticSelection(selection)
        | TypeReferenceNode::ConstructorCarrier(selection) => {
            selection.path.last().map(|ident| ident.as_str(syntax))
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            written_type_head_name(syntax, *base_type)
        }
        _ => None,
    }
}

fn eval_type_param_requires_expr(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    param_name: &str,
    actual_type_name: &str,
    depth: usize,
) -> Option<bool> {
    if depth > 32 || !expression.is_valid() {
        return None;
    }
    match syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary) => match binary.operator {
            BinaryOperator::Or => {
                let left = eval_type_param_requires_expr(
                    syntax,
                    binary.left,
                    param_name,
                    actual_type_name,
                    depth + 1,
                );
                let right = eval_type_param_requires_expr(
                    syntax,
                    binary.right,
                    param_name,
                    actual_type_name,
                    depth + 1,
                );
                match (left, right) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            BinaryOperator::And => {
                let left = eval_type_param_requires_expr(
                    syntax,
                    binary.left,
                    param_name,
                    actual_type_name,
                    depth + 1,
                );
                let right = eval_type_param_requires_expr(
                    syntax,
                    binary.right,
                    param_name,
                    actual_type_name,
                    depth + 1,
                );
                match (left, right) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                }
            }
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                let lhs = simple_expr_name(syntax, binary.left)?;
                let rhs = simple_expr_name(syntax, binary.right)?;
                let eq = if lhs == param_name {
                    actual_type_name == rhs
                } else if rhs == param_name {
                    actual_type_name == lhs
                } else {
                    return None;
                };
                Some(if binary.operator == BinaryOperator::Equal {
                    eq
                } else {
                    !eq
                })
            }
            _ => None,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            eval_type_param_requires_expr(
                syntax,
                unary.operand,
                param_name,
                actual_type_name,
                depth + 1,
            )
            .map(|value| !value)
        }
        _ => None,
    }
}

fn simple_expr_name(syntax: &SyntaxTrees, expression: ExpressionHandle) -> Option<&str> {
    if !expression.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expression) else {
        return None;
    };
    syntax
        .expressions
        .identifier_path_members(*members)
        .last()
        .map(|ident| ident.as_str(syntax))
}

// =============================================================================
// Pass 2: Compile-time constant evaluation
// =============================================================================

/// Calls can supply elements of a previously unfinished aggregate. Reopen
/// only declarations still missing a value, preserving evaluated helpers,
/// folded subexpressions and the ordinary cycle and arithmetic checks.
pub fn complete_dependent_constants(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
) {
    let mut index = DeclarationIndex::default();
    for &item in &syntax.roots.items {
        if let Item::Const(constant) = syntax.items.item(item)
            && let Some(symbol) = resolved.item_symbol(dense_index, item)
        {
            index.consts.push(ConstDeclRecord {
                symbol_id: symbol.raw(),
                initializer: constant.value(),
            });
            if prepared.symbol_const_id(symbol.raw()).is_none() {
                prepared.set_const_eval_state(symbol.raw(), ConstEvalState::Unvisited);
            }
        }
    }
    index.consts.sort_unstable_by_key(|record| record.symbol_id);
    evaluate_all_constants(syntax, dense_index, resolved, typed, &index, prepared);
}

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

/// Only a closed chain of nullary, unconditional returns can be folded here.
/// Keep each callee in the normal worklist for body and provider checking.
fn extent_result(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    index: &DeclarationIndex,
    providers: &[ExplicitProviderBinding],
    mut expression: ExpressionHandle,
) -> Option<ExpressionHandle> {
    let mut stack = Vec::new();
    loop {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            return Some(expression);
        };
        if !call.arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || !call.target_is_static
            || !call.callee.is_valid()
            || !call.evidence_arguments.is_empty()
            || !call.lifetime_arguments.is_empty()
            || stack.contains(&expression)
        {
            return None;
        }
        stack.push(expression);
        let ExpressionNode::Name {
            members,
            application: None,
        } = syntax.expressions.expression(call.callee)
        else {
            return None;
        };
        let machine = match syntax.expressions.identifier_path_members(*members) {
            [_] => {
                let symbol = resolved
                    .expression_symbol(dense, call.callee)
                    .or_else(|| resolved.expression_symbol(dense, expression))?;
                index.machine_syntax(syntax, index.machine_by_symbol(symbol.raw())?)?
            }
            [owner, method] => {
                let mut traits = syntax
                    .root_item_handles()
                    .iter()
                    .copied()
                    .filter_map(|handle| {
                        let Item::Trait(definition) = syntax.items.item(handle) else {
                            return None;
                        };
                        (definition.is_boundary
                            && definition.name.as_str(syntax) == owner.as_str(syntax))
                        .then_some((handle, definition))
                    });
                let (handle, definition) = traits.next()?;
                if traits.next().is_some() || !definition.type_parameters.is_empty() {
                    return None;
                }
                let requirement = resolved.item_symbol(dense, handle)?.raw();
                let mut selected = providers
                    .iter()
                    .filter(|row| row.requirement_symbol_id == requirement);
                let provider = selected.next()?.provider_symbol_id;
                if selected.any(|row| row.provider_symbol_id != provider) {
                    return None;
                }
                let implementation =
                    syntax.root_item_handles().iter().copied().find(|&handle| {
                        resolved
                            .item_symbol(dense, handle)
                            .is_some_and(|symbol| symbol.raw() == provider)
                    })?;
                let Item::Conformance(conformance) = syntax.items.item(implementation) else {
                    return None;
                };
                if conformance.trait_name.as_str(syntax) != owner.as_str(syntax)
                    || !conformance.type_parameters.is_empty()
                {
                    return None;
                }
                let mut methods = syntax
                    .items
                    .conformance_members(conformance.members)
                    .iter()
                    .filter_map(|member| {
                        let ConformanceMember::Machine(machine) = member else {
                            return None;
                        };
                        (machine.name.as_str(syntax) == method.as_str(syntax)).then_some(machine)
                    });
                let selected = methods.next()?;
                if methods.next().is_some() {
                    return None;
                }
                selected
            }
            _ => return None,
        };
        let [entry] = syntax.items.state_handles(machine.states) else {
            return None;
        };
        let state = syntax.items.state(*entry);
        if machine.bodyless
            || machine.boundary
            || machine.blocks
            || machine.suspends
            || !machine.invokes.is_empty()
            || !machine.service_reaches.is_empty()
            || !machine.contracts.is_empty()
            || !state.contracts.is_empty()
            || !machine.type_parameters.is_empty()
            || !state.parameters.is_empty()
            || !state.return_type.is_valid()
            || !matches!(syntax.type_references.type_reference(state.return_type), TypeReferenceNode::Named(name) if name.as_str(syntax) == "u64")
        {
            return None;
        }
        let [statement] = syntax.items.statements(state.statements) else {
            return None;
        };
        expression = match syntax.statements.statement(*statement) {
            StatementNode::Expression(value) => *value,
            StatementNode::Transition(transition)
                if matches!(transition.guard, TransitionGuardNode::Always)
                    && transition.patterns.is_empty()
                    && !transition.continuation.is_valid() =>
            {
                match syntax.statements.transition_target(transition.target) {
                    syntax_trees::statement::TransitionTargetNode::Value(value) => *value,
                    _ => return None,
                }
            }
            _ => return None,
        };
    }
}

fn prepare_called_extents(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    providers: &[ExplicitProviderBinding],
    prepared: &mut PreparedSideTable,
) {
    let mut settled = false;
    for &expression in &index.fixed_array_extent_calls {
        if let Some(slot) = dense.expression_slot(expression)
            && let Some(result) =
                extent_result(syntax, dense, resolved, index, providers, expression)
            && let Some(value) = evaluate_const_expression(
                syntax, dense, resolved, typed, index, prepared, result, false, 0,
            )
            && matches!(
                prepared.const_value(value),
                Some(PreparedConstValue::Uint(_))
            )
        {
            prepared.record_expression_const(slot, value);
            settled = true;
        }
    }

    if !settled {
        return;
    }
    // Byte-aligned fields require no target-dependent padding.
    // Resolve observations in contracts and bodies from the same prepared length.
    for (handle, node) in syntax.expressions.iter_expressions() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        let Some(slot) = dense.expression_slot(handle) else {
            continue;
        };
        if let Some(bytes) =
            byte_aligned_record_size(syntax, dense, resolved, typed, prepared, call)
        {
            let value = prepared.push_const_value(PreparedConstValue::Uint(bytes));
            prepared.record_expression_const(slot, value);
        }
    }
}

fn byte_aligned_record_size(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &PreparedSideTable,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<u64> {
    if call.receiver.is_valid() || !call.arguments.is_empty() || !call.callee.is_valid() {
        return None;
    }
    let ExpressionNode::Name {
        members,
        application,
    } = syntax.expressions.expression(call.callee)
    else {
        return None;
    };
    let [name] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    if name.as_str(syntax) != "size_of" {
        return None;
    }
    let args = if call.machine_arguments.is_empty() {
        &application.as_ref()?.arguments
    } else {
        &call.machine_arguments
    };
    let [argument] = args.as_ref() else {
        return None;
    };
    let symbol = if argument.type_reference.is_valid() {
        resolved.type_symbol(dense, argument.type_reference)
    } else {
        None
    };
    let mut candidates = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Data(data) = syntax.items.item(handle) else {
                return None;
            };
            if let Some(symbol) = symbol {
                (resolved.item_symbol(dense, handle) == Some(symbol)).then_some(data)
            } else {
                let [ident] = argument.path.as_ref() else {
                    return None;
                };
                (data.name.as_str(syntax) == ident.as_str(syntax)).then_some(data)
            }
        });
    let data = candidates.next()?;
    if candidates.next().is_some() || !data.type_parameters.is_empty() || data.quotient.is_some() {
        return None;
    }
    let mut bytes = 0u64;
    let mut observed_extent = false;
    for member in syntax.items.data_members(data.members) {
        let DataMember::Field(field) = member else {
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let field_type =
            typed.type_reference_type(dense.type_reference_slot(field.type_reference)?)?;
        let row = typed.type_pool.row(field_type)?;
        // Only byte-aligned fields have target-independent aggregate size
        // without needing a target layout plan.
        let (element, count) = if row.kind == TypeKind::Array {
            let count = match typed.type_pool.array_extent(field_type) {
                FixedArrayExtent::Expression {
                    expression_slot, ..
                } => {
                    let PreparedConstValue::Uint(count) =
                        prepared.expression_const_value(expression_slot)?
                    else {
                        return None;
                    };
                    observed_extent = true;
                    count
                }
                FixedArrayExtent::Literal(count) => count,
                _ => return None,
            };
            (TypeId::new(row.data_first)?, count)
        } else {
            (field_type, 1)
        };
        if primitive_layout_query(element, typed, DataLayoutQueryKind::Size) != Some(1) {
            return None;
        }
        bytes = bytes.checked_add(count)?;
    }
    observed_extent.then_some(bytes)
}

#[inline]
fn is_marked_non_const(bits: &[u64], slot: u32) -> bool {
    let word = (slot as usize) >> 6;
    bits.get(word)
        .is_some_and(|mask| (*mask & (1u64 << (slot & 63))) != 0)
}

#[inline]
fn mark_non_const(bits: &mut [u64], slot: u32) {
    let word = (slot as usize) >> 6;
    if let Some(mask) = bits.get_mut(word) {
        *mask |= 1u64 << (slot & 63);
    }
}

#[inline]
fn expression_span_bounds(syntax: &SyntaxTrees, expression: ExpressionHandle) -> (u64, u64) {
    let source_span = syntax.expressions.source_span(expression);
    (source_span.span.start as u64, source_span.span.end as u64)
}

#[inline]
fn resolved_expression_symbol_by_slot(resolved: &ResolvedSideTable, slot: u32) -> Option<u32> {
    resolved
        .expr_syms
        .as_slice()
        .get(slot as usize)
        .copied()
        .filter(|&raw| raw != NONE_SENTINEL)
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
    evaluate_const_expression_in_env_tracked(
        syntax,
        dense_index,
        resolved,
        typed,
        index,
        prepared,
        expression,
        require_const,
        owner_symbol_id,
        &[],
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn evaluate_const_expression_in_env(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    require_const: bool,
    owner_symbol_id: u32,
    spec_const_env: &[(&str, ConstValueId)],
) -> Option<ConstValueId> {
    evaluate_const_expression_in_env_tracked(
        syntax,
        dense_index,
        resolved,
        typed,
        index,
        prepared,
        expression,
        require_const,
        owner_symbol_id,
        spec_const_env,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn evaluate_const_expression_in_env_tracked(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    require_const: bool,
    owner_symbol_id: u32,
    spec_const_env: &[(&str, ConstValueId)],
    mut non_const_exprs: Option<&mut [u64]>,
) -> Option<ConstValueId> {
    if !expression.is_valid() {
        return None;
    }
    let expression_slot = dense_index.expression_slot(expression)?;
    let track_non_const = spec_const_env.is_empty() && !require_const;
    if track_non_const
        && let Some(bits) = non_const_exprs.as_deref()
        && is_marked_non_const(bits, expression_slot)
    {
        return None;
    }
    if spec_const_env.is_empty()
        && let Some(existing) = prepared.expression_const_id(expression_slot)
    {
        return Some(existing);
    }

    let result = evaluate_const_expression_inner(
        syntax,
        dense_index,
        resolved,
        typed,
        index,
        prepared,
        expression,
        expression_slot,
        require_const,
        owner_symbol_id,
        spec_const_env,
        non_const_exprs.as_deref_mut(),
    );
    if result.is_none()
        && track_non_const
        && let Some(bits) = non_const_exprs
    {
        mark_non_const(bits, expression_slot);
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn evaluate_const_expression_inner(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    expression_slot: u32,
    require_const: bool,
    owner_symbol_id: u32,
    spec_const_env: &[(&str, ConstValueId)],
    mut non_const_exprs: Option<&mut [u64]>,
) -> Option<ConstValueId> {
    let folded_value: Option<PreparedConstValue> = match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => Some(PreparedConstValue::Bool(*value)),
        ExpressionNode::Integer(literal) => {
            let expr_type = typed.expression_type(expression_slot);
            let is_signed = expr_type.is_some_and(|type_id| {
                unwrap_carrier_type_row(type_id, typed)
                    .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 1)
            });
            let bit_width = expr_type.and_then(|type_id| integer_carrier_bit_width(type_id, typed));
            if is_signed || literal.is_negative() {
                if let Some(signed_value) = literal.value_i64() {
                    Some(PreparedConstValue::Int(signed_value))
                } else if let Some(encoded) = encode_wide_integer_literal(literal, true, bit_width)
                {
                    let value_id =
                        prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
                    if spec_const_env.is_empty() {
                        prepared.record_expression_const(expression_slot, value_id);
                    }
                    prepared.metrics.const_folded_count =
                        prepared.metrics.const_folded_count.saturating_add(1);
                    return Some(value_id);
                } else {
                    if require_const {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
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
            } else if let Some(encoded) = encode_wide_integer_literal(literal, false, bit_width) {
                let value_id =
                    prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, value_id);
                }
                prepared.metrics.const_folded_count =
                    prepared.metrics.const_folded_count.saturating_add(1);
                return Some(value_id);
            } else {
                if require_const {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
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
            let raw_text = spelling.as_str(syntax);
            let is_f32 = raw_text.ends_with("f32")
                || (!raw_text.ends_with("f64")
                    && typed
                        .expression_type(expression_slot)
                        .is_some_and(|type_id| {
                            typed.type_pool.row(type_id).is_some_and(|row| {
                                row.kind == TypeKind::Float && row.data_first == 32
                            })
                        }));
            let cleaned = raw_text
                .trim_end_matches("f32")
                .trim_end_matches("f64")
                .replace('_', "");
            let bits = if is_f32 {
                cleaned
                    .parse::<f32>()
                    .ok()
                    .map(|value| f64::from(value).to_bits())
            } else {
                cleaned.parse::<f64>().ok().map(f64::to_bits)
            };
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
        ExpressionNode::String(source_bytes) => {
            let raw_bytes: &[u8] = source_bytes.as_ref();
            let encoded = match core::str::from_utf8(raw_bytes) {
                Ok(text) => format!("string:{text}"),
                Err(_) => {
                    let mut hex = String::with_capacity("bytes:".len() + raw_bytes.len() * 2);
                    hex.push_str("bytes:");
                    for byte in raw_bytes {
                        use core::fmt::Write;
                        let _ = write!(&mut hex, "{byte:02x}");
                    }
                    hex
                }
            };
            let value_id = prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
            prepared.record_expression_const(expression_slot, value_id);
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::ZeroValue(type_ref) => {
            let target_type = dense_index
                .type_reference_slot(*type_ref)
                .and_then(|slot| typed.type_reference_type(slot))
                .or_else(|| typed.expression_type(expression_slot));
            target_type.and_then(|type_id| zero_value_const(type_id, typed))
        }
        ExpressionNode::Block(block) => {
            if block.statements.is_empty() && block.tail.is_valid() {
                let tail_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    block.tail,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs,
                )?;
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, tail_id);
                }
                return Some(tail_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::ArrayLiteral(elements) => {
            let element_handles = syntax.expressions.expression_handles(*elements);
            let mut evaluated_elements = Vec::with_capacity(element_handles.len());
            for &element_expr in element_handles {
                let element_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    element_expr,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs.as_deref_mut(),
                )?;
                evaluated_elements.push(element_id);
            }
            let mut encoded = String::from("array:[");
            for (element_index, element_id) in evaluated_elements.into_iter().enumerate() {
                if element_index > 0 {
                    encoded.push(',');
                }
                append_prepared_const_encoding(prepared, element_id, &mut encoded);
            }
            encoded.push(']');
            let value_id = prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
            if spec_const_env.is_empty() {
                prepared.record_expression_const(expression_slot, value_id);
            }
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::StructLiteral(literal) => {
            let fields = syntax.expressions.struct_fields(literal.fields);
            let mut evaluated_fields = Vec::with_capacity(fields.len());
            for field in fields {
                let field_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    field.value,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs.as_deref_mut(),
                )?;
                evaluated_fields.push((field.name.as_str(syntax), field_id));
            }
            let mut encoded = String::from("record:");
            encoded.push_str(literal.constructor_name.as_str(syntax));
            encoded.push('{');
            for (field_index, (field_name, field_id)) in evaluated_fields.into_iter().enumerate() {
                if field_index > 0 {
                    encoded.push(',');
                }
                encoded.push_str(field_name);
                encoded.push('=');
                append_prepared_const_encoding(prepared, field_id, &mut encoded);
            }
            encoded.push('}');
            let value_id = prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
            if spec_const_env.is_empty() {
                prepared.record_expression_const(expression_slot, value_id);
            }
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::Indexed(indexed) => {
            let index_id = evaluate_const_expression_in_env_tracked(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                indexed.index,
                require_const,
                owner_symbol_id,
                spec_const_env,
                non_const_exprs.as_deref_mut(),
            )?;
            let index_val = match prepared.const_value(index_id)? {
                PreparedConstValue::Uint(value) => usize::try_from(value).ok(),
                PreparedConstValue::Int(value) => usize::try_from(value).ok(),
                _ => None,
            };
            let Some(element_index) = index_val else {
                if require_const {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                }
                return None;
            };
            let resolved_collection = if indexed.collection.is_valid() {
                match syntax.expressions.expression(indexed.collection) {
                    ExpressionNode::ArrayLiteral(elements) => Some(*elements),
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, indexed.collection)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::ArrayLiteral(elements) => Some(*elements),
                                _ => None,
                            }
                        }),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(elements) = resolved_collection {
                let handles = syntax.expressions.expression_handles(elements);
                let Some(&element_expr) = handles.get(element_index) else {
                    if require_const {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        record_const_refusal_if_required(
                            require_const,
                            PrepareRefusalKind::ConstOverflow,
                            span_start,
                            span_end,
                            owner_symbol_id,
                            prepared,
                        );
                    }
                    return None;
                };
                let element_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    element_expr,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs,
                )?;
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, element_id);
                }
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(element_id);
            }
            if !spec_const_env.is_empty()
                && indexed.collection.is_valid()
                && let Some(collection_id) = evaluate_const_expression_in_env(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    indexed.collection,
                    false,
                    owner_symbol_id,
                    spec_const_env,
                )
                && let Some(element_value) =
                    prepared.const_array_element(collection_id, element_index)
            {
                let element_id = prepared.push_const_value(element_value);
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(element_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::Member(member) => {
            let resolved_struct = if member.receiver.is_valid() {
                match syntax.expressions.expression(member.receiver) {
                    ExpressionNode::StructLiteral(literal) => Some(literal.fields),
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, member.receiver)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::StructLiteral(literal) => Some(literal.fields),
                                _ => None,
                            }
                        }),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(literal_fields) = resolved_struct {
                let fields = syntax.expressions.struct_fields(literal_fields);
                let target_field = if let Some(position) = member.position {
                    fields.get(position as usize)
                } else {
                    let target_name = member.member.as_str(syntax);
                    fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == target_name)
                };
                if let Some(field) = target_field {
                    let field_id = evaluate_const_expression_in_env_tracked(
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        index,
                        prepared,
                        field.value,
                        require_const,
                        owner_symbol_id,
                        spec_const_env,
                        non_const_exprs,
                    )?;
                    if spec_const_env.is_empty() {
                        prepared.record_expression_const(expression_slot, field_id);
                    }
                    prepared.metrics.projection_folded_count =
                        prepared.metrics.projection_folded_count.saturating_add(1);
                    return Some(field_id);
                }
            }
            if !spec_const_env.is_empty()
                && member.receiver.is_valid()
                && let Some(receiver_id) = evaluate_const_expression_in_env(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    member.receiver,
                    false,
                    owner_symbol_id,
                    spec_const_env,
                )
                && let Some(field_value) =
                    prepared.const_record_field(receiver_id, member.member.as_str(syntax))
            {
                let field_id = prepared.push_const_value(field_value);
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(field_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::Name { members, .. } => {
            if !spec_const_env.is_empty() {
                let path_members = syntax.expressions.identifier_path_members(*members);
                if path_members.len() == 1 {
                    let ident_name = path_members[0].as_str(syntax);
                    if let Some(&(_, bound_const_id)) = spec_const_env
                        .iter()
                        .find(|&&(param_name, _)| param_name == ident_name)
                    {
                        return Some(bound_const_id);
                    }
                }
            }
            let target_symbol = resolved_expression_symbol_by_slot(resolved, expression_slot)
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
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, value_id);
                }
                return Some(value_id);
            } else {
                Some(PreparedConstValue::NullaryCase {
                    symbol_id: target_symbol,
                })
            }
        }
        ExpressionNode::Unary(unary) => {
            let operand_id = evaluate_const_expression_in_env_tracked(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                unary.operand,
                require_const,
                owner_symbol_id,
                spec_const_env,
                non_const_exprs,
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
            if !require_const
                && binary.policy == ArithmeticDomain::Exact
                && let Some((numerator, 1)) = evaluate_exact_rational_const(syntax, expression)
            {
                if let Ok(unsigned_value) = u64::try_from(numerator) {
                    Some(PreparedConstValue::Uint(unsigned_value))
                } else if let Ok(signed_value) = i64::try_from(numerator) {
                    Some(PreparedConstValue::Int(signed_value))
                } else {
                    None
                }
            } else {
                let left_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    binary.left,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs.as_deref_mut(),
                )?;
                let right_id = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    binary.right,
                    require_const,
                    owner_symbol_id,
                    spec_const_env,
                    non_const_exprs,
                )?;
                let left_value = prepared.const_value(left_id)?;
                let right_value = prepared.const_value(right_id)?;
                if is_deferred_layout_query_const(prepared, left_value)
                    || is_deferred_layout_query_const(prepared, right_value)
                {
                    let mut encoded = String::from("layout_query:bin(");
                    append_prepared_const_encoding(prepared, left_id, &mut encoded);
                    encoded.push(',');
                    append_prepared_const_encoding(prepared, right_id, &mut encoded);
                    encoded.push(')');
                    let value_id =
                        prepared.push_evaluated_constant(EvaluatedConstant::Encoded(encoded));
                    prepared.record_expression_const(expression_slot, value_id);
                    prepared.metrics.const_folded_count =
                        prepared.metrics.const_folded_count.saturating_add(1);
                    return Some(value_id);
                }
                let result_bit_width = typed
                    .expression_type(expression_slot)
                    .and_then(|type_id| integer_carrier_bit_width(type_id, typed));
                let untyped_division = binary.operator == BinaryOperator::Divide
                    && is_untyped_numeric_const_expr(syntax, binary.left)
                    && is_untyped_numeric_const_expr(syntax, binary.right);
                let (span_start, span_end) = if require_const {
                    expression_span_bounds(syntax, expression)
                } else {
                    (0, 0)
                };
                evaluate_binary_const(
                    binary.operator,
                    binary.policy,
                    binary.negation,
                    result_bit_width,
                    untyped_division,
                    left_value,
                    right_value,
                    span_start,
                    span_end,
                    owner_symbol_id,
                    require_const,
                    prepared,
                )
            }
        }
        ExpressionNode::Cast(cast) => {
            let inner_id = evaluate_const_expression_in_env_tracked(
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                cast.value,
                require_const,
                owner_symbol_id,
                spec_const_env,
                non_const_exprs,
            )?;
            let inner_value = prepared.const_value(inner_id)?;
            if is_deferred_layout_query_const(prepared, inner_value) {
                prepared.record_expression_const(expression_slot, inner_id);
                return Some(inner_id);
            }
            let target_type = dense_index
                .type_reference_slot(cast.target_type)
                .and_then(|slot| typed.type_reference_type(slot));
            let (span_start, span_end) = if require_const {
                expression_span_bounds(syntax, expression)
            } else {
                (0, 0)
            };
            evaluate_cast_const(
                inner_value,
                target_type,
                typed,
                span_start,
                span_end,
                owner_symbol_id,
                require_const,
                prepared,
            )
        }
        ExpressionNode::Call(call) => {
            if let Some(CallRouteKind::DataLayout(query)) = resolved
                .call_route_for_expression(dense_index, expression)
                .map(|route| route.kind)
                && call.arguments.is_empty()
            {
                let Some(operand) = layout_type_operand(syntax, call) else {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::StaticArityMismatch,
                        span_start,
                        span_end,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                    return None;
                };
                return Some(evaluate_const_layout_query_call(
                    syntax,
                    dense_index,
                    typed,
                    prepared,
                    expression_slot,
                    query,
                    operand,
                ));
            }
            if !require_const {
                return None;
            }
            // Pure compile-time machine calls in top-level `const` initializers
            // (e.g. `const PLUGIN_ENTRY: LayoutStorage<...> = make_plugin_entry()`) are
            // evaluated by the compile-time Psi evaluator rather than Stage 04 scalar folding;
            // unresolved, boundary, or effectful calls remain strictly refused fail-closed.
            let callee_sym = typed
                .call_target_for_expression(expression_slot)
                .or_else(|| resolved_expression_symbol_by_slot(resolved, expression_slot))
                .or_else(|| {
                    call.callee
                        .is_valid()
                        .then(|| resolved.expression_symbol(dense_index, call.callee))
                        .flatten()
                        .map(|sym| sym.raw())
                });
            let is_pure_declared_machine = callee_sym
                .and_then(|sym| index.machine_by_symbol(sym))
                .is_some_and(|record| {
                    !record.is_bodyless
                        && match record.body_source {
                            MachineBodySource::RootItem(handle) => {
                                matches!(
                                    syntax.items.item(handle),
                                    Item::Machine(machine)
                                        if machine.service_reaches.is_empty()
                                            && machine.invokes.is_empty()
                                )
                            }
                            MachineBodySource::ConformanceMember { .. }
                            | MachineBodySource::TraitDefault { .. } => false,
                        }
                });
            if is_pure_declared_machine {
                return None;
            }
            let (span_start, span_end) = expression_span_bounds(syntax, expression);
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::NonConstExpression,
                span_start,
                span_end,
                related_symbol_id: owner_symbol_id,
                specialization: None,
            });
            None
        }
        _ => {
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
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
    if spec_const_env.is_empty() {
        prepared.record_expression_const(expression_slot, value_id);
    }
    prepared.metrics.const_folded_count = prepared.metrics.const_folded_count.saturating_add(1);
    Some(value_id)
}

fn is_deferred_layout_query_const(prepared: &PreparedSideTable, value: PreparedConstValue) -> bool {
    let PreparedConstValue::EvaluatedRef { index } = value else {
        return false;
    };
    matches!(
        prepared.evaluated_constants.get(index as usize),
        Some(EvaluatedConstant::Encoded(text)) if text.starts_with("layout_query:")
    )
}

fn integer_layout_query(width: u64, query: DataLayoutQueryKind) -> Option<u64> {
    let geometry = layout_planning::standalone_integer_geometry(u16::try_from(width).ok()?)?;
    Some(match query {
        DataLayoutQueryKind::Size => geometry.byte_size,
        DataLayoutQueryKind::Alignment => geometry.byte_alignment,
    })
}

fn primitive_layout_query(
    type_id: TypeId,
    typed: &TypedSideTable,
    query: DataLayoutQueryKind,
) -> Option<u64> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    match row.kind {
        TypeKind::Unit => Some(u64::from(query == DataLayoutQueryKind::Alignment)),
        TypeKind::Bool => Some(1),
        TypeKind::Int => integer_layout_query(row.data_second.into(), query),
        TypeKind::Float => match row.data_first {
            32 => Some(4),
            64 => Some(8),
            _ => None,
        },
        _ => None,
    }
}

fn layout_type_operand<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a syntax_trees::expression::TableCallExpression,
) -> Option<&'a StaticMachineArgument> {
    if call.receiver.is_valid()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return None;
    }
    let args = if call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        if application.member.is_valid()
            || !application.lifetime_arguments.is_empty()
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        &application.arguments
    } else {
        &call.machine_arguments
    };
    let [operand] = args.as_ref() else {
        return None;
    };
    (operand.const_literal.is_none() && operand.evidence_projection.is_none()).then_some(operand)
}

fn evaluate_const_layout_query_call(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    expression_slot: u32,
    query: DataLayoutQueryKind,
    static_arg: &StaticMachineArgument,
) -> ConstValueId {
    let primitive_bytes = if static_arg.type_reference.is_valid() {
        dense_index
            .type_reference_slot(static_arg.type_reference)
            .and_then(|slot| typed.type_reference_type(slot))
            .and_then(|type_id| primitive_layout_query(type_id, typed, query))
    } else if let [ident] = static_arg.path.as_ref()
        && static_arg.application.is_none()
    {
        // A bare builtin name can reach preparation without a type-reference slot.
        // Keep qualified and applied names for the selected layout policy.
        match ident.as_str(syntax) {
            "unit" | "Unit" => primitive_layout_query(TypeId::UNIT, typed, query),
            "bool" => Some(1),
            "f32" | "char" => Some(4),
            "f64" | "address" | "usize" | "isize" => Some(8),
            name => FixedInteger::from_decimal_spelling(name)
                .and_then(|integer| integer_layout_query(integer.width(), query)),
        }
    } else {
        None
    };

    let value_id = if let Some(bytes) = primitive_bytes {
        prepared.push_const_value(PreparedConstValue::Uint(bytes))
    } else {
        prepared.push_evaluated_constant(EvaluatedConstant::Encoded(format!(
            "layout_query:{}",
            query.target_name()
        )))
    };
    prepared.record_expression_const(expression_slot, value_id);
    prepared.metrics.const_folded_count = prepared.metrics.const_folded_count.saturating_add(1);
    value_id
}

fn append_prepared_const_encoding(
    prepared: &PreparedSideTable,
    value_id: ConstValueId,
    out: &mut String,
) {
    use core::fmt::Write;
    let Some(value) = prepared.const_value(value_id) else {
        out.push_str("none");
        return;
    };
    match value {
        PreparedConstValue::Uint(unsigned_value) => {
            let _ = write!(out, "u:{unsigned_value}");
        }
        PreparedConstValue::Int(signed_value) => {
            let _ = write!(out, "i:{signed_value}");
        }
        PreparedConstValue::Bool(flag) => {
            let _ = write!(out, "b:{flag}");
        }
        PreparedConstValue::FloatBits(bits) => {
            let _ = write!(out, "f:{bits:016x}");
        }
        PreparedConstValue::NullaryCase { symbol_id } => {
            let _ = write!(out, "c:{symbol_id}");
        }
        PreparedConstValue::EvaluatedRef { index } => {
            if let Some(evaluated) = prepared.evaluated_constants.get(index as usize) {
                match evaluated {
                    EvaluatedConstant::Encoded(encoded) => out.push_str(encoded),
                    EvaluatedConstant::UndeterminedNaN(_) => out.push_str("nan"),
                }
            } else {
                let _ = write!(out, "ref:{index}");
            }
        }
    }
}

#[inline]
fn is_builtin_atomic_type_name(name: &str) -> bool {
    matches!(
        name,
        "Atomic"
            | "AtomicBool"
            | "AtomicU8"
            | "AtomicU16"
            | "AtomicU32"
            | "AtomicU64"
            | "AtomicI8"
            | "AtomicI16"
            | "AtomicI32"
            | "AtomicI64"
    )
}

#[inline]
fn is_builtin_atomic_method(name: &str) -> bool {
    matches!(
        name,
        "store"
            | "load"
            | "swap"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_or"
            | "fetch_xor"
            | "fetch_min"
            | "fetch_max"
            | "compare_exchange"
            | "compare_exchange_weak"
            | "compare_exchange_once"
            | "try_exchange_once"
    )
}

fn gcd_i128(mut left: i128, mut right: i128) -> i128 {
    left = left.abs();
    right = right.abs();
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    if left == 0 { 1 } else { left }
}

fn reduce_rational(numerator: i128, denominator: i128) -> Option<(i128, i128)> {
    if denominator == 0 {
        return None;
    }
    let (num, den) = if denominator < 0 {
        (numerator.checked_neg()?, denominator.checked_neg()?)
    } else {
        (numerator, denominator)
    };
    let divisor = gcd_i128(num, den);
    Some((num / divisor, den / divisor))
}

fn evaluate_exact_rational_const(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
) -> Option<(i128, i128)> {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Integer(literal) => {
            if literal.landing().is_some() {
                return None;
            }
            let value = i128::from(literal.value_u64()?);
            Some((value, 1))
        }
        ExpressionNode::Block(block) if block.statements.is_empty() && block.tail.is_valid() => {
            evaluate_exact_rational_const(syntax, block.tail)
        }
        ExpressionNode::Binary(binary) if binary.policy == ArithmeticDomain::Exact => {
            let (l_num, l_den) = evaluate_exact_rational_const(syntax, binary.left)?;
            let (r_num, r_den) = evaluate_exact_rational_const(syntax, binary.right)?;
            match binary.operator {
                BinaryOperator::Add => {
                    let num = l_num
                        .checked_mul(r_den)?
                        .checked_add(r_num.checked_mul(l_den)?)?;
                    let den = l_den.checked_mul(r_den)?;
                    reduce_rational(num, den)
                }
                BinaryOperator::Subtract => {
                    let num = l_num
                        .checked_mul(r_den)?
                        .checked_sub(r_num.checked_mul(l_den)?)?;
                    let den = l_den.checked_mul(r_den)?;
                    reduce_rational(num, den)
                }
                BinaryOperator::Multiply => {
                    let num = l_num.checked_mul(r_num)?;
                    let den = l_den.checked_mul(r_den)?;
                    reduce_rational(num, den)
                }
                BinaryOperator::Divide => {
                    if r_num == 0 {
                        return None;
                    }
                    let num = l_num.checked_mul(r_den)?;
                    let den = l_den.checked_mul(r_num)?;
                    reduce_rational(num, den)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_callable_type(type_id: u32, typed: &TypedSideTable) -> bool {
    unwrap_reference_carrier(type_id, typed)
        .and_then(|carrier| typed.type_pool.row(carrier))
        .is_some_and(|row| row.kind == TypeKind::Machine)
}

fn data_symbol_has_callable_field(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    data_symbol_id: u32,
    field_name: &str,
) -> bool {
    for &(_, item_handle) in index.data_items_for_symbol(data_symbol_id) {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            continue;
        };
        for member in syntax.items.data_members(data.members) {
            if let DataMember::Field(field) = member
                && field.name.as_str(syntax) == field_name
                && let Some(type_ref_slot) = dense_index.type_reference_slot(field.type_reference)
                && let Some(field_type) = typed.type_reference_type(type_ref_slot)
                && is_callable_type(field_type.raw(), typed)
            {
                return true;
            }
        }
    }
    false
}

fn unwrap_reference_carrier(type_id: u32, typed: &TypedSideTable) -> Option<TypeId> {
    let mut current = TypeId::new(type_id)?;
    for _ in 0..8 {
        let row = typed.type_pool.row(current)?;
        if row.kind == TypeKind::Reference {
            current = TypeId::new(row.data_first)?;
        } else {
            return Some(current);
        }
    }
    Some(current)
}

#[inline]
fn unwrap_carrier_type_row(
    type_id: TypeId,
    typed: &TypedSideTable,
) -> Option<typed_trees::side_table::TypeRow> {
    let row = typed.type_pool.row(type_id)?;
    match row.kind {
        TypeKind::PolicyInteger | TypeKind::ConstInteger => {
            TypeId::new(row.data_first).and_then(|carrier| typed.type_pool.row(carrier))
        }
        _ => Some(row),
    }
}

#[inline]
fn integer_carrier_bit_width(type_id: TypeId, typed: &TypedSideTable) -> Option<u32> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    if row.kind == TypeKind::Int && row.data_second > 0 {
        Some(row.data_second)
    } else {
        None
    }
}

fn encode_wide_integer_literal(
    literal: &numeric_literals::IntegerLiteral,
    is_signed: bool,
    bit_width: Option<u32>,
) -> Option<String> {
    let width = bit_width.or_else(|| {
        literal
            .landing()
            .and_then(|landing| landing.landed_type.bit_width())
            .and_then(|bits| u32::try_from(bits).ok())
    })?;
    if width <= 64 || width > 128 {
        return None;
    }
    let magnitude = literal.magnitude_u128()?;
    let signed = is_signed
        || literal.is_negative()
        || literal
            .landing()
            .is_some_and(|landing| landing.landed_type.is_signed());
    if signed {
        let signed_value = if literal.is_negative() {
            if magnitude == (i128::MAX as u128) + 1 {
                i128::MIN
            } else {
                -i128::try_from(magnitude).ok()?
            }
        } else {
            i128::try_from(magnitude).ok()?
        };
        if width < 128 {
            let min_val = -(1i128 << (width - 1));
            let max_val = (1i128 << (width - 1)) - 1;
            if signed_value < min_val || signed_value > max_val {
                return None;
            }
        }
        Some(format!("i:{signed_value}"))
    } else {
        if width < 128 && magnitude >= (1u128 << width) {
            return None;
        }
        if let Ok(signed_fits) = i128::try_from(magnitude) {
            Some(format!("i:{signed_fits}"))
        } else {
            Some(format!("u:{magnitude}"))
        }
    }
}

fn zero_value_const(type_id: TypeId, typed: &TypedSideTable) -> Option<PreparedConstValue> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    match row.kind {
        TypeKind::Bool => Some(PreparedConstValue::Bool(false)),
        TypeKind::Int => {
            if row.data_first == 1 {
                Some(PreparedConstValue::Int(0))
            } else {
                Some(PreparedConstValue::Uint(0))
            }
        }
        TypeKind::Float => Some(PreparedConstValue::FloatBits(0.0_f64.to_bits())),
        _ => None,
    }
}

#[inline]
fn unsigned_width_max(bit_width: Option<u32>) -> u64 {
    match bit_width {
        Some(width) if width > 0 && width < 64 => (1u64 << width) - 1,
        _ => u64::MAX,
    }
}

#[inline]
fn signed_width_bounds(bit_width: Option<u32>) -> (i64, i64) {
    match bit_width {
        Some(width) if width > 1 && width < 64 => {
            let max = (1i64 << (width - 1)) - 1;
            let min = -(1i64 << (width - 1));
            (min, max)
        }
        _ => (i64::MIN, i64::MAX),
    }
}

#[inline]
fn wrap_unsigned_to_width(value: u64, bit_width: Option<u32>) -> u64 {
    value & unsigned_width_max(bit_width)
}

#[inline]
fn wrap_signed_to_width(value: i64, bit_width: Option<u32>) -> i64 {
    match bit_width {
        Some(width) if width > 0 && width < 64 => {
            let shift = 64 - width;
            (value << shift) >> shift
        }
        _ => value,
    }
}

fn is_untyped_numeric_const_expr(syntax: &SyntaxTrees, expr: ExpressionHandle) -> bool {
    if !expr.is_valid() {
        return false;
    }
    match syntax.expressions.expression(expr) {
        ExpressionNode::Integer(literal) => literal.landing().is_none(),
        ExpressionNode::Block(block) if block.statements.is_empty() && block.tail.is_valid() => {
            is_untyped_numeric_const_expr(syntax, block.tail)
        }
        ExpressionNode::Unary(unary) => is_untyped_numeric_const_expr(syntax, unary.operand),
        ExpressionNode::Binary(binary) => {
            is_untyped_numeric_const_expr(syntax, binary.left)
                && is_untyped_numeric_const_expr(syntax, binary.right)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn evaluate_binary_const(
    operator: BinaryOperator,
    policy: ArithmeticDomain,
    negation: bool,
    bit_width: Option<u32>,
    untyped_division: bool,
    left: PreparedConstValue,
    right: PreparedConstValue,
    span_start: u64,
    span_end: u64,
    owner_symbol_id: u32,
    require_const: bool,
    prepared: &mut PreparedSideTable,
) -> Option<PreparedConstValue> {
    // Normalize mixed Uint/Int operands when one side fits cleanly in the other's domain.
    let (left, right) = match (left, right) {
        (PreparedConstValue::Uint(lhs), PreparedConstValue::Int(rhs)) => {
            if let Ok(rhs_u64) = u64::try_from(rhs) {
                (
                    PreparedConstValue::Uint(lhs),
                    PreparedConstValue::Uint(rhs_u64),
                )
            } else if let Ok(lhs_i64) = i64::try_from(lhs) {
                (
                    PreparedConstValue::Int(lhs_i64),
                    PreparedConstValue::Int(rhs),
                )
            } else {
                (left, right)
            }
        }
        (PreparedConstValue::Int(lhs), PreparedConstValue::Uint(rhs)) => {
            if let Ok(lhs_u64) = u64::try_from(lhs) {
                (
                    PreparedConstValue::Uint(lhs_u64),
                    PreparedConstValue::Uint(rhs),
                )
            } else if let Ok(rhs_i64) = i64::try_from(rhs) {
                (
                    PreparedConstValue::Int(lhs),
                    PreparedConstValue::Int(rhs_i64),
                )
            } else {
                (left, right)
            }
        }
        pair => pair,
    };

    let raw_result = match (left, right) {
        (PreparedConstValue::Uint(lhs), PreparedConstValue::Uint(rhs)) => {
            let max_val = unsigned_width_max(bit_width);
            match operator {
                BinaryOperator::Add => match policy {
                    ArithmeticDomain::Exact => match lhs.checked_add(rhs).filter(|&v| v <= max_val)
                    {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Uint(
                        wrap_unsigned_to_width(lhs.wrapping_add(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => Some(PreparedConstValue::Uint(
                        lhs.saturating_add(rhs).min(max_val),
                    )),
                    _ => None,
                },
                BinaryOperator::Subtract => match policy {
                    ArithmeticDomain::Exact => match lhs.checked_sub(rhs) {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Uint(
                        wrap_unsigned_to_width(lhs.wrapping_sub(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => {
                        Some(PreparedConstValue::Uint(lhs.saturating_sub(rhs)))
                    }
                    _ => None,
                },
                BinaryOperator::Multiply => match policy {
                    ArithmeticDomain::Exact => match lhs.checked_mul(rhs).filter(|&v| v <= max_val)
                    {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Uint(
                        wrap_unsigned_to_width(lhs.wrapping_mul(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => Some(PreparedConstValue::Uint(
                        lhs.saturating_mul(rhs).min(max_val),
                    )),
                    _ => None,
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
                    } else if untyped_division && lhs % rhs != 0 {
                        record_const_refusal_if_required(
                            require_const,
                            PrepareRefusalKind::NonConstExpression,
                            span_start,
                            span_end,
                            owner_symbol_id,
                            prepared,
                        );
                        None
                    } else {
                        Some(PreparedConstValue::Uint(lhs / rhs))
                    }
                }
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
                BinaryOperator::ShiftLeft => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shl(shift))
                    {
                        Some(result) => Some(PreparedConstValue::Uint(wrap_unsigned_to_width(
                            result, bit_width,
                        ))),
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
                BinaryOperator::ShiftRight => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shr(shift))
                    {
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
                    }
                }
                BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(PreparedConstValue::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(PreparedConstValue::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(PreparedConstValue::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(PreparedConstValue::Bool(lhs >= rhs)),
                BinaryOperator::And | BinaryOperator::Or => None,
            }
        }
        (PreparedConstValue::Int(lhs), PreparedConstValue::Int(rhs)) => {
            let (min_val, max_val) = signed_width_bounds(bit_width);
            match operator {
                BinaryOperator::Add => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_add(rhs)
                        .filter(|&v| v >= min_val && v <= max_val)
                    {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Int(
                        wrap_signed_to_width(lhs.wrapping_add(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => Some(PreparedConstValue::Int(
                        lhs.saturating_add(rhs).clamp(min_val, max_val),
                    )),
                    _ => None,
                },
                BinaryOperator::Subtract => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_sub(rhs)
                        .filter(|&v| v >= min_val && v <= max_val)
                    {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Int(
                        wrap_signed_to_width(lhs.wrapping_sub(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => Some(PreparedConstValue::Int(
                        lhs.saturating_sub(rhs).clamp(min_val, max_val),
                    )),
                    _ => None,
                },
                BinaryOperator::Multiply => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_mul(rhs)
                        .filter(|&v| v >= min_val && v <= max_val)
                    {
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
                    ArithmeticDomain::Wrapping => Some(PreparedConstValue::Int(
                        wrap_signed_to_width(lhs.wrapping_mul(rhs), bit_width),
                    )),
                    ArithmeticDomain::Saturating => Some(PreparedConstValue::Int(
                        lhs.saturating_mul(rhs).clamp(min_val, max_val),
                    )),
                    _ => None,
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
                    } else if untyped_division && lhs.checked_rem(rhs) != Some(0) {
                        record_const_refusal_if_required(
                            require_const,
                            PrepareRefusalKind::NonConstExpression,
                            span_start,
                            span_end,
                            owner_symbol_id,
                            prepared,
                        );
                        None
                    } else {
                        match lhs
                            .checked_div(rhs)
                            .filter(|&v| v >= min_val && v <= max_val)
                        {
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
                        match lhs.checked_rem(rhs) {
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
                BinaryOperator::BitwiseAnd => Some(PreparedConstValue::Int(lhs & rhs)),
                BinaryOperator::BitwiseOr => Some(PreparedConstValue::Int(lhs | rhs)),
                BinaryOperator::BitwiseXor => Some(PreparedConstValue::Int(lhs ^ rhs)),
                BinaryOperator::ShiftLeft => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shl(shift))
                    {
                        Some(result) => Some(PreparedConstValue::Int(wrap_signed_to_width(
                            result, bit_width,
                        ))),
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
                BinaryOperator::ShiftRight => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shr(shift))
                    {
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
                BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(PreparedConstValue::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(PreparedConstValue::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(PreparedConstValue::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(PreparedConstValue::Bool(lhs >= rhs)),
                BinaryOperator::And | BinaryOperator::Or => None,
            }
        }
        (PreparedConstValue::FloatBits(lhs_bits), PreparedConstValue::FloatBits(rhs_bits)) => {
            let lhs = f64::from_bits(lhs_bits);
            let rhs = f64::from_bits(rhs_bits);
            match operator {
                BinaryOperator::Add => Some(PreparedConstValue::FloatBits((lhs + rhs).to_bits())),
                BinaryOperator::Subtract => {
                    Some(PreparedConstValue::FloatBits((lhs - rhs).to_bits()))
                }
                BinaryOperator::Multiply => {
                    Some(PreparedConstValue::FloatBits((lhs * rhs).to_bits()))
                }
                BinaryOperator::Divide => {
                    Some(PreparedConstValue::FloatBits((lhs / rhs).to_bits()))
                }
                BinaryOperator::Modulo => {
                    Some(PreparedConstValue::FloatBits((lhs % rhs).to_bits()))
                }
                BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(PreparedConstValue::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(PreparedConstValue::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(PreparedConstValue::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(PreparedConstValue::Bool(lhs >= rhs)),
                _ => None,
            }
        }
        (PreparedConstValue::Bool(lhs), PreparedConstValue::Bool(rhs)) => match operator {
            BinaryOperator::And => Some(PreparedConstValue::Bool(lhs && rhs)),
            BinaryOperator::Or => Some(PreparedConstValue::Bool(lhs || rhs)),
            BinaryOperator::Equal => Some(PreparedConstValue::Bool(lhs == rhs)),
            BinaryOperator::NotEqual => Some(PreparedConstValue::Bool(lhs != rhs)),
            _ => None,
        },
        _ => None,
    };

    match raw_result {
        Some(PreparedConstValue::Bool(flag)) if negation => Some(PreparedConstValue::Bool(!flag)),
        other => other,
    }
}

#[allow(clippy::too_many_arguments)]
fn evaluate_cast_const(
    value: PreparedConstValue,
    target_type: Option<TypeId>,
    typed: &TypedSideTable,
    span_start: u64,
    span_end: u64,
    owner_symbol_id: u32,
    require_const: bool,
    prepared: &mut PreparedSideTable,
) -> Option<PreparedConstValue> {
    let target_type = target_type?;
    let row = unwrap_carrier_type_row(target_type, typed)?;
    let bit_width = (row.kind == TypeKind::Int && row.data_second > 0).then_some(row.data_second);
    match (row.kind, value) {
        (TypeKind::Int, PreparedConstValue::Uint(unsigned_value)) => {
            if row.data_first == 1 {
                let (min_val, max_val) = signed_width_bounds(bit_width);
                match i64::try_from(unsigned_value)
                    .ok()
                    .filter(|&v| v >= min_val && v <= max_val)
                {
                    Some(converted) => Some(PreparedConstValue::Int(converted)),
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
            } else {
                let max_val = unsigned_width_max(bit_width);
                if unsigned_value <= max_val {
                    Some(PreparedConstValue::Uint(unsigned_value))
                } else {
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
        (TypeKind::Int, PreparedConstValue::Int(signed_value)) => {
            if row.data_first == 0 {
                let max_val = unsigned_width_max(bit_width);
                match u64::try_from(signed_value).ok().filter(|&v| v <= max_val) {
                    Some(converted) => Some(PreparedConstValue::Uint(converted)),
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
            } else {
                let (min_val, max_val) = signed_width_bounds(bit_width);
                if signed_value >= min_val && signed_value <= max_val {
                    Some(PreparedConstValue::Int(signed_value))
                } else {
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
        (TypeKind::Int, PreparedConstValue::Bool(flag)) => {
            let bit = u64::from(flag);
            if row.data_first == 1 {
                Some(PreparedConstValue::Int(bit as i64))
            } else {
                Some(PreparedConstValue::Uint(bit))
            }
        }
        (TypeKind::Float, PreparedConstValue::Uint(unsigned_value)) => Some(
            PreparedConstValue::FloatBits((unsigned_value as f64).to_bits()),
        ),
        (TypeKind::Float, PreparedConstValue::Int(signed_value)) => Some(
            PreparedConstValue::FloatBits((signed_value as f64).to_bits()),
        ),
        (TypeKind::Float, PreparedConstValue::FloatBits(bits)) => {
            let value = f64::from_bits(bits);
            let narrowed = if row.data_first == 32 {
                f64::from(value as f32)
            } else {
                value
            };
            Some(PreparedConstValue::FloatBits(narrowed.to_bits()))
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
// Pass 2.5: Domain predicate & schema preparation
// =============================================================================

fn prepare_domain_predicates(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    non_const_exprs: &mut [u64],
) {
    for &item_handle in &syntax.roots.items {
        let Item::Domain(domain) = syntax.items.item(item_handle) else {
            continue;
        };
        let domain_symbol_id = resolved
            .item_symbol(dense_index, item_handle)
            .map_or(NONE_SENTINEL, |symbol| symbol.raw());

        // Validate that non-alias domain declarations have a resolved carrier type.
        if domain.alias.is_none() && domain.target_type.is_valid() {
            let carrier_resolved = dense_index
                .type_reference_slot(domain.target_type)
                .and_then(|slot| typed.type_reference_type(slot))
                .is_some();
            if !carrier_resolved {
                let span = domain.name.source_span();
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::DomainApplication,
                    span_start: span.span.start as u64,
                    span_end: span.span.end as u64,
                    related_symbol_id: domain_symbol_id,
                    specialization: None,
                });
                continue;
            }
        }

        // Fold constant subexpressions inside domain predicate facts without requiring
        // the whole predicate (which typically references `self`) to be constant.
        for fact in syntax.items.proof_facts(domain.facts) {
            let root_expr = match fact {
                ProofFact::Expression(expression) => *expression,
                ProofFact::Membership(membership) => membership.value,
            };
            visit_expression_tree(syntax, root_expr, &mut |expr| {
                let _ = evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    expr,
                    false,
                    domain_symbol_id,
                    &[],
                    Some(non_const_exprs),
                );
            });
            prepared.metrics.domain_checks_count =
                prepared.metrics.domain_checks_count.saturating_add(1);
        }
    }
}

// =============================================================================
// Pass 3: Specialization closure & per-specialization dense slice population
// =============================================================================

#[allow(clippy::too_many_arguments)]
fn close_specializations(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &mut DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut Vec<SpecId>,
    non_const_exprs: &mut [u64],
) {
    let mut processed_iterations: usize = 0;
    let mut active_spec_args: Vec<u32> = Vec::new();
    let mut call_type_args: Vec<u32> = Vec::new();
    let mut effective_caller_type_params: Vec<TypeParameter> = Vec::new();
    let mut effective_args: Vec<u32> = Vec::new();
    let mut machine_expressions: Vec<(ExpressionHandle, u32)> = Vec::new();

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
        let Some(machine) = index.machine_syntax(syntax, template_record) else {
            continue;
        };

        // Copy active specialization type arguments into a reused scratch buffer so
        // `prepared` can be mutated freely while visiting the frozen body.
        active_spec_args.clear();
        active_spec_args.extend_from_slice(prepared.specialization_type_args(caller_spec));
        let enclosing_conf_params: &[TypeParameter] =
            if template_record.enclosing_type_params_len > 0 {
                let start = template_record.enclosing_type_params_start as usize;
                let end = start + template_record.enclosing_type_params_len as usize;
                &index.enclosing_type_params[start..end]
            } else {
                match template_record.body_source {
                    MachineBodySource::ConformanceMember {
                        conformance_item, ..
                    } => match syntax.items.item(conformance_item) {
                        Item::Conformance(conformance) => {
                            syntax.items.type_parameters(conformance.type_parameters)
                        }
                        _ => &[],
                    },
                    MachineBodySource::TraitDefault { trait_item, .. } => {
                        match syntax.items.item(trait_item) {
                            Item::Trait(definition) => {
                                syntax.items.type_parameters(definition.type_parameters)
                            }
                            _ => &[],
                        }
                    }
                    MachineBodySource::RootItem(_) => &[],
                }
            };
        let machine_type_params = syntax.items.type_parameters(machine.type_parameters);
        effective_caller_type_params.clear();
        effective_caller_type_params.extend_from_slice(enclosing_conf_params);
        effective_caller_type_params.extend_from_slice(machine_type_params);
        let spec_const_env = build_spec_const_env(
            syntax,
            typed,
            prepared,
            enclosing_conf_params,
            machine_type_params,
            &active_spec_args,
        );

        // Walk the frozen template body once to collect `(expression, global_slot)` and
        // compute its dense `[base, base + count)` span, then iterate flat in memory.
        let default_body = match template_record.body_source {
            MachineBodySource::TraitDefault { signature, .. } => {
                syntax.items.state_signature(signature).default_body
            }
            _ => None,
        };
        machine_expressions.clear();
        let mut minimum_slot = u32::MAX;
        let mut maximum_slot = 0u32;
        let guard_value = |guard| {
            specialized_type_guard(
                syntax,
                guard,
                &effective_caller_type_params,
                &active_spec_args,
            )
        };
        visit_machine_expressions(
            syntax,
            machine,
            default_body,
            &guard_value,
            &mut |expression| {
                if let Some(global_slot) = dense_index.expression_slot(expression) {
                    minimum_slot = minimum_slot.min(global_slot);
                    maximum_slot = maximum_slot.max(global_slot);
                    machine_expressions.push((expression, global_slot));
                }
            },
        );
        if machine_expressions.is_empty() {
            continue;
        }
        let body_expression_base = minimum_slot;
        let body_expression_count = maximum_slot - minimum_slot + 1;
        let Some(spec_header) = prepared.initialize_specialization_body_span(
            caller_spec,
            body_expression_base,
            body_expression_count,
        ) else {
            continue;
        };
        let spec_base = spec_header.body_expression_base;
        let spec_count = spec_header.body_expression_count;

        for &(expression, global_slot) in &machine_expressions {
            let Some(local_index) = global_slot
                .checked_sub(spec_base)
                .filter(|&index| index < spec_count)
            else {
                continue;
            };

            // 1. Specialized type (substitute GenericParam when present).
            let specialized_type =
                typed
                    .expression_type(global_slot)
                    .map_or(NONE_SENTINEL, |raw| {
                        if active_spec_args.is_empty() {
                            raw.raw()
                        } else {
                            substitute_type_id(raw, typed, &active_spec_args)
                        }
                    });

            // 2. Specialized resolved symbol (overloaded call target or resolved expr symbol).
            let specialized_symbol = typed
                .call_target_for_expression(global_slot)
                .or_else(|| resolved_expression_symbol_by_slot(resolved, global_slot))
                .unwrap_or(NONE_SENTINEL);

            // 3. Specialized coercion.
            let specialized_coercion = typed
                .coercion_for_expression(global_slot)
                .map_or(NONE_SENTINEL, |coercion| coercion.kind as u32);

            // 4. Specialized constant value.
            let specialized_const = if !spec_const_env.is_empty() {
                evaluate_const_expression_in_env(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    expression,
                    false,
                    spec_header.declaration_symbol_id,
                    &spec_const_env,
                )
                .or_else(|| {
                    evaluate_const_expression_in_env_tracked(
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        index,
                        prepared,
                        expression,
                        false,
                        spec_header.declaration_symbol_id,
                        &[],
                        Some(non_const_exprs),
                    )
                })
            } else {
                evaluate_const_expression_in_env_tracked(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    expression,
                    false,
                    spec_header.declaration_symbol_id,
                    &[],
                    Some(non_const_exprs),
                )
            };
            prepared.set_specialized_expression(
                caller_spec,
                local_index,
                specialized_type,
                specialized_symbol,
                specialized_coercion,
                specialized_const.map_or(NONE_SENTINEL, ConstValueId::raw),
            );

            // 5. Call site target closure and generic specialization discovery.
            if let ExpressionNode::Call(call) = syntax.expressions.expression(expression) {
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
                    continue;
                }

                let inherited = typed.trait_default_call(global_slot);
                let callee_symbol_id = inherited
                    .map(|call| {
                        synthesized_conformance_method_symbol(
                            call.conformance_symbol,
                            call.member_index as usize,
                        )
                    })
                    .or_else(|| (specialized_symbol != NONE_SENTINEL).then_some(specialized_symbol))
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| resolved.expression_symbol(dense_index, call.callee))
                            .flatten()
                            .map(|symbol| symbol.raw())
                    })
                    .unwrap_or(NONE_SENTINEL);

                if !call.receiver.is_valid()
                    && call.callee.is_valid()
                    && let ExpressionNode::Name { members, .. } =
                        syntax.expressions.expression(call.callee)
                    && let [ident] = syntax.expressions.identifier_path_members(*members)
                    && let Some(param_idx) = effective_caller_type_params
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == ident.as_str(syntax))
                    && let Some(target_spec) = active_spec_args
                        .get(param_idx)
                        .copied()
                        .and_then(prepared_source::side_table::decode_spec_callable)
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Machine {
                            spec_id: target_spec,
                        },
                    );
                    continue;
                }

                if callee_symbol_id == NONE_SENTINEL {
                    if call.callee.is_valid()
                        && let Some(callee_slot) = dense_index.expression_slot(call.callee)
                        && let Some(callee_type) = typed.expression_type(callee_slot)
                    {
                        let specialized_callee =
                            substitute_type_id(callee_type, typed, &active_spec_args);
                        if is_callable_type(specialized_callee, typed) {
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Boundary { application_id: 0 },
                            );
                            continue;
                        }
                    }
                    if call.receiver.is_valid() {
                        if call.target_is_static {
                            // Applied trait requirement call (e.g. `Identity::<Value>::identity(v)`):
                            // dispatched at the trait boundary rather than as a direct machine symbol.
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Boundary { application_id: 0 },
                            );
                            continue;
                        }
                        let method_name = call.target.as_str(syntax);
                        let receiver_type = dense_index
                            .expression_slot(call.receiver)
                            .and_then(|slot| typed.expression_type(slot))
                            .map(|raw_type| substitute_type_id(raw_type, typed, &active_spec_args))
                            .and_then(|ty| unwrap_reference_carrier(ty, typed));
                        if let Some(carrier_type) = receiver_type
                            && let Some(carrier_row) = typed.type_pool.row(carrier_type)
                        {
                            let is_builtin_slice_len =
                                matches!(carrier_row.kind, TypeKind::Slice | TypeKind::Array)
                                    && method_name == "len"
                                    && syntax
                                        .expressions
                                        .expression_handles(call.arguments)
                                        .is_empty();
                            let is_data_carrier = matches!(
                                carrier_row.kind,
                                TypeKind::Data | TypeKind::GenericInstance
                            );
                            if is_builtin_slice_len
                                || (is_data_carrier
                                    && ((index.is_atomic_type_symbol(carrier_row.data_first)
                                        && is_builtin_atomic_method(method_name))
                                        || index.is_build_facet_method(
                                            carrier_row.data_first,
                                            method_name,
                                        )
                                        || data_symbol_has_callable_field(
                                            syntax,
                                            dense_index,
                                            typed,
                                            index,
                                            carrier_row.data_first,
                                            method_name,
                                        )))
                            {
                                prepared.record_closed_call(
                                    caller_spec,
                                    local_index,
                                    PreparedCallTarget::Boundary { application_id: 0 },
                                );
                                continue;
                            }
                        }
                    }
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::UnresolvedCallTarget,
                        span_start,
                        span_end,
                        related_symbol_id: spec_header.declaration_symbol_id,
                        specialization: Some(caller_spec),
                    });
                    continue;
                }

                // Collect explicit static type/const arguments from `call.machine_arguments`
                // and (if present) from an applied `call.callee` name.
                let caller_type_params: &[TypeParameter] = &effective_caller_type_params;
                let explicit_static_args: &[StaticMachineArgument] =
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
                call_type_args.clear();
                collect_static_call_args(
                    explicit_static_args,
                    Some(global_slot),
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    caller_type_params,
                    &active_spec_args,
                    &spec_const_env,
                    spec_header.declaration_symbol_id,
                    &mut call_type_args,
                );

                // An applied machine argument must carry its own specialization.
                // Its enclosing call can have no type arguments at all, or a
                // different ordering, so reconstructing the target there loses information.
                for (argument, encoded) in explicit_static_args.iter().zip(&mut call_type_args) {
                    let Some(application) = argument.application.as_ref() else {
                        continue;
                    };
                    let [identifier] = argument.path.as_ref() else {
                        continue;
                    };
                    let name = identifier.as_str(syntax);
                    let mut matches = index.machines.iter().filter(|template| {
                        !template.is_bodyless
                            && matches!(template.body_source, MachineBodySource::RootItem(_))
                            && template.generic_param_count == application.arguments.len()
                            && index
                                .machine_syntax(syntax, **template)
                                .is_some_and(|candidate| {
                                    candidate.name.as_str(syntax) == name
                                        && candidate.name.source_span().source_id
                                            == identifier.source_span().source_id
                                })
                    });
                    let Some(template) = matches.next() else {
                        continue;
                    };
                    if matches.next().is_some() || application.arguments.is_empty() {
                        continue;
                    }
                    let mut applied = Vec::new();
                    collect_static_call_args(
                        &application.arguments,
                        None,
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        index,
                        prepared,
                        caller_type_params,
                        &active_spec_args,
                        &spec_const_env,
                        spec_header.declaration_symbol_id,
                        &mut applied,
                    );
                    if applied.len() != template.generic_param_count {
                        continue;
                    }
                    let before = prepared.specialization_count();
                    if let Some(target) = prepared.register_specialization(
                        template.symbol_id,
                        template.declaration_index,
                        template.is_nested,
                        &applied,
                        0,
                        0,
                    ) {
                        if prepared.specialization_count() > before {
                            worklist.push(target);
                        }
                        *encoded = prepared_source::side_table::encode_spec_callable(target);
                    }
                }

                if let Some(default) = inherited {
                    let template = index.machine_by_symbol(callee_symbol_id);
                    let application = typed.type_pool.row(default.trait_application);
                    if let (Some(template), Some(application)) = (template, application)
                        && matches!(template.body_source, MachineBodySource::TraitDefault { .. })
                        && prepared_source::side_table::decode_conformance_method_symbol(
                            callee_symbol_id,
                        ) == Some((default.conformance_symbol, default.member_index as usize))
                        && template.generic_param_count
                            == application.data_third as usize + call_type_args.len()
                    {
                        let captured = typed
                            .type_pool
                            .arguments_slice(application.data_second, application.data_third);
                        call_type_args.splice(
                            0..0,
                            captured.iter().map(|&raw| {
                                TypeId::new(raw).map_or(NONE_SENTINEL, |ty| {
                                    substitute_type_id(ty, typed, &active_spec_args)
                                })
                            }),
                        );
                    } else {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        prepared.record_refusal(PrepareRefusal {
                            kind: PrepareRefusalKind::ConformanceMismatch,
                            span_start,
                            span_end,
                            related_symbol_id: default.conformance_symbol,
                            specialization: Some(caller_spec),
                        });
                        continue;
                    }
                }
                let receiver_specialized_type = call
                    .receiver
                    .is_valid()
                    .then(|| dense_index.expression_slot(call.receiver))
                    .flatten()
                    .and_then(|slot| typed.expression_type(slot))
                    .map(|raw_type| substitute_type_id(raw_type, typed, &active_spec_args))
                    .unwrap_or(NONE_SENTINEL);
                let mut direct_or_conformance_template =
                    index.machine_by_symbol(callee_symbol_id).or_else(|| {
                        let method_name = call.target.as_str(syntax);
                        index.find_conformance_method(
                            syntax,
                            receiver_specialized_type,
                            method_name,
                        )
                    });

                // Resolve static calls on a named conformance (`TraversalCode::traverse::<quiet>`)
                // or on a `const` generic trait parameter (`Implementation::read()`,
                // `Implementation::value::<7>(7)`) to their concrete conformance member template.
                if direct_or_conformance_template.is_none() {
                    let static_qualifier: Option<(&str, &str)> = if call.receiver.is_valid()
                        && call.target_is_static
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.receiver)
                        && let Some(recv_ident) =
                            syntax.expressions.identifier_path_members(*members).last()
                    {
                        Some((recv_ident.as_str(syntax), call.target.as_str(syntax)))
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.callee)
                    {
                        let idents = syntax.expressions.identifier_path_members(*members);
                        if idents.len() >= 2 {
                            Some((
                                idents[idents.len() - 2].as_str(syntax),
                                idents[idents.len() - 1].as_str(syntax),
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((qualifier, method_name)) = static_qualifier {
                        let qual_leaf = qualifier.rsplit("::").next().unwrap_or(qualifier);
                        let binder = caller_type_params
                            .iter()
                            .enumerate()
                            .find(|(_, parameter)| parameter.name.as_str(syntax) == qualifier);
                        if let Some((param_idx, caller_param)) = binder
                            && let Some(&raw_tag) = active_spec_args.get(param_idx)
                            && let Some((template, conf_item)) = index
                                .find_conformance_method_for_argument(
                                    syntax,
                                    typed,
                                    raw_tag,
                                    method_name,
                                )
                        {
                            // Match conformance header type/const parameters from the caller's
                            // `const Implementation: Trait<Args...>` constraint against
                            // `Conformance<Params...> satisfies Trait<TraitArgs...>`.
                            let mut conf_args = Vec::new();
                            if let Item::Conformance(conformance) = syntax.items.item(conf_item) {
                                let conf_tparams =
                                    syntax.items.type_parameters(conformance.type_parameters);
                                if !conf_tparams.is_empty() {
                                    let conf_trait_args = syntax
                                        .type_references
                                        .type_reference_handles(conformance.trait_arguments);
                                    let param_trait_args: &[TypeReferenceHandle] =
                                        match caller_param.kind {
                                            TypeParameterKind::Const { type_reference }
                                                if type_reference.is_valid() =>
                                            {
                                                match syntax
                                                    .type_references
                                                    .type_reference(type_reference)
                                                {
                                                    TypeReferenceNode::Generic {
                                                        arguments,
                                                        ..
                                                    } => syntax
                                                        .type_references
                                                        .type_reference_handles(*arguments),
                                                    _ => &[],
                                                }
                                            }
                                            _ => &[],
                                        };
                                    for conf_tp in conf_tparams {
                                        let conf_tp_name = conf_tp.name.as_str(syntax);
                                        let matched_arg = conf_trait_args
                                            .iter()
                                            .zip(param_trait_args.iter())
                                            .find_map(|(&c_arg, &p_arg)| {
                                                let c_name = match syntax
                                                    .type_references
                                                    .type_reference(c_arg)
                                                {
                                                    TypeReferenceNode::Named(ident) => {
                                                        Some(ident.as_str(syntax))
                                                    }
                                                    _ => None,
                                                }?;
                                                if c_name != conf_tp_name {
                                                    return None;
                                                }
                                                let p_name = match syntax
                                                    .type_references
                                                    .type_reference(p_arg)
                                                {
                                                    TypeReferenceNode::Named(ident) => {
                                                        Some(ident.as_str(syntax))
                                                    }
                                                    _ => None,
                                                }?;
                                                caller_type_params
                                                    .iter()
                                                    .position(|tp| tp.name.as_str(syntax) == p_name)
                                                    .and_then(|idx| active_spec_args.get(idx))
                                                    .copied()
                                                    .or_else(|| {
                                                        // Top-level `const` item (e.g. `Reader<Zero>`).
                                                        let const_val = syntax.root_item_handles().iter().find_map(|&h| {
                                                            let Item::Const(c) = syntax.items.item(h) else {
                                                                return None;
                                                            };
                                                            if c.name.as_str(syntax) != p_name {
                                                                return None;
                                                            }
                                                            let sym = resolved.item_symbol(dense_index, h)?;
                                                            prepared.symbol_const_value(sym.raw())
                                                        })?;
                                                        let cid = prepared.push_const_value(const_val);
                                                        Some(prepared_source::side_table::encode_spec_const_value(cid))
                                                    })
                                            });
                                        if let Some(arg_val) = matched_arg {
                                            conf_args.push(arg_val);
                                        }
                                    }
                                }
                            }
                            if !conf_args.is_empty() {
                                conf_args.extend(call_type_args.iter().copied());
                                call_type_args = conf_args;
                            }
                            direct_or_conformance_template = Some(template);
                        } else if binder.is_none()
                            && let Some((template, _)) = index.find_conformance_method_by_name(
                                syntax,
                                qual_leaf,
                                method_name,
                            )
                        {
                            direct_or_conformance_template = Some(template);
                        }
                    }
                }

                if let Some(callee_template) = direct_or_conformance_template {
                    let callee_machine = index.machine_syntax(syntax, callee_template);
                    if let Some(callee_machine) = callee_machine
                        && let Some(refusal_kind) = validate_call_static_binder_contracts(
                            ResolvedTraits {
                                syntax,
                                dense_index,
                                resolved,
                                declarations: index,
                            },
                            machine,
                            caller_type_params,
                            callee_machine,
                            explicit_static_args,
                        )
                        .or_else(|| {
                            validate_applied_conformance_const_arguments(
                                syntax,
                                dense_index,
                                resolved,
                                typed,
                                index,
                                prepared,
                                callee_machine,
                                explicit_static_args,
                                &call_type_args,
                                &spec_const_env,
                                spec_header.declaration_symbol_id,
                            )
                        })
                    {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        prepared.record_refusal(PrepareRefusal {
                            kind: refusal_kind,
                            span_start,
                            span_end,
                            related_symbol_id: callee_symbol_id,
                            specialization: Some(caller_spec),
                        });
                        continue;
                    }
                    if let Some(callee) = callee_machine {
                        seed_reflection_visitor_specializations(
                            syntax,
                            dense_index,
                            typed,
                            index,
                            callee,
                            global_slot,
                            call_type_args.first().copied(),
                            explicit_static_args,
                            prepared,
                            worklist,
                        );
                    }
                    if matches!(
                        callee_template.body_source,
                        MachineBodySource::ConformanceMember { .. }
                    ) {
                        prepared.metrics.conformance_checks_count =
                            prepared.metrics.conformance_checks_count.saturating_add(1);
                    }
                    let is_layout_private_field_slot_intrinsic =
                        callee_template.generic_param_count == 0
                            && explicit_static_args.len() == 1
                            && callee_machine.is_some_and(|machine| {
                                machine.name.as_str(syntax) == "layout_plan_place_private_field"
                            });
                    if callee_template.is_bodyless {
                        prepared.record_closed_call(
                            caller_spec,
                            local_index,
                            PreparedCallTarget::Boundary {
                                application_id: callee_symbol_id,
                            },
                        );
                    } else if is_layout_private_field_slot_intrinsic {
                        let before_count = prepared.specialization_count();
                        if let Some(callee_spec_id) = prepared.register_specialization(
                            callee_template.symbol_id,
                            callee_template.declaration_index,
                            callee_template.is_nested,
                            &[],
                            0,
                            0,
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
                    } else if callee_template.generic_param_count != call_type_args.len() {
                        let arg_handles = syntax.expressions.expression_handles(call.arguments);
                        let can_infer_all =
                            explicit_static_args.is_empty() && call_type_args.is_empty();
                        let can_infer_trailing = call_type_args.len()
                            < callee_template.generic_param_count
                            && call_type_args.len() == explicit_static_args.len()
                            && !arg_handles.is_empty();
                        if can_infer_all || can_infer_trailing {
                            // Generic call with inferred static arguments (all omitted, or trailing
                            // type parameters inferred from value operands such as
                            // `inspect_record_fields::<Subject, describe>(once(@mutable counts))` or
                            // `visit_runtime_fields::<T, Visitor>(@value, @mutable ctx)`).
                            let start_param = call_type_args.len();
                            for param_index in start_param..callee_template.generic_param_count {
                                let inferred = callee_machine
                                    .and_then(|callee| {
                                        infer_generic_argument_from_call(
                                            syntax,
                                            dense_index,
                                            typed,
                                            callee,
                                            param_index,
                                            arg_handles,
                                            &active_spec_args,
                                            &call_type_args,
                                        )
                                    })
                                    .or_else(|| {
                                        arg_handles
                                            .get(param_index)
                                            .or_else(|| arg_handles.last())
                                            .and_then(|&arg_expr| {
                                                dense_index.expression_slot(arg_expr)
                                            })
                                            .and_then(|slot| typed.expression_type(slot))
                                            .map(|raw_ty| {
                                                substitute_type_id(raw_ty, typed, &active_spec_args)
                                            })
                                            .filter(|&ty| ty != NONE_SENTINEL)
                                    })
                                    .unwrap_or(1);
                                let inferred = named_const_index(typed, prepared, inferred)
                                    .map(encode_spec_const_value)
                                    .unwrap_or(inferred);
                                call_type_args.push(inferred);
                            }
                            effective_args.clear();
                            if callee_template.enclosing_generic_param_count > 0
                                && active_spec_args.len()
                                    >= callee_template.enclosing_generic_param_count
                            {
                                effective_args.extend_from_slice(
                                    &active_spec_args
                                        [..callee_template.enclosing_generic_param_count],
                                );
                            }
                            effective_args.extend_from_slice(&call_type_args);
                            let before_count = prepared.specialization_count();
                            if let Some(callee_spec_id) = prepared.register_specialization(
                                callee_template.symbol_id,
                                callee_template.declaration_index,
                                callee_template.is_nested,
                                &effective_args,
                                0,
                                0,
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
                        } else {
                            let (span_start, span_end) = expression_span_bounds(syntax, expression);
                            prepared.record_refusal(PrepareRefusal {
                                kind: PrepareRefusalKind::StaticArityMismatch,
                                span_start,
                                span_end,
                                related_symbol_id: callee_symbol_id,
                                specialization: Some(caller_spec),
                            });
                        }
                    } else {
                        let callee_spec_args: &[u32] = if callee_template
                            .enclosing_generic_param_count
                            > 0
                            && active_spec_args.len()
                                >= callee_template.enclosing_generic_param_count
                        {
                            effective_args.clear();
                            effective_args.extend_from_slice(
                                &active_spec_args[..callee_template.enclosing_generic_param_count],
                            );
                            effective_args.extend_from_slice(&call_type_args);
                            &effective_args
                        } else {
                            &call_type_args
                        };
                        let before_count = prepared.specialization_count();
                        if let Some(callee_spec_id) = prepared.register_specialization(
                            callee_template.symbol_id,
                            callee_template.declaration_index,
                            callee_template.is_nested,
                            callee_spec_args,
                            0,
                            0,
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
                    // If the bound provider resolves to a concrete machine template, ensure
                    // its specialization is closed on the worklist as well.
                    if binding.provider_symbol_id != callee_symbol_id
                        && let Some(provider_template) =
                            index.machine_by_symbol(binding.provider_symbol_id)
                        && !provider_template.is_bodyless
                    {
                        let provider_conf_param_count = match provider_template.body_source {
                            MachineBodySource::ConformanceMember {
                                conformance_item, ..
                            } => match syntax.items.item(conformance_item) {
                                Item::Conformance(conformance) => syntax
                                    .items
                                    .type_parameters(conformance.type_parameters)
                                    .len(),
                                _ => 0,
                            },
                            MachineBodySource::RootItem(_)
                            | MachineBodySource::TraitDefault { .. } => 0,
                        };
                        let provider_spec_args: Option<Vec<u32>> =
                            if provider_template.generic_param_count == call_type_args.len() {
                                Some(call_type_args.clone())
                            } else if provider_conf_param_count > 0
                                && provider_template.generic_param_count
                                    == provider_conf_param_count + call_type_args.len()
                                && active_spec_args.len() >= provider_conf_param_count
                            {
                                let mut combined =
                                    Vec::with_capacity(provider_template.generic_param_count);
                                combined.extend_from_slice(
                                    &active_spec_args[..provider_conf_param_count],
                                );
                                combined.extend_from_slice(&call_type_args);
                                Some(combined)
                            } else {
                                None
                            };
                        if let Some(provider_spec_args) = provider_spec_args {
                            let before_count = prepared.specialization_count();
                            if let Some(provider_spec_id) = prepared.register_specialization(
                                provider_template.symbol_id,
                                provider_template.declaration_index,
                                provider_template.is_nested,
                                &provider_spec_args,
                                0,
                                0,
                            ) && prepared.specialization_count() > before_count
                            {
                                worklist.push(provider_spec_id);
                            }
                        }
                    }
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
        }
    }
}

fn build_spec_const_env<'a>(
    syntax: &'a SyntaxTrees,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    enclosing_conf_params: &'a [TypeParameter],
    machine_type_params: &'a [TypeParameter],
    active_spec_args: &[u32],
) -> Vec<(&'a str, ConstValueId)> {
    let mut env = Vec::new();
    let total_params = enclosing_conf_params.len() + machine_type_params.len();
    if total_params == 0 || active_spec_args.is_empty() {
        return env;
    }
    let all_params = enclosing_conf_params
        .iter()
        .chain(machine_type_params.iter());
    for (param, &raw_arg) in all_params.zip(active_spec_args.iter()) {
        if !matches!(
            param.kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        ) {
            continue;
        }
        let param_name = param.name.as_str(syntax);
        if let Some(const_id) = decode_spec_const_value(raw_arg) {
            env.push((param_name, const_id));
            continue;
        }
        // Forward a named implementation as its descriptor. Treating its
        // dense type ID as a small integer here would erase the declaration.
        if TypeId::new(raw_arg)
            .and_then(|argument| typed.type_pool.row(argument))
            .is_some_and(|row| row.kind == TypeKind::Data)
        {
            continue;
        }
        if let Some(type_id) = TypeId::new(raw_arg)
            && let Some(row) = typed.type_pool.row(type_id)
            && row.kind == TypeKind::ConstInteger
        {
            let raw_bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
            let is_signed = TypeId::new(row.data_first)
                .and_then(|carrier| typed.type_pool.row(carrier))
                .is_some_and(|carrier_row| {
                    carrier_row.kind == TypeKind::Int && carrier_row.data_first == 1
                });
            let const_val = if is_signed {
                PreparedConstValue::Int(raw_bits as i64)
            } else {
                PreparedConstValue::Uint(raw_bits)
            };
            let const_id = prepared.push_const_value(const_val);
            env.push((param_name, const_id));
            continue;
        }
        if (raw_arg & 0xc000_0000) == 0 && raw_arg != 0 {
            let const_id = prepared.push_const_value(PreparedConstValue::Uint(u64::from(raw_arg)));
            env.push((param_name, const_id));
        }
    }
    env
}

#[allow(clippy::too_many_arguments)]
fn evaluate_static_const_arg(
    static_arg: &StaticMachineArgument,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    spec_const_env: &[(&str, ConstValueId)],
    owner_symbol_id: u32,
) -> Option<ConstValueId> {
    if static_arg.type_reference.is_valid()
        && let TypeReferenceNode::ConstExpression(expr) = syntax
            .type_references
            .type_reference(static_arg.type_reference)
    {
        return evaluate_const_expression_in_env(
            syntax,
            dense_index,
            resolved,
            typed,
            index,
            prepared,
            *expr,
            false,
            owner_symbol_id,
            spec_const_env,
        )
        .or_else(|| {
            let slot = dense_index.type_reference_slot(static_arg.type_reference)?;
            let argument = typed.type_reference_type(slot)?;
            let value = typed.type_pool.const_u64_value(argument)?;
            Some(prepared.push_const_value(PreparedConstValue::Uint(value)))
        });
    }
    if let Some(const_literal) = &static_arg.const_literal {
        if let Some(unsigned_val) = const_literal.value_u64() {
            return Some(prepared.push_const_value(PreparedConstValue::Uint(unsigned_val)));
        }
        if let Some(signed_val) = const_literal.value_i64() {
            return Some(prepared.push_const_value(PreparedConstValue::Int(signed_val)));
        }
    }
    if static_arg.path.len() == 1 {
        let name = static_arg.path[0].as_str(syntax);
        if let Some(&(_, bound_id)) = spec_const_env
            .iter()
            .find(|&&(param_name, _)| param_name == name)
        {
            return Some(bound_id);
        }
    }
    None
}

/// Validates that applied conformance arguments (such as `Selected<([Base, Base + 3])>`)
/// match the evaluated const arguments of the callee's trait bound (`Reading<Required>`).
/// Fails closed with `PrepareRefusalKind::ConformanceMismatch` on any evaluated mismatch.
#[allow(clippy::too_many_arguments)]
fn validate_applied_conformance_const_arguments(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    callee_machine: &Machine,
    static_args: &[StaticMachineArgument],
    call_type_args: &[u32],
    spec_const_env: &[(&str, ConstValueId)],
    owner_symbol_id: u32,
) -> Option<PrepareRefusalKind> {
    let callee_type_params = syntax.items.type_parameters(callee_machine.type_parameters);
    for (param_index, callee_param) in callee_type_params.iter().enumerate() {
        let TypeParameterKind::Const { type_reference } = callee_param.kind else {
            continue;
        };
        let Some(static_arg) = static_args.get(param_index) else {
            continue;
        };
        let Some(application) = &static_arg.application else {
            continue;
        };
        if application.arguments.is_empty() {
            continue;
        }
        let Some(conformance_name) = static_arg.path.last().map(|ident| ident.as_str(syntax))
        else {
            continue;
        };
        let (required_trait_name, required_trait_arg_refs): (&str, Vec<TypeReferenceHandle>) =
            match syntax.type_references.type_reference(type_reference) {
                TypeReferenceNode::Generic {
                    base_name,
                    arguments,
                    ..
                } => (
                    base_name.as_str(syntax),
                    syntax
                        .type_references
                        .type_reference_handles(*arguments)
                        .to_vec(),
                ),
                TypeReferenceNode::StaticSelection(selection) => {
                    let Some(trait_name) = selection.path.last().map(|ident| ident.as_str(syntax))
                    else {
                        continue;
                    };
                    let refs = selection
                        .application
                        .as_ref()
                        .map(|app| app.arguments.iter().map(|arg| arg.type_reference).collect())
                        .unwrap_or_default();
                    (trait_name, refs)
                }
                _ => continue,
            };
        if required_trait_arg_refs.is_empty() {
            continue;
        }
        let Some(conformance) = syntax.roots.items.iter().find_map(|&item_handle| {
            let Item::Conformance(conf) = syntax.items.item(item_handle) else {
                return None;
            };
            let alias_matches = conf
                .alias
                .as_ref()
                .is_some_and(|alias| alias.as_str(syntax) == conformance_name);
            (alias_matches && conf.trait_name.as_str(syntax) == required_trait_name).then_some(conf)
        }) else {
            continue;
        };
        let conf_params = syntax.items.type_parameters(conformance.type_parameters);
        let conf_trait_args = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        for (&req_arg_ref, &conf_trait_arg_ref) in
            required_trait_arg_refs.iter().zip(conf_trait_args.iter())
        {
            // Resolve callee's required const arg (e.g. `Required` -> `call_type_args[0]`).
            let required_const_id = match syntax.type_references.type_reference(req_arg_ref) {
                TypeReferenceNode::Named(ident) => {
                    let req_name = ident.as_str(syntax);
                    callee_type_params
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == req_name)
                        .and_then(|ord| call_type_args.get(ord).copied())
                        .and_then(decode_spec_const_value)
                }
                TypeReferenceNode::ConstExpression(expr) => evaluate_const_expression_in_env(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    *expr,
                    false,
                    owner_symbol_id,
                    spec_const_env,
                ),
                _ => None,
            };
            // Resolve supplied conformance's trait arg (e.g. `Setting` -> `application.arguments[0]`).
            let supplied_const_id = match syntax.type_references.type_reference(conf_trait_arg_ref)
            {
                TypeReferenceNode::Named(ident) => {
                    let conf_param_name = ident.as_str(syntax);
                    conf_params
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == conf_param_name)
                        .and_then(|ord| application.arguments.get(ord))
                        .and_then(|supplied_arg| {
                            evaluate_static_const_arg(
                                supplied_arg,
                                syntax,
                                dense_index,
                                resolved,
                                typed,
                                index,
                                prepared,
                                spec_const_env,
                                owner_symbol_id,
                            )
                        })
                }
                TypeReferenceNode::ConstExpression(expr) => evaluate_const_expression_in_env(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    *expr,
                    false,
                    owner_symbol_id,
                    spec_const_env,
                ),
                _ => None,
            };
            if let (Some(req_id), Some(sup_id)) = (required_const_id, supplied_const_id)
                && !prepared.const_values_equal(req_id, sup_id)
            {
                return Some(PrepareRefusalKind::ConformanceMismatch);
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn collect_static_call_args(
    arguments: &[StaticMachineArgument],
    call_slot: Option<u32>,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    caller_type_params: &[syntax_trees::item::TypeParameter],
    active_spec_args: &[u32],
    spec_const_env: &[(&str, ConstValueId)],
    owner_symbol_id: u32,
    out: &mut Vec<u32>,
) {
    for (ordinal, static_arg) in arguments.iter().enumerate() {
        // Stage 03 interns the named implementation's descriptor by declaration
        // symbol. Reuse it for the specialization key, including forwarded calls.
        if let [name] = static_arg.path.as_ref()
            && let Some((symbol, _)) = resolved.static_conformance_argument(name.source_span())
        {
            if let Some(descriptor) = typed.symbol_type(symbol.zero_based_index() as u32) {
                out.push(descriptor.raw());
            } else {
                let span = name.source_span().span;
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::InvalidHandle,
                    span_start: span.start as u64,
                    span_end: span.end as u64,
                    related_symbol_id: symbol.raw(),
                    specialization: None,
                });
            }
            continue;
        }
        if let Some(application) =
            call_slot.and_then(|slot| typed.applied_call_argument(slot, ordinal as u32))
        {
            out.push(application.raw());
            continue;
        }
        if static_arg.type_reference.is_valid()
            && let TypeReferenceNode::Named(ident) = syntax
                .type_references
                .type_reference(static_arg.type_reference)
        {
            let raw_name = ident.as_str(syntax);
            let leaf_name = raw_name.rsplit("::").next().unwrap_or(raw_name);
            if let Some(&(_, const_id)) =
                spec_const_env.iter().find(|(param, _)| *param == leaf_name)
            {
                out.push(encode_spec_const_value(const_id));
                continue;
            }
            if let Some(const_id) =
                resolve_named_const_static_arg(leaf_name, syntax, dense_index, resolved, prepared)
            {
                out.push(encode_spec_const_value(const_id));
                continue;
            }
        }
        if static_arg.type_reference.is_valid()
            && matches!(
                syntax
                    .type_references
                    .type_reference(static_arg.type_reference),
                TypeReferenceNode::ConstExpression(_)
            )
            && let Some(const_id) = evaluate_static_const_arg(
                static_arg,
                syntax,
                dense_index,
                resolved,
                typed,
                index,
                prepared,
                spec_const_env,
                owner_symbol_id,
            )
        {
            out.push(encode_spec_const_value(const_id));
        } else if static_arg.type_reference.is_valid()
            && let Some(type_ref_slot) = dense_index.type_reference_slot(static_arg.type_reference)
            && let Some(arg_type) = typed.type_reference_type(type_ref_slot)
        {
            let concrete_arg = substitute_type_id(arg_type, typed, active_spec_args);
            out.push(concrete_arg);
        } else if let Some(const_literal) = &static_arg.const_literal {
            // Encode constant integer static arguments via `encode_spec_const_value` so
            // they never collide with `TypeId` slots and decode cleanly in Stage 05.
            if let Some(unsigned_val) = const_literal.value_u64() {
                let const_id = prepared.push_const_value(PreparedConstValue::Uint(unsigned_val));
                out.push(encode_spec_const_value(const_id));
            } else if let Some(signed_val) = const_literal.value_i64() {
                let const_id = prepared.push_const_value(PreparedConstValue::Int(signed_val));
                out.push(encode_spec_const_value(const_id));
            } else {
                out.push(1);
            }
        } else if let Some(last_ident) = static_arg.path.last() {
            let authored = last_ident.as_str(syntax);
            let name = resolved
                .static_conformances
                .iter()
                .find(|(span, _)| *span == last_ident.source_span())
                .and_then(|(_, symbol)| {
                    index
                        .conformance_methods
                        .iter()
                        .find(|record| record.conformance_symbol_id == symbol.raw())
                })
                .and_then(|record| match syntax.items.item(record.conformance_item) {
                    Item::Conformance(definition) => {
                        definition.alias.as_ref().map(|alias| alias.as_str(syntax))
                    }
                    _ => None,
                })
                .unwrap_or(authored);
            if let Some(&(_, const_id)) = spec_const_env.iter().find(|(param, _)| *param == name) {
                out.push(encode_spec_const_value(const_id));
            } else if let Some(resolved_arg) = resolve_static_type_argument_name(
                name,
                syntax,
                dense_index,
                typed,
                caller_type_params,
                active_spec_args,
            ) {
                out.push(resolved_arg);
            } else if let Some(const_id) =
                resolve_named_const_static_arg(name, syntax, dense_index, resolved, prepared)
            {
                out.push(encode_spec_const_value(const_id));
            } else {
                // Non-type static argument (const machine, named conformance, or runtime value
                // parameter such as `done_step`, `count`, `Canonical`): encode stably so
                // specialization keys remain distinct and arity matches `generic_param_count`.
                let mut hash: u32 = 2_166_136_261;
                for byte in name.as_bytes() {
                    hash ^= u32::from(*byte);
                    hash = hash.wrapping_mul(16_777_619);
                }
                out.push((hash & 0x3fff_ffff) | 0x4000_0000);
            }
        } else if static_arg.type_reference.is_valid() {
            // If this is an applied conformance type reference (e.g. `Selected<Base + 4>`,
            // `Second<Cell>`), encode its conformance alias with the same FNV-1a tag as bare
            // conformance names so `Implementation::method(...)` resolves it uniformly.
            let conformance_base =
                match syntax
                    .type_references
                    .type_reference(static_arg.type_reference)
                {
                    TypeReferenceNode::Generic { base_name, .. } => {
                        let raw = base_name.as_str(syntax);
                        let leaf = raw.rsplit("::").next().unwrap_or(raw);
                        index.conformance_methods.iter().any(|rec| {
                        matches!(
                            syntax.items.item(rec.conformance_item),
                            Item::Conformance(conf)
                                if conf.alias.as_ref().is_some_and(|a| a.as_str(syntax) == leaf)
                        )
                    }).then_some(leaf)
                    }
                    _ => None,
                };
            if let Some(name) = conformance_base {
                let mut hash: u32 = 2_166_136_261;
                for byte in name.as_bytes() {
                    hash ^= u32::from(*byte);
                    hash = hash.wrapping_mul(16_777_619);
                }
                out.push((hash & 0x3fff_ffff) | 0x4000_0000);
            } else {
                // Unlowered const-expression or type reference: encode by slot so arity is preserved.
                let slot = dense_index
                    .type_reference_slot(static_arg.type_reference)
                    .unwrap_or(1);
                out.push((slot & 0x3fff_ffff) | 0x4000_0000);
            }
        } else if static_arg.evidence_projection.is_some() || static_arg.application.is_some() {
            // Runtime value projection or applied static symbol argument (e.g. `held.count`):
            // encode stably by its selected member path so specialization arity is preserved.
            let mut hash: u32 = 2_166_136_261;
            for member in static_arg.selected_members(syntax) {
                for byte in member.as_str(syntax).as_bytes() {
                    hash ^= u32::from(*byte);
                    hash = hash.wrapping_mul(16_777_619);
                }
                hash ^= 0xff;
            }
            out.push((hash & 0x3fff_ffff) | 0x4000_0000);
        }
    }
}

fn resolve_named_const_static_arg(
    name: &str,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &mut PreparedSideTable,
) -> Option<ConstValueId> {
    let leaf_name = name.rsplit("::").next().unwrap_or(name);
    for &item_handle in &syntax.roots.items {
        let Item::Const(const_def) = syntax.items.item(item_handle) else {
            continue;
        };
        if const_def.name.as_str(syntax) != leaf_name {
            continue;
        }
        if let Some(sym_id) = resolved.item_symbol(dense_index, item_handle)
            && let Some(const_id) = prepared.symbol_const_id(sym_id.raw())
        {
            return Some(const_id);
        }
        if let ExpressionNode::Integer(lit) = syntax.expressions.expression(const_def.value()) {
            if let Some(unsigned_val) = lit.value_u64() {
                return Some(prepared.push_const_value(PreparedConstValue::Uint(unsigned_val)));
            }
            if let Some(signed_val) = lit.value_i64() {
                return Some(prepared.push_const_value(PreparedConstValue::Int(signed_val)));
            }
        }
        break;
    }
    None
}

fn resolve_static_type_argument_name(
    name: &str,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    caller_type_params: &[syntax_trees::item::TypeParameter],
    active_spec_args: &[u32],
) -> Option<u32> {
    if let Some(ordinal) = caller_type_params
        .iter()
        .position(|param| param.name.as_str(syntax) == name)
        && let Some(&concrete_type_id) = active_spec_args.get(ordinal)
        && concrete_type_id != NONE_SENTINEL
    {
        return Some(concrete_type_id);
    }
    if let Some(builtin) = builtin_type_id_from_name(name) {
        return Some(builtin.raw());
    }
    for &item_handle in &syntax.roots.items {
        let item_name = match syntax.items.item(item_handle) {
            Item::Data(data) => data.name.as_str(syntax),
            Item::Domain(domain) => domain.name.as_str(syntax),
            Item::TypeAlias(alias) => alias.name.as_str(syntax),
            _ => continue,
        };
        if item_name == name
            && let Some(item_slot) = dense_index.item_slot(item_handle)
            && let Some(type_id) = typed.item_type(item_slot)
        {
            return Some(type_id.raw());
        }
    }
    None
}

fn builtin_type_id_from_name(name: &str) -> Option<TypeId> {
    match name {
        "unit" | "()" => Some(TypeId::UNIT),
        "bool" => Some(TypeId::BOOL),
        "never" => Some(TypeId::NEVER),
        "str" => Some(TypeId::STR),
        "u8" => Some(TypeId::U8),
        "u16" => Some(TypeId::U16),
        "u32" => Some(TypeId::U32),
        "u64" => Some(TypeId::U64),
        "i8" => Some(TypeId::I8),
        "i16" => Some(TypeId::I16),
        "i32" => Some(TypeId::I32),
        "i64" => Some(TypeId::I64),
        "address" => Some(TypeId::ADDRESS),
        "usize" => Some(TypeId::USIZE),
        "isize" => Some(TypeId::ISIZE),
        "f32" => Some(TypeId::F32),
        "f64" => Some(TypeId::F64),
        _ => None,
    }
}

/// Substitutes a `TypeId` when it refers to a 1-based positional `GenericParam`
/// in `spec_args`, or when it is a compound wrapper (`Reference`, `Slice`, `Array`,
/// `PolicyInteger`) whose substituted form is already interned in `typed.type_pool`.
fn substitute_type_id(type_id: TypeId, typed: &TypedSideTable, spec_args: &[u32]) -> u32 {
    let Some(row) = typed.type_pool.row(type_id) else {
        return type_id.raw();
    };
    match row.kind {
        TypeKind::GenericParam => {
            let ordinal = row
                .data_first
                .checked_sub(1)
                .filter(|&ord| (ord as usize) < spec_args.len() && row.data_second == 0)
                .unwrap_or(row.data_second);
            if let Some(&concrete_type_id) = spec_args.get(ordinal as usize)
                && concrete_type_id != NONE_SENTINEL
                && (concrete_type_id & 0xC000_0000) == 0
            {
                return concrete_type_id;
            }
            type_id.raw()
        }
        TypeKind::Reference | TypeKind::Slice | TypeKind::Array | TypeKind::PolicyInteger => {
            let Some(inner_id) = TypeId::new(row.data_first) else {
                return type_id.raw();
            };
            let substituted_inner = substitute_type_id(inner_id, typed, spec_args);
            if substituted_inner == row.data_first {
                return type_id.raw();
            }
            // Read-only lookup for an already-interned concrete compound type.
            for (slot_index, existing) in typed.type_pool.rows.iter().enumerate() {
                if existing.kind == row.kind
                    && existing.data_first == substituted_inner
                    && existing.data_second == row.data_second
                    && existing.data_third == row.data_third
                {
                    return TypeId::from_zero_based(slot_index).raw();
                }
            }
            type_id.raw()
        }
        _ => type_id.raw(),
    }
}

/// Structurally infers an omitted static type or const-extent argument for `param_index`
/// by unifying the callee's formal parameter `TypeReference`s against the call's actual
/// value operand `TypeId`s (peeling `@T`, `@mutable Context`, `@[T]`, `[T; N]`, and
/// applied generic wrappers so e.g. `inspect_record_fields::<Subject, describe>(once(@mutable counts))`
/// binds `Context = Counts` rather than `@mutable Counts`).
fn infer_generic_argument_from_call(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    typed: &TypedSideTable,
    callee_machine: &Machine,
    param_index: usize,
    arg_handles: &[ExpressionHandle],
    active_spec_args: &[u32],
    inferred_call_args: &[u32],
) -> Option<u32> {
    let callee_type_params = syntax.items.type_parameters(callee_machine.type_parameters);
    let target_param_name = callee_type_params.get(param_index)?.name.as_str(syntax);
    let first_state_handle = *syntax.items.state_handles(callee_machine.states).first()?;
    let first_state = syntax.items.state(first_state_handle);
    let formal_params = syntax.items.state_parameters(first_state.parameters);

    for (&formal_handle, &arg_expr) in formal_params.iter().zip(arg_handles.iter()) {
        let formal = syntax.items.state_parameter(formal_handle);
        let Some(arg_slot) = dense_index.expression_slot(arg_expr) else {
            continue;
        };
        let Some(raw_arg_ty) = typed.expression_type(arg_slot) else {
            continue;
        };
        let actual_type_id = substitute_type_id(raw_arg_ty, typed, active_spec_args);
        if actual_type_id == NONE_SENTINEL {
            continue;
        }
        if let Some(inferred) = unify_type_param_from_reference(
            syntax,
            typed,
            target_param_name,
            formal.type_reference,
            actual_type_id,
            0,
        ) && inferred != NONE_SENTINEL
        {
            return Some(inferred);
        }
    }

    // Also infer trailing type or const-extent parameters from `requires` type equations
    // such as `requires Length == [u8; Capacity]` where `Length` is already bound in
    // `inferred_call_args`.
    infer_generic_argument_from_requires_equations(
        syntax,
        typed,
        callee_machine,
        target_param_name,
        inferred_call_args,
    )
}

// A named index in a generic instance refers to the constant declaration,
// not to the declaration's carrier type. Only evaluated symbols have a value.
fn named_const_index(
    typed: &TypedSideTable,
    prepared: &PreparedSideTable,
    argument: u32,
) -> Option<ConstValueId> {
    let row = typed.type_pool.row(TypeId::new(argument)?)?;
    if row.kind != TypeKind::Data {
        return None;
    }
    prepared.symbol_const_id(row.data_first)
}

fn infer_generic_argument_from_requires_equations(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    callee_machine: &Machine,
    target_param_name: &str,
    inferred_call_args: &[u32],
) -> Option<u32> {
    use syntax_trees::item::{CapabilityContractKind, ProofFact};

    if inferred_call_args.is_empty() {
        return None;
    }
    let callee_type_params = syntax.items.type_parameters(callee_machine.type_parameters);
    let mut worklist = Vec::new();
    for contract in syntax.items.capability_contracts(callee_machine.contracts) {
        if !matches!(contract.kind, CapabilityContractKind::Requires) {
            continue;
        }
        for fact in syntax.items.proof_facts(contract.facts) {
            if let ProofFact::Expression(expr_handle) = fact {
                worklist.push(*expr_handle);
            }
        }
    }
    while let Some(expr_handle) = worklist.pop() {
        let ExpressionNode::Binary(binary) = syntax.expressions.expression(expr_handle) else {
            continue;
        };
        if binary.operator == BinaryOperator::And {
            worklist.push(binary.right);
            worklist.push(binary.left);
            continue;
        }
        if binary.operator != BinaryOperator::Equal {
            continue;
        }
        for (param_side, ref_side) in [(binary.left, binary.right), (binary.right, binary.left)] {
            let ExpressionNode::Name { members, .. } = syntax.expressions.expression(param_side)
            else {
                continue;
            };
            let idents = syntax.expressions.identifier_path_members(*members);
            if idents.len() != 1 {
                continue;
            }
            let bound_name = idents[0].as_str(syntax);
            let Some(other_idx) = callee_type_params
                .iter()
                .position(|param| param.name.as_str(syntax) == bound_name)
            else {
                continue;
            };
            let Some(&bound_type_id) = inferred_call_args.get(other_idx) else {
                continue;
            };
            if bound_type_id == NONE_SENTINEL {
                continue;
            }
            let ExpressionNode::TypeExpression(type_ref) = syntax.expressions.expression(ref_side)
            else {
                continue;
            };
            if let Some(inferred) = unify_type_param_from_reference(
                syntax,
                typed,
                target_param_name,
                *type_ref,
                bound_type_id,
                0,
            ) && inferred != NONE_SENTINEL
            {
                return Some(inferred);
            }
        }
    }
    None
}

fn unify_type_param_from_reference(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    target_param_name: &str,
    type_reference: TypeReferenceHandle,
    actual_type_id: u32,
    depth: usize,
) -> Option<u32> {
    if depth > 16 || !type_reference.is_valid() || actual_type_id == NONE_SENTINEL {
        return None;
    }
    let actual_row = TypeId::new(actual_type_id).and_then(|id| typed.type_pool.row(id));
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(ident) => {
            (ident.as_str(syntax) == target_param_name).then_some(actual_type_id)
        }
        TypeReferenceNode::ConstExpression(expr) => {
            if let ExpressionNode::Name { members, .. } = syntax.expressions.expression(*expr) {
                let idents = syntax.expressions.identifier_path_members(*members);
                if idents.len() == 1 && idents[0].as_str(syntax) == target_param_name {
                    return Some(actual_type_id);
                }
            }
            None
        }
        TypeReferenceNode::Reference { referee, .. } => {
            let row = actual_row?;
            if row.kind == TypeKind::Reference {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    target_param_name,
                    *referee,
                    row.data_first,
                    depth + 1,
                );
            }
            if row.kind == TypeKind::Slice
                && let TypeReferenceNode::Slice { element_type } =
                    syntax.type_references.type_reference(*referee)
            {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    target_param_name,
                    *element_type,
                    row.data_first,
                    depth + 1,
                );
            }
            None
        }
        TypeReferenceNode::Slice { element_type } => {
            let row = actual_row?;
            if row.kind == TypeKind::Slice {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    target_param_name,
                    *element_type,
                    row.data_first,
                    depth + 1,
                );
            }
            if row.kind == TypeKind::Reference
                && let Some(inner_row) =
                    TypeId::new(row.data_first).and_then(|id| typed.type_pool.row(id))
                && inner_row.kind == TypeKind::Slice
            {
                return unify_type_param_from_reference(
                    syntax,
                    typed,
                    target_param_name,
                    *element_type,
                    inner_row.data_first,
                    depth + 1,
                );
            }
            None
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let row = actual_row?;
            if row.kind != TypeKind::Array {
                return None;
            }
            if let Some(found) = unify_type_param_from_reference(
                syntax,
                typed,
                target_param_name,
                *element_type,
                row.data_first,
                depth + 1,
            ) {
                return Some(found);
            }
            let length_param_name = match length {
                FixedArrayLength::ConstParameter(ident) => Some(ident.as_str(syntax)),
                FixedArrayLength::Expression(len_ref) => {
                    match syntax.type_references.type_reference(*len_ref) {
                        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
                        _ => None,
                    }
                }
                _ => None,
            };
            if length_param_name == Some(target_param_name)
                && let Some(actual_tid) = TypeId::new(actual_type_id)
                && let FixedArrayExtent::Literal(extent) = typed.type_pool.array_extent(actual_tid)
            {
                return Some((extent as u32).max(1));
            }
            None
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let row = actual_row?;
            if row.kind != TypeKind::GenericInstance {
                return None;
            }
            let arg_refs = syntax.type_references.type_reference_handles(*arguments);
            let actual_args = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            for (&arg_ref, &actual_arg) in arg_refs.iter().zip(actual_args.iter()) {
                if let Some(found) = unify_type_param_from_reference(
                    syntax,
                    typed,
                    target_param_name,
                    arg_ref,
                    actual_arg,
                    depth + 1,
                ) {
                    return Some(found);
                }
            }
            None
        }
        TypeReferenceNode::StaticSelection(selection) => {
            let application = selection.application.as_ref()?;
            let row = actual_row?;
            if row.kind != TypeKind::GenericInstance {
                return None;
            }
            let actual_args = typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            for (static_arg, &actual_arg) in application.arguments.iter().zip(actual_args.iter()) {
                if static_arg.type_reference.is_valid() {
                    if let Some(found) = unify_type_param_from_reference(
                        syntax,
                        typed,
                        target_param_name,
                        static_arg.type_reference,
                        actual_arg,
                        depth + 1,
                    ) {
                        return Some(found);
                    }
                } else if static_arg.path.len() == 1
                    && static_arg.path[0].as_str(syntax) == target_param_name
                {
                    return Some(actual_arg);
                }
            }
            None
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            let unwrapped = match actual_row {
                Some(row) if row.kind == TypeKind::PolicyInteger => row.data_first,
                _ => actual_type_id,
            };
            unify_type_param_from_reference(
                syntax,
                typed,
                target_param_name,
                *base_type,
                unwrapped,
                depth + 1,
            )
        }
        _ => None,
    }
}

// =============================================================================
// Read-only frozen SyntaxTrees traversal helpers
// =============================================================================

// Only omit calls when the same closed type comparison that lowering folds
// selects another arm. A dynamic guard still demands all possible targets.
fn specialized_type_guard(
    syntax: &SyntaxTrees,
    guard: ExpressionHandle,
    parameters: &[TypeParameter],
    arguments: &[u32],
) -> Option<bool> {
    let ExpressionNode::Binary(binary) = syntax.expressions.expression(guard) else {
        return None;
    };
    let resolve = |operand| {
        let ExpressionNode::Name {
            members,
            application: None,
        } = syntax.expressions.expression(operand)
        else {
            return None;
        };
        let [identifier] = syntax.expressions.identifier_path_members(*members) else {
            return None;
        };
        let name = identifier.as_str(syntax);
        if let Some(position) = parameters
            .iter()
            .position(|parameter| parameter.name.as_str(syntax) == name)
        {
            let argument = *arguments.get(position)?;
            if argument & 0xc000_0000 != 0 {
                return None;
            }
            return Some((TypeId::new(argument)?, true));
        }
        Some((builtin_type_id_from_name(name)?, false))
    };
    let (left, left_parameter) = resolve(binary.left)?;
    let (right, right_parameter) = resolve(binary.right)?;
    if !left_parameter && !right_parameter {
        return None;
    }
    match binary.operator {
        BinaryOperator::Equal => Some(left == right),
        BinaryOperator::NotEqual => Some(left != right),
        _ => None,
    }
}

fn visit_machine_expressions(
    syntax: &SyntaxTrees,
    machine: &Machine,
    default_body: Option<syntax_trees::item::MachineBody>,
    guard_value: &impl Fn(ExpressionHandle) -> Option<bool>,
    visit: &mut impl FnMut(ExpressionHandle),
) {
    if let Some(body) = default_body {
        for &statement in syntax.items.statements(body.statements) {
            visit_statement_expressions(syntax, statement, guard_value, visit);
        }
    }
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            visit_statement_expressions(syntax, statement_handle, guard_value, visit);
        }
    }
}

fn visit_statement_expressions(
    syntax: &SyntaxTrees,
    statement_handle: StatementHandle,
    guard_value: &impl Fn(ExpressionHandle) -> Option<bool>,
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
            if dispatch.subjects.is_empty() {
                for arm in &dispatch.arms {
                    let selected = match arm.guard {
                        TransitionGuardNode::Always => Some(true),
                        TransitionGuardNode::When(guard) => {
                            visit_expression_tree(syntax, guard, visit);
                            guard_value(guard)
                        }
                    };
                    if selected != Some(false)
                        && let Some(target) =
                            syntax.statements.transition_target(arm.target).expression()
                    {
                        visit_expression_tree(syntax, target, visit);
                    }
                    if selected == Some(true) {
                        break;
                    }
                }
                return;
            }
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
                visit_statement_expressions(syntax, statement, &|_| None, visit);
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

#[cfg(test)]
mod wide_integer_const_tests {
    use super::encode_wide_integer_literal;
    use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;

    fn landing(name: &str) -> IntegerLanding {
        IntegerLanding {
            landed_type: LandedIntegerType::from_name(name).expect("valid integer landing"),
            domain: ArithmeticDomain::Exact,
        }
    }

    #[test]
    fn encodes_wide_u128_and_i128_literals_and_rejects_narrow_or_overflowing_ones() {
        let opt_all_mask =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "1180591620717411303422")
                .expect("u128")
                .with_landing(landing("u128"));
        assert_eq!(
            encode_wide_integer_literal(&opt_all_mask, false, Some(128)).as_deref(),
            Some("i:1180591620717411303422")
        );
        assert_eq!(
            encode_wide_integer_literal(&opt_all_mask, false, None).as_deref(),
            Some("i:1180591620717411303422")
        );
        assert_eq!(
            encode_wide_integer_literal(&opt_all_mask, false, Some(64)),
            None
        );

        let u128_max = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "340282366920938463463374607431768211455",
        )
        .expect("u128 max")
        .with_landing(landing("u128"));
        assert_eq!(
            encode_wide_integer_literal(&u128_max, false, Some(128)).as_deref(),
            Some("u:340282366920938463463374607431768211455")
        );

        let i128_min = IntegerLiteral::from_parts(
            true,
            IntegerRadix::Decimal,
            "170141183460469231731687303715884105728",
        )
        .expect("i128 min")
        .with_landing(landing("i128"));
        assert_eq!(
            encode_wide_integer_literal(&i128_min, true, Some(128)).as_deref(),
            Some("i:-170141183460469231731687303715884105728")
        );

        let i128_pos_overflow = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "170141183460469231731687303715884105728",
        )
        .expect("i128 overflow")
        .with_landing(landing("i128"));
        assert_eq!(
            encode_wide_integer_literal(&i128_pos_overflow, true, Some(128)),
            None
        );

        let u96_overflow = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "79228162514264337593543950336",
        )
        .expect("2^96");
        assert_eq!(
            encode_wide_integer_literal(&u96_overflow, false, Some(96)),
            None
        );
    }
}

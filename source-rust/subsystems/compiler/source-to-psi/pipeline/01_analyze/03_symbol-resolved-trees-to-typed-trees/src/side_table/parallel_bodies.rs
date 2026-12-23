// Parallel `Item::Machine` body typing for Stage 03.
//
// After `type_declarations()` finishes, every declaration index and nominal table
// on `SideTableTyper` is frozen read-only. Top-level `Item::Machine` items have
// strictly disjoint expression, type-reference, statement, and nested-item slots,
// so chunks of top-level machines can be typed concurrently on `worker_budget`
// workers and replayed back into the main `TypedSideTable` in exact source order.
//
// Each worker writes into one flat `arena::Arena<BodyWrite>` log plus a local
// `TypePool` cloned once per worker from the post-declaration pool. After all
// chunks finish, `merge_worker_chunk` remaps any newly interned `TypeId`s
// bottom-up in source order (`base_rows_len..worker_pool.rows.len()`) and replays
// every `BodyWrite` and refusal deterministically.

use super::*;
use arena::{Arena, FlatFnvMap};
use typed_trees::side_table::{
    DomainQualification, TraitMethodId, TypePool, TypeRefusal, TypeRow, TypedSideTable,
};

#[derive(Clone, Copy, Default)]
pub(super) enum BodyWrite {
    #[default]
    None,
    ExpressionType {
        slot: u32,
        type_id: TypeId,
    },
    TypeReferenceType {
        slot: u32,
        type_id: TypeId,
    },
    LocalType {
        slot: u32,
        type_id: TypeId,
    },
    CarrierDomain {
        slot: u32,
        symbol: u32,
    },
    Coercion(CoercionEntry),
    MemberField {
        slot: u32,
        field_symbol: u32,
    },
    FieldApplication(FieldApplicationEntry),
    CallTarget {
        slot: u32,
        target_symbol: u32,
    },
    TraitMethod {
        slot: u32,
        method: TraitMethodId,
    },
    BindingReference {
        slot: u32,
        type_reference_slot: u32,
    },
    BuildMethod {
        slot: u32,
        method: language_core::build_operations::BuildFacetMethod,
    },
    Visitor(typed_trees::side_table::VisitorBinding),
    AppliedCallArgument {
        slot: u32,
        ordinal: u32,
        type_id: TypeId,
    },
    TraitDefaultCall(typed_trees::side_table::TraitDefaultCall),
    DomainQualification {
        slot: u32,
        qualification: DomainQualification,
    },
    SymbolType {
        symbol_slot: u32,
        type_id: TypeId,
    },
    ItemType {
        slot: u32,
        type_id: TypeId,
    },
    BuildOnlyMachine {
        slot: u32,
    },
}

pub(super) struct ParallelBodyOverlay<'input> {
    base_typed: &'input TypedSideTable,
    pub(super) writes: Arena<BodyWrite>,
    body_expr_types: FlatFnvMap<u32, TypeId>,
    body_type_ref_types: FlatFnvMap<u32, TypeId>,
    body_call_targets: FlatFnvMap<u32, u32>,
    body_binding_references: FlatFnvMap<u32, u32>,
    body_trait_methods: FlatFnvMap<u32, TraitMethodId>,
    typed_expressions: usize,
    lowered_type_refs: usize,
    local_bindings_indexed: usize,
    borrow_checks: usize,
}

impl<'input> ParallelBodyOverlay<'input> {
    fn new(base_typed: &'input TypedSideTable, estimated_writes: usize) -> Self {
        Self {
            base_typed,
            writes: Arena::with_capacity(estimated_writes),
            body_expr_types: FlatFnvMap::with_capacity(64),
            body_type_ref_types: FlatFnvMap::with_capacity(32),
            body_call_targets: FlatFnvMap::with_capacity(16),
            body_binding_references: FlatFnvMap::new(),
            body_trait_methods: FlatFnvMap::new(),
            typed_expressions: 0,
            lowered_type_refs: 0,
            local_bindings_indexed: 0,
            borrow_checks: 0,
        }
    }

    #[inline]
    fn begin_machine(&mut self) {
        self.body_expr_types.clear();
        self.body_type_ref_types.clear();
        self.body_call_targets.clear();
        self.body_binding_references.clear();
        self.body_trait_methods.clear();
    }
}

struct WorkerChunkOutput {
    type_pool: TypePool,
    writes: Arena<BodyWrite>,
    typed_expressions: usize,
    lowered_type_refs: usize,
    local_bindings_indexed: usize,
    borrow_checks: usize,
}

type WorkerChunkResult = (WorkerChunkOutput, Vec<TypeRefusal>, Vec<String>);

impl<'input> SideTableTyper<'input> {
    #[inline]
    pub(super) fn write_expression_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_expr_types.insert(slot, type_id);
            overlay
                .writes
                .append(BodyWrite::ExpressionType { slot, type_id });
            return;
        }
        let _ = self.typed.bind_expression_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_type_reference_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_type_ref_types.insert(slot, type_id);
            overlay
                .writes
                .append(BodyWrite::TypeReferenceType { slot, type_id });
            return;
        }
        let _ = self.typed.bind_type_reference_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_local_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(BodyWrite::LocalType { slot, type_id });
            return;
        }
        let _ = self.typed.bind_local_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_carrier_domain(&mut self, slot: u32, symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(BodyWrite::CarrierDomain { slot, symbol });
            return;
        }
        self.typed.bind_carrier_domain(slot, symbol);
    }

    #[inline]
    pub(super) fn write_coercion(&mut self, entry: CoercionEntry) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::Coercion(entry));
            return;
        }
        self.typed.record_coercion(entry);
    }

    #[inline]
    pub(super) fn write_member_field(&mut self, slot: u32, field_symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(BodyWrite::MemberField { slot, field_symbol });
            return;
        }
        self.typed.record_member_field(slot, field_symbol);
    }

    #[inline]
    pub(super) fn write_field_application(&mut self, entry: FieldApplicationEntry) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::FieldApplication(entry));
            return;
        }
        self.typed.record_field_application(entry);
    }

    #[inline]
    pub(super) fn write_call_target(&mut self, slot: u32, target_symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_call_targets.insert(slot, target_symbol);
            overlay.writes.append(BodyWrite::CallTarget {
                slot,
                target_symbol,
            });
            return;
        }
        self.typed.record_call_target(slot, target_symbol);
    }

    #[inline]
    pub(super) fn write_trait_method(&mut self, slot: u32, method: TraitMethodId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_trait_methods.insert(slot, method);
            overlay
                .writes
                .append(BodyWrite::TraitMethod { slot, method });
            return;
        }
        self.typed.record_trait_method(slot, method);
    }

    #[inline]
    pub(super) fn write_binding_reference(&mut self, slot: u32, type_reference_slot: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .body_binding_references
                .insert(slot, type_reference_slot);
            overlay.writes.append(BodyWrite::BindingReference {
                slot,
                type_reference_slot,
            });
            return;
        }
        self.typed
            .record_binding_reference(slot, type_reference_slot);
    }

    #[inline]
    pub(super) fn write_build_method(
        &mut self,
        slot: u32,
        method: language_core::build_operations::BuildFacetMethod,
    ) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(BodyWrite::BuildMethod { slot, method });
            return;
        }
        self.typed.record_build_method(slot, method);
    }

    #[inline]
    pub(super) fn write_visitor(&mut self, binding: typed_trees::side_table::VisitorBinding) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::Visitor(binding));
            return;
        }
        self.typed.record_visitors(binding);
    }

    #[inline]
    pub(super) fn write_applied_call_argument(&mut self, slot: u32, ordinal: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::AppliedCallArgument {
                slot,
                ordinal,
                type_id,
            });
            return;
        }
        self.typed
            .record_applied_call_argument(slot, ordinal, type_id);
    }

    #[inline]
    pub(super) fn write_trait_default_call(
        &mut self,
        call: typed_trees::side_table::TraitDefaultCall,
    ) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::TraitDefaultCall(call));
            return;
        }
        self.typed.record_trait_default_call(call);
    }

    #[inline]
    pub(super) fn write_domain_qualification(
        &mut self,
        slot: u32,
        qualification: DomainQualification,
    ) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.append(BodyWrite::DomainQualification {
                slot,
                qualification,
            });
            return;
        }
        self.typed.qualifications.bind_domain(slot, qualification);
    }

    #[inline]
    pub(super) fn bump_typed_expressions(&mut self) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.typed_expressions = overlay.typed_expressions.saturating_add(1);
            return;
        }
        self.typed.metrics.typed_expressions =
            self.typed.metrics.typed_expressions.saturating_add(1);
    }

    #[inline]
    pub(super) fn bump_lowered_type_refs(&mut self) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.lowered_type_refs = overlay.lowered_type_refs.saturating_add(1);
            return;
        }
        self.typed.metrics.lowered_type_refs =
            self.typed.metrics.lowered_type_refs.saturating_add(1);
    }

    #[inline]
    pub(super) fn bump_local_bindings_indexed(&mut self) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.local_bindings_indexed = overlay.local_bindings_indexed.saturating_add(1);
            return;
        }
        self.typed.metrics.local_bindings_indexed =
            self.typed.metrics.local_bindings_indexed.saturating_add(1);
    }

    #[inline]
    pub(super) fn bump_borrow_checks(&mut self) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.borrow_checks = overlay.borrow_checks.saturating_add(1);
            return;
        }
        self.typed.metrics.borrow_checks = self.typed.metrics.borrow_checks.saturating_add(1);
    }

    #[inline]
    pub(super) fn read_expression_type(&self, slot: u32) -> Option<TypeId> {
        if let Some(overlay) = &self.parallel_overlay {
            if let Some(&ty) = overlay.body_expr_types.get(slot) {
                return Some(ty);
            }
            return overlay.base_typed.expression_type(slot);
        }
        self.typed.expression_type(slot)
    }

    #[inline]
    pub(super) fn read_type_reference_type(&self, slot: u32) -> Option<TypeId> {
        if let Some(overlay) = &self.parallel_overlay {
            if let Some(&ty) = overlay.body_type_ref_types.get(slot) {
                return Some(ty);
            }
            return overlay.base_typed.type_reference_type(slot);
        }
        self.typed.type_reference_type(slot)
    }

    #[inline]
    pub(super) fn read_call_target(&self, slot: u32) -> Option<u32> {
        if let Some(overlay) = &self.parallel_overlay {
            if let Some(&target) = overlay.body_call_targets.get(slot) {
                return Some(target);
            }
            return overlay.base_typed.call_target_for_expression(slot);
        }
        self.typed.call_target_for_expression(slot)
    }

    #[inline]
    pub(super) fn read_projected_method(&self, member: u32) -> Option<TraitMethodId> {
        if let Some(overlay) = &self.parallel_overlay {
            return overlay.base_typed.projected_method(member);
        }
        self.typed.projected_method(member)
    }

    #[inline]
    pub(super) fn read_binding_reference(&self, slot: u32) -> Option<u32> {
        if let Some(overlay) = &self.parallel_overlay {
            if let Some(&reference) = overlay.body_binding_references.get(slot) {
                return Some(reference);
            }
            return overlay.base_typed.binding_reference(slot);
        }
        self.typed.binding_reference(slot)
    }

    #[inline]
    pub(super) fn read_trait_method(&self, slot: u32) -> Option<TraitMethodId> {
        if let Some(overlay) = &self.parallel_overlay {
            if let Some(&method) = overlay.body_trait_methods.get(slot) {
                return Some(method);
            }
            return overlay.base_typed.trait_method(slot);
        }
        self.typed.trait_method(slot)
    }

    fn machine_work_weight(&self, machine: &Machine) -> usize {
        let mut weight = 1usize;
        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            weight = weight.saturating_add(state.statements.len().saturating_mul(4));
            weight = weight.saturating_add(state.parameters.len());
            weight = weight.saturating_add(state.contracts.len().saturating_mul(2));
        }
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested) = self.ast.items.item(nested_handle) {
                weight = weight.saturating_add(self.machine_work_weight(nested));
            }
        }
        weight
    }

    fn worker_typer_from<'w>(
        base: &'w SideTableTyper<'input>,
        estimated_writes: usize,
    ) -> SideTableTyper<'w>
    where
        'input: 'w,
    {
        let mut worker_typed = TypedSideTable::default();
        worker_typed.type_pool = base.typed.type_pool.clone();
        worker_typed.symbol_types = base.typed.symbol_types.clone();
        worker_typed.item_types = base.typed.item_types.clone();
        worker_typed.qualifications = base.typed.qualifications.clone();

        SideTableTyper {
            refusal_messages: Vec::new(),
            unrestricted_boundary_parameters: Vec::new(),
            receiving: refusals::ReceivingContext::default(),
            last_builtin_truth_comparison: None,
            root_by_symbol: base.root_by_symbol.clone(),
            deferred_body_symbol_set: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.deferred_body_symbol_set,
            )),
            domains_by_source: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.domains_by_source,
            )),
            ast: base.ast,
            dense_index: base.dense_index,
            resolved: base.resolved,
            typed: worker_typed,
            parallel_overlay: Some(ParallelBodyOverlay::new(&base.typed, estimated_writes)),
            data_names: base.data_names.clone(),
            data_symbols_by_name: base.data_symbols_by_name.clone(),
            data_symbols_by_source_name: base.data_symbols_by_source_name.clone(),
            empty_data: DeclarationTable(std::borrow::Cow::Borrowed(&base.empty_data)),
            data_sources: DeclarationTable(std::borrow::Cow::Borrowed(&base.data_sources)),
            machine_satisfies: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.machine_satisfies,
            )),
            callback_applications: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.callback_applications,
            )),
            const_param_callable_requirements: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.const_param_callable_requirements,
            )),
            data_fields: base.data_fields.clone(),
            data_field_by_name: base.data_field_by_name.clone(),
            data_field_by_position: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.data_field_by_position,
            )),
            data_variants: base.data_variants.clone(),
            data_variant_by_name: base.data_variant_by_name.clone(),
            data_variant_by_ordinal: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.data_variant_by_ordinal,
            )),
            data_variant_counts: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.data_variant_counts,
            )),
            generic_params: DeclarationTable(std::borrow::Cow::Borrowed(&base.generic_params)),
            active_generic_params: Vec::new(),
            type_aliases: DeclarationTable(std::borrow::Cow::Borrowed(&base.type_aliases)),
            active_alias_stack: Vec::new(),
            active_const_param_values: Vec::new(),
            boolean_family: base.boolean_family,
            positive_widths: DeclarationTable(std::borrow::Cow::Borrowed(&base.positive_widths)),
            type_argument_depth: 0,
            type_lowering_depth: 0,
            type_argument_owner: None,
            conformance_owners: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.conformance_owners,
            )),
            attached_methods: DeclarationTable(std::borrow::Cow::Borrowed(&base.attached_methods)),
            active_machine_states: Vec::new(),
            local_bindings: Vec::new(),
            local_borrow_bindings: Vec::new(),
            trait_schemas: DeclarationTable(std::borrow::Cow::Borrowed(&base.trait_schemas)),
            trait_schema_by_symbol: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.trait_schema_by_symbol,
            )),
            conformance_keys: DeclarationTable(std::borrow::Cow::Borrowed(&base.conformance_keys)),
            conformance_member_types: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.conformance_member_types,
            )),
            conformance_identities: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.conformance_identities,
            )),
            pending_operational_refinement_checks: Vec::new(),
            pending_selection_checks: Vec::new(),
            pending_data_implementations: None,
            domain_carrier_types: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.domain_carrier_types,
            )),
            domain_index_param_symbols: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.domain_index_param_symbols,
            )),
            owner_lifetime_counts: base.owner_lifetime_counts.clone(),
            active_lifetimes: Vec::new(),
            state_parameter_lifetimes: Vec::new(),
            state_binding_type_refs: Vec::new(),
            state_opened_packages: Vec::new(),
            state_return_lifetime: None,
            state_return_type_ref: TypeReferenceHandle::invalid(),
            state_return_has_declared_lifetime: false,
            const_values_by_symbol: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.const_values_by_symbol,
            )),
            const_symbols: base.const_symbols.clone(),
            inferred_constants: Vec::new(),
            constant_depth: 0,
            case_type_equations: Vec::new(),
            active_type_equations: Vec::new(),
            active_const_equations: Vec::new(),
            active_carrier_families: Vec::new(),
            active_match_variants: Vec::new(),
            state_domain_constraints: Vec::new(),
            top_level_machines: base.top_level_machines.clone(),
            top_level_machine_by_source_name: base.top_level_machine_by_source_name.clone(),
            top_level_machine_by_name: base.top_level_machine_by_name.clone(),
            top_level_machine_by_symbol: base.top_level_machine_by_symbol.clone(),
            operator_machines: base.operator_machines.clone(),
            callback_generic_owners: DeclarationTable(std::borrow::Cow::Borrowed(
                &base.callback_generic_owners,
            )),
            in_contract: false,
            in_cast_run: false,
        }
    }

    pub(super) fn type_machine_bodies_parallel(
        &mut self,
        machines: &[(ItemHandle, &'input Machine, Option<SymbolId>)],
    ) {
        let worker_count = worker_budget::current_workers().min(machines.len());
        let weights: Vec<usize> = machines
            .iter()
            .map(|&(_, machine, _)| self.machine_work_weight(machine))
            .collect();
        let total_weight: usize = weights.iter().sum();
        let target_weight = total_weight.div_ceil(worker_count.max(1)).max(1);
        let mut ranges: Vec<std::ops::Range<usize>> = Vec::with_capacity(worker_count);
        let mut start = 0usize;
        let mut running_weight = 0usize;
        for (index, &weight) in weights.iter().enumerate() {
            running_weight = running_weight.saturating_add(weight);
            let remaining_workers = worker_count.saturating_sub(ranges.len() + 1);
            let remaining_items = machines.len().saturating_sub(index + 1);
            if remaining_workers > 0
                && (running_weight >= target_weight || remaining_items <= remaining_workers)
            {
                ranges.push(start..(index + 1));
                start = index + 1;
                running_weight = 0;
            }
        }
        if start < machines.len() {
            ranges.push(start..machines.len());
        }

        let base_rows_len = self.typed.type_pool.rows.len();
        let outputs: Vec<Option<WorkerChunkResult>> = {
            let base: &SideTableTyper<'input> = self;
            let mut results: Vec<Option<WorkerChunkResult>> =
                (0..ranges.len()).map(|_| None).collect();
            worker_budget::scope(|scope| {
                for (range, slot) in ranges.iter().zip(results.iter_mut()) {
                    let chunk = &machines[range.clone()];
                    let chunk_weight: usize = weights[range.clone()].iter().sum();
                    scope.spawn(move |_| {
                        let mut worker = Self::worker_typer_from(base, chunk_weight * 4);
                        for &(_, machine, symbol) in chunk {
                            if let Some(overlay) = &mut worker.parallel_overlay {
                                overlay.begin_machine();
                            }
                            worker.type_machine_body(machine, symbol);
                        }
                        let overlay = worker
                            .parallel_overlay
                            .take()
                            .expect("parallel worker owns overlay");
                        *slot = Some((
                            WorkerChunkOutput {
                                type_pool: worker.typed.type_pool,
                                writes: overlay.writes,
                                typed_expressions: overlay.typed_expressions,
                                lowered_type_refs: overlay.lowered_type_refs,
                                local_bindings_indexed: overlay.local_bindings_indexed,
                                borrow_checks: overlay.borrow_checks,
                            },
                            worker.typed.type_refusals,
                            worker.refusal_messages,
                        ));
                    });
                }
            });
            results
        };

        let mut remap = Vec::new();
        let mut scratch_ids = Vec::new();
        let mut scratch_raws = Vec::new();
        for (output, refusals, refusal_messages) in outputs.into_iter().flatten() {
            self.merge_worker_chunk(
                base_rows_len,
                output,
                refusals,
                refusal_messages,
                &mut remap,
                &mut scratch_ids,
                &mut scratch_raws,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn merge_worker_chunk(
        &mut self,
        base_rows_len: usize,
        output: WorkerChunkOutput,
        refusals: Vec<TypeRefusal>,
        refusal_messages: Vec<String>,
        remap: &mut Vec<u32>,
        scratch_ids: &mut Vec<TypeId>,
        scratch_raws: &mut Vec<u32>,
    ) {
        let has_new_types = output.type_pool.rows.len() > base_rows_len;
        if has_new_types {
            remap_worker_type_pool(
                &mut self.typed.type_pool,
                &output.type_pool,
                base_rows_len,
                remap,
                scratch_ids,
                scratch_raws,
            );
        }
        let map_id = |type_id: TypeId| -> TypeId {
            if !has_new_types || type_id.zero_based_index() < base_rows_len {
                type_id
            } else {
                TypeId::new(remap[type_id.zero_based_index() - base_rows_len])
                    .expect("remapped type id is nonzero")
            }
        };

        for &write in output.writes.storage_view().items {
            match write {
                BodyWrite::None => {}
                BodyWrite::ExpressionType { slot, type_id } => {
                    let _ = self.typed.bind_expression_type(slot, map_id(type_id));
                }
                BodyWrite::TypeReferenceType { slot, type_id } => {
                    let _ = self.typed.bind_type_reference_type(slot, map_id(type_id));
                }
                BodyWrite::LocalType { slot, type_id } => {
                    let _ = self.typed.bind_local_type(slot, map_id(type_id));
                }
                BodyWrite::CarrierDomain { slot, symbol } => {
                    self.typed.bind_carrier_domain(slot, symbol);
                }
                BodyWrite::Coercion(entry) => {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: entry.expression_slot,
                        kind: entry.kind,
                        source_type: map_id(entry.source_type),
                        target_type: map_id(entry.target_type),
                    });
                }
                BodyWrite::MemberField { slot, field_symbol } => {
                    self.typed.record_member_field(slot, field_symbol);
                }
                BodyWrite::FieldApplication(entry) => {
                    self.typed.record_field_application(FieldApplicationEntry {
                        receiver_type: map_id(entry.receiver_type),
                        field_symbol: entry.field_symbol,
                        field_type: map_id(entry.field_type),
                    });
                }
                BodyWrite::CallTarget {
                    slot,
                    target_symbol,
                } => {
                    self.typed.record_call_target(slot, target_symbol);
                }
                BodyWrite::TraitMethod { slot, method } => {
                    self.typed.record_trait_method(slot, method);
                }
                BodyWrite::BindingReference {
                    slot,
                    type_reference_slot,
                } => {
                    self.typed
                        .record_binding_reference(slot, type_reference_slot);
                }
                BodyWrite::BuildMethod { slot, method } => {
                    self.typed.record_build_method(slot, method);
                }
                BodyWrite::Visitor(binding) => {
                    self.typed.record_visitors(binding);
                }
                BodyWrite::AppliedCallArgument {
                    slot,
                    ordinal,
                    type_id,
                } => {
                    self.typed
                        .record_applied_call_argument(slot, ordinal, map_id(type_id));
                }
                BodyWrite::TraitDefaultCall(call) => {
                    self.typed.record_trait_default_call(
                        typed_trees::side_table::TraitDefaultCall {
                            expression_slot: call.expression_slot,
                            conformance_symbol: call.conformance_symbol,
                            trait_application: map_id(call.trait_application),
                            signature_index: call.signature_index,
                            member_index: call.member_index,
                        },
                    );
                }
                BodyWrite::DomainQualification {
                    slot,
                    qualification,
                } => {
                    self.typed.qualifications.bind_domain(slot, qualification);
                }
                BodyWrite::SymbolType {
                    symbol_slot,
                    type_id,
                } => {
                    let mapped = map_id(type_id);
                    let slot = symbol_slot as usize;
                    self.typed.symbol_types.ensure_slot_capacity(slot + 1);
                    if self.typed.sym_storage_usage.len() <= slot {
                        self.typed.sym_storage_usage.resize(slot + 1, 0);
                    }
                    let _ = self.typed.bind_symbol_type(symbol_slot, mapped);
                }
                BodyWrite::ItemType { slot, type_id } => {
                    let _ = self.typed.bind_item_type(slot, map_id(type_id));
                }
                BodyWrite::BuildOnlyMachine { slot } => {
                    self.typed.record_build_only_machine(slot);
                }
            }
        }
        for (refusal, message) in refusals.into_iter().zip(refusal_messages) {
            self.refusal_messages.push(message);
            self.typed.record_refusal(TypeRefusal {
                kind: refusal.kind,
                span: refusal.span,
                expected_type: refusal.expected_type.map(map_id),
                found_type: refusal.found_type.map(map_id),
            });
        }
        self.typed.metrics.typed_expressions = self
            .typed
            .metrics
            .typed_expressions
            .saturating_add(u32::try_from(output.typed_expressions).unwrap_or(u32::MAX));
        self.typed.metrics.lowered_type_refs = self
            .typed
            .metrics
            .lowered_type_refs
            .saturating_add(u32::try_from(output.lowered_type_refs).unwrap_or(u32::MAX));
        self.typed.metrics.local_bindings_indexed = self
            .typed
            .metrics
            .local_bindings_indexed
            .saturating_add(u32::try_from(output.local_bindings_indexed).unwrap_or(u32::MAX));
        self.typed.metrics.borrow_checks = self
            .typed
            .metrics
            .borrow_checks
            .saturating_add(u32::try_from(output.borrow_checks).unwrap_or(u32::MAX));
    }

    pub(super) fn type_machine_declarations_parallel(
        &mut self,
        machines: &[(&'input Machine, Option<SymbolId>, Option<u32>)],
    ) {
        type DeclChunkResult = (
            WorkerChunkOutput,
            Vec<TypeRefusal>,
            Vec<String>,
            Vec<generics::GenericParamEntry>,
            Vec<((u32, u32), u32)>,
            Vec<(u32, u32)>,
            Vec<(TypeReferenceHandle, Vec<TypeId>)>,
            Vec<(SymbolId, SymbolId, String, Vec<TypeId>, CallbackLifetimes)>,
            Vec<(u32, u32, TraitMethodId, Vec<TypeId>)>,
            Vec<OperatorMachine>,
            Vec<AttachedMethodEntry>,
            Vec<(Option<u32>, Option<SymbolId>, TypeId)>,
        );

        let worker_count = worker_budget::current_workers().min(machines.len());
        let base_chunk = machines.len() / worker_count;
        let remainder = machines.len() % worker_count;
        let mut ranges: Vec<std::ops::Range<usize>> = Vec::with_capacity(worker_count);
        let mut cursor = 0usize;
        for chunk_index in 0..worker_count {
            let len = base_chunk + usize::from(chunk_index < remainder);
            if len == 0 {
                continue;
            }
            ranges.push(cursor..cursor + len);
            cursor += len;
        }

        let base_rows_len = self.typed.type_pool.rows.len();
        let base_gp_len = self.generic_params.len();
        let outputs: Vec<Option<DeclChunkResult>> = {
            let base: &SideTableTyper<'input> = self;
            let mut results: Vec<Option<DeclChunkResult>> =
                (0..ranges.len()).map(|_| None).collect();
            worker_budget::scope(|scope| {
                for (range, slot) in ranges.iter().zip(results.iter_mut()) {
                    let chunk = &machines[range.clone()];
                    scope.spawn(move |_| {
                        let mut worker = Self::worker_typer_from(base, chunk.len() * 8);
                        worker.positive_widths = DeclarationTable::default();
                        worker.callback_applications = DeclarationTable::default();
                        worker.machine_satisfies = DeclarationTable::default();
                        worker.const_param_callable_requirements = DeclarationTable::default();
                        worker.callback_generic_owners = DeclarationTable::default();
                        worker.attached_methods = DeclarationTable::default();
                        worker.top_level_machines = Vec::new();
                        worker.top_level_machine_by_source_name = DeclarationNames::new();
                        worker.top_level_machine_by_name = DeclarationNames::new();
                        worker.top_level_machine_by_symbol = FlatFnvMap::new();
                        worker.operator_machines = Vec::new();

                        for &(machine, symbol, item_slot) in chunk {
                            worker.type_machine_declaration(machine, symbol, item_slot);
                        }
                        let overlay = worker
                            .parallel_overlay
                            .take()
                            .expect("parallel worker owns overlay");
                        let new_gp = match worker.generic_params.0 {
                            std::borrow::Cow::Owned(mut owned) => owned.drain_from(base_gp_len),
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_cb_owners = match worker.callback_generic_owners.0 {
                            std::borrow::Cow::Owned(owned) => {
                                owned.iter().map(|&(k, v)| (k, v)).collect()
                            }
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_pos_widths = match worker.positive_widths.0 {
                            std::borrow::Cow::Owned(owned) => {
                                owned.iter().map(|&(k, v)| (k, v)).collect()
                            }
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_cb_apps = match worker.callback_applications.0 {
                            std::borrow::Cow::Owned(owned) => owned,
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_satisfies = match worker.machine_satisfies.0 {
                            std::borrow::Cow::Owned(owned) => owned,
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_const_reqs = match worker.const_param_callable_requirements.0 {
                            std::borrow::Cow::Owned(owned) => owned,
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_attached = match worker.attached_methods.0 {
                            std::borrow::Cow::Owned(owned) => owned.entries,
                            std::borrow::Cow::Borrowed(_) => Vec::new(),
                        };
                        let new_top_level: Vec<(Option<u32>, Option<SymbolId>, TypeId)> = worker
                            .top_level_machines
                            .into_iter()
                            .map(|registered| {
                                (
                                    registered.item_slot,
                                    registered.symbol,
                                    registered.signature,
                                )
                            })
                            .collect();
                        *slot = Some((
                            WorkerChunkOutput {
                                type_pool: worker.typed.type_pool,
                                writes: overlay.writes,
                                typed_expressions: overlay.typed_expressions,
                                lowered_type_refs: overlay.lowered_type_refs,
                                local_bindings_indexed: overlay.local_bindings_indexed,
                                borrow_checks: overlay.borrow_checks,
                            },
                            worker.typed.type_refusals,
                            worker.refusal_messages,
                            new_gp,
                            new_cb_owners,
                            new_pos_widths,
                            new_cb_apps,
                            new_satisfies,
                            new_const_reqs,
                            worker.operator_machines,
                            new_attached,
                            new_top_level,
                        ));
                    });
                }
            });
            results
        };

        let mut remap = Vec::new();
        let mut scratch_ids = Vec::new();
        let mut scratch_raws = Vec::new();
        for (
            output,
            refusals,
            refusal_messages,
            new_gp,
            new_cb_owners,
            new_pos_widths,
            new_cb_apps,
            new_satisfies,
            new_const_reqs,
            new_operators,
            new_attached,
            new_top_level,
        ) in outputs.into_iter().flatten()
        {
            let has_new_types = output.type_pool.rows.len() > base_rows_len;
            if has_new_types {
                remap_worker_type_pool(
                    &mut self.typed.type_pool,
                    &output.type_pool,
                    base_rows_len,
                    &mut remap,
                    &mut scratch_ids,
                    &mut scratch_raws,
                );
            }
            let map_id = |type_id: TypeId| -> TypeId {
                if !has_new_types || type_id.zero_based_index() < base_rows_len {
                    type_id
                } else {
                    TypeId::new(remap[type_id.zero_based_index() - base_rows_len])
                        .expect("remapped type id is nonzero")
                }
            };

            for &write in output.writes.storage_view().items {
                match write {
                    BodyWrite::None => {}
                    BodyWrite::ExpressionType { slot, type_id } => {
                        let _ = self.typed.bind_expression_type(slot, map_id(type_id));
                    }
                    BodyWrite::TypeReferenceType { slot, type_id } => {
                        let _ = self.typed.bind_type_reference_type(slot, map_id(type_id));
                    }
                    BodyWrite::LocalType { slot, type_id } => {
                        let _ = self.typed.bind_local_type(slot, map_id(type_id));
                    }
                    BodyWrite::CarrierDomain { slot, symbol } => {
                        self.typed.bind_carrier_domain(slot, symbol);
                    }
                    BodyWrite::Coercion(entry) => {
                        self.typed.record_coercion(CoercionEntry {
                            expression_slot: entry.expression_slot,
                            kind: entry.kind,
                            source_type: map_id(entry.source_type),
                            target_type: map_id(entry.target_type),
                        });
                    }
                    BodyWrite::MemberField { slot, field_symbol } => {
                        self.typed.record_member_field(slot, field_symbol);
                    }
                    BodyWrite::FieldApplication(entry) => {
                        self.typed.record_field_application(FieldApplicationEntry {
                            receiver_type: map_id(entry.receiver_type),
                            field_symbol: entry.field_symbol,
                            field_type: map_id(entry.field_type),
                        });
                    }
                    BodyWrite::CallTarget {
                        slot,
                        target_symbol,
                    } => {
                        self.typed.record_call_target(slot, target_symbol);
                    }
                    BodyWrite::TraitMethod { slot, method } => {
                        self.typed.record_trait_method(slot, method);
                    }
                    BodyWrite::BindingReference {
                        slot,
                        type_reference_slot,
                    } => {
                        self.typed
                            .record_binding_reference(slot, type_reference_slot);
                    }
                    BodyWrite::BuildMethod { slot, method } => {
                        self.typed.record_build_method(slot, method);
                    }
                    BodyWrite::Visitor(binding) => {
                        self.typed.record_visitors(binding);
                    }
                    BodyWrite::AppliedCallArgument {
                        slot,
                        ordinal,
                        type_id,
                    } => {
                        self.typed
                            .record_applied_call_argument(slot, ordinal, map_id(type_id));
                    }
                    BodyWrite::TraitDefaultCall(call) => {
                        self.typed.record_trait_default_call(
                            typed_trees::side_table::TraitDefaultCall {
                                expression_slot: call.expression_slot,
                                conformance_symbol: call.conformance_symbol,
                                trait_application: map_id(call.trait_application),
                                signature_index: call.signature_index,
                                member_index: call.member_index,
                            },
                        );
                    }
                    BodyWrite::DomainQualification {
                        slot,
                        qualification,
                    } => {
                        self.typed.qualifications.bind_domain(slot, qualification);
                    }
                    BodyWrite::SymbolType {
                        symbol_slot,
                        type_id,
                    } => {
                        let mapped = map_id(type_id);
                        let slot = symbol_slot as usize;
                        self.typed.symbol_types.ensure_slot_capacity(slot + 1);
                        if self.typed.sym_storage_usage.len() <= slot {
                            self.typed.sym_storage_usage.resize(slot + 1, 0);
                        }
                        let _ = self.typed.bind_symbol_type(symbol_slot, mapped);
                    }
                    BodyWrite::ItemType { slot, type_id } => {
                        let _ = self.typed.bind_item_type(slot, map_id(type_id));
                    }
                    BodyWrite::BuildOnlyMachine { slot } => {
                        self.typed.record_build_only_machine(slot);
                    }
                }
            }
            for mut entry in new_gp {
                entry.const_type = entry.const_type.map(map_id);
                self.generic_params.push(entry);
            }
            for (key, value) in new_cb_owners {
                self.callback_generic_owners.insert(key, value);
            }
            for (symbol, owner) in new_pos_widths {
                self.positive_widths.insert(symbol, owner);
            }
            for (handle, mut args) in new_cb_apps {
                for arg in &mut args {
                    *arg = map_id(*arg);
                }
                self.callback_applications.push((handle, args));
            }
            for (sym, req, req_name, mut args, lifetimes) in new_satisfies {
                for arg in &mut args {
                    *arg = map_id(*arg);
                }
                self.machine_satisfies
                    .push((sym, req, req_name, args, lifetimes));
            }
            for (owner, index, method, mut args) in new_const_reqs {
                for arg in &mut args {
                    *arg = map_id(*arg);
                }
                self.const_param_callable_requirements
                    .push((owner, index, method, args));
            }
            for mut op in new_operators {
                op.machine_type = map_id(op.machine_type);
                self.operator_machines.push(op);
            }
            for mut method in new_attached {
                method.signature_type = map_id(method.signature_type);
                self.attached_methods.push(method);
            }
            for (item_slot, sym, signature) in new_top_level {
                let Some(slot) = item_slot else {
                    continue;
                };
                let Some(item_handle) = self.dense_index.items.handle_at(slot as usize) else {
                    continue;
                };
                let Item::Machine(declaration) = self.ast.items.item(item_handle) else {
                    continue;
                };
                let mapped_signature = map_id(signature);
                let machine_source_id = declaration.name.source_span().source_id;
                let machine_name = declaration.name.as_str(self.ast);
                let machine_index = self.top_level_machines.len();
                self.top_level_machines.push(RegisteredMachine {
                    item_slot,
                    declaration,
                    symbol: sym,
                    signature: mapped_signature,
                });
                self.top_level_machine_by_source_name.insert(
                    machine_source_id.0 as u32,
                    machine_name,
                    machine_index,
                );
                let global_scope = 0u32;
                self.top_level_machine_by_name
                    .insert(global_scope, machine_name, machine_index);
                if let Some(sym) = sym {
                    self.top_level_machine_by_symbol
                        .insert(sym.raw(), machine_index);
                }
            }
            for (refusal, message) in refusals.into_iter().zip(refusal_messages) {
                self.refusal_messages.push(message);
                self.typed.record_refusal(TypeRefusal {
                    kind: refusal.kind,
                    span: refusal.span,
                    expected_type: refusal.expected_type.map(map_id),
                    found_type: refusal.found_type.map(map_id),
                });
            }
            self.typed.metrics.typed_expressions = self
                .typed
                .metrics
                .typed_expressions
                .saturating_add(u32::try_from(output.typed_expressions).unwrap_or(u32::MAX));
            self.typed.metrics.lowered_type_refs = self
                .typed
                .metrics
                .lowered_type_refs
                .saturating_add(u32::try_from(output.lowered_type_refs).unwrap_or(u32::MAX));
            self.typed.metrics.local_bindings_indexed =
                self.typed.metrics.local_bindings_indexed.saturating_add(
                    u32::try_from(output.local_bindings_indexed).unwrap_or(u32::MAX),
                );
            self.typed.metrics.borrow_checks = self
                .typed
                .metrics
                .borrow_checks
                .saturating_add(u32::try_from(output.borrow_checks).unwrap_or(u32::MAX));
        }
    }
}

fn remap_worker_type_pool(
    dest: &mut TypePool,
    source: &TypePool,
    base_rows_len: usize,
    remap: &mut Vec<u32>,
    scratch_ids: &mut Vec<TypeId>,
    scratch_raws: &mut Vec<u32>,
) {
    let new_count = source.rows.len() - base_rows_len;
    remap.clear();
    remap.reserve(new_count);
    let map_raw = |raw: u32, remap: &[u32]| -> u32 {
        if raw == 0 || (raw as usize) <= base_rows_len {
            raw
        } else {
            remap[(raw as usize) - 1 - base_rows_len]
        }
    };
    let map_id = |raw: u32, remap: &[u32]| -> TypeId {
        TypeId::new(map_raw(raw, remap)).expect("remapped child type id is nonzero")
    };

    for &row in &source.rows[base_rows_len..] {
        let mapped = match row {
            TypeRow {
                kind:
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::Data
                    | TypeKind::GenericParam
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger,
                data_first,
                data_second,
                data_third,
            } => dest.intern(row.kind, data_first, data_second, data_third),
            TypeRow {
                kind: TypeKind::ConstInteger,
                data_first,
                data_second,
                data_third,
            } => dest.intern(
                TypeKind::ConstInteger,
                map_raw(data_first, remap),
                data_second,
                data_third,
            ),
            TypeRow {
                kind: TypeKind::Reference,
                data_first,
                data_second,
                data_third: _,
            } => dest.intern_reference(map_id(data_first, remap), data_second),
            TypeRow {
                kind: TypeKind::Slice,
                data_first,
                data_second: _,
                data_third: _,
            } => dest.intern_slice(map_id(data_first, remap)),
            TypeRow {
                kind: TypeKind::Array,
                data_first,
                data_second,
                data_third: _,
            } => {
                let extent = source
                    .array_extents
                    .get((data_second.saturating_sub(1)) as usize)
                    .copied()
                    .unwrap_or(FixedArrayExtent::Missing);
                dest.intern_array(map_id(data_first, remap), extent)
                    .unwrap_or(TypeId::UNIT)
            }
            TypeRow {
                kind: TypeKind::Tuple,
                data_first,
                data_second,
                data_third: _,
            } => {
                scratch_ids.clear();
                for &raw in source.arguments_slice(data_first, data_second) {
                    scratch_ids.push(map_id(raw, remap));
                }
                dest.intern_tuple(scratch_ids)
            }
            TypeRow {
                kind: TypeKind::GenericInstance,
                data_first,
                data_second,
                data_third,
            } => {
                scratch_raws.clear();
                for &raw in source.arguments_slice(data_second, data_third) {
                    scratch_raws.push(map_raw(raw, remap));
                }
                dest.intern_generic_instance(data_first, scratch_raws)
            }
            TypeRow {
                kind: TypeKind::Machine,
                data_first,
                data_second,
                data_third,
            } => {
                scratch_ids.clear();
                for &raw in source.arguments_slice(data_first, data_second) {
                    scratch_ids.push(map_id(raw, remap));
                }
                dest.intern_machine(scratch_ids, map_id(data_third, remap))
            }
        };
        remap.push(mapped.raw());
    }
}

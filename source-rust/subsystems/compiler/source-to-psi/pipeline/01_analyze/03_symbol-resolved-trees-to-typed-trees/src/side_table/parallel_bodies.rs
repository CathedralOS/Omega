use super::*;
use arena::{Arena, FlatFnvMap};
use typed_trees::side_table::{
    DomainQualification, TraitMethodId, TypePool, TypeRefusal, TypeRow, TypedSideTable,
};

#[derive(Clone, Copy, Default)]
pub(super) enum BodyWrite {
    #[default]
    None,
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

pub(super) struct BodyTyperScratch<'input> {
    pub(super) base_typed: &'input TypedSideTable,
    pub(super) symbols: Arena<(u32, u32)>,
    pub(super) items: Arena<(u32, u32)>,
    pub(super) dense: [Arena<(u32, u32)>; 3],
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

impl<'input> BodyTyperScratch<'input> {
    fn new(base_typed: &'input TypedSideTable, estimated_writes: usize) -> Self {
        Self {
            base_typed,
            symbols: Arena::new(),
            items: Arena::new(),
            dense: [
                Arena::with_capacity(estimated_writes),
                Arena::new(),
                Arena::new(),
            ],
            writes: Arena::with_capacity(estimated_writes / 4),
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
        self.symbols.clear();
        self.items.clear();
        self.body_expr_types.clear();
        self.body_type_ref_types.clear();
        self.body_call_targets.clear();
        self.body_binding_references.clear();
        self.body_trait_methods.clear();
    }
}

struct WorkerChunkOutput {
    dense: [Arena<(u32, u32)>; 3],
    remap: Box<[u32]>,
    type_pool: TypePool,
    reused_parameters: Arena<(usize, u32)>,
    writes: Arena<BodyWrite>,
    typed_expressions: usize,
    lowered_type_refs: usize,
    local_bindings_indexed: usize,
    borrow_checks: usize,
}

type WorkerChunkResult = (
    WorkerChunkOutput,
    Vec<TypeRefusal>,
    Vec<std::sync::Arc<str>>,
);

impl<'input> SideTableTyper<'input> {
    #[inline]
    pub(super) fn write_expression_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_expr_types.insert(slot, type_id);
            overlay.dense[0].append((slot, type_id.raw()));
            return;
        }
        let _ = self.typed.bind_expression_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_type_reference_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_type_ref_types.insert(slot, type_id);
            overlay.dense[1].append((slot, type_id.raw()));
            return;
        }
        let _ = self.typed.bind_type_reference_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_local_type(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.dense[2].append((slot, type_id.raw()));
            return;
        }
        let _ = self.typed.bind_local_type(slot, type_id);
    }

    #[inline]
    pub(super) fn write_carrier_domain(&mut self, slot: u32, symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .insert(BodyWrite::CarrierDomain { slot, symbol });
            return;
        }
        self.typed.bind_carrier_domain(slot, symbol);
    }

    #[inline]
    pub(super) fn write_coercion(&mut self, entry: CoercionEntry) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.insert(BodyWrite::Coercion(entry));
            return;
        }
        self.typed.record_coercion(entry);
    }

    #[inline]
    pub(super) fn write_member_field(&mut self, slot: u32, field_symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .insert(BodyWrite::MemberField { slot, field_symbol });
            return;
        }
        self.typed.record_member_field(slot, field_symbol);
    }

    #[inline]
    pub(super) fn write_field_application(&mut self, entry: FieldApplicationEntry) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.insert(BodyWrite::FieldApplication(entry));
            return;
        }
        self.typed.record_field_application(entry);
    }

    #[inline]
    pub(super) fn write_call_target(&mut self, slot: u32, target_symbol: u32) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.body_call_targets.insert(slot, target_symbol);
            overlay.writes.insert(BodyWrite::CallTarget {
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
                .insert(BodyWrite::TraitMethod { slot, method });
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
            overlay.writes.insert(BodyWrite::BindingReference {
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
                .insert(BodyWrite::BuildMethod { slot, method });
            return;
        }
        self.typed.record_build_method(slot, method);
    }

    #[inline]
    pub(super) fn write_visitor(&mut self, binding: typed_trees::side_table::VisitorBinding) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.insert(BodyWrite::Visitor(binding));
        }
        self.typed.record_visitors(binding);
    }

    #[inline]
    pub(super) fn write_applied_call_argument(&mut self, slot: u32, ordinal: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.writes.insert(BodyWrite::AppliedCallArgument {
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
            overlay.writes.insert(BodyWrite::TraitDefaultCall(call));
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
            overlay.writes.insert(BodyWrite::DomainQualification {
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

    // Capture just the immutable declaration columns. The parent also
    // owns non-shared scratch, so it cannot itself cross the scope boundary.
    pub(super) fn worker_factory<'w>(
        base: &'w SideTableTyper<'input>,
        catalog: &'w type_pool_overlay::DeclarationCatalog<'w>,
    ) -> impl Fn(usize) -> SideTableTyper<'w> + Sync + 'w
    where
        'input: 'w,
    {
        let SideTableTyper {
            ast,
            dense_index,
            resolved,
            typed,
            deferred_body_symbol_set,
            domains_by_source,
            all_domain_items,
            type_alias_items,
            empty_data,
            data_sources,
            machine_satisfies,
            callback_applications,
            const_param_callable_requirements,
            data_field_by_position,
            data_variant_by_ordinal,
            data_variant_counts,
            generic_params,
            type_aliases,
            positive_widths,
            conformance_owners,
            attached_methods,
            trait_schemas,
            trait_schema_by_symbol,
            conformance_keys,
            conformance_member_types,
            conformance_identities,
            domain_carrier_types,
            domain_index_param_symbols,
            const_values_by_symbol,
            callback_generic_owners,
            root_by_symbol,
            data_names,
            data_symbols_by_name,
            data_symbols_by_source_name,
            data_fields,
            data_field_by_name,
            data_variants,
            data_variant_by_name,
            owner_lifetime_counts,
            const_symbols,
            top_level_machines,
            top_level_machine_by_symbol,
            operator_machines,
            inferred_constants,
            boolean_family,
            ..
        } = base;
        move |estimated_writes| {
            let mut worker = empty_typer(ast, dense_index, resolved, TypedSideTable::default());
            worker.typed.type_pool = TypePoolOverlay::worker(catalog);
            worker.parallel_overlay = Some(BodyTyperScratch::new(typed, estimated_writes));
            worker.deferred_body_symbol_set =
                DeclarationTable(std::borrow::Cow::Borrowed(deferred_body_symbol_set));
            worker.domains_by_source =
                DeclarationTable(std::borrow::Cow::Borrowed(domains_by_source));
            worker.all_domain_items =
                DeclarationSlice(std::borrow::Cow::Borrowed(all_domain_items));
            worker.type_alias_items =
                DeclarationSlice(std::borrow::Cow::Borrowed(type_alias_items));
            worker.empty_data = DeclarationSlice(std::borrow::Cow::Borrowed(empty_data));
            worker.data_sources = DeclarationTable(std::borrow::Cow::Borrowed(data_sources));
            worker.machine_satisfies =
                DeclarationSlice(std::borrow::Cow::Borrowed(machine_satisfies));
            worker.callback_applications =
                DeclarationSlice(std::borrow::Cow::Borrowed(callback_applications));
            worker.const_param_callable_requirements = DeclarationSlice(
                std::borrow::Cow::Borrowed(const_param_callable_requirements),
            );
            worker.data_field_by_position =
                DeclarationTable(std::borrow::Cow::Borrowed(data_field_by_position));
            worker.data_variant_by_ordinal =
                DeclarationTable(std::borrow::Cow::Borrowed(data_variant_by_ordinal));
            worker.data_variant_counts =
                DeclarationTable(std::borrow::Cow::Borrowed(data_variant_counts));
            worker.generic_params = DeclarationTable(std::borrow::Cow::Borrowed(generic_params));
            worker.type_aliases = DeclarationTable(std::borrow::Cow::Borrowed(type_aliases));
            worker.positive_widths = DeclarationTable(std::borrow::Cow::Borrowed(positive_widths));
            worker.conformance_owners =
                DeclarationSlice(std::borrow::Cow::Borrowed(conformance_owners));
            worker.attached_methods =
                DeclarationTable(std::borrow::Cow::Borrowed(attached_methods));
            worker.trait_schemas = DeclarationSlice(std::borrow::Cow::Borrowed(trait_schemas));
            worker.trait_schema_by_symbol =
                DeclarationTable(std::borrow::Cow::Borrowed(trait_schema_by_symbol));
            worker.conformance_keys =
                DeclarationSlice(std::borrow::Cow::Borrowed(conformance_keys));
            worker.conformance_member_types =
                DeclarationSlice(std::borrow::Cow::Borrowed(conformance_member_types));
            worker.conformance_identities =
                DeclarationTable(std::borrow::Cow::Borrowed(conformance_identities));
            worker.domain_carrier_types =
                DeclarationTable(std::borrow::Cow::Borrowed(domain_carrier_types));
            worker.domain_index_param_symbols =
                DeclarationTable(std::borrow::Cow::Borrowed(domain_index_param_symbols));
            worker.const_values_by_symbol =
                DeclarationSlice(std::borrow::Cow::Borrowed(const_values_by_symbol));
            worker.callback_generic_owners =
                DeclarationTable(std::borrow::Cow::Borrowed(callback_generic_owners));
            worker.root_by_symbol = DeclarationTable(std::borrow::Cow::Borrowed(root_by_symbol));
            worker.data_names = DeclarationTable(std::borrow::Cow::Borrowed(data_names));
            worker.data_symbols_by_name = data_symbols_by_name.borrow_names();
            worker.data_symbols_by_source_name = data_symbols_by_source_name.borrow_names();
            worker.data_fields = DeclarationTable(std::borrow::Cow::Borrowed(data_fields));
            worker.data_field_by_name = data_field_by_name.borrow_names();
            worker.data_variants = DeclarationTable(std::borrow::Cow::Borrowed(data_variants));
            worker.data_variant_by_name = data_variant_by_name.borrow_names();
            worker.owner_lifetime_counts =
                DeclarationTable(std::borrow::Cow::Borrowed(owner_lifetime_counts));
            worker.const_symbols = DeclarationTable(std::borrow::Cow::Borrowed(const_symbols));
            worker.top_level_machines =
                DeclarationTable(std::borrow::Cow::Borrowed(top_level_machines));
            worker.top_level_machine_by_symbol =
                DeclarationTable(std::borrow::Cow::Borrowed(top_level_machine_by_symbol));
            worker.operator_machines =
                DeclarationTable(std::borrow::Cow::Borrowed(operator_machines));
            worker.inferred_constants =
                DeclarationTable(std::borrow::Cow::Borrowed(inferred_constants));

            worker.boolean_family = *boolean_family;
            worker
        }
    }
    pub(super) fn type_body_chunks(&mut self, items: &[ItemHandle], symbols: &[u32]) {
        let catalog = type_pool_overlay::DeclarationCatalog::new(
            &self.typed.type_pool.local,
            self.typed.type_pool.secrecy_variants,
        );
        let base_rows_len = self.typed.type_pool.local.len();
        let width = items
            .len()
            .div_ceil(worker_budget::current_workers() * 4)
            .min(128);
        let mut outputs: Vec<Option<WorkerChunkResult>> =
            (0..items.len().div_ceil(width)).map(|_| None).collect();
        {
            let factory = Self::worker_factory(self, &catalog);
            let create = &factory;
            worker_budget::scope(|scope| {
                for ((chunk, ids), slot) in items
                    .chunks(width)
                    .zip(symbols.chunks(width))
                    .zip(&mut outputs)
                {
                    scope.spawn(move |_| {
                        let mut worker = create(chunk.len() * 8);
                        for (&item, &symbol) in chunk.iter().zip(ids) {
                            worker
                                .parallel_overlay
                                .as_mut()
                                .expect("worker scratch")
                                .begin_machine();
                            worker.type_body_tile(
                                std::slice::from_ref(&item),
                                std::slice::from_ref(&symbol),
                            );
                        }
                        let overlay = worker.parallel_overlay.expect("worker scratch");
                        let refusals = std::mem::take(&mut worker.typed.type_refusals);
                        *slot = Some((
                            WorkerChunkOutput {
                                type_pool: worker.typed.type_pool.local,
                                reused_parameters: worker.typed.type_pool.reused_parameters,
                                dense: overlay.dense,
                                remap: Box::default(),
                                writes: overlay.writes,
                                typed_expressions: overlay.typed_expressions,
                                lowered_type_refs: overlay.lowered_type_refs,
                                local_bindings_indexed: overlay.local_bindings_indexed,
                                borrow_checks: overlay.borrow_checks,
                            },
                            refusals,
                            worker.refusal_messages,
                        ));
                    });
                }
            });
        }
        // Scope completion order is arbitrary. Only the indexed chunk order
        // determines global type IDs and the order of sparse events.
        let mut scratch_ids = Vec::new();
        let mut scratch_raws = Vec::new();
        let mut outputs: Vec<_> = outputs
            .into_iter()
            .map(|chunk| chunk.expect("joined worker output"))
            .collect();
        for (output, _, _) in &mut outputs {
            let mut remap = Vec::new();
            remap_worker_type_pool(
                &mut self.typed.type_pool.local,
                &output.type_pool,
                output.reused_parameters.storage_slice(),
                base_rows_len,
                &mut remap,
                &mut scratch_ids,
                &mut scratch_raws,
            );
            output.remap = remap.into_boxed_slice();
        }

        // Give each dense column a single writer. Repeated writes within a
        // root (e.g. coercions) retain their original last-write semantics.
        let tables: &mut TypedSideTable = &mut self.typed;
        let chunks = &outputs;
        worker_budget::scope(|scope| {
            for (column, table) in [
                &mut tables.expr_types,
                &mut tables.type_ref_types,
                &mut tables.local_types,
            ]
            .into_iter()
            .enumerate()
            {
                scope.spawn(move |_| {
                    for (output, _, _) in chunks {
                        for &(slot, raw) in output.dense[column].storage_slice() {
                            let mapped = if raw as usize <= base_rows_len {
                                raw
                            } else {
                                output.remap[raw as usize - 1 - base_rows_len]
                            };
                            assert!(table.set_raw(slot, mapped));
                        }
                    }
                });
            }
        });
        for (output, refusals, messages) in outputs {
            self.merge_worker_chunk(base_rows_len, output, refusals, messages);
        }
    }

    fn merge_worker_chunk(
        &mut self,
        base_rows_len: usize,
        output: WorkerChunkOutput,
        refusals: Vec<TypeRefusal>,
        refusal_messages: Vec<std::sync::Arc<str>>,
    ) {
        let map_id = |type_id: TypeId| -> TypeId {
            if type_id.zero_based_index() < base_rows_len {
                type_id
            } else {
                TypeId::new(output.remap[type_id.zero_based_index() - base_rows_len])
                    .expect("remapped type id is nonzero")
            }
        };

        for &write in output.writes.storage_slice() {
            match write {
                BodyWrite::None => {}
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
        assert_eq!(refusals.len(), refusal_messages.len());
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
}
fn remap_worker_type_pool(
    dest: &mut TypePool,
    source: &TypePool,
    reused_parameters: &[(usize, u32)],
    base_rows_len: usize,
    remap: &mut Vec<u32>,
    scratch_ids: &mut Vec<TypeId>,
    scratch_raws: &mut Vec<u32>,
) {
    remap.clear();
    extend_type_remap(
        dest,
        source,
        reused_parameters,
        base_rows_len,
        source.rows.len(),
        remap,
        scratch_ids,
        scratch_raws,
    );
}

// A signature chunk can straddle dependent declarations. Publish only
// the prefix reached by the current root, leaving later IDs unallocated.
#[allow(clippy::too_many_arguments)]
pub(super) fn extend_type_remap(
    dest: &mut TypePool,
    source: &TypePool,
    reused_parameters: &[(usize, u32)],
    base_rows_len: usize,
    end: usize,
    remap: &mut Vec<u32>,
    scratch_ids: &mut Vec<TypeId>,
    scratch_raws: &mut Vec<u32>,
) {
    remap.reserve(end - remap.len());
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

    let mut reused = reused_parameters
        .iter()
        .copied()
        .skip_while({
            let start = remap.len();
            move |&(position, _)| position < start
        })
        .peekable();
    for (slot, &row) in source.rows.iter().enumerate().take(end).skip(remap.len()) {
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
                    | TypeKind::MathematicalInteger,
                data_first,
                data_second,
                data_third,
            } => dest.intern(row.kind, data_first, data_second, data_third),
            TypeRow {
                kind: TypeKind::ConstInteger | TypeKind::PolicyInteger | TypeKind::ClassifiedScalar,
                data_first,
                data_second,
                data_third,
            } => dest.intern(
                row.kind,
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
                    .expect("worker interned a valid array")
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
                let result = map_id(data_third, remap);
                if let Some((_, original)) = reused.next_if(|&(position, _)| position == slot) {
                    let signature = dest
                        .row(map_id(original, remap))
                        .expect("remapped source signature");
                    dest.intern(
                        TypeKind::Machine,
                        signature.data_first,
                        signature.data_second,
                        result.raw(),
                    )
                } else {
                    dest.intern_machine(scratch_ids, result)
                }
            }
        };
        remap.push(mapped.raw());
    }
}

#[test]
fn compound_suffix_reuses_declaration_rows_and_argument_spans() {
    let mut pool = TypePool::new();
    let owner = pool.intern_data(42);
    let signature = pool.intern_machine(&[owner], TypeId::U32);
    let mut expected = pool.clone();
    let original = expected.row(signature).unwrap();
    let applied = expected.intern(
        TypeKind::Machine,
        original.data_first,
        original.data_second,
        TypeId::U64.raw(),
    );
    let reference = expected.intern_reference(applied, REFERENCE_ACCESS_SHARED);
    let instance = expected.intern_generic_instance(38, &[reference.raw(), owner.raw()]);
    expected
        .intern_array(instance, FixedArrayExtent::Literal(3))
        .unwrap();
    let base_len = pool.len();
    let catalog = type_pool_overlay::DeclarationCatalog::new(&pool, None);
    let mut worker = TypePoolOverlay::worker(&catalog);
    assert_eq!(worker.intern_data(42), owner);
    assert_eq!(worker.intern_machine(&[owner], TypeId::U32), signature);
    assert!(worker.local.is_empty());
    let applied = worker.replace_result(signature, TypeId::U64);
    let reference = worker.intern_reference(applied, REFERENCE_ACCESS_SHARED);
    let instance = worker.intern_generic_instance(38, &[reference.raw(), owner.raw()]);
    worker
        .intern_array(instance, FixedArrayExtent::Literal(3))
        .unwrap();
    let suffix = worker.local;
    let reused = worker.reused_parameters;
    for _ in 0..2 {
        remap_worker_type_pool(
            &mut pool,
            &suffix,
            reused.storage_slice(),
            base_len,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
        );
        assert_eq!(pool, expected);
    }
}

//! Resolve signatures against the frozen declaration prefix. A checkpoint
//! per root lets dependent declarations interleave with worker results in
//! exactly the same order as the single-worker pass.
use super::*;
use typed_trees::side_table::TypePool;

struct Checkpoint {
    rows: usize,
    references: usize,
    signatures: usize,
}

struct SignatureChunk {
    pool: TypePool,
    references: arena::Arena<(u32, u32)>,
    signatures: Box<[TypeId]>,
    ends: Box<[Checkpoint]>,
}

impl<'input> SideTableTyper<'input> {
    pub(super) fn lower_signatures(&mut self, items: &[ItemHandle]) {
        let workers = worker_budget::current_workers();
        if workers == 1 || items.len() < 32 {
            for &item in items {
                self.publish_signature(item, &[]);
            }
            return;
        }
        let base = self.typed.type_pool.local.len();
        let width = items.len().div_ceil(workers * 4).min(128);
        let mut outputs: Vec<_> = items.chunks(width).map(|_| None).collect();
        {
            let catalog = type_pool_overlay::DeclarationCatalog::new(
                &self.typed.type_pool.local,
                self.typed.type_pool.secrecy_variants,
            );
            let factory = Self::worker_factory(self, &catalog);
            let create = &factory;
            worker_budget::scope(|scope| {
                for (chunk, output) in items.chunks(width).zip(&mut outputs) {
                    scope.spawn(move |_| {
                        *output = Some(create(chunk.len()).prepare_signatures(chunk))
                    });
                }
            });
        }

        let mut remap = Vec::new();
        let mut scratch_ids = Vec::new();
        let mut scratch_raws = Vec::new();
        for (chunk, output) in items.chunks(width).zip(outputs) {
            let mut output = output.expect("joined signature task");
            remap.clear();
            remap.reserve(output.pool.len());
            let mut reference_start = 0;
            let mut signature_start = 0;
            for (&item, end) in chunk.iter().zip(&output.ends) {
                if remap.len() < end.rows {
                    parallel_bodies::extend_type_remap(
                        &mut self.typed.type_pool.local,
                        &output.pool,
                        &[],
                        base,
                        end.rows,
                        &mut remap,
                        &mut scratch_ids,
                        &mut scratch_raws,
                    );
                }
                let map = |raw: u32| {
                    TypeId::new(if raw as usize <= base {
                        raw
                    } else {
                        remap[raw as usize - base - 1]
                    })
                    .expect("signature type")
                };
                for &(slot, raw) in
                    &output.references.storage_slice()[reference_start..end.references]
                {
                    self.write_type_reference_type(slot, map(raw));
                    self.bump_lowered_type_refs();
                }
                let prepared = &mut output.signatures[signature_start..end.signatures];
                for signature in prepared.iter_mut() {
                    *signature = map(signature.raw());
                }
                self.publish_signature(item, prepared);
                reference_start = end.references;
                signature_start = end.signatures;
            }
        }
    }

    fn prepare_signatures(mut self, items: &[ItemHandle]) -> SignatureChunk {
        let mut signatures = Vec::with_capacity(items.len());
        let mut ends = Vec::with_capacity(items.len());
        for &item in items {
            self.prepare_signature(item, &mut signatures);
            ends.push(Checkpoint {
                rows: self.typed.type_pool.local.len(),
                references: self
                    .parallel_overlay
                    .as_ref()
                    .expect("signature scratch")
                    .dense[1]
                    .storage_slice()
                    .len(),
                signatures: signatures.len(),
            });
        }
        // The admitted shapes only intern types and bind references. Never
        // silently discard diagnostics or other effects if lowering changes.
        let scratch = self.parallel_overlay.expect("signature scratch");
        assert!(self.refusal_messages.is_empty() && self.typed.type_refusals.is_empty());
        assert!(
            self.typed
                .type_pool
                .reused_parameters
                .storage_slice()
                .is_empty()
        );
        assert!(scratch.writes.storage_slice().is_empty());
        let [expressions, references, locals] = scratch.dense;
        assert!(expressions.storage_slice().is_empty() && locals.storage_slice().is_empty());
        SignatureChunk {
            pool: self.typed.type_pool.local,
            references,
            signatures: signatures.into_boxed_slice(),
            ends: ends.into_boxed_slice(),
        }
    }

    // Aliases, dependent applications, lifetime checks and generic binders
    // may observe or extend earlier declarations. Keep those on the ordered path.
    fn frozen_reference(&self, mut handle: TypeReferenceHandle) -> bool {
        for _ in 0..64 {
            if !handle.is_valid() {
                return true;
            }
            if self.dense_index.type_reference_slot(handle).is_none() {
                return false;
            }
            match self.ast.type_references.type_reference(handle) {
                TypeReferenceNode::Unit => return true,
                TypeReferenceNode::Named(name) => {
                    return match self.resolved.type_symbol(self.dense_index, handle) {
                        Some(symbol) => self.data_names.contains_key(symbol.raw()),
                        None => generics::fixed_builtin_type(name.as_str(self.ast)).is_some(),
                    };
                }
                TypeReferenceNode::Reference {
                    referee,
                    lifetime: None,
                    ..
                } => handle = *referee,
                TypeReferenceNode::Slice { element_type } => handle = *element_type,
                TypeReferenceNode::Reference {
                    lifetime: Some(_), ..
                }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_) => return false,
            }
        }
        false
    }

    fn prepare_signature(&mut self, item: ItemHandle, signatures: &mut Vec<TypeId>) {
        let symbol = self.resolved.item_symbol(self.dense_index, item);
        let ast = self.ast;
        let parameter_is_frozen =
            |&handle| self.frozen_reference(ast.items.state_parameter(handle).type_reference);
        match ast.items.item(item) {
            Item::Machine(machine) => {
                if machine.type_parameters.is_empty()
                    && machine.invokes.is_empty()
                    && machine.service_reaches.is_empty()
                    && !symbol.is_some_and(|symbol| self.is_deferred_body_symbol(symbol))
                    && !self.is_unscoped_build_plan_machine(machine)
                    && ast
                        .items
                        .state_handles(machine.states)
                        .first()
                        .is_some_and(|&handle| {
                            let state = ast.items.state(handle);
                            self.frozen_reference(state.return_type)
                                && ast
                                    .items
                                    .state_parameters(state.parameters)
                                    .iter()
                                    .all(parameter_is_frozen)
                        })
                {
                    signatures.push(
                        self.lower_machine_signature(machine, symbol.map_or(0, SymbolId::raw)),
                    );
                }
            }
            Item::Data(data) => {
                if symbol.is_none() || !data.type_parameters.is_empty() || data.quotient.is_some() {
                    return;
                }
                // Field metadata and erasure checks still publish in order.
                // Only prime the reference cache for independent field types.
                for member in ast.items.data_members(data.members) {
                    if let DataMember::Field(field) = member
                        && field.mathematical_type.is_none()
                        && self.frozen_reference(field.type_reference)
                    {
                        self.lower_type_reference(field.type_reference, field.name.source_span());
                    } else {
                        break;
                    }
                }
            }
            Item::Trait(definition) => {
                if !definition.type_parameters.is_empty()
                    || !definition.parents.is_empty()
                    || definition.refines.is_some()
                    || !definition.fields.is_empty()
                {
                    return;
                }
                let methods = ast.items.state_signatures(definition.machines);
                if methods.iter().all(|&handle| {
                    let method = ast.items.state_signature(handle);
                    method.type_parameters.is_empty()
                        && method.invokes.is_empty()
                        && method.service_reaches.is_empty()
                        && self.frozen_reference(method.return_type)
                        && ast
                            .items
                            .state_parameters(method.parameters)
                            .iter()
                            .all(parameter_is_frozen)
                }) {
                    for &handle in methods {
                        let method = ast.items.state_signature(handle);
                        signatures.push(
                            self.lower_state_signature_type(method, method.name.source_span()),
                        );
                    }
                }
            }
            Item::TypeAlias(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Conformance(_)
            | Item::Package(_)
            | Item::Use(_) => {}
        }
    }
}

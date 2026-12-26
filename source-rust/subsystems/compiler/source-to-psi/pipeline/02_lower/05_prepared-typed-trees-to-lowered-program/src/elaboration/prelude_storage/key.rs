// Referenced declaration closure collection, live fingerprinting, and FinishedPreludeKey.

use super::*;

pub(super) fn collect_field_type_ids(
    field_type: &StructuralFieldType,
    queue: &mut Vec<StructuralTypeId>,
) {
    match field_type {
        StructuralFieldType::Structural(type_id) => queue.push(*type_id),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => {}
    }
}

/// Collects sorted, deduplicated referenced `BoundaryMachineId`s and
/// transitively referenced `StructuralTypeId`s without cloning any declarations.
pub(super) fn collect_referenced_ids(
    module: &TerminalModule,
    sub_slots: &[usize],
) -> Option<(Vec<BoundaryMachineId>, Vec<StructuralTypeId>)> {
    let mut boundary_ids: Vec<BoundaryMachineId> = Vec::new();
    let mut type_queue: Vec<StructuralTypeId> = Vec::new();

    for &slot in sub_slots {
        let machine = &module.machines[slot];
        if let Some(attachment) = machine.attachment {
            type_queue.push(attachment);
        }
        for parameter in &machine.structural_parameters {
            type_queue.push(parameter.structural_type);
        }
        for place in &machine.structural_places {
            if let Some(place_type) = machine.structural_place_type(place.id) {
                type_queue.push(place_type);
            }
        }
        if let Some(result) = machine.result.structural() {
            type_queue.push(result.structural_type);
        }
        for block in &machine.blocks {
            for parameter in &block.structural_parameters {
                type_queue.push(parameter.structural_type);
            }
            for operation in &block.operations {
                if let Some(result) = operation.result.structural() {
                    type_queue.push(result.structural_type);
                }
            }
        }
        for invocation in machine.boundary_invocations() {
            boundary_ids.push(invocation.boundary);
        }
    }

    boundary_ids.sort_unstable();
    boundary_ids.dedup();

    for &boundary_id in &boundary_ids {
        let declaration = module.boundary_machine(boundary_id)?;
        if let Some(attachment) = declaration.attachment {
            type_queue.push(attachment);
        }
        for parameter in &declaration.structural_parameters {
            type_queue.push(parameter.structural_type);
        }
        if let BoundaryMachineResult::Structural(result) = &declaration.result {
            type_queue.push(result.structural_type);
        }
    }

    let mut seen_types: Vec<StructuralTypeId> = Vec::new();
    while let Some(type_id) = type_queue.pop() {
        if seen_types.contains(&type_id) {
            continue;
        }
        seen_types.push(type_id);
        let declaration = module.structural_type(type_id)?;
        if let Some(carrier) = declaration.quotient_carrier {
            type_queue.push(carrier);
        }
        if let Some(restriction) = &declaration.scalar_restriction {
            collect_field_type_ids(restriction, &mut type_queue);
        }
        match &declaration.shape {
            StructuralTypeShape::Reference { referent, .. } => type_queue.push(*referent),
            StructuralTypeShape::ElementView { element, .. }
            | StructuralTypeShape::FixedArray { element, .. } => type_queue.push(*element),
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    collect_field_type_ids(&field.field_type, &mut type_queue);
                }
            }
            StructuralTypeShape::Sum { cases } => {
                for case_row in cases {
                    for field in &case_row.fields {
                        collect_field_type_ids(&field.field_type, &mut type_queue);
                    }
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                for field in fields {
                    collect_field_type_ids(&field.field_type, &mut type_queue);
                }
                for case_row in cases {
                    for field in &case_row.fields {
                        collect_field_type_ids(&field.field_type, &mut type_queue);
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    seen_types.sort_unstable();
    Some((boundary_ids, seen_types))
}

pub(super) fn compute_live_fingerprint(
    machine_id: MachineId,
    module: &TerminalModule,
    tables: &MachineTables,
    sub_slots: &[usize],
    boundary_ids: &[BoundaryMachineId],
    type_ids: &[StructuralTypeId],
) -> u64 {
    let mut hasher = DefaultHasher::new();
    machine_id.hash(&mut hasher);
    sub_slots.len().hash(&mut hasher);
    for &slot in sub_slots {
        let machine = &module.machines[slot];
        machine.id.hash(&mut hasher);
        machine.blocks.len().hash(&mut hasher);
        machine.structural_places.len().hash(&mut hasher);
        machine.parameters.len().hash(&mut hasher);
        machine.structural_parameters.len().hash(&mut hasher);
        machine.requires.len().hash(&mut hasher);
        machine.ensures.len().hash(&mut hasher);
        for block in &machine.blocks {
            block.id.hash(&mut hasher);
            block.operations.len().hash(&mut hasher);
        }
    }
    tables.values.len().hash(&mut hasher);
    tables.knowledge.len().hash(&mut hasher);
    tables.obligations.len().hash(&mut hasher);
    tables.places.len().hash(&mut hasher);
    tables.edges.len().hash(&mut hasher);
    tables.invocations.len().hash(&mut hasher);
    type_ids.len().hash(&mut hasher);
    for &type_id in type_ids {
        type_id.hash(&mut hasher);
    }
    boundary_ids.len().hash(&mut hasher);
    for &boundary_id in boundary_ids {
        boundary_id.hash(&mut hasher);
    }
    hasher.finish()
}

impl FinishedPreludeKey {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn capture(
        fingerprint: u64,
        machine_id: MachineId,
        module_env: Arc<NormalizedPreludeModuleEnv>,
        elaboration: &Elaboration,
        tables: &MachineTables,
        sources: &MachineSources,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
    ) -> Option<Self> {
        let module = &elaboration.module;
        let machine_tables = MachineTablesSnapshot::capture(tables, sub_machine_ids)?;
        let machine_sources = MachineSourcesSnapshot::capture(sources);
        let nominal_calls: Arc<[NormalizedNominalCall]> = elaboration
            .nominal_calls
            .iter()
            .filter(|call| sub_machine_ids.binary_search(&call.caller).is_ok())
            .map(|call| NormalizedNominalCall::capture(&module.identities, call))
            .collect();
        let data_type_requires_origins: Arc<[(StructuralTypeId, Arc<[Option<usize>]>)]> =
            elaboration
                .data_type_requires_origins
                .iter()
                .filter(|(ty, _)| referenced_type_ids.binary_search(ty).is_ok())
                .map(|(ty, origins)| (*ty, Arc::from(origins.as_slice())))
                .collect();

        let mut referenced_boundaries = Vec::with_capacity(referenced_boundary_ids.len());
        for &boundary_id in referenced_boundary_ids {
            let declaration = module.boundary_machine(boundary_id)?;
            referenced_boundaries.push(normalize_boundary(&module.identities, declaration)?);
        }

        let mut referenced_types = Vec::with_capacity(referenced_type_ids.len());
        for &type_id in referenced_type_ids {
            let declaration = module.structural_type(type_id)?;
            referenced_types.push(normalize_structural_type(&module.identities, declaration));
        }

        let referenced_referents: Arc<[NormalizedReferent]> = module
            .types
            .structural_referents
            .iter()
            .filter(|referent| referenced_type_ids.binary_search(&referent.id).is_ok())
            .map(|referent| {
                let mut cloned = referent.clone();
                let identity_text =
                    identity_text_at(&module.identities, cloned.identity).map(std::sync::Arc::from);
                cloned.identity = TerminalIdentityIndex::ABSENT;
                NormalizedReferent {
                    referent: cloned,
                    identity_text,
                }
            })
            .collect();

        let referenced_domains: Arc<[NormalizedStructuralDomain]> = module
            .types
            .structural_domains
            .iter()
            .filter(|domain| referenced_type_ids.binary_search(&domain.carrier).is_ok())
            .map(|domain| normalize_domain(&module.identities, domain))
            .collect();

        let referenced_opaque_representations: Arc<[NormalizedOpaqueRepresentation]> = module
            .types
            .opaque_representations
            .iter()
            .filter(|representation| {
                referenced_type_ids
                    .binary_search(&representation.opaque)
                    .is_ok()
                    || referenced_type_ids
                        .binary_search(&representation.carrier)
                        .is_ok()
            })
            .map(|representation| {
                let mut cloned = representation.clone();
                let opaque_text =
                    identity_text_at(&module.identities, cloned.opaque_storage_identity)
                        .map(std::sync::Arc::from);
                cloned.opaque_storage_identity = TerminalIdentityIndex::ABSENT;
                let carrier_text =
                    identity_text_at(&module.identities, cloned.carrier_storage_identity)
                        .map(std::sync::Arc::from);
                cloned.carrier_storage_identity = TerminalIdentityIndex::ABSENT;
                NormalizedOpaqueRepresentation {
                    representation: cloned,
                    identity_texts: [opaque_text, carrier_text],
                }
            })
            .collect();

        let sub_machines: Arc<[TerminalMachine]> = sub_slots
            .iter()
            .map(|&sub_slot| module.machines[sub_slot].clone())
            .collect();

        let machine_envelopes: Arc<[Option<terminal_psi::TerminalMachineEnvelope>]> = sub_slots
            .iter()
            .map(|&sub_slot| {
                module
                    .execution
                    .callables
                    .machine_envelopes
                    .get(sub_slot)
                    .cloned()
                    .flatten()
            })
            .collect();
        let boundary_envelopes: Arc<[Option<terminal_psi::TerminalBoundaryEnvelope>]> =
            referenced_boundary_ids
                .iter()
                .map(|&boundary_id| {
                    usize::try_from(boundary_id.get() - 1)
                        .ok()
                        .and_then(|boundary_slot| {
                            module
                                .execution
                                .callables
                                .boundary_envelopes
                                .get(boundary_slot)
                                .cloned()
                                .flatten()
                        })
                })
                .collect();
        let structural_qualification_changes: Arc<[terminal_psi::StructuralQualificationChange]> =
            module
                .types
                .structural_qualification_changes
                .iter()
                .filter(|change| sub_machine_ids.binary_search(&change.machine).is_ok())
                .cloned()
                .collect();

        Some(Self {
            fingerprint,
            machine_id,
            module_env,
            sub_machines,
            machine_envelopes,
            boundary_envelopes,
            referenced_types: referenced_types.into(),
            referenced_referents,
            referenced_domains,
            referenced_boundaries: referenced_boundaries.into(),
            referenced_opaque_representations,
            structural_qualification_changes,
            machine_tables,
            machine_sources,
            nominal_calls,
            data_type_requires_origins,
        })
    }

    /// Zero-clone exact structural comparison against live `TerminalModule` and `MachineTables`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn matches_live(
        &self,
        elaboration: &Elaboration,
        tables: &MachineTables,
        sources: &MachineSources,
        sub_slots: &[usize],
        sub_machine_ids: &[MachineId],
        referenced_boundary_ids: &[BoundaryMachineId],
        referenced_type_ids: &[StructuralTypeId],
        verified_envs: &mut Vec<usize>,
    ) -> bool {
        let module = &elaboration.module;
        if !self.machine_sources.matches_live(sources) {
            return false;
        }
        let mut nominal_iter = elaboration
            .nominal_calls
            .iter()
            .filter(|call| sub_machine_ids.binary_search(&call.caller).is_ok());
        for stored in self.nominal_calls.iter() {
            let Some(live) = nominal_iter.next() else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }
        if nominal_iter.next().is_some() {
            return false;
        }
        let mut origin_iter = elaboration
            .data_type_requires_origins
            .iter()
            .filter(|(ty, _)| referenced_type_ids.binary_search(ty).is_ok());
        for (stored_ty, stored_origins) in self.data_type_requires_origins.iter() {
            let Some((live_ty, live_origins)) = origin_iter.next() else {
                return false;
            };
            if stored_ty != live_ty || stored_origins.as_ref() != live_origins.as_slice() {
                return false;
            }
        }
        if origin_iter.next().is_some() {
            return false;
        }
        if self.sub_machines.len() != sub_slots.len()
            || self.referenced_boundaries.len() != referenced_boundary_ids.len()
            || self.referenced_types.len() != referenced_type_ids.len()
        {
            return false;
        }
        let env_token = Arc::as_ptr(&self.module_env) as usize;
        if !verified_envs.contains(&env_token) {
            if !self.module_env.matches_live(module) {
                return false;
            }
            verified_envs.push(env_token);
        }

        if !self
            .sub_machines
            .iter()
            .zip(sub_slots)
            .all(|(stored, &slot)| stored == &module.machines[slot])
        {
            return false;
        }

        if !self.machine_tables.matches_live(tables, sub_machine_ids) {
            return false;
        }

        // Compare `machine_envelopes` and `boundary_envelopes`.
        if self.machine_envelopes.len() != sub_slots.len()
            || !self
                .machine_envelopes
                .iter()
                .zip(sub_slots)
                .all(|(stored, &slot)| {
                    let live = module
                        .execution
                        .callables
                        .machine_envelopes
                        .get(slot)
                        .and_then(Option::as_ref);
                    stored.as_ref() == live
                })
        {
            return false;
        }
        if self.boundary_envelopes.len() != referenced_boundary_ids.len()
            || !self
                .boundary_envelopes
                .iter()
                .zip(referenced_boundary_ids)
                .all(|(stored, &boundary_id)| {
                    let live = usize::try_from(boundary_id.get() - 1)
                        .ok()
                        .and_then(|slot| {
                            module
                                .execution
                                .callables
                                .boundary_envelopes
                                .get(slot)
                                .and_then(Option::as_ref)
                        });
                    stored.as_ref() == live
                })
        {
            return false;
        }

        // Compare `structural_qualification_changes` filtered to `sub_machine_ids`.
        let mut change_iter = module
            .types
            .structural_qualification_changes
            .iter()
            .filter(|change| sub_machine_ids.binary_search(&change.machine).is_ok());
        if !self
            .structural_qualification_changes
            .iter()
            .all(|stored| change_iter.next() == Some(stored))
            || change_iter.next().is_some()
        {
            return false;
        }

        // Compare `referenced_boundaries`.
        for (stored, &boundary_id) in self
            .referenced_boundaries
            .iter()
            .zip(referenced_boundary_ids)
        {
            let Some(live) = module.boundary_machine(boundary_id) else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }

        // Compare `referenced_types`.
        for (stored, &type_id) in self.referenced_types.iter().zip(referenced_type_ids) {
            let Some(live) = module.structural_type(type_id) else {
                return false;
            };
            if !stored.matches_live(&module.identities, live) {
                return false;
            }
        }

        // Compare `referenced_referents`.
        let mut referent_iter = module
            .types
            .structural_referents
            .iter()
            .filter(|referent| referenced_type_ids.binary_search(&referent.id).is_ok());
        for stored in self.referenced_referents.iter() {
            let Some(live) = referent_iter.next() else {
                return false;
            };
            if stored.referent.id != live.id
                || stored.referent.foreign_descriptor != live.foreign_descriptor
                || identity_text_at(&module.identities, live.identity)
                    != stored.identity_text.as_deref()
            {
                return false;
            }
        }
        if referent_iter.next().is_some() {
            return false;
        }

        // Compare `referenced_domains`.
        let mut domain_iter = module
            .types
            .structural_domains
            .iter()
            .filter(|domain| referenced_type_ids.binary_search(&domain.carrier).is_ok());
        for stored in self.referenced_domains.iter() {
            let Some(live) = domain_iter.next() else {
                return false;
            };
            if normalize_domain(&module.identities, live) != *stored {
                return false;
            }
        }
        if domain_iter.next().is_some() {
            return false;
        }

        // Compare `referenced_opaque_representations`.
        let mut opaque_iter = module
            .types
            .opaque_representations
            .iter()
            .filter(|representation| {
                referenced_type_ids
                    .binary_search(&representation.opaque)
                    .is_ok()
                    || referenced_type_ids
                        .binary_search(&representation.carrier)
                        .is_ok()
            });
        for stored in self.referenced_opaque_representations.iter() {
            let Some(live) = opaque_iter.next() else {
                return false;
            };
            if stored.representation.opaque != live.opaque
                || stored.representation.carrier != live.carrier
                || stored.representation.application != live.application
                || identity_text_at(&module.identities, live.opaque_storage_identity)
                    != stored.identity_texts[0].as_deref()
                || identity_text_at(&module.identities, live.carrier_storage_identity)
                    != stored.identity_texts[1].as_deref()
            {
                return false;
            }
        }
        opaque_iter.next().is_none()
    }
}

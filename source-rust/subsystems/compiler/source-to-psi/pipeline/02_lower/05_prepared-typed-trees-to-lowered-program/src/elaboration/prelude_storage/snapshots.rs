// Prelude module environment, machine source, nominal call, and checking-table snapshots.

use super::*;

impl NormalizedPreludeModuleEnv {
    pub(super) fn capture(module: &TerminalModule) -> Self {
        let referenced_services: Vec<NormalizedService> = module
            .interfaces
            .services
            .iter()
            .map(|service| {
                let mut cloned = service.clone();
                let identity_text =
                    identity_text_at(&module.identities, cloned.identity).map(std::sync::Arc::from);
                cloned.identity = TerminalIdentityIndex::ABSENT;
                NormalizedService {
                    declaration: cloned,
                    identity_text,
                }
            })
            .collect();
        let mut scalar_qual_catalog = module.types.scalar_qualifications.clone();
        let mut domain_identity_texts = Vec::with_capacity(scalar_qual_catalog.domains.len());
        for domain in &mut scalar_qual_catalog.domains {
            domain_identity_texts.push(
                identity_text_at(&module.identities, domain.identity).map(std::sync::Arc::from),
            );
            domain.identity = TerminalIdentityIndex::ABSENT;
        }
        let scalar_qualifications = NormalizedScalarQualifications {
            catalog: scalar_qual_catalog,
            domain_identity_texts,
        };
        let mut scalars = module.scalars.clone();
        if scalars.scalar_applications.is_empty()
            && scalars.scalar_applications.conditions == Default::default()
        {
            scalars.scalar_applications.proof_scope = Default::default();
        }
        Self {
            vocabulary_marker: module.vocabulary_marker,
            root_service_reach: module.interfaces.root_service_reach.clone(),
            referenced_services,
            scalar_qualifications,
            scalars,
            access: module.access.clone(),
            proofs: module.proofs.clone(),
            layouts: module.layouts.clone(),
        }
    }

    pub(super) fn matches_live(&self, module: &TerminalModule) -> bool {
        if self.vocabulary_marker != module.vocabulary_marker
            || self.root_service_reach != module.interfaces.root_service_reach
            || self.referenced_services.len() != module.interfaces.services.len()
            || self.access != module.access
            || self.proofs != module.proofs
            || self.layouts != module.layouts
        {
            return false;
        }
        if self.scalars.folded_constants != module.scalars.folded_constants
            || self.scalars.float_meaning_projections != module.scalars.float_meaning_projections
            || self.scalars.float_meaning_equalities != module.scalars.float_meaning_equalities
            || self.scalars.scalar_predicate_definitions
                != module.scalars.scalar_predicate_definitions
            || self.scalars.scalar_applications.declarations()
                != module.scalars.scalar_applications.declarations()
            || self.scalars.scalar_applications.conditions
                != module.scalars.scalar_applications.conditions
        {
            return false;
        }
        if !(module.scalars.scalar_applications.is_empty()
            && module.scalars.scalar_applications.conditions == Default::default())
            && self.scalars.scalar_applications.proof_scope
                != module.scalars.scalar_applications.proof_scope
        {
            return false;
        }
        let sq_stored = &self.scalar_qualifications.catalog;
        let sq_live = &module.types.scalar_qualifications;
        if sq_stored.fields != sq_live.fields
            || sq_stored.primitives != sq_live.primitives
            || sq_stored.returns != sq_live.returns
            || sq_stored.sets != sq_live.sets
            || sq_stored.coercions != sq_live.coercions
            || sq_stored.float_entry_ranges != sq_live.float_entry_ranges
            || sq_stored.integer_entry_ranges != sq_live.integer_entry_ranges
            || sq_stored.domains.len() != sq_live.domains.len()
            || self.scalar_qualifications.domain_identity_texts.len() != sq_live.domains.len()
        {
            return false;
        }
        for ((stored_domain, live_domain), expected_text) in sq_stored
            .domains
            .iter()
            .zip(&sq_live.domains)
            .zip(&self.scalar_qualifications.domain_identity_texts)
        {
            if stored_domain.id != live_domain.id
                || stored_domain.semantic_domain != live_domain.semantic_domain
                || stored_domain.carrier != live_domain.carrier
                || stored_domain.required_memberships != live_domain.required_memberships
                || stored_domain.predicate != live_domain.predicate
                || stored_domain.establishment_routes != live_domain.establishment_routes
                || stored_domain.access_policy != live_domain.access_policy
                || identity_text_at(&module.identities, live_domain.identity)
                    != expected_text.as_deref()
            {
                return false;
            }
        }
        for (stored, live) in self
            .referenced_services
            .iter()
            .zip(&module.interfaces.services)
        {
            if stored.declaration.id != live.id
                || stored.declaration.parents != live.parents
                || identity_text_at(&module.identities, live.identity)
                    != stored.identity_text.as_deref()
            {
                return false;
            }
        }
        true
    }
}

impl MachineSourcesSnapshot {
    pub(super) fn capture(sources: &MachineSources) -> Self {
        let MachineSources {
            blocks,
            operations,
            edges,
            obligations,
            call_targets,
            heads,
            predicate_establishments,
            unreachable,
            branches,
            dead_wildcards,
        } = sources;
        Self {
            blocks: blocks.iter().map(|(_, row)| *row).collect(),
            operations: operations.iter().map(|(_, row)| *row).collect(),
            edges: edges.iter().map(|(_, row)| *row).collect(),
            obligations: obligations.iter().map(|(_, row)| *row).collect(),
            call_targets: call_targets.clone(),
            heads: heads.clone(),
            predicate_establishments: predicate_establishments.clone(),
            unreachable: unreachable.clone(),
            branches: branches.clone(),
            dead_wildcards: dead_wildcards.clone(),
        }
    }

    pub(super) fn matches_live(&self, sources: &MachineSources) -> bool {
        let MachineSources {
            blocks,
            operations,
            edges,
            obligations,
            call_targets,
            heads,
            predicate_establishments,
            unreachable,
            branches,
            dead_wildcards,
        } = sources;
        self.blocks.len() == blocks.len()
            && self.operations.len() == operations.len()
            && self.edges.len() == edges.len()
            && self.obligations.len() == obligations.len()
            && self.call_targets == *call_targets
            && self.heads == *heads
            && self.predicate_establishments == *predicate_establishments
            && self.unreachable == *unreachable
            && self.branches == *branches
            && self.dead_wildcards == *dead_wildcards
            && self
                .blocks
                .iter()
                .zip(blocks.iter().map(|(_, row)| row))
                .all(|(stored_block, live_block)| stored_block == live_block)
            && self
                .operations
                .iter()
                .zip(operations.iter().map(|(_, row)| row))
                .all(|(stored_operation, live_operation)| stored_operation == live_operation)
            && self
                .edges
                .iter()
                .zip(edges.iter().map(|(_, row)| row))
                .all(|(stored_edge, live_edge)| stored_edge == live_edge)
            && self
                .obligations
                .iter()
                .zip(obligations.iter().map(|(_, row)| row))
                .all(|(stored_obligation, live_obligation)| stored_obligation == live_obligation)
    }
}

impl NormalizedNominalCall {
    pub(super) fn capture(identities: &TerminalIdentityTable, call: &NominalCallType) -> Self {
        let NominalCallType {
            caller,
            site,
            callee,
            position,
            actual,
            expected,
            actual_constructor,
            expected_constructor,
            declaration,
            actual_application,
            expected_application,
            const_arguments,
            same_family_transport,
        } = call;
        Self {
            caller: *caller,
            site: *site,
            callee: *callee,
            position: *position,
            actual: *actual,
            expected: *expected,
            actual_constructor: *actual_constructor,
            expected_constructor: *expected_constructor,
            declaration_text: identity_text_at(identities, *declaration).map(std::sync::Arc::from),
            actual_application_text: identity_text_at(identities, *actual_application)
                .map(std::sync::Arc::from),
            expected_application_text: identity_text_at(identities, *expected_application)
                .map(std::sync::Arc::from),
            const_arguments: const_arguments
                .iter()
                .map(|arg| (arg.parameter, arg.actual.clone()))
                .collect(),
            same_family_transport: *same_family_transport,
        }
    }

    pub(super) fn matches_live(
        &self,
        identities: &TerminalIdentityTable,
        call: &NominalCallType,
    ) -> bool {
        let NominalCallType {
            caller,
            site,
            callee,
            position,
            actual,
            expected,
            actual_constructor,
            expected_constructor,
            declaration,
            actual_application,
            expected_application,
            const_arguments,
            same_family_transport,
        } = call;
        self.caller == *caller
            && self.site == *site
            && self.callee == *callee
            && self.position == *position
            && self.actual == *actual
            && self.expected == *expected
            && self.actual_constructor == *actual_constructor
            && self.expected_constructor == *expected_constructor
            && self.const_arguments.len() == const_arguments.len()
            && self
                .const_arguments
                .iter()
                .zip(const_arguments.iter())
                .all(|((param, actual), live)| *param == live.parameter && *actual == live.actual)
            && self.same_family_transport == *same_family_transport
            && self.declaration_text.as_deref() == identity_text_at(identities, *declaration)
            && self.actual_application_text.as_deref()
                == identity_text_at(identities, *actual_application)
            && self.expected_application_text.as_deref()
                == identity_text_at(identities, *expected_application)
    }
}

impl MachineTablesSnapshot {
    /// Captures every field of `tables` via exhaustive destructuring so adding
    /// any new field to `MachineTables` fails to compile until covered here.
    pub(super) fn capture(tables: &MachineTables, sub_machine_ids: &[MachineId]) -> Option<Self> {
        let MachineTables {
            cpu_obligations,
            has_body_law_contract,
            values,
            knowledge,
            propositions,
            places,
            roots,
            obligations,
            edges,
            invocations,
            collection_contracts,
            erased_field_terms,
            mutable_omission_constructions,
            mutable_omission_stores,
            omitted_field_initializations,
            omission_scope_exits,
            quotient_soundness,
            applied_operations,
            restated_ensures,
            realized_guarantees,
            record_index_equalities,
            index_arguments,
            crash_summaries,
            forwarded_suppliers,
        } = tables;

        let mut captured_crash_summaries = Vec::new();
        for &sub_id in sub_machine_ids {
            if let Some(routes) = crash_summaries.get(sub_id) {
                captured_crash_summaries.push((sub_id, routes.to_vec()));
            }
        }
        if captured_crash_summaries.len() != crash_summaries.len() {
            return None;
        }

        let captured_values: Vec<ValueRow> = values.iter().map(|(_, row)| *row).collect();
        let captured_knowledge: Vec<(KnowledgeRow, Option<Proposition>)> = knowledge
            .iter()
            .map(|(_, row)| (row.clone(), propositions.get(row.proposition)))
            .collect();
        let captured_places: Vec<PlaceRow> = places.iter().map(|(_, row)| row.clone()).collect();
        let captured_roots: Vec<ExactPlaceId> = roots.iter().map(|(_, &exact)| exact).collect();
        let captured_obligations: Vec<ObligationRow> =
            obligations.iter().map(|(_, &row)| row).collect();
        let captured_edges: Vec<EdgeRow> = edges.iter().map(|(_, row)| row.clone()).collect();
        let captured_invocations: Vec<InvocationRow> =
            invocations.iter().map(|(_, row)| row.clone()).collect();
        let captured_collection_contracts: Vec<CollectionOperationContract> = collection_contracts
            .iter()
            .map(|(_, row)| row.clone())
            .collect();
        let (has_index_arguments, index_arguments_scalars, index_arguments_operations) =
            match index_arguments.as_deref() {
                Some(arguments) => (
                    true,
                    arguments.scalars.clone(),
                    arguments.operations.clone(),
                ),
                None => (false, Vec::new(), Vec::new()),
            };

        Some(Self {
            cpu_obligations: cpu_obligations.clone(),
            has_body_law_contract: *has_body_law_contract,
            values: captured_values,
            knowledge: captured_knowledge,
            places: captured_places,
            roots: captured_roots,
            obligations: captured_obligations,
            edges: captured_edges,
            invocations: captured_invocations,
            collection_contracts: captured_collection_contracts,
            erased_field_terms: erased_field_terms.clone(),
            mutable_omission_constructions: mutable_omission_constructions.clone(),
            mutable_omission_stores: mutable_omission_stores.clone(),
            omitted_field_initializations: omitted_field_initializations.clone(),
            omission_scope_exits: omission_scope_exits.clone(),
            quotient_soundness: quotient_soundness.clone(),
            applied_operations: applied_operations.clone(),
            restated_ensures: restated_ensures.clone(),
            realized_guarantees: realized_guarantees.clone(),
            record_index_equalities: record_index_equalities.clone(),
            index_arguments_scalars,
            index_arguments_operations,
            has_index_arguments,
            crash_summaries: captured_crash_summaries,
            forwarded_suppliers: forwarded_suppliers.clone(),
        })
    }

    /// Zero-clone, compile-time exhaustive equality check against live `MachineTables`.
    pub(super) fn matches_live(
        &self,
        tables: &MachineTables,
        sub_machine_ids: &[MachineId],
    ) -> bool {
        let MachineTables {
            cpu_obligations,
            has_body_law_contract,
            values,
            knowledge,
            propositions,
            places,
            roots,
            obligations,
            edges,
            invocations,
            collection_contracts,
            erased_field_terms,
            mutable_omission_constructions,
            mutable_omission_stores,
            omitted_field_initializations,
            omission_scope_exits,
            quotient_soundness,
            applied_operations,
            restated_ensures,
            realized_guarantees,
            record_index_equalities,
            index_arguments,
            crash_summaries,
            forwarded_suppliers,
        } = tables;

        if self.has_body_law_contract != *has_body_law_contract
            || self.values.len() != values.len()
            || self.knowledge.len() != knowledge.len()
            || self.places.len() != places.len()
            || self.roots.len() != roots.len()
            || self.obligations.len() != obligations.len()
            || self.edges.len() != edges.len()
            || self.invocations.len() != invocations.len()
            || self.collection_contracts.len() != collection_contracts.len()
            || self.crash_summaries.len() != crash_summaries.len()
            || self.cpu_obligations != *cpu_obligations
            || self.erased_field_terms != *erased_field_terms
            || self.mutable_omission_constructions != *mutable_omission_constructions
            || self.mutable_omission_stores != *mutable_omission_stores
            || self.omitted_field_initializations != *omitted_field_initializations
            || self.omission_scope_exits != *omission_scope_exits
            || self.quotient_soundness != *quotient_soundness
            || self.applied_operations != *applied_operations
            || self.restated_ensures != *restated_ensures
            || self.realized_guarantees != *realized_guarantees
            || self.record_index_equalities != *record_index_equalities
            || self.forwarded_suppliers != *forwarded_suppliers
        {
            return false;
        }

        match index_arguments.as_deref() {
            Some(arguments) => {
                if !self.has_index_arguments
                    || self.index_arguments_scalars != arguments.scalars
                    || self.index_arguments_operations != arguments.operations
                {
                    return false;
                }
            }
            None => {
                if self.has_index_arguments {
                    return false;
                }
            }
        }

        let mut summary_cursor = 0;
        for &sub_id in sub_machine_ids {
            if let Some(routes) = crash_summaries.get(sub_id) {
                let Some((stored_id, stored_routes)) = self.crash_summaries.get(summary_cursor)
                else {
                    return false;
                };
                if *stored_id != sub_id || stored_routes.as_slice() != routes {
                    return false;
                }
                summary_cursor += 1;
            }
        }
        if summary_cursor != self.crash_summaries.len() {
            return false;
        }

        if !self
            .values
            .iter()
            .zip(values.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .places
            .iter()
            .zip(places.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .roots
            .iter()
            .zip(roots.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .obligations
            .iter()
            .zip(obligations.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .edges
            .iter()
            .zip(edges.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .invocations
            .iter()
            .zip(invocations.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        if !self
            .collection_contracts
            .iter()
            .zip(collection_contracts.iter().map(|(_, row)| row))
            .all(|(stored, live)| stored == live)
        {
            return false;
        }
        self.knowledge
            .iter()
            .zip(knowledge.iter().map(|(_, row)| row))
            .all(|((stored_row, stored_prop), live_row)| {
                stored_row == live_row
                    && propositions.get(live_row.proposition).as_ref() == stored_prop.as_ref()
            })
    }
}

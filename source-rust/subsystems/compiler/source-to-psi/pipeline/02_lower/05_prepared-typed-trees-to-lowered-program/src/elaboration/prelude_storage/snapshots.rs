// Prelude module environment, machine source, nominal call, and checking-table snapshots.

use super::*;

impl NormalizedPreludeModuleEnv {
    pub(super) fn capture(module: &TerminalModule) -> Self {
        let referenced_services: Arc<[NormalizedService]> = module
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
            item: scalar_qual_catalog,
            identity_texts: domain_identity_texts.into(),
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
        let sq_stored = &self.scalar_qualifications.item;
        let sq_live = &module.types.scalar_qualifications;
        if sq_stored.fields != sq_live.fields
            || sq_stored.primitives != sq_live.primitives
            || sq_stored.returns != sq_live.returns
            || sq_stored.sets != sq_live.sets
            || sq_stored.coercions != sq_live.coercions
            || sq_stored.float_entry_ranges != sq_live.float_entry_ranges
            || sq_stored.integer_entry_ranges != sq_live.integer_entry_ranges
            || sq_stored.domains.len() != sq_live.domains.len()
            || self.scalar_qualifications.identity_texts.len() != sq_live.domains.len()
        {
            return false;
        }
        for ((stored_domain, live_domain), expected_text) in sq_stored
            .domains
            .iter()
            .zip(&sq_live.domains)
            .zip(self.scalar_qualifications.identity_texts.iter())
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

impl PartialEq for MachineSourcesSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.matches_live(&other.0)
    }
}

impl Eq for MachineSourcesSnapshot {}

impl MachineSourcesSnapshot {
    pub(super) fn capture(sources: &MachineSources) -> Self {
        Self(sources.clone())
    }

    /// Zero-clone, compile-time exhaustive equality check against live `MachineSources`.
    pub(super) fn matches_live(&self, sources: &MachineSources) -> bool {
        let MachineSources {
            blocks: s_blocks,
            operations: s_operations,
            edges: s_edges,
            obligations: s_obligations,
            call_targets: s_call_targets,
            heads: s_heads,
            predicate_establishments: s_predicate_establishments,
            unreachable: s_unreachable,
            branches: s_branches,
            dead_wildcards: s_dead_wildcards,
        } = &self.0;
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
        s_blocks.len() == blocks.len()
            && s_operations.len() == operations.len()
            && s_edges.len() == edges.len()
            && s_obligations.len() == obligations.len()
            && s_call_targets == call_targets
            && s_heads == heads
            && s_predicate_establishments == predicate_establishments
            && s_unreachable == unreachable
            && s_branches == branches
            && s_dead_wildcards == dead_wildcards
            && s_blocks
                .iter()
                .zip(blocks.iter())
                .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
            && s_operations
                .iter()
                .zip(operations.iter())
                .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
            && s_edges
                .iter()
                .zip(edges.iter())
                .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
            && s_obligations
                .iter()
                .zip(obligations.iter())
                .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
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

impl PartialEq for MachineTablesSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.crash_summary_ids == other.crash_summary_ids
            && self.matches_live(&other.tables, &other.crash_summary_ids)
    }
}

impl Eq for MachineTablesSnapshot {}

impl MachineTablesSnapshot {
    /// Captures `tables` directly after verifying its `crash_summaries` keys
    /// belong exclusively to `sub_machine_ids`.
    pub(super) fn capture(tables: &MachineTables, sub_machine_ids: &[MachineId]) -> Option<Self> {
        let crash_summary_ids: Arc<[MachineId]> = sub_machine_ids
            .iter()
            .copied()
            .filter(|&sub_id| tables.crash_summaries.get(sub_id).is_some())
            .collect();
        if crash_summary_ids.len() != tables.crash_summaries.len() {
            return None;
        }
        Some(Self {
            tables: tables.clone(),
            crash_summary_ids,
        })
    }

    /// Zero-clone, compile-time exhaustive equality check against live `MachineTables`.
    /// Adding any field to `MachineTables` fails to compile until covered here.
    pub(super) fn matches_live(
        &self,
        tables: &MachineTables,
        sub_machine_ids: &[MachineId],
    ) -> bool {
        let MachineTables {
            cpu_obligations: s_cpu_obligations,
            has_body_law_contract: s_has_body_law_contract,
            values: s_values,
            knowledge: s_knowledge,
            propositions: s_propositions,
            places: s_places,
            roots: s_roots,
            obligations: s_obligations,
            edges: s_edges,
            invocations: s_invocations,
            collection_contracts: s_collection_contracts,
            erased_field_terms: s_erased_field_terms,
            mutable_omission_constructions: s_mutable_omission_constructions,
            mutable_omission_stores: s_mutable_omission_stores,
            omitted_field_initializations: s_omitted_field_initializations,
            omission_scope_exits: s_omission_scope_exits,
            quotient_soundness: s_quotient_soundness,
            applied_operations: s_applied_operations,
            restated_ensures: s_restated_ensures,
            realized_guarantees: s_realized_guarantees,
            record_index_equalities: s_record_index_equalities,
            index_arguments: s_index_arguments,
            crash_summaries: s_crash_summaries,
            forwarded_suppliers: s_forwarded_suppliers,
        } = &self.tables;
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

        if s_has_body_law_contract != has_body_law_contract
            || s_values.len() != values.len()
            || s_knowledge.len() != knowledge.len()
            || s_places.len() != places.len()
            || s_roots.len() != roots.len()
            || s_obligations.len() != obligations.len()
            || s_edges.len() != edges.len()
            || s_invocations.len() != invocations.len()
            || s_collection_contracts.len() != collection_contracts.len()
            || s_crash_summaries.len() != crash_summaries.len()
            || s_cpu_obligations != cpu_obligations
            || s_erased_field_terms != erased_field_terms
            || s_mutable_omission_constructions != mutable_omission_constructions
            || s_mutable_omission_stores != mutable_omission_stores
            || s_omitted_field_initializations != omitted_field_initializations
            || s_omission_scope_exits != omission_scope_exits
            || s_quotient_soundness != quotient_soundness
            || s_applied_operations != applied_operations
            || s_restated_ensures != restated_ensures
            || s_realized_guarantees != realized_guarantees
            || s_record_index_equalities != record_index_equalities
            || s_forwarded_suppliers != forwarded_suppliers
        {
            return false;
        }

        match (s_index_arguments.as_deref(), index_arguments.as_deref()) {
            (Some(stored), Some(live)) => {
                if stored.scalars != live.scalars || stored.operations != live.operations {
                    return false;
                }
            }
            (None, None) => {}
            _ => return false,
        }

        let mut summary_cursor = 0;
        for &sub_id in sub_machine_ids {
            if let Some(routes) = crash_summaries.get(sub_id) {
                if self.crash_summary_ids.get(summary_cursor) != Some(&sub_id)
                    || s_crash_summaries.get(sub_id) != Some(routes)
                {
                    return false;
                }
                summary_cursor += 1;
            }
        }
        if summary_cursor != self.crash_summary_ids.len() {
            return false;
        }

        if !s_values
            .iter()
            .zip(values.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_places
            .iter()
            .zip(places.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_roots
            .iter()
            .zip(roots.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_obligations
            .iter()
            .zip(obligations.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_edges
            .iter()
            .zip(edges.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_invocations
            .iter()
            .zip(invocations.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        if !s_collection_contracts
            .iter()
            .zip(collection_contracts.iter())
            .all(|((sid, stored), (lid, live))| sid == lid && stored == live)
        {
            return false;
        }
        s_knowledge
            .iter()
            .zip(knowledge.iter())
            .all(|((sid, stored_row), (lid, live_row))| {
                sid == lid
                    && stored_row == live_row
                    && s_propositions.get(stored_row.proposition)
                        == propositions.get(live_row.proposition)
            })
    }
}

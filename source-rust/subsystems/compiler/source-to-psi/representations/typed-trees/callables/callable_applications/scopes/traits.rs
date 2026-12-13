use super::super::{AppliedCallableOwner, AppliedCallableSignature, CallableApplication};
use crate::source_state::{TypedTrees, signature, trait_definition::AppliedTraitScope};
use symbols::SymbolHandle;

// The existing installation loop owns these transient requests for both a
// program preparation and a newly constructed call's exact application.
type CallableSignatureRequest = (
    SymbolHandle,
    SymbolHandle,
    crate::source_state::type_identity::NormalizedTypeIdentity,
    SymbolHandle,
    crate::source_state::trait_definition::TraitApplicationEnvironment,
    Vec<(
        crate::source_state::trait_definition::TraitRefinementClause,
        crate::source_state::trait_definition::TraitApplicationEnvironment,
    )>,
);

/// Signatures requested by a particular set of trait scopes, ready for substitution.
pub struct CallableSignatureRequests {
    pending: Vec<CallableSignatureRequest>,
    deferred: Vec<crate::source_state::trait_definition::TraitApplicationEnvironment>,
}

impl TypedTrees {
    pub fn applied_callable_signature(
        &self,
        application: &AppliedTraitScope<'_>,
        requirement: SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        if let Some(closed) = self.closed_requirement_application(requirement)
            && self.requirement_application_matches_contract_scope(requirement, application)
        {
            return Some(closed.signature);
        }
        let (owner, identity) = application.callable_contract_key(self)?;
        self.applied_callable_signatures
            .iter()
            .find_map(|(_, prepared)| {
                let AppliedCallableOwner::Trait {
                    declaration,
                    application: prepared_identity,
                    ..
                } = &prepared.owner
                else {
                    return None;
                };
                if *declaration != owner
                    || *prepared_identity != identity
                    || prepared.signature.symbol != requirement
                {
                    return None;
                }
                Some(&prepared.signature)
            })
            // A Build may close a provider's entire public contract without
            // a source call ever requesting a separate applied signature.
            .or_else(|| self.closed_requirement_in_scope(application, requirement))
    }

    /// A witness names this exact applied header. The requirement's own generic
    /// parameters remain bound so the proof holds for every choice of them.
    pub fn refined_witness(
        &self,
        scope: &AppliedTraitScope<'_>,
        member: SymbolHandle,
    ) -> Option<SymbolHandle> {
        if let Some(header) = self.closed_requirement_in_scope(scope, member) {
            return Some(header.symbol);
        }
        let (owner, key) = scope.callable_contract_key(self)?;
        self.applied_callable_signatures
            .iter()
            .find_map(|(_, row)| match row.owner {
                AppliedCallableOwner::Trait {
                    declaration,
                    application,
                    witness,
                    ..
                } if declaration == owner
                    && application == key
                    && row.signature.symbol == member
                    && witness.is_valid() =>
                {
                    Some(witness)
                }
                _ => None,
            })
    }

    /// Recover the applied header selected for a conformance proof. A closed
    /// member can name the concrete record arguments of the receiving scope.
    pub fn refined_witness_header(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(SymbolHandle, &signature::StateSignature)> {
        if !self.symbols.symbols().nodes().is_valid(symbol)
            || !self.symbols.get(symbol).generated_from.is_valid()
        {
            return None;
        }
        if let Some(closed) = self.closed_requirement_application(symbol) {
            let scope = closed.trait_scope.scope(self)?;
            return scope
                .refines_requirement(self, closed.signature)
                .then_some((closed.template, closed.signature));
        }
        self.applied_callable_signatures
            .iter()
            .find_map(|(_, row)| match row.owner {
                AppliedCallableOwner::Trait { witness, .. } if witness == symbol => {
                    Some((row.signature.symbol, &row.signature))
                }
                _ => None,
            })
    }

    /// The header an implementation's own row is checked against. For a
    /// trait over static record arguments it is the conformance's closed
    /// header, which names the requirement as an explicit call does: the
    /// applied header typing prepared for such a trait keeps the template's
    /// source selections. Any other trait keeps its applied header.
    pub fn conformance_requirement_header(
        &self,
        application: &AppliedTraitScope<'_>,
        requirement: SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        use crate::source_state::data::TypeParameterKind;
        let over_records = self
            .trait_type_parameters(application.declaration)
            .iter()
            .any(|parameter| {
                matches!(
                    parameter.kind,
                    TypeParameterKind::Const { .. } | TypeParameterKind::Implementation
                )
            });
        if over_records
            && let Some(closed) = self.closed_requirement_in_scope(application, requirement)
        {
            return Some(closed);
        }
        self.applied_callable_signature(application, requirement)
    }

    /// The already closed header of a requirement with no local arguments
    /// in this exact declaring trait application.
    pub fn closed_requirement_in_scope(
        &self,
        scope: &AppliedTraitScope<'_>,
        template: SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        let mut matching = self
            .closed_requirement_applications_for_template(template)
            .filter(|closed| {
                closed.local_arguments.is_empty()
                    && self.requirement_application_matches_contract_scope(
                        closed.signature.symbol,
                        scope,
                    )
            });
        let header = matching.next()?.signature;
        matching.next().is_none().then_some(header)
    }

    /// Prepare the public signatures of the exact retained application
    /// before constructing its runtime actuals. The ordinary program pass
    /// uses the same request and installation operations; this grants no
    /// conformance proof or executable body.
    pub fn prepare_applied_callable_signatures_for_application(
        &mut self,
        lexical_owner: SymbolHandle,
        application: crate::source_state::types::TypeReferenceHandle,
    ) -> Result<(), &'static str> {
        if !self
            .type_reference_table
            .contains_type_reference(application)
            || !self.symbols.symbols().nodes().is_valid(lexical_owner)
        {
            return Err("applied callable lost its source application owner");
        }
        let scope = self
            .applied_requirement_scope(lexical_owner, application)
            .ok_or("applied callable lost its complete requirement application")?;
        let pending = self.applied_callable_signature_requests(vec![scope]);
        pending.apply(self)
    }

    /// Prepare the applied signatures of each named implementation whose
    /// trait takes a static record argument (`L satisfies Laws<Frame, V>`),
    /// so a call that names the implementation (`L::rejects(frame)`)
    /// selects its member. Such an application has an identity only once
    /// its record arguments are typed, and it changes as they are closed, so
    /// specialization prepares the one a call names again (`only`).
    pub fn prepare_static_record_implementation_signatures(
        &mut self,
        only: Option<SymbolHandle>,
    ) -> Result<(), &'static str> {
        use crate::source_state::data::TypeParameterKind;
        let takes_record_arg = |edge: &crate::source_state::trait_definition::Conformance| {
            self.trait_definition_by_symbol(edge.trait_symbol)
                .is_some_and(|declaration| {
                    self.trait_type_parameters(declaration)
                        .iter()
                        .any(|parameter| {
                            matches!(
                                parameter.kind,
                                TypeParameterKind::Const { .. } | TypeParameterKind::Implementation
                            )
                        })
                })
        };
        let roots = if let Some(symbol) = only {
            self.conformance_by_symbol(symbol)
                .filter(|edge| takes_record_arg(edge))
                .and_then(|edge| AppliedTraitScope::from_conformance(self, edge))
                .into_iter()
                .collect::<Vec<_>>()
        } else {
            self.conformances()
                .iter()
                .filter(|edge| takes_record_arg(edge))
                .filter_map(|edge| AppliedTraitScope::from_conformance(self, edge))
                .collect::<Vec<_>>()
        };
        if roots.is_empty() {
            return Ok(());
        }
        let pending = self.applied_callable_signature_requests(roots);
        pending.apply(self)
    }

    pub fn applied_callable_signature_requests<'program>(
        &'program self,
        mut roots: Vec<AppliedTraitScope<'program>>,
    ) -> CallableSignatureRequests {
        if roots.is_empty() {
            return CallableSignatureRequests {
                pending: Vec::new(),
                deferred: Vec::new(),
            };
        }
        let mut bound_roots = Vec::new();
        for root in &roots {
            root.visit(self, &mut |scope| {
                for bound in &scope.declaration.conformance_bounds {
                    if let Some(bound) = scope.bound_scope(self, bound.binder) {
                        bound_roots.push(bound);
                    }
                }
                if !scope.declaration.type_parameters.is_empty() {
                    for parameter in self.trait_type_parameters(scope.declaration) {
                        if matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Const { .. }
                        ) && let Some(bound) = scope.bound_scope(self, parameter.symbol)
                        {
                            bound_roots.push(bound);
                        }
                    }
                }
            });
        }
        roots.extend(bound_roots);
        let mut pending = Vec::new();
        let mut deferred = Vec::new();
        for scope in roots {
            scope.visit(self, &mut |scope| {
                let signatures = self.trait_machine_signatures(scope.declaration);
                if signatures.is_empty() {
                    return;
                }
                let mut scope_deferred = false;
                let mut contract_key: Option<
                    Option<(
                        SymbolHandle,
                        crate::source_state::type_identity::NormalizedTypeIdentity,
                    )>,
                > = None;
                for signature in signatures {
                    let clauses = scope.callable_refinement_clauses(self, signature.name.as_str());
                    if signature.type_parameters.is_empty()
                        && scope.substitutions.is_empty()
                        && scope.declaration.lifetime_parameters.is_empty()
                        && clauses.is_empty()
                    {
                        continue;
                    }
                    let Some((owner, identity)) =
                        *contract_key.get_or_insert_with(|| scope.callable_contract_key(self))
                    else {
                        if !scope_deferred {
                            deferred.push(scope.environment());
                            scope_deferred = true;
                        }
                        continue;
                    };
                    if !clauses.is_empty() {
                        for closed in self
                            .closed_requirement_applications_for_template(signature.symbol)
                            .filter(|closed| {
                                self.requirement_application_matches_scope(
                                    closed.signature.symbol,
                                    scope,
                                ) && !self.requirement_application_matches_contract_scope(
                                    closed.signature.symbol,
                                    scope,
                                )
                            })
                        {
                            pending.push((
                                scope.declaration.symbol,
                                owner,
                                identity,
                                closed.signature.symbol,
                                scope.environment(),
                                clauses.clone(),
                            ));
                        }
                    }
                    pending.push((
                        scope.declaration.symbol,
                        owner,
                        identity,
                        signature.symbol,
                        scope.environment(),
                        clauses,
                    ));
                }
            });
        }
        CallableSignatureRequests { pending, deferred }
    }
}

const PREPARED_ROW_INLINE_LIMIT: usize = 16;

type PreparedRowKey = (
    (u32, u32),
    (u32, u32),
    crate::source_state::type_identity::NormalizedTypeIdentity,
);

#[inline]
fn prepared_row_hash(key: PreparedRowKey) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, key)
}

#[derive(Default)]
struct PreparedRowSet {
    entries: Vec<PreparedRowKey>,
    slots: Option<Box<[Option<usize>]>>,
}

impl PreparedRowSet {
    fn contains(&self, key: PreparedRowKey) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (prepared_row_hash(key) as usize) & slot_mask;
        while let Some(entry_index) = slots[slot_position] {
            if self.entries[entry_index] == key {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        false
    }

    fn insert(&mut self, key: PreparedRowKey) {
        if self.contains(key) {
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push(key);
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > PREPARED_ROW_INLINE_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot_position = (prepared_row_hash(entry_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = prepared_row_hash(self.entries[entry_index]);
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = Some(entry_index);
    }
}

impl CallableSignatureRequests {
    pub fn apply(self, program: &mut TypedTrees) -> Result<(), &'static str> {
        let mut current = self;
        loop {
            let initial_revision = program.applied_callable_signatures.revision();
            let pending = current.pending;
            let deferred = current.deferred;
            if !pending.is_empty() {
                let row_key =
                    |requirement: SymbolHandle,
                     declaration: SymbolHandle,
                     identity: crate::source_state::type_identity::NormalizedTypeIdentity|
                     -> PreparedRowKey {
                        (
                            (requirement.arena_index(), requirement.generation()),
                            (declaration.arena_index(), declaration.generation()),
                            identity,
                        )
                    };
                let index_rows = |program: &TypedTrees| {
                    let mut rows = PreparedRowSet::default();
                    for (_, prepared) in program.applied_callable_signatures.iter() {
                        if let AppliedCallableOwner::Trait {
                            declaration,
                            application,
                            ..
                        } = prepared.owner
                        {
                            rows.insert(row_key(
                                prepared.signature.symbol,
                                declaration,
                                application,
                            ));
                        }
                    }
                    (rows, program.applied_callable_signatures.revision())
                };
                let (mut prepared_rows, mut indexed_revision) = index_rows(program);
                for (trait_symbol, owner, identity, requirement, environment, clauses) in pending {
                    if program.applied_callable_signatures.revision() != indexed_revision {
                        (prepared_rows, indexed_revision) = index_rows(program);
                    }
                    if prepared_rows.contains(row_key(requirement, owner, identity)) {
                        continue;
                    }
                    let (mut applied, is_closed) = if let Some(closed) =
                        program.closed_requirement_application(requirement)
                    {
                        (closed.signature.clone(), true)
                    } else {
                        let application = program.materialize_trait_application(&environment)?;
                        let arguments =
                            program.trait_application_arguments(trait_symbol, &application)?;
                        let Some(applied) = CallableApplication {
                            trait_region_application: Some((
                                environment.clone(),
                                environment.frame_count(),
                            )),
                            ..CallableApplication::default()
                        }
                        .nominal(
                            program,
                            trait_symbol,
                            requirement,
                            &arguments,
                        )?
                        else {
                            continue;
                        };
                        (applied, false)
                    };
                    program.apply_callable_refinements(&mut applied, &clauses)?;
                    let scope = environment.retain(program)?;
                    let inserted = row_key(applied.symbol, owner, identity);
                    let before_insert = program.applied_callable_signatures.revision();
                    let witness =
                        if clauses.is_empty() || applied.type_parameters.is_empty() || is_closed {
                            SymbolHandle::invalid()
                        } else {
                            program.symbols.insert_generated_root_from(
                                requirement,
                                program.symbols.get(requirement).kind,
                                applied.name.as_str(),
                            )
                        };
                    program
                        .applied_callable_signatures
                        .insert(AppliedCallableSignature {
                            owner: AppliedCallableOwner::Trait {
                                declaration: owner,
                                witness,
                                application: identity,
                                scope,
                            },
                            signature: applied,
                        });
                    let after_insert = program.applied_callable_signatures.revision();
                    if before_insert == indexed_revision && after_insert == before_insert + 1 {
                        prepared_rows.insert(inserted);
                        indexed_revision = after_insert;
                    } else {
                        (prepared_rows, indexed_revision) = index_rows(program);
                    }
                }
            }
            if deferred.is_empty()
                || program.applied_callable_signatures.revision() == initial_revision
            {
                break;
            }
            // Retry scopes whose contract keys depended on an inner conformance's
            // applied callable signature installed during this pass.
            let next_roots = deferred
                .iter()
                .filter_map(|environment| environment.scope(program))
                .collect::<Vec<_>>();
            if next_roots.is_empty() {
                break;
            }
            current = program.applied_callable_signature_requests(next_roots);
        }
        Ok(())
    }
}

impl TypedTrees {
    pub fn materialize_trait_application_arguments(
        &mut self,
        environment: &crate::source_state::trait_definition::TraitApplicationEnvironment,
    ) -> Result<Vec<crate::source_state::types::TypeReferenceHandle>, &'static str> {
        let trait_symbol = environment
            .scope(self)
            .ok_or("applied callable lost its complete source environment")?
            .declaration
            .symbol;
        let application = self.materialize_trait_application(environment)?;
        self.trait_application_arguments(trait_symbol, &application)
    }

    pub(crate) fn materialize_trait_application(
        &mut self,
        environment: &crate::source_state::trait_definition::TraitApplicationEnvironment,
    ) -> Result<CallableApplication, &'static str> {
        let scope = environment
            .scope(self)
            .ok_or("applied callable lost its complete source environment")?;
        let substitutions = scope.substitutions;
        let scope_starts = scope.substitution_scope_starts;
        let argument_owner = scope.argument_owner;
        let mut application = CallableApplication {
            types: Vec::with_capacity(substitutions.len()),
            trait_region_application: Some((environment.clone(), 0)),
            ..CallableApplication::default()
        };
        let mut group = Vec::new();
        for (ordinal, start) in scope_starts.iter().copied().enumerate() {
            let end = scope_starts
                .get(ordinal + 1)
                .copied()
                .unwrap_or(substitutions.len());
            let frame_slice = &substitutions[start..end];
            if frame_slice.is_empty() {
                continue;
            }
            if let Some((_, preceding_frames)) = &mut application.trait_region_application {
                *preceding_frames = ordinal;
            }
            if frame_slice.len() == 1 {
                let (parameter, argument) = frame_slice[0];
                let applied = application.type_reference(self, argument)?;
                if ordinal == 0
                    && applied.is_valid()
                    && !self
                        .type_reference_table
                        .operand_lifetime_owner(applied)
                        .is_valid()
                {
                    self.type_reference_table
                        .retain_operand_lifetime_owner(applied, argument_owner)?;
                }
                application.types.push((parameter, applied));
                continue;
            }
            group.clear();
            group.reserve(frame_slice.len());
            for &(parameter, argument) in frame_slice {
                let applied = application.type_reference(self, argument)?;
                if ordinal == 0
                    && applied.is_valid()
                    && !self
                        .type_reference_table
                        .operand_lifetime_owner(applied)
                        .is_valid()
                {
                    self.type_reference_table
                        .retain_operand_lifetime_owner(applied, argument_owner)?;
                }
                group.push((parameter, applied));
            }
            application.types.append(&mut group);
        }
        Ok(application)
    }

    fn trait_application_arguments(
        &self,
        trait_symbol: SymbolHandle,
        application: &CallableApplication,
    ) -> Result<Vec<crate::source_state::types::TypeReferenceHandle>, &'static str> {
        let declaration = self
            .trait_definition_by_symbol(trait_symbol)
            .ok_or("applied callable lost its declaring trait")?;
        if declaration.type_parameters.is_empty() {
            return Ok(Vec::new());
        }
        let parameters = self.trait_type_parameters(declaration);
        let mut arguments = Vec::with_capacity(parameters.len());
        for parameter in parameters.iter() {
            let symbol = parameter.symbol;
            let argument = application
                .types
                .iter()
                .rev()
                .find(|(candidate, _)| *candidate == symbol)
                .map(|(_, argument)| *argument)
                .ok_or("applied callable lost a trait argument")?;
            arguments.push(argument);
        }
        Ok(arguments)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::type_identity::TypeIdentityTable;

    #[test]
    fn prepared_row_set_rehashes_and_deduplicates() {
        let identities = TypeIdentityTable::default();
        let mut set = PreparedRowSet::default();
        let mut keys = Vec::new();
        for step in (1u32..=36).rev() {
            let identity = identities.intern(&format!("row-{step}"));
            let key = ((step, 1), (step * 3, 2), identity);
            set.insert(key);
            set.insert(key);
            keys.push(key);
        }
        assert!(set.slots.is_some());
        assert_eq!(set.entries.len(), 36);
        for key in &keys {
            assert!(set.contains(*key));
        }
        let missing = identities.intern("missing-row");
        assert!(!set.contains(((999, 1), (999, 2), missing)));
    }
}

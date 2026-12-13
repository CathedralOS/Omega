//! Bind service effects to checked trait applications. A reach row closes over
//! the declared parents, while an invocation keeps the directly named receiver.
use super::{
    AppliedTraitScope, TraitApplicationArguments, TraitApplicationEnvironment, TraitDefinition,
};
use crate::source_state::{TypedTrees, types::TypeReferenceNode};

impl TypedTrees {
    /// Recover the exact application carried by this effect coordinate, including
    /// the lexical owner and each substituted parent frame.
    pub fn service_reach_scope(
        &self,
        id: semantic_vocabulary::ServiceReachId,
    ) -> Option<AppliedTraitScope<'_>> {
        let row = self.service_reaches.definition(id)?;
        if let Some(application) = &row.application {
            return application.arguments.scope(self);
        }
        let declaration = self.trait_definition_by_symbol(row.symbol)?;
        if !declaration.is_boundary
            || !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
        {
            return None;
        }
        AppliedTraitScope::new(
            self,
            declaration,
            TraitApplicationArguments {
                lexical_owner: declaration.symbol,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
    }

    /// Describe an effect as seen by a selected service receiver. Service
    /// slots and their inherited parents use complete substituted identities.
    pub fn service_effect_scope<'program>(
        &'program self,
        id: semantic_vocabulary::ServiceReachId,
        receiver: Option<&AppliedTraitScope<'program>>,
    ) -> Result<AppliedTraitScope<'program>, &'static str> {
        let member = self
            .service_reach_scope(id)
            .ok_or("effect requires its complete boundary service application")?;
        Ok(match receiver {
            // The effect's own arguments were written where the member declares
            // its reach, so they keep that lexical owner under the receiver's
            // frames; the receiver's owner would hide its own substitutions.
            Some(owner) => {
                let argument_owner = member.argument_owner;
                let mut scope = member.preceded_by(owner);
                scope.argument_owner = argument_owner;
                scope
            }
            None => member,
        })
    }

    /// Form an explicitly written service row under the declaration's binder telescope.
    pub fn checked_service_scope<'a>(
        &'a self,
        declaration: &'a TraitDefinition,
        application: TraitApplicationArguments<'_>,
    ) -> Result<AppliedTraitScope<'a>, &'static str> {
        use crate::source_state::data::TypeParameterKind;
        let scope = AppliedTraitScope::new(self, declaration, application)
            .ok_or("wrong number of static or lifetime arguments for the boundary service")?;
        for (parameter, argument) in self
            .trait_type_parameters(declaration)
            .iter()
            .zip(application.arguments)
        {
            match parameter.kind {
                TypeParameterKind::Const { type_reference } => {
                    let Some(expected) = self.primitive_type_reference(type_reference) else {
                        return Err(
                            "an applied service const binder requires a supported scalar carrier",
                        );
                    };
                    if !crate::source_state::type_identity::scoped_scalar_argument_matches(
                        self,
                        *argument,
                        expected,
                        &[],
                        &[],
                    ) {
                        return Err(
                            "the boundary service const argument does not inhabit its declared carrier",
                        );
                    }
                }
                TypeParameterKind::Type => {
                    if matches!(
                        self.type_reference_node(*argument),
                        TypeReferenceNode::ConstExpression(_)
                    ) || self
                        .static_operand_from_type_reference(*argument)
                        .is_ok_and(|operand| {
                            self.data_type_parameter_by_symbol(operand.symbol)
                                .is_some_and(|binder| {
                                    matches!(
                                        binder.kind,
                                        TypeParameterKind::Const { .. }
                                            | TypeParameterKind::Value { .. }
                                    )
                                })
                                || self.const_declaration_by_symbol(operand.symbol).is_some()
                        })
                    {
                        return Err("the boundary service type parameter received a value");
                    }
                }
                TypeParameterKind::Machine { .. } => {
                    let valid = self
                        .static_operand_from_type_reference(*argument)
                        .is_ok_and(|operand| {
                            operand.symbol.is_valid()
                                && self.symbols.symbols().nodes().is_valid(operand.symbol)
                                && (self
                                    .machine_by_own_or_state_symbol(operand.symbol)
                                    .is_some()
                                    || self.trait_machine_signature(operand.symbol).is_some()
                                    || self
                                        .data_type_parameter_by_symbol(operand.symbol)
                                        .is_some_and(|binder| {
                                            matches!(binder.kind, TypeParameterKind::Machine { .. })
                                        }))
                        });
                    if !valid {
                        return Err(
                            "the boundary service machine parameter requires a machine or machine parameter",
                        );
                    }
                }
                _ => return Err("the applied service has an unsupported binder kind"),
            }
        }
        Ok(scope)
    }

    /// Close the authored application over the parent's own argument telescope.
    /// The entries axis uses the canonical ID alone and never takes this closure.
    pub fn settle_applied_service_lineage(&mut self) -> Result<(), &'static str> {
        let mut pending = self
            .service_reaches
            .all_definitions()
            .filter_map(|(id, row)| row.application.is_some().then_some(id))
            .collect::<std::collections::VecDeque<_>>();
        if pending.is_empty() {
            return Ok(());
        }
        for id in &pending {
            self.service_reach_scope(*id)
                .ok_or("an applied effect lost its declaration")?
                .try_visit(self, &mut |_| Ok(()))?;
        }
        let mut known = CanonicalServiceTable::default();
        let mut completed: Vec<bool> = Vec::new();
        while let Some(id) = pending.pop_front() {
            let slot = id.0 as usize;
            if slot < completed.len() && completed[slot] {
                continue;
            }
            if slot >= completed.len() {
                completed.resize(slot + 1, false);
            }
            completed[slot] = true;
            let scope = self
                .service_reach_scope(id)
                .ok_or("an applied service lost its checked boundary")?;
            let identity = scope
                .canonical_service_application_identity(self)
                .filter(|&identity| self.type_identities.text(identity).is_some())
                .ok_or("an applied service lost its normalized identity")?;
            let symbol = scope.declaration.symbol;
            let key = (symbol.arena_index(), symbol.generation(), identity);
            let canonical = known.get_or_insert(key, id);
            let parents = scope
                .parent_scopes(self)?
                .into_iter()
                .filter(|scope| scope.declaration.is_boundary)
                .map(|scope| scope.environment())
                .collect::<Vec<_>>();
            self.service_reaches.set_canonical_id(id, canonical);
            let mut ids = Vec::with_capacity(parents.len());
            for parent in parents {
                let parent = self.intern_service_reach_environment(&parent)?;
                pending.push_back(parent);
                ids.push(parent);
            }
            self.service_reaches.set_parents(id, ids);
        }
        Ok(())
    }

    pub(crate) fn intern_service_reach_environment(
        &mut self,
        environment: &TraitApplicationEnvironment,
    ) -> Result<semantic_vocabulary::ServiceReachId, &'static str> {
        let scope = environment
            .scope(self)
            .ok_or("service substitution lost its checked declaration")?;
        let symbol = scope.declaration.symbol;
        let identity = scope
            .canonical_service_application_identity(self)
            .filter(|&identity| self.type_identities.text(identity).is_some())
            .ok_or("substituted service lacks a portable application identity")?;
        if let Some((id, _)) = self.service_reaches.all_definitions().find(|(id, row)| {
            row.symbol == symbol
                && self
                    .service_reach_scope(*id)
                    .and_then(|existing| existing.canonical_service_application_identity(self))
                    == Some(identity)
        }) {
            return Ok(id);
        }
        let name = scope.declaration.name.as_str().to_owned();
        let arguments = environment.retain(self)?;
        Ok(self
            .service_reaches
            .push_derived(crate::source_tables::ServiceReachDefinition {
                symbol,
                name,
                canonical: None,
                parents: Vec::new(),
                application: Some(crate::source_tables::ServiceReachApplication {
                    lexical_owner: arguments.supplying_owner(),
                    arguments,
                }),
            }))
    }

    pub fn service_reach_application_identity(
        &self,
        id: semantic_vocabulary::ServiceReachId,
    ) -> Option<String> {
        let identity = self
            .service_reach_scope(id)?
            .canonical_service_application_identity(self)?;
        self.type_identity_text(identity)
    }
}

type CanonicalServiceKey = (u32, u32, crate::type_identity::TypeIdentityId);

const CANONICAL_SERVICE_INLINE_LIMIT: usize = 16;

fn canonical_service_key_hash(service_key: CanonicalServiceKey) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, service_key)
}

#[derive(Default)]
struct CanonicalServiceTable {
    entries: Vec<(CanonicalServiceKey, semantic_vocabulary::ServiceReachId)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl CanonicalServiceTable {
    fn find_entry(&self, service_key: CanonicalServiceKey) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == service_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (canonical_service_key_hash(service_key) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == service_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(service_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (canonical_service_key_hash(service_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn get_or_insert(
        &mut self,
        service_key: CanonicalServiceKey,
        service_id: semantic_vocabulary::ServiceReachId,
    ) -> semantic_vocabulary::ServiceReachId {
        if let Some(entry_index) = self.find_entry(service_key) {
            return self.entries[entry_index].1;
        }
        let entry_index = self.entries.len();
        self.entries.push((service_key, service_id));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position =
                    (canonical_service_key_hash(service_key) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > CANONICAL_SERVICE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        service_id
    }
}

#[cfg(test)]
mod canonical_service_table_tests {
    use super::*;

    #[test]
    fn canonical_service_table_rehashes_and_keeps_first_canonical_id() {
        let identities = crate::type_identity::TypeIdentityTable::default();
        let mut table = CanonicalServiceTable::default();
        let ids: Vec<_> = (0u32..36)
            .map(|step| identities.intern(&format!("service-{step}")))
            .collect();
        for step in (0u32..36).rev() {
            let key = (step, 1, ids[step as usize]);
            let first_id = semantic_vocabulary::ServiceReachId(step + 1);
            let duplicate_id = semantic_vocabulary::ServiceReachId(step + 100);
            assert_eq!(table.get_or_insert(key, first_id), first_id);
            assert_eq!(table.get_or_insert(key, duplicate_id), first_id);
        }
        assert!(table.slots.is_some());
        for step in 0u32..36 {
            let key = (step, 1, ids[step as usize]);
            let first_id = semantic_vocabulary::ServiceReachId(step + 1);
            assert_eq!(
                table.get_or_insert(key, semantic_vocabulary::ServiceReachId(999)),
                first_id
            );
        }
    }
}

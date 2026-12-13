#![deny(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
    /// The one requirement that owns this body. A reference row owns no
    /// body and supplies no context here. Both source spellings therefore
    /// share the same advertised entry and the same root-only body check.
    pub(crate) fn conformer_requirement(
        &self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Option<(SymbolHandle, &'t StateSignature)>> {
        let typed = self.typed;
        // A mathematical declaration has no executable entry for a requirement
        // to replace. The signature reads the requirement at the trait's
        // actual arguments and states its law beside the machine's own
        // (`signature::satisfaction`).
        if self.mathematical {
            return Ok(None);
        }
        // Name the conformer: the refusal is raised before its signature is read.
        let unserved = |what| {
            self.read_failure_at(
                refuse_at(id, Unserved::Machine(what)),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let foreign_at = |what: &str| {
            self.read_failure_at(
                foreign(id, what),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let context = match self.declared_requirement_origin(id, machine)? {
            Some(context) => context,
            None => {
                let authored = typed.lifetime_declaration_owner(machine.symbol);
                if authored.is_valid() && authored != machine.symbol {
                    typed
                        .validate_executable_template_symbol(authored)
                        .map_err(foreign_at)?;
                }
                let Some((_, row)) = typed.owned_conformance_realization(authored) else {
                    return Ok(None);
                };
                // The typed capture, when present, fixes the owning map's
                // exact application. The template's generic check instead
                // retains its own lexical telescope as a rigid scope.
                let scope = typed
                    .machine_conformance_requirement_scope(
                        machine.symbol,
                        row.declaring_trait,
                        row.requirement,
                    )
                    .map_err(foreign_at)?
                    .ok_or_else(|| foreign_at("conformer lost its exact owning application"))?;
                let public_method =
                    self.provider_method_requirement(id, machine.symbol, row.requirement)?;
                if public_method.is_some_and(|method| {
                    !typed.requirement_application_matches_contract_scope(method.symbol, &scope)
                }) {
                    return Err(foreign_at(
                        "the selected method belongs to another trait application",
                    ));
                }
                let requirement = public_method
                    .or_else(|| typed.conformance_requirement_header(&scope, row.requirement))
                    .or_else(|| {
                        (scope.substitutions.is_empty()
                            && scope.declaration.lifetime_parameters.is_empty())
                        .then(|| {
                            typed.trait_machine_signature_by_symbol(
                                scope.declaration,
                                row.requirement,
                            )
                        })
                        .flatten()
                    })
                    .ok_or_else(|| foreign_at("conformer lost its prepared owning requirement"))?;
                let Some([entry]) = typed.machine_states(machine).as_array() else {
                    return Err(foreign_at("conformer without one owned entry state"));
                };
                if !typed.instantiated_machine_state_matches(
                    machine.symbol,
                    authored,
                    row.realization_state,
                    entry.symbol,
                ) {
                    return Err(foreign_at("conformer disagrees with its exact owning row"));
                }
                (row.declaring_trait, requirement)
            }
        };
        let (owner, _) = context;
        let definition = self
            .typed
            .trait_definition_by_symbol(owner)
            .ok_or_else(|| foreign_at("conformer lost its originating trait declaration"))?;
        // A parent edge leaves the requirement's own contract as declared;
        // its application is judged with the trait (`served_trait_header`).
        if crate::read::subjects::served_trait_header(typed, definition).is_err() {
            return Err(unserved(
                "declared requirement needs its complete trait application",
            ));
        }
        if machine.is_public && !definition.is_public {
            return Err(self.read_failure_at(
                crate::reject(
                    id,
                    self.declared_at(machine.symbol),
                    "conformer is more visible than its requirement",
                ),
                machine.symbol,
                "the requirement it satisfies",
            ));
        }
        Ok(Some(context))
    }

    pub(super) fn declared_requirement_origin(
        &self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Option<(SymbolHandle, &'t StateSignature)>> {
        if machine.satisfies.is_empty() {
            return Ok(None);
        }
        // Name the conformer: the refusal is raised before its signature is read.
        let unserved = |what| {
            self.read_failure_at(
                refuse_at(id, Unserved::Machine(what)),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let foreign_at = |what: &str| {
            self.read_failure_at(
                foreign(id, what),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let edges = self.typed.machine_trait_conformances(machine);
        let Some([edge]) = edges.as_array() else {
            return Err(if edges.is_empty() {
                foreign_at("conformer with non-empty satisfies span lost its requirement edge")
            } else {
                // conformances.md, "Exact requirement edges": a machine may
                // declare at most one `satisfies` edge.
                self.read_failure_at(
                    crate::reject(
                        id,
                        self.declared_at(machine.symbol),
                        "machine may declare at most one satisfies requirement",
                    ),
                    machine.symbol,
                    "the requirement it satisfies",
                )
            });
        };
        if edge.external_binding.is_some()
            || edge.external_binding_source_span.is_some()
            || edge.via_expression.is_valid()
        {
            return Err(foreign_at(
                "declared requirement retains retired external supply metadata",
            ));
        }
        let typed = self.typed;
        let (definition, requirement) =
            match crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
            {
                Some(crate::source_state::machine::SatisfiedDeclaration::Trait {
                    definition,
                    requirement,
                }) => (definition, requirement),
                Some(_) => {
                    return Err(unserved(
                        "declared edge without one exact trait requirement",
                    ));
                }
                None => {
                    return Err(foreign_at(
                        "declared satisfies edge lost its target declaration",
                    ));
                }
            };
        if edge.requirement_symbol != requirement.symbol || edge.symbol != definition.symbol {
            return Err(foreign_at(
                "declared requirement identity differs from its resolved edge",
            ));
        }
        if let Some((_, row)) = self.typed.owned_conformance_realization(machine.symbol)
            && (row.declaring_trait != definition.symbol || row.requirement != requirement.symbol)
        {
            return Err(foreign_at(
                "inline and declared edges name different requirements",
            ));
        }
        let scope =
            crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                typed, machine, edge,
            )
            .ok_or_else(|| foreign_at("declared edge lost its trait application"))?;
        // The trait application fixes enclosing binders. The selected call
        // additionally fixes the generic parameters on the requirement itself.
        let header = if let Some(method) =
            self.provider_method_requirement(id, machine.symbol, requirement.symbol)?
        {
            if !typed.requirement_application_matches_contract_scope(method.symbol, &scope) {
                return Err(foreign_at(
                    "the selected method belongs to another trait application",
                ));
            }
            method
        } else if scope.keeps_declared_signatures(typed) {
            requirement
        } else {
            typed
                .closed_requirement_in_scope(&scope, requirement.symbol)
                .ok_or_else(|| {
                    foreign_at("declared edge lost its prepared requirement application")
                })?
        };
        Ok(Some((definition.symbol, header)))
    }

    pub(super) fn same_conformer_shape(
        &mut self,
        id: MachineId,
        body: &Signature,
        required: &Signature,
        machine: SymbolHandle,
    ) -> Checked<()> {
        // Distinct declarations own distinct lifetime binders. Compare the
        // supplied signature after instantiating it in the requirement's
        // regions, for both inherited clauses and the advertised entry.
        if !self.same_signature(id, required, body, machine)? || body.erased != required.erased {
            return Err(crate::reject(
                id,
                self.declared_at(machine),
                "member signature differs from its requirement's",
            ));
        }
        Ok(())
    }

    /// An owning body inherits missing logical clauses and progress from
    /// its requirement. A selection row supplies no body context
    /// (conformances.md, "Binding a machine to a requirement"). Logical
    /// clauses retain formal positions; progress is owed by the actual body.
    /// Written clauses still owe refinement, and omitted operational
    /// ceilings retain their separate inference rules.
    pub(super) fn inherit_requirement_contract(
        &mut self,
        id: MachineId,
        machine: &'t Machine,
        signature: &mut Signature,
        names: &mut MachineNames,
    ) -> Checked<()> {
        let Some((_, requirement)) = self.conformer_requirement(id, machine)? else {
            return Ok(());
        };
        if matches!(signature.termination, Termination::Silent) {
            signature.termination = self.requirement_termination(requirement);
        }
        let clauses = span(
            |span| self.typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "contract span",
        )?;
        let (mut has_authored_requires, mut has_authored_ensures) = (false, false);
        for clause in clauses {
            if clause.keyword_source_span.is_none() {
                continue;
            }
            if clause.kind == SignatureContractKind::Requires {
                has_authored_requires = true;
            } else if clause.kind == SignatureContractKind::Ensures {
                has_authored_ensures = true;
            }
            if has_authored_requires && has_authored_ensures {
                break;
            }
        }
        let requires = !has_authored_requires;
        let ensures = !has_authored_ensures;
        if !requires && !ensures {
            return Ok(());
        }
        let (inherited, mut inherited_names) =
            self.with_boundary_provider_requirement(requirement.symbol, |program| {
                // The requirement is applied by this machine's implementation and
                // names its binders; its view is read for this machine.
                let owner = program
                    .unapplied_map_body(machine.symbol)
                    .then_some(machine.symbol)
                    .or(program.signature_view_owner);
                let outer = std::mem::replace(&mut program.signature_view_owner, owner);
                let read = if program.rigid && program.is_generic_template(machine) {
                    program.with_method_parameters(id, machine, requirement, |program| {
                        let enclosing = program.value_binders(id, machine)?;
                        let own = program.requirement_value_sources(id, requirement)?;
                        let values = if own.is_empty() && !enclosing.is_empty() {
                            RequirementValues::BoundWithEnclosing {
                                arguments: &[],
                                enclosing: &enclosing,
                            }
                        } else {
                            RequirementValues::Rigid
                        };
                        program.applied_requirement_signature(id, requirement, values)
                    })
                } else {
                    let (arguments, sources) =
                        program.conformer_value_bindings(id, machine, requirement)?;
                    program.with_conformer_source_scope(sources, |program| {
                        program.requirement_signature(id, requirement, &arguments)
                    })
                };
                program.signature_view_owner = outer;
                read
            })?;
        self.same_conformer_shape(id, signature, &inherited, machine.symbol)?;
        if requires {
            // Implicit formal-domain obligations remain alongside inherited
            // inputs. Canonicalization may merge an obligation both declare.
            signature
                .membership_requires
                .extend(inherited.membership_requires);
            // Progress premises come with the requirement's `requires`
            // clauses: the implementation owes the same exact subjects.
            signature
                .termination_premises
                .extend(inherited.termination_premises);
            if !signature.requires.is_empty() || !inherited.requires.is_empty() {
                let mut clauses = std::mem::take(&mut signature.requires);
                clauses.extend(inherited.requires);
                let mut texts = std::mem::take(&mut names.requires);
                texts.extend(inherited_names.requires);
                signature.requires = canonical::clauses(clauses.clone(), Repeated::Merge, id)?;
                let clause_lookup = PropositionFirstIndexLookup::new(&clauses);
                names.requires = signature
                    .requires
                    .iter()
                    .map(|clause| {
                        let position = clause_lookup.position(clause);
                        position
                            .and_then(|position| texts.get(position).cloned())
                            .unwrap_or_default()
                    })
                    .collect();
            }
        }
        if ensures {
            signature
                .membership_ensures
                .extend(inherited.membership_ensures);
            signature.content_ensures.extend(inherited.content_ensures);
            let mut ensures_seen = PropositionMembershipSet::from_slice(&signature.ensures);
            for (position, clause) in inherited.ensures.into_iter().enumerate() {
                if ensures_seen.insert(&signature.ensures, &clause) {
                    signature.ensures.push(clause);
                    names.ensures.push(
                        inherited_names
                            .ensures
                            .get_mut(position)
                            .map(std::mem::take)
                            .unwrap_or_default(),
                    );
                }
            }
        }
        Ok(())
    }

    /// Run `read` with `boundary_provider_requirement` set to `(boundary_trait,
    /// requirement_template)` when `requirement` belongs to a boundary trait.
    /// Result `ensures` whose domain lists this exact boundary requirement in
    /// `established by` are established by the boundary crossing itself upon
    /// Build admission (matching `BoundaryMachineResult::accepts_provider_result`),
    /// so the provider body and its conformance witness neither can nor need
    /// prove them.
    pub(super) fn with_boundary_provider_requirement<T>(
        &mut self,
        requirement: SymbolHandle,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let req_sym = self
            .typed
            .closed_requirement_application(requirement)
            .map_or(requirement, |closed| closed.template);
        let active = self
            .typed
            .trait_machine_signature(req_sym)
            .filter(|(owner, _)| owner.is_boundary)
            .map(|(owner, _)| (owner.symbol, req_sym));
        let previous = std::mem::replace(&mut self.boundary_provider_requirement, active);
        let result = read(self);
        self.boundary_provider_requirement = previous;
        result
    }

    /// Reuse the generated member's exact invocation bindings when advertising
    /// its public requirement. The two declarations have distinct binder IDs;
    /// their ordered, carrier-checked telescope supplies the correspondence.
    /// Returns both the scalar clause values and the complete source scope.
    /// Applied clauses retain authored trait selections, so their relation
    /// binders need the same arguments as dependent types (`Prepared<Width>`).
    pub(super) fn conformer_value_bindings(
        &self,
        id: MachineId,
        machine: &Machine,
        requirement: &StateSignature,
    ) -> Checked<(
        Vec<semantic_vocabulary::ScalarTerm>,
        Vec<(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )>,
    )> {
        let typed = self.typed;
        let (declaring_trait, _) = self
            .conformer_requirement(id, machine)?
            .ok_or_else(|| foreign(id, "member has no owning requirement"))?;
        let receiver = match typed.lexical_conformance_scope(machine.symbol) {
            Some((_, scope)) => scope,
            None => {
                let edges = typed.machine_trait_conformances(machine);
                let Some([edge]) = edges.as_array() else {
                    return Err(foreign(id, "member lost its exact trait application"));
                };
                crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                    typed, machine, edge,
                )
                .ok_or_else(|| foreign(id, "member lost its exact trait application"))?
            }
        };
        let receiver = receiver
            .declaring_scope(typed, declaring_trait)
            .ok_or_else(|| foreign(id, "member lost its declaring trait scope"))?;
        let mut sources = typed
            .trait_type_parameters(receiver.declaration)
            .iter()
            .map(|parameter| {
                (
                    parameter.symbol,
                    receiver.parameter_argument(typed, parameter.symbol),
                )
            })
            .collect::<Vec<_>>();
        let required = self.requirement_binders(id, requirement)?;
        if required.is_empty() {
            return Ok((Vec::new(), sources));
        }
        let application = self
            .typed
            .machine_instantiation(machine.symbol)
            .map_err(|what| foreign(id, what))?
            .ok_or_else(|| foreign(id, "member lost its exact value application"))?;
        let template = self.required_machine(id, application.template(), "member template")?;
        let parameters = self.typed.machine_callable_parameters(template);
        let binders = self.value_binder_correspondence(id, &required, (&parameters).into())?;
        let binding = application.binding_application();
        if !self
            .typed
            .expression_table
            .static_machine_application_is_valid(binding)
            || self
                .typed
                .expression_table
                .static_machine_application(binding)
                .binding_declaration
                != template.symbol
        {
            return Err(foreign(
                id,
                "member application belongs to another declaration",
            ));
        }
        let values = self.bound_scalar_values(id, &binders, binding)?;
        let retained = self
            .typed
            .expression_table
            .static_machine_application_bindings(binding);
        sources.reserve(required.len());
        for (&(req_symbol, _), &(tpl_symbol, _)) in required.iter().zip(&binders) {
            if let Some(
                crate::source_state::static_applications::StaticMachineBindingValue::Const(
                    reference,
                ),
            ) = retained
                .iter()
                .find(|entry| entry.parameter == tpl_symbol)
                .map(|entry| &entry.value)
            {
                sources.push((req_symbol, *reference));
            }
        }
        Ok((values, sources))
    }

    pub(super) fn with_conformer_source_scope<T>(
        &mut self,
        substitutions: Vec<(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )>,
        action: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        if substitutions.is_empty() {
            return action(self);
        }
        let scope = self.extended_source_scope(substitutions);
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let result = action(self);
        self.source_scope = outer;
        result
    }

    pub(in crate::read) fn value_binder_correspondence(
        &self,
        id: MachineId,
        required: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> Checked<Vec<(SymbolHandle, semantic_vocabulary::ScalarType)>> {
        let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        if parameters.len() != required.len() {
            return Err(crate::reject(
                id,
                no_span,
                "member and requirement have different value telescopes",
            ));
        }
        let mut binders = Vec::with_capacity(required.len());
        for (parameter, &(_, expected)) in parameters.iter().zip(required) {
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                return Err(crate::reject(
                    id,
                    self.declared_at(parameter.symbol),
                    "member invocation parameter is not a static value",
                ));
            };
            if self.scalar_type(id, type_reference)? != expected {
                return Err(crate::reject(
                    id,
                    self.declared_at(parameter.symbol),
                    "member value parameter has another carrier",
                ));
            }
            binders.push((parameter.symbol, expected));
        }
        Ok(binders)
    }

    /// A generic provider checks its public method at every argument of the
    /// enclosing implementation. Those values are inputs to both sides of
    /// the refinement check, before the method's own static parameters.
    pub(super) fn requirement_parameters(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<&'t crate::source_state::data::TypeParameter>> {
        use crate::source_state::data::TypeParameterKind;
        let typed = self.typed;
        let own = typed
            .data_type_parameters
            .span_or_empty(requirement.type_parameters);
        if own.is_empty() != requirement.type_parameters.is_empty() {
            return Err(foreign(id, "type parameter span"));
        }
        if !self.rigid && own.is_empty() {
            return Ok(Vec::new());
        }
        let mut parameters = Vec::with_capacity(own.len());
        if self.rigid
            && let Some((owner, row)) = self
                .signature_view_owner
                .and_then(|member| typed.owned_conformance_realization(member))
            && row.requirement == requirement.symbol
        {
            parameters.extend(
                typed
                    .conformance_type_parameters(owner)
                    .into_iter()
                    .filter(|parameter| matches!(parameter.kind, TypeParameterKind::Const { .. })),
            );
        }
        parameters.extend(own);
        // The declaration check form quantifies its trait's constants too. Keep
        // them after the method's own binders when lowering and reviewing the header.
        if self.rigid
            && !self.reading_schema
            && self.signature_view_owner.is_none()
            && let Some((owner, _)) = typed.trait_machine_signature(requirement.symbol)
        {
            parameters.extend(
                typed
                    .trait_type_parameters(owner)
                    .iter()
                    .filter(|parameter| {
                        parameter.kind.is_const_or_value()
                            && self.generic_binders.contains(&parameter.symbol)
                    }),
            );
        }
        Ok(parameters)
    }

    /// The value parameters of a trait requirement, in declaration order,
    /// each with its carrier. The type scope holds the type parameters.
    pub(super) fn requirement_value_sources(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<(SymbolHandle, TypeReferenceHandle)>> {
        let parameters = self.requirement_parameters(id, requirement)?;
        if parameters.is_empty() {
            return Ok(Vec::new());
        }
        let mut binders = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            if parameter.kind == crate::source_state::data::TypeParameterKind::Type
                && self
                    .scope
                    .iter()
                    .any(|(binder, _)| *binder == parameter.symbol)
            {
                continue;
            }
            if let crate::source_state::data::TypeParameterKind::Machine { contract } =
                &parameter.kind
                && ((self.rigid
                    && self.requirement_headers.iter().any(|(origin, _)| {
                        *origin == RequirementHeaderOrigin::CallableParameter(parameter.symbol)
                    }))
                    || (self.reading_schema
                        && self
                            .typed
                            .machine_parameter_contract_view(contract)
                            .is_some()))
            {
                continue;
            }
            if parameter.kind == crate::source_state::data::TypeParameterKind::Implementation
                && (self.rigid || self.reading_schema)
                && crate::read::subjects::served_requirement_conformance_bounds(
                    self.typed,
                    requirement,
                )
            {
                continue;
            }
            if parameter.bounds != crate::source_state::data::DataProperties::default() {
                return Err(crate::reject(
                    id,
                    self.declared_at(requirement.symbol),
                    "requirement value parameter cannot declare data property bounds",
                ));
            }
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                return Err(refuse_parameters(
                    id,
                    "requirement parameter that is not a value",
                    requirement.name.as_str(),
                ));
            };
            if self
                .typed
                .static_record_schema(type_reference, requirement.symbol)
                .is_some()
            {
                continue;
            }
            if !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(parameter.symbol)
            {
                return Err(foreign(id, "value parameter without a symbol"));
            }
            binders.push((parameter.symbol, type_reference));
        }
        Ok(binders)
    }

    pub(super) fn rigid_requirement_binders(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<ValueBinder>> {
        self.requirement_value_sources(id, requirement)?
            .into_iter()
            .map(|(symbol, source)| self.static_value_binder(id, symbol, source))
            .collect()
    }

    pub(in crate::read) fn requirement_binders(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<(SymbolHandle, semantic_vocabulary::ScalarType)>> {
        self.requirement_value_sources(id, requirement)?
            .into_iter()
            .map(|(symbol, source)| {
                let scalar = self.scalar_type(id, source)?;
                if !matches!(
                    scalar,
                    semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::Boolean
                ) {
                    return Err(crate::reject(
                        id,
                        self.declared_at(symbol),
                        "value parameter must be an integer or a Boolean",
                    ));
                }
                Ok((symbol, scalar))
            })
            .collect()
    }
}

const CONFORMER_CLAUSE_INLINE_THRESHOLD: usize = 16;

fn proposition_hash(proposition: &semantic_vocabulary::Proposition) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(proposition) as usize
}

struct PropositionFirstIndexLookup<'a> {
    clauses: &'a [semantic_vocabulary::Proposition],
    slots: Vec<Option<usize>>,
}

impl<'a> PropositionFirstIndexLookup<'a> {
    fn new(clauses: &'a [semantic_vocabulary::Proposition]) -> Self {
        if clauses.len() <= CONFORMER_CLAUSE_INLINE_THRESHOLD {
            return Self {
                clauses,
                slots: Vec::new(),
            };
        }
        let capacity = clauses
            .len()
            .saturating_mul(2)
            .max(CONFORMER_CLAUSE_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        let mask = capacity - 1;
        let mut slots: Vec<Option<usize>> = vec![None; capacity];
        for (clause_index, clause) in clauses.iter().enumerate() {
            let mut slot_position = proposition_hash(clause) & mask;
            loop {
                match slots[slot_position] {
                    None => {
                        slots[slot_position] = Some(clause_index);
                        break;
                    }
                    Some(existing_index) if clauses[existing_index] == *clause => break,
                    Some(_) => {
                        slot_position = (slot_position + 1) & mask;
                    }
                }
            }
        }
        Self { clauses, slots }
    }

    fn position(&self, needle: &semantic_vocabulary::Proposition) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .clauses
                .iter()
                .position(|candidate| candidate == needle);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = proposition_hash(needle) & mask;
        while let Some(clause_index) = self.slots[slot_position] {
            if self.clauses[clause_index] == *needle {
                return Some(clause_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
        None
    }
}

struct PropositionMembershipSet {
    slots: Vec<Option<usize>>,
}

impl PropositionMembershipSet {
    fn from_slice(existing: &[semantic_vocabulary::Proposition]) -> Self {
        let mut set = Self { slots: Vec::new() };
        if existing.len() > CONFORMER_CLAUSE_INLINE_THRESHOLD {
            let capacity = existing
                .len()
                .saturating_mul(2)
                .max(CONFORMER_CLAUSE_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            set.rebuild(existing, capacity);
        }
        set
    }

    fn rebuild(&mut self, items: &[semantic_vocabulary::Proposition], capacity: usize) {
        let mask = capacity - 1;
        let mut slots: Vec<Option<usize>> = vec![None; capacity];
        for (item_index, item) in items.iter().enumerate() {
            let mut slot_position = proposition_hash(item) & mask;
            loop {
                match slots[slot_position] {
                    None => {
                        slots[slot_position] = Some(item_index);
                        break;
                    }
                    Some(existing_index) if items[existing_index] == *item => break,
                    Some(_) => {
                        slot_position = (slot_position + 1) & mask;
                    }
                }
            }
        }
        self.slots = slots;
    }

    /// Returns `true` if `candidate` is not yet in `existing`, updating the index
    /// under the expectation that the caller will immediately push `candidate` to `existing`.
    fn insert(
        &mut self,
        existing: &[semantic_vocabulary::Proposition],
        candidate: &semantic_vocabulary::Proposition,
    ) -> bool {
        if self.slots.is_empty() {
            if existing.contains(candidate) {
                return false;
            }
            let next_len = existing.len() + 1;
            if next_len > CONFORMER_CLAUSE_INLINE_THRESHOLD {
                let capacity = next_len
                    .saturating_mul(2)
                    .max(CONFORMER_CLAUSE_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                self.rebuild(existing, capacity);
                self.insert_known_absent(candidate, existing.len());
            }
            return true;
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = proposition_hash(candidate) & mask;
        loop {
            match self.slots[slot_position] {
                None => {
                    let next_len = existing.len() + 1;
                    if next_len.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                        self.rebuild(existing, self.slots.len().saturating_mul(2));
                        self.insert_known_absent(candidate, existing.len());
                    } else {
                        self.slots[slot_position] = Some(existing.len());
                    }
                    return true;
                }
                Some(existing_index) if existing[existing_index] == *candidate => return false,
                Some(_) => {
                    slot_position = (slot_position + 1) & mask;
                }
            }
        }
    }

    fn insert_known_absent(
        &mut self,
        candidate: &semantic_vocabulary::Proposition,
        new_index: usize,
    ) {
        let mask = self.slots.len() - 1;
        let mut slot_position = proposition_hash(candidate) & mask;
        while self.slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & mask;
        }
        self.slots[slot_position] = Some(new_index);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn value_binder_correspondence_rejects_mismatched_telescope_as_violation() {
        let mut typed = TypedTrees::default();
        let params_span =
            typed
                .data_type_parameters
                .insert_many([crate::source_state::data::TypeParameter {
                    symbol: SymbolHandle::invalid(),
                    kind: crate::source_state::data::TypeParameterKind::Type,
                    bounds: Default::default(),
                    name: Default::default(),
                }]);
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("1 is nonzero");
        let rows = typed.data_type_parameters.span_or_empty(params_span);

        let mismatch = program
            .value_binder_correspondence(id, &[], rows)
            .expect_err("different telescope length must reject");
        assert_eq!(mismatch.reason, RefusalReason::Violation);

        let non_value = program
            .value_binder_correspondence(
                id,
                &[(
                    SymbolHandle::invalid(),
                    semantic_vocabulary::ScalarType::Boolean,
                )],
                rows,
            )
            .expect_err("non-value parameter must reject");
        assert_eq!(non_value.reason, RefusalReason::Violation);
    }

    #[test]
    fn declared_requirement_origin_rejects_multiple_edges_and_retired_external_supply() {
        use crate::source_state::machine::TraitConformance;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_sym = symbols
            .insert_children(
                root,
                [(SymbolKind::Machine, SymbolNameRef::Static("conformer"))],
            )
            .handle_at(0);
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let two_edges = typed
            .machine_trait_conformances
            .insert_many([TraitConformance::default(), TraitConformance::default()]);
        let via_edge = typed
            .machine_trait_conformances
            .insert_many([TraitConformance {
                external_binding_source_span: Some(source_text::SourceSpan::default()),
                ..Default::default()
            }]);
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");

        let multiple = Machine {
            symbol: machine_sym,
            satisfies: two_edges,
            ..Default::default()
        };
        let multi_err = program
            .declared_requirement_origin(id, &multiple)
            .expect_err("machine declaring multiple satisfies edges must reject as Violation");
        assert_eq!(multi_err.reason, RefusalReason::Violation);
        assert!(
            multi_err
                .detail
                .contains("machine may declare at most one satisfies requirement")
        );

        let retired = Machine {
            symbol: machine_sym,
            satisfies: via_edge,
            ..Default::default()
        };
        let retired_err = program
            .declared_requirement_origin(id, &retired)
            .expect_err("retired external_binding metadata must refuse as ForeignIdentity");
        assert_eq!(retired_err.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn proposition_lookup_and_membership_set_preserve_first_match_and_deduplicate() {
        use super::{PropositionFirstIndexLookup, PropositionMembershipSet};
        use semantic_vocabulary::{Proposition, PropositionId};

        let atom = |raw: u64| Proposition::Atom(PropositionId::new(raw).unwrap());
        let mut large: Vec<Proposition> = (1u64..=24).map(atom).collect();
        large.push(atom(4));
        let lookup = PropositionFirstIndexLookup::new(&large);
        assert!(!lookup.slots.is_empty());
        assert_eq!(lookup.position(&atom(4)), Some(3));
        assert_eq!(lookup.position(&atom(24)), Some(23));
        assert_eq!(lookup.position(&atom(99)), None);

        let mut items: Vec<Proposition> = (1u64..=12).map(atom).collect();
        let mut seen = PropositionMembershipSet::from_slice(&items);
        for raw in 1u64..=30 {
            let candidate = atom(raw);
            if seen.insert(&items, &candidate) {
                items.push(candidate);
            }
        }
        assert!(!seen.slots.is_empty());
        assert_eq!(items.len(), 30);
    }
}

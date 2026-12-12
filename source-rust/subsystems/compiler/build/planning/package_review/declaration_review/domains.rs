//! Public domain contracts and the checked applications required by transparent aliases.
use super::super::{
    contracts::ContractScope, declarations::unavailable, input::PolicySource,
    telescope::SignatureScope,
};
use access_vocabulary::{AccessExposure, ExternalRead, ObservationDemand};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyCallable, PackagePolicyCallableRole, PackagePolicyDomainShape,
    PackageReviewByteSequencePredicate, PackageReviewContractCallTarget,
    PackageReviewContractExpression, PackageReviewContractFact, PackageReviewDomainAccessCaller,
    PackageReviewDomainAccessCallerRule, PackageReviewDomainAccessExposure,
    PackageReviewDomainAccessPlan, PackageReviewDomainAccessRegion, PackageReviewDomainAtom,
    PackageReviewDomainEstablishmentRoute as ReviewedIssuer, PackageReviewDomainExternalRead,
    PackageReviewDomainFieldObservation, PackageReviewDomainObservationDemand,
    PackageReviewDomainRequirements, PackageReviewDomainUse, PackageReviewDomainUsePosition,
    PackageReviewNominalIdentity, PackageReviewSemanticDependencyExposure,
    PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::representations::source_state::domain::{
    AccessPlanJudgment, CheckedDomainAccessPlan, CheckedIssuance, DomainDefinition, ProofFact,
    expanded_alias_members, inherited_domain_applications, refinement_parent,
};
use source_compiler::representations::source_state::evidence::byte_predicates::{
    ByteSequencePredicate, byte_domain_predicate,
};
use source_compiler::representations::source_state::reflection::{
    CallableDescription, SchemaNode, SchemaNodeHandle, construction::callable_description_sources,
};

impl PolicySource<'_> {
    fn review_establishment_routes(
        &self,
        routes: &[source_declarations::DomainEstablishmentRoute],
    ) -> Result<Vec<ReviewedIssuer>, Vec<Diagnostic>> {
        use source_declarations::DomainEstablishmentRoute as Source;

        let mut result = Vec::with_capacity(routes.len());
        for route in routes {
            result.push(match *route {
                Source::CheckedRequirement {
                    trait_definition,
                    requirement,
                } => ReviewedIssuer::CheckedRequirement {
                    trait_identity: self.nominal(trait_definition)?,
                    requirement_identity: self.nominal(requirement)?,
                },
                Source::BoundaryRequirement {
                    boundary_trait,
                    requirement,
                } => ReviewedIssuer::BoundaryRequirement {
                    trait_identity: self.nominal(boundary_trait)?,
                    requirement_identity: self.nominal(requirement)?,
                },
                Source::ExactMachine { machine } => ReviewedIssuer::ExactMachine {
                    machine_identity: self.nominal(machine)?,
                },
            });
        }
        result.sort();
        result.dedup();
        Ok(result)
    }

    fn domain_issuance_and_access(
        &self,
        domain: &DomainDefinition,
    ) -> Result<
        (
            Option<Vec<ReviewedIssuer>>,
            Option<PackageReviewDomainAccessPlan>,
        ),
        Vec<Diagnostic>,
    > {
        let Some(policy) = &domain.access_policy else {
            return Ok((None, None));
        };
        let AccessPlanJudgment::Checked(checked) = &policy.plan else {
            return Err(unavailable("domain issuance authority"));
        };
        if checked.normalized.reach.services().len() != 0 {
            return Err(unavailable("an access plan's required boundary reach"));
        }
        let issuance = match &checked.issuance {
            CheckedIssuance::Unrestricted => None,
            CheckedIssuance::Only(routes) => Some(self.review_establishment_routes(routes)?),
        };
        let access_plan = if checked.normalized.has_operation_rules() {
            Some(self.domain_access_plan(policy.implementation(), checked)?)
        } else {
            None
        };
        Ok((issuance, access_plan))
    }

    fn domain_access_plan(
        &self,
        policy_symbol: symbols::SymbolHandle,
        checked: &CheckedDomainAccessPlan,
    ) -> Result<PackageReviewDomainAccessPlan, Vec<Diagnostic>> {
        let policy = self.nominal(policy_symbol)?;
        let schema = &checked.normalized.schema;
        let fields = schema.governed_fields().map_err(unavailable)?;

        let field_identity =
            |handle: SchemaNodeHandle| -> Result<(Option<String>, String), Vec<Diagnostic>> {
                let index = lookup_sorted_by_key(&fields, &handle, |(candidate, _)| *candidate)
                    .map_err(|_| unavailable("an access rule's governed field"))?;
                let field = fields[index].1;
                let case_name = if field.owner_case.is_valid() {
                    let SchemaNode::Case(case) = schema.node(field.owner_case) else {
                        return Err(unavailable("an access rule's owning case"));
                    };
                    Some(case.name.clone())
                } else {
                    None
                };
                Ok((case_name, field.name.clone()))
            };

        let region_of =
            |handle: SchemaNodeHandle| -> Result<PackageReviewDomainAccessRegion, Vec<Diagnostic>> {
                if handle == schema.root() {
                    Ok(PackageReviewDomainAccessRegion::Subject)
                } else {
                    let (case_name, field_name) = field_identity(handle)?;
                    Ok(PackageReviewDomainAccessRegion::Field {
                        case_name,
                        field_name,
                    })
                }
            };

        let mut requested: Vec<CallableDescription> = checked
            .normalized
            .readers
            .iter()
            .chain(&checked.normalized.writers)
            .flat_map(|(_, callers)| callers.iter().cloned())
            .collect();
        requested.sort_unstable();
        requested.dedup();
        let bindings = callable_description_sources(self.typed(), &requested)
            .map_err(|_| unavailable("an access caller rule's source declaration"))?;
        let mut resolved_callers = Vec::with_capacity(bindings.len());
        for (description, selected, _) in bindings {
            let route = if let Some((owner, requirement)) =
                self.typed().trait_machine_signature(selected.symbol)
            {
                if owner.is_boundary {
                    ReviewedIssuer::BoundaryRequirement {
                        trait_identity: self.nominal(owner.symbol)?,
                        requirement_identity: self.nominal(requirement.symbol)?,
                    }
                } else {
                    ReviewedIssuer::CheckedRequirement {
                        trait_identity: self.nominal(owner.symbol)?,
                        requirement_identity: self.nominal(requirement.symbol)?,
                    }
                }
            } else {
                ReviewedIssuer::ExactMachine {
                    machine_identity: self.nominal(selected.symbol)?,
                }
            };
            let application = if description.1[1] != description.1[0] {
                Some(
                    std::str::from_utf8(&description.1[1])
                        .map_err(|_| unavailable("an access caller's resolved application"))?
                        .to_owned(),
                )
            } else {
                None
            };
            resolved_callers.push((
                description.clone(),
                PackageReviewDomainAccessCaller { route, application },
            ));
        }
        resolved_callers.sort_unstable_by(|left, right| left.0.cmp(&right.0));

        let review_rules = |rows: &[(SchemaNodeHandle, Vec<CallableDescription>)]| -> Result<
            Vec<PackageReviewDomainAccessCallerRule>,
            Vec<Diagnostic>,
        > {
            let mut result = Vec::with_capacity(rows.len());
            for (region, callers) in rows {
                let mut reviewed_callers = Vec::with_capacity(callers.len());
                for caller in callers {
                    let index =
                        lookup_sorted_by(&resolved_callers, |(candidate, _)| candidate.cmp(caller))
                            .map_err(|_| unavailable("an access caller rule's resolved target"))?;
                    reviewed_callers.push(resolved_callers[index].1.clone());
                }
                reviewed_callers.sort();
                reviewed_callers.dedup();
                result.push(PackageReviewDomainAccessCallerRule {
                    region: region_of(*region)?,
                    callers: reviewed_callers,
                });
            }
            result.sort();
            result.dedup();
            Ok(result)
        };

        let readers = review_rules(&checked.normalized.readers)?;
        let writers = review_rules(&checked.normalized.writers)?;

        let mut observations = Vec::with_capacity(checked.normalized.observations.len());
        for (region, demand) in &checked.normalized.observations {
            let (case_name, field_name) = field_identity(*region)?;
            let demand = demand.map(|(demand, exposure)| {
                let exposure = match exposure {
                    AccessExposure::Exported => PackageReviewDomainAccessExposure::Exported,
                    AccessExposure::BindingPrivate => {
                        PackageReviewDomainAccessExposure::BindingPrivate
                    }
                };
                match demand {
                    ObservationDemand::Stable {
                        read,
                        take,
                        write,
                        swap,
                    } => PackageReviewDomainObservationDemand::Stable {
                        read,
                        take,
                        write,
                        swap,
                        exposure,
                    },
                    ObservationDemand::External { read, write } => {
                        PackageReviewDomainObservationDemand::External {
                            read: match read {
                                ExternalRead::None => PackageReviewDomainExternalRead::None,
                                ExternalRead::Read => PackageReviewDomainExternalRead::Read,
                                ExternalRead::Take => PackageReviewDomainExternalRead::Take,
                            },
                            write,
                            exposure,
                        }
                    }
                    ObservationDemand::Atomic(ops) => {
                        PackageReviewDomainObservationDemand::Atomic {
                            load: ops.load,
                            store: ops.store,
                            fetch_add: ops.fetch_add,
                            fetch_sub: ops.fetch_sub,
                            fetch_xor: ops.fetch_xor,
                            fetch_or: ops.fetch_or,
                            fetch_and: ops.fetch_and,
                            swap: ops.swap,
                            compare_exchange: ops.compare_exchange,
                            compare_exchange_once: ops.compare_exchange_once,
                            try_exchange: ops.try_exchange,
                            try_exchange_once: ops.try_exchange_once,
                            exposure,
                        }
                    }
                }
            });
            observations.push(PackageReviewDomainFieldObservation {
                case_name,
                field_name,
                demand,
            });
        }
        observations.sort();
        observations.dedup();

        Ok(PackageReviewDomainAccessPlan {
            policy,
            readers,
            writers,
            observations,
        })
    }

    pub(in crate::planning::package_review) fn public_domains(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<PackagePolicyDomainShape>, Vec<Diagnostic>> {
        let mut rows = Vec::new();
        for definition in self
            .typed()
            .domain_definitions()
            .iter()
            .filter(|row| row.is_public)
        {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            if definition.cleanup_selection.is_some() || !definition.operators.is_empty() {
                return Err(unavailable("this domain's complete role contract"));
            }
            if definition.semantic_roles.arithmetic_policy.is_some() {
                return Err(unavailable("domain semantic roles"));
            }
            let contract = ContractScope {
                owner: definition.symbol,
                subject: Some((definition.subject_symbol, definition.target_type)),
                parameters: Default::default(),
                statics: self.typed().domain_type_parameters(definition),
                result: None,
            };
            let parent = refinement_parent(self.typed(), definition);
            let bytes = byte_domain_predicate(self.typed(), definition);
            let mut predicate_facts = Vec::new();
            for fact in self.typed().proof_facts(definition).iter() {
                // A refinement's implicit parent is an applied requirement even when
                // its own predicate clause is absent.
                if let ProofFact::Membership(membership) = fact
                    && Some(membership) == parent
                {
                    continue;
                }
                let fact = match (fact, bytes) {
                    (ProofFact::Expression(expression), Some((observed, predicate)))
                        if *expression == observed =>
                    {
                        reviewed_byte_predicate(predicate)
                    }
                    _ => self.review_fact(fact, contract)?,
                };
                predicate_facts.push(fact);
            }
            predicate_facts.sort();
            predicate_facts.dedup();
            let scope = SignatureScope::declaration(self, &[definition.symbol])?;
            let (issuance, access_plan) = self.domain_issuance_and_access(definition)?;
            rows.push(PackagePolicyDomainShape {
                identity: self.nominal(definition.symbol)?,
                type_parameters: self.scoped_parameters(definition.symbol, &scope)?,
                target_type: self.scoped_type(definition.symbol, definition.target_type, &scope)?,
                index_arguments: definition
                    .index_arguments
                    .iter()
                    .map(|&argument| self.scoped_type(definition.symbol, argument, &scope))
                    .collect::<Result<_, _>>()?,
                predicate_presence: definition.predicate_presence,
                predicate_facts,
                requirements: self.domain_requirements(definition)?,
                classification: definition.classification,
                semantic_roles: Vec::new(),
                issuance,
                access_plan,
                uses: Vec::new(),
            });
        }
        rows.sort_by(|left, right| left.identity.cmp(&right.identity));
        Ok(rows)
    }

    pub(in crate::planning::package_review) fn populate_domain_uses(
        &self,
        package: PackageKeyIdentity,
        domains: &mut [PackagePolicyDomainShape],
        callables: &[PackagePolicyCallable],
    ) -> Result<(), Vec<Diagnostic>> {
        use source_compiler::representations::source_state::data::DataMember;
        use source_compiler::representations::source_state::references::{
            collect_type_symbol_dependencies, visit_proof_fact,
        };
        use source_compiler::representations::source_state::types::TypeReferenceHandle;
        use symbols::SymbolHandle;

        if domains.is_empty() {
            return Ok(());
        }
        let typed = self.typed();
        let symbol_key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut domain_index: Vec<(SymbolHandle, usize)> = Vec::new();
        for definition in typed
            .domain_definitions()
            .iter()
            .filter(|row| row.is_public)
        {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            let identity = self.nominal(definition.symbol)?;
            if let Ok(index) = lookup_sorted_by(domains, |row| row.identity.cmp(&identity)) {
                domain_index.push((definition.symbol, index));
            }
        }
        if domain_index.is_empty() {
            return Ok(());
        }
        domain_index.sort_unstable_by_key(|&(symbol, _)| symbol_key(symbol));

        let mut alias_expansions: Vec<(SymbolHandle, TypeReferenceHandle)> = typed
            .type_aliases()
            .iter()
            .map(|alias| (alias.symbol, alias.expansion))
            .collect();
        alias_expansions.sort_unstable_by_key(|&(symbol, _)| symbol_key(symbol));

        let lookup_domain = |symbol: SymbolHandle| -> Option<usize> {
            lookup_sorted_by_key(&domain_index, &symbol_key(symbol), |&(entry, _)| {
                symbol_key(entry)
            })
            .ok()
            .map(|position| domain_index[position].1)
        };
        let lookup_alias = |symbol: SymbolHandle| -> Option<TypeReferenceHandle> {
            lookup_sorted_by_key(&alias_expansions, &symbol_key(symbol), |&(entry, _)| {
                symbol_key(entry)
            })
            .ok()
            .map(|position| alias_expansions[position].1)
        };

        let mut boundary_or_service_callables: Vec<&PackageReviewNominalIdentity> = callables
            .iter()
            .filter(|callable| {
                callable.role() == PackagePolicyCallableRole::Boundary
                    || callable.exposed_services().next().is_some()
            })
            .map(PackagePolicyCallable::identity)
            .collect();
        boundary_or_service_callables.sort_unstable();
        boundary_or_service_callables.dedup();

        let has_service_reach = |row: semantic_vocabulary::ServiceReachRowId| -> bool {
            row != semantic_vocabulary::ServiceReachRowId::NULL
                && (!typed.service_reach_rows.services(row).is_empty()
                    || typed.service_reach_rows.is_abstract(row))
        };

        let collect_domains_from_symbols =
            |initial: Vec<SymbolHandle>, found: &mut Vec<SymbolHandle>| {
                let mut seen_aliases: Vec<SymbolHandle> = Vec::new();
                let mut pending = initial;
                while let Some(symbol) = pending.pop() {
                    if lookup_domain(symbol).is_some() {
                        found.push(symbol);
                    }
                    if let Some(expansion) = lookup_alias(symbol)
                        && !seen_aliases.contains(&symbol)
                    {
                        seen_aliases.push(symbol);
                        pending.extend(collect_type_symbol_dependencies(typed, expansion));
                    }
                }
            };

        let collect_type_domains =
            |reference: TypeReferenceHandle, found: &mut Vec<SymbolHandle>| {
                if !reference.is_valid() {
                    return;
                }
                collect_domains_from_symbols(
                    collect_type_symbol_dependencies(typed, reference),
                    found,
                );
            };

        struct FactSymbols {
            symbols: Vec<SymbolHandle>,
        }
        impl Extend<SymbolHandle> for FactSymbols {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, iter: T) {
                self.symbols.extend(iter);
            }
        }
        impl source_compiler::representations::source_state::references::TypedReferences for FactSymbols {}

        let collect_fact_domains = |fact: &ProofFact, found: &mut Vec<SymbolHandle>| {
            let mut collector = FactSymbols {
                symbols: Vec::new(),
            };
            visit_proof_fact(typed, &mut collector, fact);
            collect_domains_from_symbols(collector.symbols, found);
        };

        let mut record = |symbols: &[SymbolHandle],
                          owner: &PackageReviewNominalIdentity,
                          position: PackageReviewDomainUsePosition,
                          at_boundary_or_service: bool| {
            for &symbol in symbols {
                if let Some(index) = lookup_domain(symbol) {
                    domains[index].uses.push(PackageReviewDomainUse {
                        owner: owner.clone(),
                        position,
                        at_boundary_or_service,
                    });
                }
            }
        };

        let mut found = Vec::new();

        // 1. Machines owned by this package (parameter types, results, contracts).
        for machine in typed.machines() {
            if !self.owns(machine.symbol, package)? {
                continue;
            }
            if typed
                .machine_instantiation(machine.symbol)
                .map_err(|_| unavailable("a callable's authenticated generic application"))?
                .is_some()
            {
                continue;
            }
            let owner = self.nominal(machine.symbol)?;
            let at_boundary_or_service = machine.supply_mode
                == source_declarations::MachineSupplyMode::TopLevelRequirement
                || has_service_reach(machine.service_reach_row)
                || contains_sorted(&boundary_or_service_callables, &&owner)
                || typed
                    .trait_machine_signature(machine.symbol)
                    .is_some_and(|(trait_def, _)| trait_def.is_boundary);
            if let Some(state) = typed.machine_states(machine).first() {
                for parameter in typed.state_parameters(state) {
                    found.clear();
                    collect_type_domains(parameter.type_reference, &mut found);
                    record(
                        &found,
                        &owner,
                        PackageReviewDomainUsePosition::Parameter,
                        at_boundary_or_service,
                    );
                }
                found.clear();
                collect_type_domains(state.return_type, &mut found);
                record(
                    &found,
                    &owner,
                    PackageReviewDomainUsePosition::Result,
                    at_boundary_or_service,
                );
                for clause in typed
                    .machine_contracts(machine)
                    .iter()
                    .chain(typed.state_contracts(state))
                {
                    if let Some(facts) = typed.proof_facts.span(clause.facts) {
                        for fact in facts {
                            found.clear();
                            collect_fact_domains(fact, &mut found);
                            record(
                                &found,
                                &owner,
                                PackageReviewDomainUsePosition::Predicate,
                                at_boundary_or_service,
                            );
                        }
                    }
                }
            }
        }

        // 2. Traits and trait requirements owned by this package.
        for trait_def in typed.traits() {
            if !self.owns(trait_def.symbol, package)? {
                continue;
            }
            for signature in typed.trait_machine_signatures(trait_def) {
                let owner = self.nominal(signature.symbol)?;
                let at_boundary_or_service = trait_def.is_boundary
                    || signature.service_reach_is_installation_bound
                    || has_service_reach(signature.service_reach_row)
                    || contains_sorted(&boundary_or_service_callables, &&owner);
                for parameter in typed.state_signature_parameters(signature) {
                    found.clear();
                    collect_type_domains(parameter.type_reference, &mut found);
                    record(
                        &found,
                        &owner,
                        PackageReviewDomainUsePosition::Parameter,
                        at_boundary_or_service,
                    );
                }
                found.clear();
                collect_type_domains(signature.return_type, &mut found);
                record(
                    &found,
                    &owner,
                    PackageReviewDomainUsePosition::Result,
                    at_boundary_or_service,
                );
                for clause in typed.state_signature_contracts(signature) {
                    if let Some(facts) = typed.proof_facts.span(clause.facts) {
                        for fact in facts {
                            found.clear();
                            collect_fact_domains(fact, &mut found);
                            record(
                                &found,
                                &owner,
                                PackageReviewDomainUsePosition::Predicate,
                                at_boundary_or_service,
                            );
                        }
                    }
                }
            }
        }

        // 3. Data declarations owned by this package (fields and invariants).
        for definition in typed.data_definitions() {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            let owner = self.nominal(definition.symbol)?;
            for member in typed.data_members(definition) {
                match member {
                    DataMember::Field(field) => {
                        found.clear();
                        collect_type_domains(field.type_reference, &mut found);
                        record(&found, &owner, PackageReviewDomainUsePosition::Field, false);
                    }
                    DataMember::Variant(variant) => {
                        for field in typed.data_payload_fields(variant) {
                            found.clear();
                            collect_type_domains(field.type_reference, &mut found);
                            record(&found, &owner, PackageReviewDomainUsePosition::Field, false);
                        }
                    }
                }
            }
            if let Some(facts) = typed.proof_facts.span(definition.requires_facts) {
                for fact in facts {
                    found.clear();
                    collect_fact_domains(fact, &mut found);
                    record(
                        &found,
                        &owner,
                        PackageReviewDomainUsePosition::Predicate,
                        false,
                    );
                }
            }
        }

        // 4. Domain predicates owned by this package.
        for definition in typed.domain_definitions() {
            if !self.owns(definition.symbol, package)? {
                continue;
            }
            let owner = self.nominal(definition.symbol)?;
            let parent = refinement_parent(typed, definition);
            for fact in typed.proof_facts(definition).iter() {
                if let ProofFact::Membership(membership) = fact
                    && Some(membership) == parent
                {
                    continue;
                }
                found.clear();
                collect_fact_domains(fact, &mut found);
                record(
                    &found,
                    &owner,
                    PackageReviewDomainUsePosition::Predicate,
                    false,
                );
            }
        }

        for domain in domains.iter_mut() {
            domain.uses.sort();
            domain.uses.dedup();
        }
        Ok(())
    }

    fn domain_requirements(
        &self,
        domain: &DomainDefinition,
    ) -> Result<PackageReviewDomainRequirements, Vec<Diagnostic>> {
        let typed = self.typed();
        let sources = self.sources().exact_toolchain_sources();
        let mut pending = if domain.alias.is_some() {
            vec![(domain.symbol, domain.semantic_id)]
        } else {
            inherited_domain_applications(typed, domain)
        };
        let mut atoms = Vec::new();
        let mut included: Vec<(u32, u32, semantic_vocabulary::SemanticDomainId)> = Vec::new();
        while let Some((symbol, identity)) = pending.pop() {
            let key = (symbol.arena_index(), symbol.generation(), identity);
            match lookup_sorted_tail_first(&included, &key) {
                Ok(_) => continue,
                Err(slot) if slot == included.len() => included.push(key),
                Err(slot) => included.insert(slot, key),
            }
            let declaration = typed
                .domain_definition(symbol)
                .ok_or_else(|| unavailable("the declaration of a required domain"))?;
            if declaration.alias.is_some() {
                pending.extend(
                    expanded_alias_members(typed, symbol)
                        .map_err(unavailable)?
                        .into_iter()
                        .map(|(leaf, identity)| (leaf.symbol, identity)),
                );
                continue;
            }
            let member = typed
                .domain_definition_for_instance(symbol, identity)
                .ok_or_else(|| unavailable("the checked application of a required domain"))?;
            let declaring = self.contract_domain(domain.symbol, symbol)?;
            let arguments = typed
                .domain_arguments_for_instance(symbol, identity)
                .ok_or_else(|| unavailable("the indices of a required domain"))?;
            for &argument in arguments {
                self.require_type_dependencies(
                    domain.symbol,
                    argument,
                    PackageReviewSemanticDependencyExposure::PublicInterface,
                )?;
            }
            let arguments = typed
                .canonical_domain_arguments(symbol, identity, sources, &[], &[])
                .map_err(unavailable)?
                .into_iter()
                .map(|canonical| PackageReviewTypeIdentity { canonical })
                .collect();
            let (issuance, access_plan) = self.domain_issuance_and_access(member)?;
            atoms.push(PackageReviewDomainAtom {
                declaration: declaring,
                arguments,
                issuance,
                access_plan,
            });
            pending.extend(inherited_domain_applications(typed, member));
        }
        atoms.sort();
        atoms.dedup();
        Ok(if domain.alias.is_some() {
            PackageReviewDomainRequirements::Alias(atoms)
        } else {
            PackageReviewDomainRequirements::Inherited(atoms)
        })
    }
}

fn reviewed_byte_predicate(predicate: ByteSequencePredicate) -> PackageReviewContractFact {
    let predicate = match predicate {
        ByteSequencePredicate::ValidUtf8 => PackageReviewByteSequencePredicate::ValidUtf8,
        ByteSequencePredicate::NoNul => PackageReviewByteSequencePredicate::NoNul,
        ByteSequencePredicate::AsciiOnly => PackageReviewByteSequencePredicate::AsciiOnly,
        ByteSequencePredicate::NonEmpty => PackageReviewByteSequencePredicate::NonEmpty,
    };
    PackageReviewContractFact::Expression(PackageReviewContractExpression::Call {
        receiver: None,
        target: PackageReviewContractCallTarget::ByteSequencePredicate(predicate),
        static_arguments: Vec::new(),
        evidence_arguments: Vec::new(),
        arguments: vec![PackageReviewContractExpression::DomainSubject],
    })
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    lookup_sorted_by(slice, |entry| key(entry).cmp(target))
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    lookup_sorted_by(slice, |entry| entry.cmp(target)).is_ok()
}

fn lookup_sorted_tail_first<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search(target) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

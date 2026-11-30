//! Public domain contracts and the checked applications required by transparent aliases.
use super::super::{
    contracts::ContractScope, declarations::unavailable, input::PolicySource,
    telescope::SignatureScope,
};
use access_vocabulary::{AccessExposure, ExternalRead, ObservationDemand};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewByteSequencePredicate, PackageReviewContractCallTarget,
    PackageReviewContractExpression, PackageReviewContractFact, PackageReviewDomainAccessCaller,
    PackageReviewDomainAccessCallerRule, PackageReviewDomainAccessExposure,
    PackageReviewDomainAccessPlan, PackageReviewDomainAccessRegion, PackageReviewDomainAtom,
    PackageReviewDomainEstablishmentRoute as ReviewedIssuer, PackageReviewDomainExternalRead,
    PackageReviewDomainFieldObservation, PackageReviewDomainObservationDemand,
    PackageReviewDomainRequirements, PackageReviewSemanticDependencyExposure,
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
            let issuance = if domain.establishment_routes.is_empty() {
                None
            } else {
                Some(self.review_establishment_routes(&domain.establishment_routes)?)
            };
            return Ok((issuance, None));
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
                let index = fields
                    .binary_search_by_key(&handle, |(candidate, _)| *candidate)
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
                        .map_err(|_| unavailable("an access caller's canonical application"))?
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
                    let index = resolved_callers
                        .binary_search_by(|(candidate, _)| candidate.cmp(caller))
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
            if definition.semantic_roles.denotation_dimension.is_some()
                || definition.semantic_roles.arithmetic_policy.is_some()
            {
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
            });
        }
        rows.sort_by(|left, right| left.identity.cmp(&right.identity));
        Ok(rows)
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
        let mut included = std::collections::HashSet::new();
        while let Some((symbol, identity)) = pending.pop() {
            if !included.insert((symbol, identity)) {
                continue;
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

//! Public domain contracts and the checked applications required by transparent aliases.
use super::{
    contracts::ContractScope, declarations::unavailable, input::PolicySource,
    telescope::SignatureScope,
};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewByteSequencePredicate, PackageReviewContractCallTarget,
    PackageReviewContractExpression, PackageReviewContractFact, PackageReviewDomainAtom,
    PackageReviewDomainEstablishmentRoute as ReviewedIssuer, PackageReviewDomainRequirements,
    PackageReviewSemanticDependencyExposure, PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::representations::source_state::domain::{
    DomainDefinition, DomainIssuance, ProofFact, expanded_alias_members,
    inherited_domain_applications, refinement_parent,
};
use source_compiler::representations::source_state::evidence::byte_predicates::{
    ByteSequencePredicate, byte_domain_predicate,
};

impl PolicySource<'_> {
    fn domain_issuance(
        &self,
        domain: &DomainDefinition,
    ) -> Result<Option<Vec<ReviewedIssuer>>, Vec<Diagnostic>> {
        use source_declarations::DomainEstablishmentRoute as Source;

        if domain.requires_access_retention() {
            return Err(unavailable("the domain's evaluated access rules"));
        }
        let routes = match domain.issuance() {
            DomainIssuance::Unrestricted => return Ok(None),
            DomainIssuance::Only(routes) => routes,
            DomainIssuance::Planned(_) => return Err(unavailable("domain issuance authority")),
        };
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
        Ok(Some(result))
    }

    pub(super) fn public_domains(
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
                issuance: self.domain_issuance(definition)?,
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
            let application = if arguments.is_empty() {
                None
            } else {
                let exact = typed
                    .exact_owner_nominal_identity(symbol, sources)
                    .and_then(|nominal| typed.type_identity_text(nominal))
                    .ok_or_else(|| unavailable("the identity of an applied domain family"))?;
                let canonical = typed
                    .domain_application_identity(symbol, identity, &exact, sources)
                    .map_err(unavailable)?;
                Some(PackageReviewTypeIdentity { canonical })
            };
            atoms.push(PackageReviewDomainAtom {
                declaration: declaring,
                application,
                issuance: self.domain_issuance(member)?,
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

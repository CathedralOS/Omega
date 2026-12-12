use super::AppliedTraitScope;
use crate::source_state::{
    TypedTrees,
    signature::StateSignature,
    trait_definition::{TraitRefinementClause, TraitRefinementReach},
};
use symbols::SymbolHandle;

impl TraitRefinementClause {
    pub fn apply_operational_bounds(&self, signature: &mut StateSignature) {
        if !self.signature.suspends_keyword_source_spans.is_empty() {
            if !self.signature.suspends {
                signature.suspends = false;
                signature.suspend_modality = language_core::OperationalModality::Never;
            }
            signature
                .suspends_keyword_source_spans
                .extend_from_slice(&self.signature.suspends_keyword_source_spans);
        }
        if !self.signature.blocks_keyword_source_spans.is_empty() {
            if !self.signature.blocks {
                signature.blocks = false;
                signature.block_modality = language_core::OperationalModality::Never;
            }
            signature
                .blocks_keyword_source_spans
                .extend_from_slice(&self.signature.blocks_keyword_source_spans);
        }
    }

    fn applies_to(&self, member: &str) -> bool {
        self.requirement
            .as_ref()
            .is_none_or(|name| name.as_str() == member)
    }
}

impl<'program> AppliedTraitScope<'program> {
    fn prefix_scope<'scope>(
        &'scope self,
        declaration: &'scope crate::source_state::trait_definition::TraitDefinition,
        position: usize,
    ) -> AppliedTraitScope<'scope> {
        let end = self
            .substitution_scope_starts
            .get(position + 1)
            .copied()
            .unwrap_or(self.substitutions.len());
        AppliedTraitScope {
            declaration,
            argument_owner: self.argument_owner,
            substitutions: self.substitutions[..end].to_vec(),
            substitution_scope_starts: self.substitution_scope_starts[..=position].to_vec(),
            region_scopes: self.region_scopes[..=position].to_vec(),
        }
    }

    fn refinement_prefixes<'scope>(
        &'scope self,
        program: &'scope TypedTrees,
    ) -> Vec<AppliedTraitScope<'scope>> {
        let mut prefixes = Vec::new();
        for (position, frame) in self.region_scopes.iter().enumerate() {
            let Some(declaration) = program.trait_definition_by_symbol(frame.declaration) else {
                continue;
            };
            if declaration.refines.is_none() || declaration.refinement_clauses.is_empty() {
                continue;
            }
            prefixes.push(self.prefix_scope(declaration, position));
        }
        prefixes
    }

    pub fn callable_contract_key(
        &self,
        program: &TypedTrees,
    ) -> Option<(
        SymbolHandle,
        crate::source_state::type_identity::NormalizedTypeIdentity,
    )> {
        let prefixes = self.refinement_prefixes(program);
        if prefixes.is_empty() {
            return crate::source_state::type_identity::local_trait_contract_identity(
                program,
                self.application_identity(program)?,
                &[],
            )
            .map(|identity| (self.declaration.symbol, identity));
        }
        let owner = prefixes[0].declaration.symbol;
        let identities = prefixes
            .iter()
            .map(|scope| scope.application_identity(program))
            .collect::<Option<Vec<_>>>()?;
        crate::source_state::type_identity::local_trait_contract_identity(
            program,
            self.application_identity(program)?,
            &identities,
        )
        .map(|identity| (owner, identity))
    }

    /// The portable applications of the refinements whose clauses reach
    /// this scope, sorted. Empty when no refinement narrows its contract.
    pub fn portable_refinement_identities(&self, program: &TypedTrees) -> Option<Vec<String>> {
        let prefixes = self.refinement_prefixes(program);
        if prefixes.is_empty() {
            return Some(Vec::new());
        }
        let mut identities = prefixes
            .iter()
            .map(|scope| {
                scope
                    .portable_application_identity(program)
                    .and_then(|identity| program.type_identity_text(identity))
                    .filter(|text| !text.is_empty())
            })
            .collect::<Option<Vec<_>>>()?;
        if identities.len() > 1 && !identities.windows(2).all(|pair| pair[0] < pair[1]) {
            if !identities.is_sorted() {
                identities.sort();
            }
            identities.dedup();
        }
        Some(identities)
    }

    /// Whether a clause in the receiving scope changes this base requirement.
    pub fn refines_requirement(&self, program: &TypedTrees, required: &StateSignature) -> bool {
        self.region_scopes.iter().any(|frame| {
            program
                .trait_definition_by_symbol(frame.declaration)
                .is_some_and(|owner| {
                    owner
                        .refinement_clauses
                        .iter()
                        .any(|clause| clause.applies_to(required.name.as_str()))
                })
        })
    }

    pub(crate) fn callable_refinement_clauses(
        &self,
        program: &TypedTrees,
        requirement: &str,
    ) -> Vec<(TraitRefinementClause, super::TraitApplicationEnvironment)> {
        let mut result = Vec::new();
        for (position, frame) in self.region_scopes.iter().enumerate() {
            let Some(declaration) = program.trait_definition_by_symbol(frame.declaration) else {
                continue;
            };
            if declaration.refines.is_none() {
                continue;
            }
            let matching_count = declaration
                .refinement_clauses
                .iter()
                .filter(|clause| clause.applies_to(requirement))
                .count();
            if matching_count == 0 {
                continue;
            }
            let environment = self.prefix_scope(declaration, position).environment();
            let mut remaining = matching_count;
            let mut environment = Some(environment);
            for clause in &declaration.refinement_clauses {
                if !clause.applies_to(requirement) {
                    continue;
                }
                remaining -= 1;
                let clause_env = if remaining == 0 {
                    environment
                        .take()
                        .expect("remaining matches count matching clauses")
                } else {
                    environment
                        .as_ref()
                        .expect("remaining matches count matching clauses")
                        .clone()
                };
                result.push((clause.clone(), clause_env));
            }
        }
        result
    }
}

impl TypedTrees {
    /// Subset checks use the base requirement in the refining trait's scope,
    /// so a renamed binder and an inherited fixed parent keep their meanings.
    pub fn check_refined_service_ceilings(&self) -> Result<(), String> {
        for declaration in self
            .traits()
            .iter()
            .filter(|declaration| !declaration.refinement_clauses.is_empty())
        {
            let scope = AppliedTraitScope::abstract_scope(declaration);
            let base = scope.parent_scope(
                self,
                declaration
                    .refines
                    .as_ref()
                    .ok_or("refinement lost its base")?,
            )?;
            for clause in &declaration.refinement_clauses {
                let TraitRefinementReach::Concrete(narrowed) = clause.service_reach else {
                    continue;
                };
                let narrowed = self.refinement_service_keys(&scope, narrowed)?;
                if narrowed.is_empty() {
                    continue;
                }
                for requirement in self
                    .trait_machine_signatures(base.declaration)
                    .iter()
                    .filter(|requirement| {
                        clause
                            .requirement
                            .as_ref()
                            .is_none_or(|name| name == &requirement.name)
                    })
                {
                    let wider =
                        self.refinement_service_keys(&base, requirement.service_reach_row)?;
                    let mut wider_rest = wider.as_slice();
                    let mut is_subset = narrowed.len() <= wider_rest.len();
                    if is_subset {
                        for (index, id) in narrowed.iter().enumerate() {
                            if wider_rest.len() < narrowed.len() - index {
                                is_subset = false;
                                break;
                            }
                            let Ok(offset) = wider_rest.binary_search(id) else {
                                is_subset = false;
                                break;
                            };
                            wider_rest = &wider_rest[offset + 1..];
                        }
                    }
                    if !is_subset {
                        return Err(format!(
                            "refinement clause adds a service outside the declared ceiling of `{}::{}`",
                            base.declaration.name, requirement.name
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn refinement_service_keys(
        &self,
        scope: &AppliedTraitScope<'_>,
        row: semantic_vocabulary::ServiceReachRowId,
    ) -> Result<Vec<crate::type_identity::TypeIdentityId>, &'static str> {
        let row_services = self.service_reach_rows.services(row);
        if row_services.is_empty() {
            return Ok(Vec::new());
        }
        let mut services = Vec::with_capacity(row_services.len());
        for &id in row_services {
            let member = self
                .service_reach_scope(id)
                .ok_or("refined service lacks its complete declared application")?
                .preceded_by(scope);
            member.try_visit(self, &mut |parent| {
                if parent.declaration.is_boundary {
                    let identity = parent
                        .portable_application_identity(self)
                        .filter(|&identity| self.type_identities.text(identity).is_some())
                        .ok_or("refined service has no checked application identity")?;
                    services.push(identity);
                }
                Ok(())
            })?;
        }
        if services.len() > 1 && !services.windows(2).all(|pair| pair[0] < pair[1]) {
            if !services.is_sorted() {
                services.sort_unstable();
            }
            services.dedup();
        }
        Ok(services)
    }

    fn applied_refinement_row(
        &mut self,
        environment: &super::TraitApplicationEnvironment,
        row: semantic_vocabulary::ServiceReachRowId,
        from_base: bool,
    ) -> Result<semantic_vocabulary::ServiceReachRowId, &'static str> {
        let scope = environment
            .scope(self)
            .ok_or("refinement lost its applied trait")?;
        let scope = if from_base {
            scope.parent_scope(
                self,
                scope
                    .declaration
                    .refines
                    .as_ref()
                    .ok_or("refinement lost its base trait")?,
            )?
        } else {
            scope
        };
        let row_services = self.service_reach_rows.services(row);
        if row_services.is_empty() {
            let bound = self.service_reach_rows.intern(Vec::new());
            return Ok(if self.service_reach_rows.is_abstract(row) {
                self.service_reach_rows.intern_abstract(bound)
            } else {
                bound
            });
        }
        let mut members = Vec::with_capacity(row_services.len());
        for &id in row_services {
            if self
                .service_reaches
                .definition(id)
                .is_some_and(|row| row.application.is_none())
            {
                members.push((id, None));
                continue;
            }
            let applied = self
                .service_reach_scope(id)
                .ok_or("refinement lost an applied service")?
                .preceded_by(&scope);
            applied.try_visit(self, &mut |parent| {
                if parent.declaration.is_boundary {
                    members.push((id, Some(parent.environment())));
                }
                Ok(())
            })?;
        }
        let mut ids = Vec::with_capacity(members.len());
        for (original, applied) in members {
            let id = match applied {
                Some(environment) => self.intern_service_reach_environment(&environment)?,
                None => self.service_reaches.canonical_id(original),
            };
            self.service_reaches.extend_closure(id, &mut ids);
        }
        let bound = self.service_reach_rows.intern(ids);
        Ok(if self.service_reach_rows.is_abstract(row) {
            self.service_reach_rows.intern_abstract(bound)
        } else {
            bound
        })
    }

    pub(crate) fn apply_callable_refinements(
        &mut self,
        signature: &mut StateSignature,
        clauses: &[(TraitRefinementClause, super::TraitApplicationEnvironment)],
    ) -> Result<(), &'static str> {
        for (clause, environment) in clauses {
            if !clause.signature.contracts.is_empty() {
                self.apply_refinement_postconditions(signature, &clause.signature, environment)?;
            }
            clause.apply_operational_bounds(signature);
            if let source_declarations::TerminationGuarantee::Terminates { premises } =
                &clause.signature.termination_guarantee
                && (premises.is_empty()
                    || matches!(
                        signature.termination_guarantee,
                        source_declarations::TerminationGuarantee::NoGuarantee
                    ))
            {
                signature.termination_guarantee = clause.signature.termination_guarantee.clone();
            }
            let row = match &clause.service_reach {
                TraitRefinementReach::Inherited => continue,
                TraitRefinementReach::Concrete(row) => *row,
                TraitRefinementReach::IndependentBounded(rows) => {
                    rows.iter()
                        .find(|row| row.requirement == signature.name)
                        .ok_or("refinement callable view lost its independent requirement row")?
                        .row
                }
            };
            if row == semantic_vocabulary::ServiceReachRowId::NULL {
                return Err("refinement callable view lost its authored reach row");
            }
            let row = self.applied_refinement_row(
                environment,
                row,
                matches!(
                    clause.service_reach,
                    TraitRefinementReach::IndependentBounded(_)
                ),
            )?;
            if signature.service_reach_is_installation_bound {
                signature.service_reach_row = row;
            } else if matches!(clause.service_reach, TraitRefinementReach::Concrete(_))
                && signature.contract_axes.reaches.is_open()
            {
                // An omitted base reach is a selection-dependent row; the
                // refinement's written ceiling closes it, as `reaches none`
                // means empty reach (conformances.md, "Transparent
                // refinements"). `check_refined_service_ceilings` keeps the
                // written services inside the base's declared ceiling.
                signature.service_reach_row = row;
                signature.contract_axes.reaches = language_core::ReachAxis::Closed;
                self.authored_service_reach_rows.push(
                    crate::source_state::signature::AuthoredServiceReachRow {
                        owner: signature.symbol,
                        keyword_source_spans: Vec::new(),
                        targets: self
                            .service_reach_rows
                            .services(row)
                            .iter()
                            .map(|service| {
                                crate::source_state::signature::AuthoredServiceReachTarget {
                                    service: crate::source_state::signature::ReachSubject::Service(
                                        *service,
                                    ),
                                    source_span: source_text::SourceSpan::default(),
                                }
                            })
                            .collect(),
                        installation_bound: false,
                    },
                );
            } else {
                let current = signature.service_reach_row;
                let abstract_row = self.service_reach_rows.is_abstract(current)
                    || self.service_reach_rows.is_abstract(row);
                let row_services = self.service_reach_rows.services(row);
                let services = self
                    .service_reach_rows
                    .services(current)
                    .iter()
                    .filter(|service| row_services.contains(service))
                    .copied()
                    .collect();
                let ceiling = self.service_reach_rows.intern(services);
                signature.service_reach_row = if abstract_row {
                    self.service_reach_rows.intern_abstract(ceiling)
                } else {
                    ceiling
                };
            }
            signature.service_reach_is_installation_bound = false;
        }
        Ok(())
    }
}

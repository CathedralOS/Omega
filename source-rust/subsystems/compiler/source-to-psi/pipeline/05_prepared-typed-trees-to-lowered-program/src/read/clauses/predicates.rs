use crate::read::refuse_at;
/*
A named domain's `requires` predicates, stated as ordinary contracts on the
place whose declared type carries the domain. The generic declaration is
retained in the module's domain catalog so its arithmetic forms before use.
Each place a type can be written on already has a contract the checker proves
and assumes, and the instantiated predicate joins that contract.

| Where `T in D` is written | What the predicates of `D` become |
| A formal | Entry `requires` clauses of the callable, over the formal. |
| A result | `ensures` clauses of the callable, over `result`. |
| A field of a data type | `requires` clauses of that data type, over `self.field`. |
| The result of `value as +D` | The invariant of the block the cast continues in. |

`wiki/spec/language/domains.md`: a parameter `value: T in D` "gives the body
the fact `value in D`"; "`+D` obeys the establishment rules of `D`: Has
predicates | Prove them for this value."; and of mutation, "Declared
default-domain obligations are enforced at consumption points".
`wiki/spec/language/dependent_values.md`: "A data declaration's field
qualifications and `requires` clauses define its default domain", so a
field's domain is owed by every construction and store of its owner and
kept by the owner's invariant windows, with nothing added here.

`self` in a domain's clause "is the value in the underlying carrier without
the domain being defined" (domains.md, "Operands"), so it is read at the
plain carrier.

On a nominal data carrier (`domain Player::Alive requires self.health > 0`) the
clauses name fields beneath `self`, so a field `player: Player in Alive`
owes `self.player.health > 0` as a clause of its owner, kept by the owner's
windows like any other. A formal or result states the same predicates in its
ordinary callable contract at its exact storage root. A borrowed formal also
owes them on normal handback.

A cast that adds such a domain states the predicates of the value it casts.
Of a scalar they are clauses over one value (`cast_predicates`). Of an
array, a record or a shared reference (`@text as +Terminated`) they are
clauses over one structural subject (`record_cast_predicates`), a reference's
read through its `Referent` step. Lowering makes either the invariant of the
block the cast continues in, so the edge into it owes them. A case payload,
an array element and a partial write inside such a value (`read::authority`)
retain their independent establishment restrictions.
*/

use crate::source_state::domain::ProofFact;
use crate::source_state::expression::ExpressionHandle;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, PlaceId, Proposition, ScalarTerm, ScalarType,
    ValueId,
};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::body::{Qualification, ValueType};
use crate::read::authority::has_predicates;
use crate::read::clause_terms::ClauseUse;
use crate::read::contracts::{ClauseScope, DataSubject, ResultTerm};
use crate::read::{Program, Slot};
use crate::{ClauseText, Unserved};

/// One authored clause of a declared domain: either an ordinary Boolean
/// expression or a membership test (`self.field in D`) over a subexpression.
#[derive(Clone, Copy)]
enum PredicateFact<'t> {
    Expression(ExpressionHandle),
    Membership(&'t crate::source_state::domain::ProofMembershipFact),
}

/// One predicate of a declared domain: the symbol its `self` resolved to
/// and the clause's expression or membership fact.
struct Predicate<'t> {
    instance: crate::body::DomainInstance,
    domain: &'t crate::source_state::domain::DomainDefinition,
    fact: PredicateFact<'t>,
}

impl<'t> Program<'t> {
    /// Predicate-only readers cannot discard nominal evidence obligations.
    pub(in crate::read) fn runtime_membership_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        membership: &crate::source_state::domain::ProofMembershipFact,
    ) -> Checked<Option<(Proposition, ClauseText)>> {
        let (fact, clause) = self.runtime_membership(id, scope, membership)?;
        if fact.is_some() {
            return Err(refuse_at(
                id,
                Unserved::Contract(
                    "runtime membership needs its published nominal evidence obligation",
                ),
            ));
        }
        Ok(clause)
    }

    /// An authored runtime membership states the selected domain's predicates
    /// of the actual value. It supplies a normal contract goal or premise;
    /// selecting the declaration itself supplies no membership evidence.
    pub(in crate::read) fn runtime_membership(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        membership: &crate::source_state::domain::ProofMembershipFact,
    ) -> Checked<(
        Option<crate::body::RuntimeMembership>,
        Option<(Proposition, ClauseText)>,
    )> {
        let ((fact, clause), arguments) = self.with_clause_arguments(id, |program| {
            program.read_runtime_membership(id, scope, membership)
        })?;
        if arguments.is_empty() {
            return Ok((fact, clause));
        }
        let (clause, text) = clause.unwrap_or_else(|| {
            (
                Proposition::Truth,
                self.clause_text(scope.slots, membership.value),
            )
        });
        Ok((
            fact,
            Some((self.form_call_arguments(id, clause, arguments)?, text)),
        ))
    }

    fn read_runtime_membership(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        membership: &crate::source_state::domain::ProofMembershipFact,
    ) -> Checked<(
        Option<crate::body::RuntimeMembership>,
        Option<(Proposition, ClauseText)>,
    )> {
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let domain = crate::body::DomainInstance {
            declaration: membership.domain_symbol,
            identity: membership.semantic_domain,
        };
        typed
            .validate_runtime_membership_application(membership, &[], &[])
            .map_err(unavailable)?;
        let definition = self.domain_theory(id, domain)?;
        let supplied = typed
            .type_reference_table
            .type_reference_handles(membership.domain_arguments);
        if definition.requires_access_retention() {
            return Err(unavailable(
                "runtime contract membership governed by an access policy",
            ));
        }
        let nominal = definition.requires_result_membership();
        let qualification = Qualification {
            policy: None,
            domains: crate::body::DomainSet::EMPTY
                .with(domain)
                .ok_or_else(|| unavailable("runtime membership domain roster"))?,
        };
        let at = crate::SourceOrigin::of(typed.expression_table.source_span(membership.value));
        let alias = membership
            .authored_domain_selection
            .and_then(|occurrence| typed.authored_declaration_selections().get(occurrence))
            .and_then(|selection| selection.target().as_resolved().copied())
            .and_then(|selected| typed.domain_definition(selected.selected_symbol()))
            .filter(|domain| domain.alias.is_some());
        let check_carrier = |this: &mut Self, actual| {
            if let Some(alias) = alias {
                let carrier = this.value_type(id, alias.target_type)?;
                this.checked_membership_carrier(id, alias, carrier, Some(actual), at)?;
            }
            this.form_domain(
                id,
                domain,
                actual,
                at,
                crate::read::types::DomainUse::test(nominal),
            )
        };
        let (subject, clauses) =
            if let Some((root, path, actual @ ValueType::Record(carrier, _, _))) =
                self.projected(id, scope, membership.value)?
            {
                let plain = actual
                    .qualified(Qualification::NONE)
                    .ok_or_else(|| unavailable("runtime membership of a rigid storage value"))?;
                // The ordinary type owner checks the exact carrier, generic
                // eligibility and remaining domain requirements before reading
                // its predicates; equal fields or names cannot substitute it.
                check_carrier(self, actual)?;
                let subject = plain
                    .qualified(qualification)
                    .ok_or_else(|| unavailable("runtime membership storage qualification"))?;
                let clauses = self.storage_predicates(id, scope, subject, root, &path)?;
                (
                    crate::body::RuntimeMembershipSubject::Structural {
                        root,
                        path,
                        carrier,
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                    },
                    clauses,
                )
            } else {
                let landing = if self.wholly_anonymous(membership.value) {
                    self.value_type(id, definition.target_type)?.scalar()
                } else {
                    None
                };
                let (subject, actual) = self
                    .clause_term(id, scope, membership.value, ClauseUse::Scalar(landing))?
                    .scalar(id)?;
                check_carrier(self, actual)?;
                let clauses = self.of_value(id, scope, qualification, &subject)?;
                (
                    crate::body::RuntimeMembershipSubject::Scalar(subject),
                    clauses,
                )
            };
        let clauses = clauses
            .into_iter()
            .map(|(clause, _)| clause)
            .collect::<Vec<_>>();
        if nominal {
            // An ensures names either the result or the same formal storage at
            // normal completion. Match each by its local identity before the
            // service surface assigns portable parameter positions.
            let result_subject = match (&subject, scope.result) {
                (
                    crate::body::RuntimeMembershipSubject::Scalar(ScalarTerm::Value { id, .. }),
                    ResultTerm::Named(result, ..),
                ) => *id == result,
                (
                    crate::body::RuntimeMembershipSubject::Structural { root, .. }
                    | crate::body::RuntimeMembershipSubject::Scalar(
                        ScalarTerm::BooleanField { root, .. }
                        | ScalarTerm::IntegerField { root, .. }
                        | ScalarTerm::IeeeFloatField { root, .. },
                    ),
                    ResultTerm::Structural(result, _),
                ) => *root == result,
                _ => false,
            };
            let formal_subject = match &subject {
                crate::body::RuntimeMembershipSubject::Scalar(ScalarTerm::Value {
                    id: value,
                    ..
                }) => scope
                    .slots
                    .iter()
                    .zip(scope.values)
                    .any(|(slot, formal)| !slot.erased && *formal == Some(*value)),
                crate::body::RuntimeMembershipSubject::Structural { root, .. }
                | crate::body::RuntimeMembershipSubject::Scalar(
                    ScalarTerm::BooleanField { root, .. }
                    | ScalarTerm::IntegerField { root, .. }
                    | ScalarTerm::IeeeFloatField { root, .. },
                ) => scope.slots.iter().enumerate().any(|(index, slot)| {
                    !slot.erased
                        && (slot.borrowed.is_some()
                            || matches!(slot.value_type, ValueType::Record(..)))
                        && crate::read::contracts::formal_place(id, scope.slots, index).ok()
                            == Some(*root)
                }),
                _ => false,
            };
            if !result_subject && !formal_subject {
                return Err(unavailable(
                    "routed membership must name a declared input or the normal result",
                ));
            }
            let established_by_crossing = result_subject
                && self
                    .boundary_provider_requirement
                    .is_some_and(|(owner_trait, req_sym)| {
                        matches!(
                            definition.issuance(),
                            crate::source_state::domain::DomainIssuance::Only(routes)
                                if routes.iter().any(|route| {
                                    matches!(
                                        route,
                                        source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                                            boundary_trait,
                                            requirement,
                                        } if *boundary_trait == owner_trait && *requirement == req_sym
                                    )
                                })
                        )
                    });
            let fact = (!established_by_crossing)
                .then_some(crate::body::RuntimeMembership { subject, domain });
            if clauses.is_empty() {
                return Ok((fact, None));
            }
            let proposition = crate::canonical::conjunction(clauses, id)?;
            let mut text = self.clause_text(scope.slots, membership.value);
            text.push_text(" in ");
            let name = typed
                .domain_path_members(membership.domain)
                .iter()
                .map(|member| member.as_str())
                .collect::<Vec<_>>()
                .join("::");
            text.push_text(&name);
            if !supplied.is_empty() {
                text.push_text("<");
                for (position, argument) in supplied.iter().enumerate() {
                    if position != 0 {
                        text.push_text(", ");
                    }
                    text.push_text(&typed.normalized_type_identity_text(*argument));
                }
                text.push_text(">");
            }
            return Ok((fact, Some((proposition, text))));
        }
        let fact = None;
        if clauses.is_empty() {
            return Ok((fact, None));
        }
        let proposition = crate::canonical::conjunction(clauses, id)?;
        let mut text = self.clause_text(scope.slots, membership.value);
        text.push_text(" in ");
        let name = typed
            .domain_path_members(membership.domain)
            .iter()
            .map(|member| member.as_str())
            .collect::<Vec<_>>()
            .join("::");
        text.push_text(&name);
        if !supplied.is_empty() {
            text.push_text("<");
            for (position, argument) in supplied.iter().enumerate() {
                if position != 0 {
                    text.push_text(", ");
                }
                text.push_text(&typed.normalized_type_identity_text(*argument));
            }
            text.push_text(">");
        }
        Ok((fact, Some((proposition, text))))
    }

    /// The predicates of every declared domain in `qualification`, in the
    /// domains' order and each domain's authored order. A clause that says
    /// nothing (`requires true`) is left out.
    fn predicates(
        &self,
        id: MachineId,
        qualification: Qualification,
    ) -> Checked<Vec<Predicate<'t>>> {
        let mut predicates = Vec::new();
        let mut visiting = Vec::new();
        let mut expanded = Vec::new();
        for domain in qualification.domains.members() {
            self.collect_predicates(
                id,
                domain,
                false,
                &mut visiting,
                &mut expanded,
                &mut predicates,
            )?;
        }
        Ok(predicates)
    }

    fn collect_predicates(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        nested: bool,
        visiting: &mut Vec<crate::body::DomainInstance>,
        expanded: &mut Vec<(crate::body::DomainInstance, bool)>,
        predicates: &mut Vec<Predicate<'t>>,
    ) -> Checked<()> {
        if expanded.contains(&(domain, nested)) {
            return Ok(());
        }
        if visiting.contains(&domain) {
            return Err(refuse_at(
                id,
                Unserved::Contract("recursive subject membership in a domain predicate"),
            ));
        }
        let definition = self.domain_theory(id, domain)?;
        if !has_predicates(definition) {
            return Ok(());
        }
        let facts = crate::read::span(
            |span| self.typed.proof_facts.span(span),
            definition.facts,
            id,
            "domain requires span",
        )?;
        let parent = crate::source_state::domain::refinement_parent(self.typed, definition);
        visiting.push(domain);
        for fact in facts {
            if let ProofFact::Membership(member) = fact {
                if crate::source_state::domain::domain_subject_reference(
                    self.typed,
                    definition,
                    member.value,
                ) {
                    // A written refinement already carries its parent in the type.
                    // A predicate `self in D` must prove D's complete theory on the
                    // same value, including any parent of that tested domain.
                    if !nested && parent == Some(member) {
                        continue;
                    }
                    let required = crate::body::DomainInstance {
                        declaration: member.domain_symbol,
                        identity: member.semantic_domain,
                    };
                    let theory = self.domain_theory(id, required)?;
                    if theory.requires_result_membership()
                        || !theory.has_complete_predicate_theory()
                    {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "subject membership needs its published domain evidence",
                            ),
                        ));
                    }
                    let subject = self
                        .typed
                        .package_qualified_type_identity(definition.target_type);
                    if self.typed.type_identity_text(subject).is_none()
                        || subject
                            != self
                                .typed
                                .package_qualified_type_identity(theory.target_type)
                    {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "subject membership requires the same declared carrier",
                            ),
                        ));
                    }
                    self.collect_predicates(id, required, true, visiting, expanded, predicates)?;
                    continue;
                }
                self.typed
                    .validate_runtime_membership_application(member, &[], &[])
                    .map_err(|what| refuse_at(id, Unserved::Contract(what)))?;
                let required = crate::body::DomainInstance {
                    declaration: member.domain_symbol,
                    identity: member.semantic_domain,
                };
                let theory = self.domain_theory(id, required)?;
                if theory.requires_result_membership() || !theory.has_complete_predicate_theory() {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract(
                            "membership in a domain predicate needs its published domain evidence",
                        ),
                    ));
                }
                predicates.push(Predicate {
                    instance: domain,
                    domain: definition,
                    fact: PredicateFact::Membership(member),
                });
                continue;
            }
            let expression = self.fact(id, fact)?;
            if !self.states_nothing(id, expression, true)? {
                predicates.push(Predicate {
                    instance: domain,
                    domain: definition,
                    fact: PredicateFact::Expression(expression),
                });
            }
        }
        visiting.pop();
        expanded.push((domain, nested));
        Ok(())
    }

    /// Open a clause-application collection scope for a non-callable subject
    /// (a domain predicate, cast, or data declaration) when no outer callable
    /// signature is already collecting clause calls.
    pub(in crate::read) fn with_subject_clause_calls<T>(
        &mut self,
        id: MachineId,
        parameters: Vec<ValueType>,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        if self.reading_clause_calls.is_some() {
            return read(self);
        }
        let outer_calls = self.reading_clause_calls.replace(Vec::new());
        let outer_phase = std::mem::replace(&mut self.clause_at_completion, false);
        let outer_premises = std::mem::take(&mut self.enclosing_requires);
        let result = read(self);
        self.enclosing_requires = outer_premises;
        self.clause_at_completion = outer_phase;
        let calls = std::mem::replace(&mut self.reading_clause_calls, outer_calls)
            .expect("reading a declaration opened a clause scope");
        let value = result?;
        if !calls.is_empty() {
            let signature = crate::body::Signature {
                parameters,
                ..crate::body::Signature::unread()
            };
            self.clause_applications.push((id, signature, calls));
        }
        Ok(value)
    }

    /// Ancestor predicates of every refinement domain in `qualification`
    /// (`A::B::C` inherits `A::B`) that are not already in `qualification`.
    /// Reading a child domain's clauses may rely on its parents' predicates,
    /// because establishing the child always establishes every ancestor first.
    fn ancestor_domains(
        &self,
        id: MachineId,
        qualification: Qualification,
    ) -> Checked<Qualification> {
        let mut ancestors = Vec::new();
        for instance in qualification.domains.members() {
            let mut chain = Vec::new();
            let mut current = instance;
            while let Some(parent) = crate::source_state::domain::refinement_parent(
                self.typed,
                self.domain_theory(id, current)?,
            ) {
                let next = crate::body::DomainInstance {
                    declaration: parent.domain_symbol,
                    identity: parent.semantic_domain,
                };
                if next == instance || chain.contains(&next) {
                    break;
                }
                chain.push(next);
                current = next;
            }
            chain.reverse();
            for ancestor in chain {
                if !qualification
                    .domains
                    .members()
                    .any(|member| member == ancestor)
                    && !ancestors.contains(&ancestor)
                {
                    ancestors.push(ancestor);
                }
            }
        }
        let mut domains = crate::body::DomainSet::EMPTY;
        for ancestor in ancestors {
            domains = domains
                .with(ancestor)
                .ok_or_else(|| refuse_at(id, Unserved::Type("domain refinement depth")))?;
        }
        Ok(Qualification {
            policy: None,
            domains,
        })
    }

    /// Read one domain predicate fact (expression or subexpression membership)
    /// in `scope`, guarding against recursive domain membership cycles.
    fn read_predicate_fact(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        predicate: &Predicate<'t>,
    ) -> Checked<Option<Proposition>> {
        match predicate.fact {
            PredicateFact::Expression(expression) => self
                .clause(id, scope, expression)
                .map(Some)
                .map_err(|refusal| {
                    self.read_failure_at(refusal, predicate.domain.symbol, "the domain predicate")
                }),
            PredicateFact::Membership(membership) => {
                let target = crate::body::DomainInstance {
                    declaration: membership.domain_symbol,
                    identity: membership.semantic_domain,
                };
                if predicate.instance == target
                    || self
                        .reading_domain_memberships
                        .contains(&predicate.instance)
                    || self.reading_domain_memberships.contains(&target)
                {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("recursive membership in a domain predicate"),
                    ));
                }
                self.reading_domain_memberships.push(predicate.instance);
                let result = self.runtime_membership_clause(id, scope, membership);
                self.reading_domain_memberships.pop();
                result
                    .map(|clause| clause.map(|(clause, _)| clause))
                    .map_err(|refusal| {
                        self.read_failure_at(
                            refusal,
                            predicate.domain.symbol,
                            "the domain predicate",
                        )
                    })
            }
        }
    }

    fn predicate_subject_text(
        &self,
        slots: &[Slot],
        position: usize,
        fact: PredicateFact<'t>,
    ) -> ClauseText {
        match fact {
            PredicateFact::Expression(expression) => self.subject_text(slots, position, expression),
            PredicateFact::Membership(membership) => {
                let mut text = self.subject_text(slots, position, membership.value);
                text.push_text(" in ");
                text.push_text(&self.domain_named(crate::body::DomainInstance {
                    declaration: membership.domain_symbol,
                    identity: membership.semantic_domain,
                }));
                text
            }
        }
    }

    fn predicate_clause_text(&self, fact: PredicateFact<'t>) -> ClauseText {
        match fact {
            PredicateFact::Expression(expression) => self.clause_text(&[], expression),
            PredicateFact::Membership(membership) => {
                let mut text = self.clause_text(&[], membership.value);
                text.push_text(" in ");
                text.push_text(&self.domain_named(crate::body::DomainInstance {
                    declaration: membership.domain_symbol,
                    identity: membership.semantic_domain,
                }));
                text
            }
        }
    }

    /// The predicates of `qualification` about one scalar value, `subject`,
    /// read in `scope` with each clause's `self` bound to that value.
    fn of_value(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        qualification: Qualification,
        subject: &ScalarTerm,
    ) -> Checked<Vec<(Proposition, PredicateFact<'t>)>> {
        let ancestors = self.ancestor_domains(id, qualification)?;
        let ancestor_predicates = self.predicates(id, ancestors)?;
        let predicates = self.predicates(id, qualification)?;
        let saved = self.enclosing_requires.len();
        let read = (|| {
            for predicate in ancestor_predicates {
                if !predicate.domain.subject_symbol.is_valid() {
                    return Err(refuse_at(
                        id,
                        Unserved::Spelling("domain predicate without a subject symbol"),
                    ));
                }
                let mut bound = scope.bound.to_vec();
                bound.push((predicate.domain.subject_symbol, subject.clone()));
                let scope = ClauseScope {
                    bound: &bound,
                    owner: predicate.domain.symbol,
                    ..*scope
                };
                if let Some(clause) = self.read_predicate_fact(id, &scope, &predicate)? {
                    self.enclosing_requires.push(clause);
                }
            }
            let mut clauses = Vec::with_capacity(predicates.len());
            for predicate in predicates {
                if !predicate.domain.subject_symbol.is_valid() {
                    return Err(refuse_at(
                        id,
                        Unserved::Spelling("domain predicate without a subject symbol"),
                    ));
                }
                let mut bound = scope.bound.to_vec();
                bound.push((predicate.domain.subject_symbol, subject.clone()));
                let scope = ClauseScope {
                    bound: &bound,
                    owner: predicate.domain.symbol,
                    ..*scope
                };
                if let Some(clause) = self.read_predicate_fact(id, &scope, &predicate)? {
                    self.enclosing_requires.push(clause.clone());
                    clauses.push((clause, predicate.fact));
                }
            }
            Ok(clauses)
        })();
        self.enclosing_requires.truncate(saved);
        read
    }

    /// What the domains of a callable's formals and result add to its
    /// contract: entry clauses over each formal in a domain with
    /// predicates, and guarantees over a result in one. `entry` and `exit`
    /// are the scopes the callable's authored `requires` and `ensures` are
    /// read in.
    pub(in crate::read) fn signature_predicates(
        &mut self,
        id: MachineId,
        entry: &ClauseScope<'_>,
        exit: &ClauseScope<'_>,
        result: Option<(ValueType, ValueId)>,
    ) -> Checked<SignaturePredicates> {
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        let mut added = SignaturePredicates::default();
        for (position, slot) in entry.slots.iter().enumerate() {
            let qualification = slot.value_type.qualification();
            if self.predicates(id, qualification)?.is_empty() {
                continue;
            }
            let clauses =
                if slot.borrowed.is_some() || matches!(slot.value_type, ValueType::Record(..)) {
                    if slot.erased {
                        return unserved("erased formal in a domain with predicates");
                    }
                    let root = crate::read::contracts::formal_place(id, entry.slots, position)?;
                    // A borrowed input must hand back storage satisfying its declared
                    // predicates. Its return clause observes completion contents,
                    // using the same binding as an authored postcondition.
                    if slot.borrowed.is_some() {
                        for (clause, fact) in
                            self.storage_predicates(id, exit, slot.value_type, root, &[])?
                        {
                            added.ensures.push((
                                clause,
                                self.predicate_subject_text(exit.slots, position, fact),
                            ));
                        }
                    }
                    self.storage_predicates(id, entry, slot.value_type, root, &[])?
                } else {
                    let ValueType::Scalar(scalar_type, _) = slot.value_type else {
                        return unserved("formal of a rigid type in a domain with predicates");
                    };
                    let Some(value) = entry.values.get(position).copied().flatten() else {
                        return unserved("erased formal in a domain with predicates");
                    };
                    self.of_value(
                        id,
                        entry,
                        qualification,
                        &ScalarTerm::Value {
                            id: value,
                            scalar_type,
                        },
                    )?
                };
            for (clause, fact) in clauses {
                added.requires.push((
                    clause,
                    self.predicate_subject_text(entry.slots, position, fact),
                ));
            }
        }
        if let Some((value_type, value)) = result {
            let clauses = match value_type {
                ValueType::Scalar(scalar_type, qualification) => {
                    let exit = ClauseScope {
                        result: ResultTerm::Absent("result in a domain predicate"),
                        ..*exit
                    };
                    self.of_value(
                        id,
                        &exit,
                        qualification,
                        &ScalarTerm::Value {
                            id: value,
                            scalar_type,
                        },
                    )?
                }
                ValueType::Record(..) => {
                    let ResultTerm::Structural(root, declared) = exit.result else {
                        return unserved("domain-qualified result without its structural root");
                    };
                    if declared != value_type {
                        return unserved("domain-qualified result has another declared type");
                    }
                    self.storage_predicates(id, exit, value_type, root, &[])?
                }
                ValueType::Rigid(_) => Vec::new(),
            };
            for (clause, fact) in clauses {
                added
                    .ensures
                    .push((clause, self.predicate_clause_text(fact)));
            }
        }
        Ok(added)
    }

    /// A domain clause's text with the formal at `position` where the
    /// domain wrote `self`.
    fn subject_text(
        &self,
        slots: &[Slot],
        position: usize,
        expression: ExpressionHandle,
    ) -> ClauseText {
        let subject = self.clause_subject(expression);
        let mut renamed = slots.to_vec();
        for (at, slot) in renamed.iter_mut().enumerate() {
            slot.symbol = if at == position {
                subject
            } else {
                SymbolHandle::invalid()
            };
        }
        self.clause_text(&renamed, expression)
    }

    /// The symbol of the first name in a clause: a domain clause names only
    /// its `self` and literals, so that is the subject.
    fn clause_subject(&self, expression: ExpressionHandle) -> SymbolHandle {
        use crate::source_state::expression::ExpressionNode;
        let table = &self.typed.expression_table;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            match table.expression(expression) {
                ExpressionNode::Name(path) if path.symbol.is_valid() => return path.symbol,
                ExpressionNode::Binary(binary) => {
                    pending.push(binary.right);
                    pending.push(binary.left);
                }
                ExpressionNode::Unary(unary) => pending.push(unary.operand),
                _ => {}
            }
        }
        SymbolHandle::invalid()
    }

    /// The predicates `value as +D` proves, for the domains `added` to a
    /// scalar of `carrier`: each clause over the one value `ValueId(1)`,
    /// which lowering replaces by the parameter of the block the cast
    /// continues in (`canonical::substitute`). Beside them, the domain and
    /// the predicates as written.
    pub(crate) fn prepare_domain_predicates(&mut self, id: MachineId) -> Checked<()> {
        let mut slot = 0;
        while let Some(domain) = self.declared_domains.get(slot) {
            self.in_domain_scope(domain.schema_scope.clone(), |program| {
                program.prepare_declared_predicate(id, slot)
            })?;
            slot += 1;
        }
        Ok(())
    }

    fn in_domain_scope<T>(
        &mut self,
        scope: Option<crate::read::traits::RequirementTypeScope>,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let Some(scope) = scope else {
            return read(self);
        };
        let values = std::mem::replace(&mut self.scope, scope.values);
        let source = std::mem::replace(&mut self.source_scope, scope.source);
        let schema = std::mem::replace(&mut self.reading_schema, true);
        let result = read(self);
        self.scope = values;
        self.source_scope = source;
        self.reading_schema = schema;
        result
    }

    fn prepare_declared_predicate(&mut self, id: MachineId, slot: usize) -> Checked<()> {
        let domain = &self.declared_domains[slot];
        let instance = domain.instance;
        let carrier = domain.carrier;
        // An entry may use a domain from outside the requested package subjects.
        // Its concrete predicate cannot establish formation for the whole family.
        if let Some(declaration) = self.typed.domain_definition(instance.declaration) {
            self.require_domain_predicate_form(id, declaration);
        }
        let domains = crate::body::DomainSet::EMPTY
            .with(instance)
            .ok_or_else(|| refuse_at(id, Unserved::Type("domain predicate subject")))?;
        let qualification = Qualification {
            policy: None,
            domains,
        };
        // Successful clause translation completes a predicate theory,
        // including clauses that simplify to true. Unsupported semantic
        // definitions must not become complete from a missing proposition.
        self.declared_domains[slot].complete_predicate_theory = self
            .domain_theory(id, instance)?
            .has_complete_predicate_theory();
        let subject_param = carrier
            .qualified(Qualification::NONE)
            .ok_or_else(|| refuse_at(id, Unserved::Type("domain retains an unresolved carrier")))?;
        let open_schema = self.declared_domains[slot].schema_scope.is_some()
            && self
                .typed
                .domain_application(instance.declaration, instance.identity)
                .is_some_and(|application| !application.is_closed);
        self.declared_domains[slot].predicate =
            self.with_subject_clause_calls(id, vec![subject_param], |program| match carrier {
                ValueType::Scalar(scalar, _) => {
                    if open_schema {
                        Ok(None)
                    } else {
                        let (clauses, _, _) = program.cast_predicates(id, qualification, scalar)?;
                        if clauses.is_empty() {
                            Ok(None)
                        } else {
                            Ok(Some(crate::canonical::conjunction(clauses, id)?))
                        }
                    }
                }
                ValueType::Record(record, _, regions) => {
                    if open_schema {
                        Ok(None)
                    } else if crate::read::has_predicates(program.domain_theory(id, instance)?) {
                        let clauses = program.field_predicates(
                            id,
                            &[],
                            ValueType::Record(record, qualification, regions),
                        )?;
                        Ok(Some(crate::canonical::conjunction(clauses, id)?))
                    } else {
                        Ok(None)
                    }
                }
                ValueType::Rigid(_) => Err(refuse_at(
                    id,
                    Unserved::Type("domain retains an unresolved carrier"),
                )),
            })?;
        Ok(())
    }

    pub(crate) fn cast_predicates(
        &mut self,
        id: MachineId,
        added: Qualification,
        carrier: ScalarType,
    ) -> Checked<(Vec<Proposition>, String, Vec<ValueId>)> {
        let Some(subject) = ValueId::new(1) else {
            return Err(refuse_at(id, Unserved::Contract("cast subject identity")));
        };
        let mut bound = Vec::new();
        let mut const_values = Vec::new();
        for binding in &self.const_scope {
            if binding.owner == id {
                let placeholder = ValueId::new(bound.len() as u64 + 2)
                    .ok_or_else(|| refuse_at(id, Unserved::Contract("cast const identity")))?;
                bound.push((
                    binding.symbol,
                    ScalarTerm::Value {
                        id: placeholder,
                        scalar_type: binding.scalar_type,
                    },
                ));
                const_values.push(binding.value);
            }
        }
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("result in a domain predicate"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let subject = ScalarTerm::Value {
            id: subject,
            scalar_type: carrier,
        };
        let stated = self.stated(id, added)?;
        let mut subject_params = vec![ValueType::plain(carrier)];
        for (_, term) in &bound {
            subject_params.push(ValueType::plain(term.scalar_type()));
        }
        let clauses = self.with_subject_clause_calls(id, subject_params, |program| {
            Ok(program
                .of_value(id, &scope, added, &subject)?
                .into_iter()
                .map(|(clause, _)| clause)
                .collect())
        })?;
        Ok((clauses, stated, const_values))
    }

    /// The predicates `value as +D` proves of an array, a record or a
    /// reference `result`, for the domains `added`: each clause over the
    /// plain value at the one structural subject `self_place()`, which
    /// lowering binds to the structural parameter of the block the cast
    /// continues in (`canonical::substitute_parameters`). A shared
    /// reference's clauses read the referent it shows through one
    /// `Referent` step; a shared referent cannot change while it is lent,
    /// so what the cast proves holds while the reference does.
    pub(crate) fn record_cast_predicates(
        &mut self,
        id: MachineId,
        added: Qualification,
        result: ValueType,
    ) -> Checked<(Vec<Proposition>, String)> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        // A shared view can establish a predicate over bytes that stay
        // unchanged for the duration of its loan.
        if let ValueType::Record(row, _, _) = result
            && matches!(
                self.data_type(id, row)?.shape,
                crate::StorageShape::ByteSequence(carrier) if !carrier.is_shared_readable_view()
            )
        {
            return Err(unserved(
                "cast that adds a domain with predicates to a byte sequence",
            ));
        }
        let Some(root) = crate::body::self_place() else {
            return Err(unserved("cast subject place identity"));
        };
        let plain = result
            .qualified(Qualification::NONE)
            .ok_or_else(|| unserved("cast of a rigid value into a domain with predicates"))?;
        let value_type = result
            .qualified(added)
            .ok_or_else(|| unserved("cast of a rigid value into a domain with predicates"))?;
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("result in a domain predicate"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let clauses = self.with_subject_clause_calls(id, vec![plain], |program| {
            Ok(program
                .storage_predicates(id, &scope, value_type, root, &[])?
                .into_iter()
                .map(|(clause, _)| clause)
                .collect())
        })?;
        Ok((clauses, self.stated(id, added)?))
    }

    /// The domains of `added` and their predicates as written, for a
    /// diagnostic.
    fn stated(&self, id: MachineId, added: Qualification) -> Checked<String> {
        Ok(self
            .predicates(id, added)?
            .iter()
            .map(|predicate| {
                let name = predicate.domain.name.as_str();
                // A bracketed domain's lookup name abstracts its carrier. The
                // diagnostic can print the selected target's element and extent.
                let domain = match name.split_once("]::") {
                    Some((_, path)) => format!(
                        "{}::{path}",
                        self.typed
                            .display_type_reference(predicate.domain.target_type)
                    ),
                    None => name.to_owned(),
                };
                let requirement = match predicate.fact {
                    PredicateFact::Expression(expression) => {
                        self.typed.expression_table.display_name(expression)
                    }
                    PredicateFact::Membership(membership) => format!(
                        "{} in {}",
                        self.typed.expression_table.display_name(membership.value),
                        self.domain_named(crate::body::DomainInstance {
                            declaration: membership.domain_symbol,
                            identity: membership.semantic_domain,
                        }),
                    ),
                };
                format!("domain `{domain}` requires `{requirement}`")
            })
            .collect::<Vec<_>>()
            .join(" and "))
    }

    /// Read domain clauses while their source types and declarations can still
    /// be retained. Publication consumes these clauses after discovery closes.
    pub(in crate::read) fn declared_domain_schema(
        &mut self,
        id: MachineId,
        definition: &crate::source_state::domain::DomainDefinition,
        schema: Option<&prepared_source::DomainSchema>,
    ) -> Checked<()> {
        let Some(schema) = schema else {
            return self.declared_predicates(id, definition);
        };
        let identity = *schema.application.as_ref().map_err(|reason| {
            let mut refusal = refuse_at(
                id,
                Unserved::Declaration("domain family with an unsupported declaration application"),
            );
            refusal.detail.push_str(": ");
            refusal.detail.push_str(reason);
            self.read_failure_at(refusal, definition.symbol, "the domain declaration")
        })?;
        let parameters = self.typed.domain_type_parameters(definition);
        if parameters.iter().any(|parameter| {
            !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(parameter.symbol)
                || self.typed.symbols.get(parameter.symbol).parent != definition.symbol
        }) {
            return Err(refuse_at(
                id,
                Unserved::Declaration("domain schema with a foreign or stale parameter"),
            ));
        }
        let instance = crate::body::DomainInstance {
            declaration: definition.symbol,
            identity,
        };
        let scope = crate::read::traits::RequirementTypeScope {
            values: crate::read::type_parameters::rigid_type_scope(parameters),
            source: std::sync::Arc::new(crate::source_state::SourceTypeScope {
                rigid_parameters: parameters
                    .iter()
                    .map(|parameter| parameter.symbol)
                    .collect(),
                ..Default::default()
            }),
        };
        self.in_domain_scope(Some(scope), |program| {
            let theory = program.domain_theory(id, instance)?;
            if program.require_domain_predicate_form(id, definition) {
                return Ok(());
            }
            program.declared_predicates(id, theory)
        })
    }

    pub(in crate::read) fn declared_predicates(
        &mut self,
        id: MachineId,
        definition: &crate::source_state::domain::DomainDefinition,
    ) -> Checked<()> {
        if !has_predicates(definition) {
            if !definition.content_projections.is_empty() {
                let carrier = self.declaration_subject(id, definition)?;
                let domain = crate::body::DomainInstance {
                    declaration: definition.symbol,
                    identity: definition.semantic_id,
                };
                let at = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
                self.declared_domain(id, domain, carrier, at)?;
            }
            return Ok(());
        }
        // A slice domain has a logical, unsized subject. Authenticate its
        // complete primitive clause without materializing that subject as
        // executable storage. Its explicit shared range still owes the
        // ordinary operator selection on the actual declared slice type.
        if let Some((expression, _)) =
            crate::source_state::byte_predicates::byte_slice_domain_predicate(
                self.typed, definition,
            )
        {
            let (_, argument) =
                crate::source_state::byte_predicates::byte_predicate_call(self.typed, expression)
                    .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Contract("primitive byte domain lost its observer call"),
                    )
                })?;
            return self.complete_byte_observation_range(
                id,
                definition.symbol,
                argument,
                Some(definition.target_type),
            );
        }
        let carrier = match self.logical_byte_domain_carrier(id, definition.target_type, None)? {
            Some(carrier) => carrier,
            None => self.declaration_subject(id, definition)?,
        };
        let domain = crate::body::DomainInstance {
            declaration: definition.symbol,
            identity: definition.semantic_id,
        };
        let at = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        self.declared_domain(id, domain, carrier, at)?;
        match carrier {
            ValueType::Scalar(scalar_type, _) => {
                let domains = crate::body::DomainSet::EMPTY
                    .with(domain)
                    .ok_or_else(|| refuse_at(id, Unserved::Declaration("domain identity")))?;
                self.with_subject_clause_calls(id, vec![ValueType::plain(scalar_type)], |program| {
                    program
                        .cast_predicates(
                            id,
                            Qualification {
                                policy: None,
                                domains,
                            },
                            scalar_type,
                        )
                        .map(|_| ())
                })
            }
            // Registration requires Qualifications to read the generic
            // predicate before the module can reach the lowered checker.
            ValueType::Record(..) => Ok(()),
            ValueType::Rigid(_) => Err(refuse_at(
                id,
                Unserved::Declaration("domain with predicates on a type parameter"),
            )),
        }
    }

    /// A domain's `self` is its plain carrier at the exact declared storage
    /// root. Fields, invocation inputs and results share this binding; their
    /// surrounding contract selects entry or completion observations.
    fn storage_predicates(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        value_type: ValueType,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Checked<Vec<(Proposition, PredicateFact<'t>)>> {
        let predicates = self.predicates(id, value_type.qualification())?;
        if predicates.is_empty() {
            return Ok(Vec::new());
        }
        let Some(plain @ (ValueType::Scalar(..) | ValueType::Record(..))) =
            value_type.qualified(Qualification::NONE)
        else {
            return Err(refuse_at(
                id,
                Unserved::Declaration("storage of a rigid type in a domain with predicates"),
            ));
        };
        let ancestors = self.ancestor_domains(id, value_type.qualification())?;
        let ancestor_predicates = self.predicates(id, ancestors)?;
        let saved = self.enclosing_requires.len();
        let read = (|| {
            for predicate in ancestor_predicates {
                if !predicate.domain.subject_symbol.is_valid() {
                    return Err(refuse_at(
                        id,
                        Unserved::Spelling("domain predicate without a subject symbol"),
                    ));
                }
                let scope = ClauseScope {
                    owner: predicate.domain.symbol,
                    result: ResultTerm::Absent("result in a domain predicate"),
                    subject: Some(DataSubject {
                        value_type: plain,
                        symbol: predicate.domain.subject_symbol,
                        root,
                        path,
                        bare_fields: false,
                    }),
                    ..*scope
                };
                if let Some(clause) = self.read_predicate_fact(id, &scope, &predicate)? {
                    self.enclosing_requires.push(clause);
                }
            }
            let mut clauses = Vec::with_capacity(predicates.len());
            for predicate in predicates {
                if let PredicateFact::Expression(predicate_expression) = predicate.fact
                    && let Some((expression, _)) =
                        crate::source_state::byte_predicates::byte_slice_domain_predicate(
                            self.typed,
                            predicate.domain,
                        )
                    && expression == predicate_expression
                {
                    let ValueType::Record(carrier, _, _) = plain else {
                        return Err(refuse_at(
                            id,
                            Unserved::Type("primitive byte domain on non-byte storage"),
                        ));
                    };
                    if !self.is_readable_byte_view(id, carrier)? {
                        return Err(refuse_at(
                            id,
                            Unserved::Type("primitive byte domain without its readable descriptor"),
                        ));
                    }
                    let domains = crate::body::DomainSet::EMPTY
                        .with(predicate.instance)
                        .ok_or_else(|| {
                            refuse_at(id, Unserved::Type("primitive byte domain identity"))
                        })?;
                    // Retain the exact descriptor membership and its theory.
                    // The ordinary clause reader below also states the canonical
                    // byte predicate at this storage root, so every call and
                    // return must prove it from the actual source.
                    self.retain_byte_domains(
                        id,
                        carrier,
                        Qualification {
                            policy: None,
                            domains,
                        },
                    )?;
                }
                if !predicate.domain.subject_symbol.is_valid() {
                    return Err(refuse_at(
                        id,
                        Unserved::Spelling("domain predicate without a subject symbol"),
                    ));
                }
                let scope = ClauseScope {
                    owner: predicate.domain.symbol,
                    result: ResultTerm::Absent("result in a domain predicate"),
                    subject: Some(DataSubject {
                        value_type: plain,
                        symbol: predicate.domain.subject_symbol,
                        root,
                        path,
                        bare_fields: false,
                    }),
                    ..*scope
                };
                if let Some(clause) = self.read_predicate_fact(id, &scope, &predicate)? {
                    self.enclosing_requires.push(clause.clone());
                    clauses.push((clause, predicate.fact));
                }
            }
            Ok(clauses)
        })();
        self.enclosing_requires.truncate(saved);
        read
    }

    /// Instantiate domain clauses at a field path under `self`. An empty
    /// path gives the declaration's own predicate over its plain carrier.
    pub(crate) fn field_predicates(
        &mut self,
        id: MachineId,
        path: &[CanonicalStructuralPathSegment],
        value_type: ValueType,
    ) -> Checked<Vec<Proposition>> {
        // The encoded PredicateByteSequence field type already owns proof
        // of its primitive predicates at every store. Authenticate each full
        // domain theory before avoiding a duplicate enclosing-record clause;
        // ordinary or extra-theory domains keep the full clause path.
        if let ValueType::Record(carrier, qualification, _) = value_type
            && self.is_readable_byte_view(id, carrier)?
        {
            let mut primitive = true;
            for instance in qualification.domains.members() {
                if crate::source_state::byte_predicates::byte_slice_domain_predicate(
                    self.typed,
                    self.domain_theory(id, instance)?,
                )
                .is_none()
                {
                    primitive = false;
                    break;
                }
            }
            if primitive {
                self.retain_byte_domains(id, carrier, qualification)?;
                return Ok(Vec::new());
            }
        }
        let Some(root) = crate::body::self_place() else {
            return Err(refuse_at(id, Unserved::Declaration("self place identity")));
        };
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("result in a domain predicate"),
            formal_fields: false,
            logical: None,
            subject: None,
        };
        let read = |program: &mut Self| -> Checked<Vec<Proposition>> {
            Ok(program
                .storage_predicates(id, &scope, value_type, root, path)?
                .into_iter()
                .map(|(clause, _)| clause)
                .collect())
        };
        if path.is_empty()
            && let Some(plain) = value_type.qualified(Qualification::NONE)
        {
            self.with_subject_clause_calls(id, vec![plain], read)
        } else {
            read(self)
        }
    }
}

/// The clauses the domains of a callable's formals and result add to its
/// contract, each with its text.
#[derive(Default)]
pub(in crate::read) struct SignaturePredicates {
    pub(in crate::read) requires: Vec<(Proposition, ClauseText)>,
    pub(in crate::read) ensures: Vec<(Proposition, ClauseText)>,
}

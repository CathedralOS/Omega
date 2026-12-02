//! Machine-contract and whole-module clause formation checking, including
//! projected default domains and data-domain qualification guards.

use std::cell::OnceCell;
use std::collections::BTreeSet;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, MachineId, PlaceId,
    Proposition, PropositionContext, ScalarTerm,
};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    MachineContract, StructuralAccess, StructuralTypeDeclaration, TerminalModule, ValueDeclaration,
};
use terminal_semantics::CanonicalScalarGoal;
use terminal_semantics::content_transformations::declarations as content_guarantees;
use terminal_semantics::substitution::clauses::substitute_clause;

use super::content_projections;
use super::scope::{Facts, Root, Scope};

pub(super) fn owes(
    clauses: impl IntoIterator<Item = impl std::borrow::Borrow<Proposition>>,
) -> bool {
    let mut owes = false;
    for clause in clauses {
        let clause = clause.borrow();
        clause.visit_scalar_terms(|term| {
            // A total byte observation still owes its exact carrier and path.
            // Every declaration entrance must form it, even under Falsehood.
            owes |= matches!(
                term,
                ScalarTerm::ByteSequencePredicate { .. } | ScalarTerm::StructuralRead { .. }
            ) || !matches!(CanonicalScalarGoal::for_term(term), Ok(None));
        });
        clause.visit_integer_math_terms(|term| {
            owes |= matches!(
                term,
                semantic_vocabulary::IntegerMathTerm::Quotient(..)
                    | semantic_vocabulary::IntegerMathTerm::Remainder(..)
            );
        });
    }
    owes
}

pub(super) fn roots(parameters: &[terminal_psi::StructuralParameterDeclaration]) -> Vec<Root> {
    parameters
        .iter()
        .map(|formal| Root {
            place: formal.place,
            ty: formal.structural_type,
            access: formal.access,
            result: false,
            has_entry: true,
        })
        .collect()
}

fn crash_clauses(routes: &[terminal_psi::CrashRouteBucket]) -> impl Iterator<Item = &Proposition> {
    routes
        .iter()
        .flat_map(|route| &route.alternatives)
        .filter_map(|guard| match guard {
            terminal_psi::CrashRouteGuard::Truth => None,
            terminal_psi::CrashRouteGuard::Predicate(predicate) => Some(predicate.proposition()),
        })
}

pub(crate) fn contract(
    module: &TerminalModule,
    diagnostic: MachineId,
    contract: &MachineContract,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    content_guarantees::contract(module, contract).map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    })?;
    let guards: Vec<_> = crash_clauses(&contract.crash_routes)
        .chain(
            contract
                .declared_crash_routes
                .iter()
                .flat_map(|routes| crash_clauses(routes)),
        )
        .collect();
    if !owes(
        contract
            .requires
            .iter()
            .chain(&contract.source_checked_requires)
            .chain(contract.ensures.iter().map(|clause| &clause.proposition))
            .chain(
                contract
                    .outcome_specific_ensures
                    .iter()
                    .map(|clause| &clause.proposition),
            )
            .chain(guards.iter().copied()),
    ) {
        return Ok(());
    }
    let mut scope = Scope::for_signature(
        module,
        diagnostic,
        contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .copied()
            .collect(),
        &contract.structural_parameters,
        &contract.result,
        activity,
    );
    let ensures_clauses: Vec<Proposition> = contract
        .ensures
        .iter()
        .map(|clause| clause.proposition.clone())
        .collect();
    let all_clauses: Vec<Proposition> = contract
        .requires
        .iter()
        .chain(&contract.source_checked_requires)
        .chain(&ensures_clauses)
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .chain(guards.iter().copied())
        .cloned()
        .collect();
    let ordered = OnceCell::new();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if !root.result && root.access != StructuralAccess::WriteOnlyBorrow {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &all_clauses)?;
        }
    }
    scope.clauses(&contract.requires, "callable requires")?;
    // Source-checked contracts are independently retained interfaces, not an
    // additional premise that can establish the executable input contract.
    let entry = scope.facts.clone();
    scope.clauses(&contract.source_checked_requires, "source requires")?;
    scope.facts = entry.clone();
    for guard in guards {
        scope.clauses(std::slice::from_ref(guard), "crash guard")?;
        scope.facts = entry.clone();
    }
    scope.completion = true;
    let completion_clauses: Vec<Proposition> = ensures_clauses
        .iter()
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .cloned()
        .collect();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if root.result || root.access != StructuralAccess::Owned {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &completion_clauses)?;
        }
    }
    scope.clauses(&ensures_clauses, "normal ensures")?;
    let normal = scope.facts.clone();
    for clause in &contract.outcome_specific_ensures {
        scope.clauses(std::slice::from_ref(&clause.proposition), "outcome ensures")?;
        scope.facts = normal.clone();
    }
    Ok(())
}

/// Reconstruct from each real declaration namespace, including interfaces
/// without bodies. No source witness, cached row or executable arrival stands
/// in for a declaration's complete term inventory.
pub(crate) fn module(
    module: &TerminalModule,
    predicate_sources: &[terminal_check_tables::program::PredicateSource],
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let diagnostic = module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("nonzero"));
    if module
        .scalars
        .scalar_predicate_definitions
        .windows(2)
        .any(|pair| pair[0].declaration >= pair[1].declaration)
    {
        return Err(crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            "mathematical predicate declarations are duplicated or unordered",
        ));
    }
    for definition in &module.scalars.scalar_predicate_definitions {
        let source = predicate_sources
            .binary_search_by_key(&definition.declaration, |source| source.declaration)
            .ok()
            .map(|position| &predicate_sources[position]);
        let diagnostic = source.map_or(diagnostic, |source| source.machine);
        let invalid = |detail: &str| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                detail,
            )
        };
        if module
            .identities
            .text(definition.declaration)
            .is_none_or(str::is_empty)
        {
            return Err(invalid(
                "mathematical predicate has no exact declaration identity",
            ));
        }
        if definition
            .parameters
            .iter()
            .any(|parameter| !parameter.qualifications.is_empty())
        {
            return Err(invalid(
                "qualified mathematical predicate input is not supported",
            ));
        }
        let context = PropositionContext::from_value_types(
            definition
                .parameters
                .iter()
                .map(|parameter| (parameter.id, parameter.scalar_type)),
        )
        .map_err(|error| invalid(&format!("mathematical predicate formal scope: {error:?}")))?;
        let Some(body) = definition.clause_body().map_err(invalid)? else {
            continue;
        };
        context
            .validate(body)
            .map_err(|error| invalid(&format!("mathematical predicate formal scope: {error:?}")))?;
        let mut scope = Scope {
            module,
            diagnostic,
            inputs: definition.parameters.clone(),
            result: None,
            roots: Vec::new(),
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity: &mut *activity,
        };
        // The body defines a proposition; it supplies no premise, including
        // when a conjunct states a bound another conjunct would need.
        substitute_clause(body, &mut scope).map_err(|error| {
            let owner = source.map_or_else(
                || "mathematical definition".to_owned(),
                |source| format!("named predicate `{}`", source.name),
            );
            scope
                .error(error, &owner)
                .with_source_span(source.and_then(|source| source.source_span))
        })?;
    }
    for machine in &module.machines {
        contract(module, machine.id, &machine.contract, activity)?;
    }
    for declared in &module.execution.declaration_contracts {
        contract(module, diagnostic, declared, activity)?;
    }
    for boundary in &module.interfaces.boundary_machines {
        content_guarantees::boundary(module, boundary).map_err(|detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                detail,
            )
        })?;
        let guards: Vec<_> = crash_clauses(&boundary.crash_routes).collect();
        if !owes(
            boundary
                .scalar_requires
                .iter()
                .chain(&boundary.scalar_ensures)
                .chain(guards.iter().copied()),
        ) {
            continue;
        }
        let mut scope = Scope {
            module,
            diagnostic,
            inputs: boundary.scalar_contract_parameters().ok_or_else(|| {
                crate::refusal(
                    RefusalReason::Unsupported,
                    diagnostic,
                    Construct::Machine,
                    "boundary contract formal identities overflow",
                )
            })?,
            result: boundary.scalar_contract_result(),
            roots: roots(&boundary.structural_parameters),
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity: &mut *activity,
        };
        if let Some((place, ty)) = boundary.structural_contract_result() {
            scope.roots.push(Root {
                place,
                ty,
                access: StructuralAccess::Owned,
                result: true,
                has_entry: false,
            });
        }
        scope.clauses(&boundary.scalar_requires, "boundary requires")?;
        let entry = scope.facts.clone();
        for guard in guards {
            scope.clauses(std::slice::from_ref(guard), "boundary crash guard")?;
            scope.facts = entry.clone();
        }
        scope.completion = true;
        scope.clauses(&boundary.scalar_ensures, "boundary ensures")?;
    }
    data_domains(module, diagnostic, activity)?;
    content_projections::form(module, diagnostic, activity)?;
    for domain in &module.types.scalar_qualifications.domains {
        if let Some(predicate) = &domain.predicate
            && owes([&predicate.proposition])
        {
            let mut scope = Scope {
                module,
                diagnostic,
                inputs: vec![ValueDeclaration {
                    id: predicate.subject,
                    scalar_type: domain.carrier,
                    qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                }],
                result: None,
                roots: Vec::new(),
                subject_root: None,
                subject_prefix: Vec::new(),
                completion: false,
                facts: Facts::default(),
                activity: &mut *activity,
            };
            scope.clauses(
                std::slice::from_ref(&predicate.proposition),
                "scalar domain",
            )?;
        }
    }
    Ok(())
}

/// Seed the declared default-domain invariants of a machine contract's
/// structural root (and any nested inline carriers observed in the contract or
/// its invariants) before checking `requires`/`ensures` totality.
pub(super) fn add_contract_root_defaults<'types>(
    scope: &mut Scope<'types, '_>,
    ordered: &OnceCell<Vec<&'types StructuralTypeDeclaration>>,
    root_index: usize,
    contract_clauses: &[Proposition],
) -> Checked<()> {
    let root = scope.roots[root_index];
    let types = &scope.module.types.structural_types;
    let declarations = ordered.get_or_init(|| {
        let mut rows = types.iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|row| row.id);
        rows
    });
    let start = declarations.partition_point(|row| row.id < root.ty);
    let Some(&carrier) = declarations.get(start) else {
        return Ok(());
    };
    if carrier.id != root.ty
        || declarations
            .get(start + 1)
            .is_some_and(|next| next.id == root.ty)
    {
        return Ok(());
    }
    let default_subject = PlaceId::new(1).expect("one is a place");
    let mut pending = Vec::new();
    if !carrier.requires.is_empty() {
        pending.push(DataSubject {
            carrier,
            subject: default_subject,
            prefix: Vec::new(),
            clauses: &carrier.requires,
        });
    }
    if !contract_clauses.is_empty() {
        pending.push(DataSubject {
            carrier,
            subject: root.place,
            prefix: Vec::new(),
            clauses: contract_clauses,
        });
    }
    if pending.is_empty() {
        return Ok(());
    }
    scope.subject_root = Some((default_subject, root_index));
    let seeded = (|| {
        add_projected_defaults(scope, ordered, pending, default_subject)?;
        if !carrier.requires.is_empty() {
            let root_subject = DataSubject {
                carrier,
                subject: default_subject,
                prefix: Vec::new(),
                clauses: &carrier.requires,
            };
            let clauses = carrier
                .requires
                .iter()
                .filter(|clause| root_subject.inline_clause(clause));
            scope.clauses(clauses, "data domain")?;
        }
        Ok(())
    })();
    scope.subject_root = None;
    scope.subject_prefix.clear();
    seeded
}

struct DataSubject<'types, 'clauses> {
    carrier: &'types StructuralTypeDeclaration,
    subject: PlaceId,
    prefix: Vec<Segment>,
    clauses: &'clauses [Proposition],
}

/// Read the storage coordinates already served by scalar clause binding.
fn clause_storage(term: &ScalarTerm) -> Option<(Version, PlaceId, &[Segment])> {
    match term {
        ScalarTerm::IntegerField {
            version,
            root,
            path,
            ..
        }
        | ScalarTerm::BooleanField {
            version,
            root,
            path,
        } => Some((*version, *root, path)),
        ScalarTerm::ViewExtent { root, path, .. } => Some((Version::Current, *root, path)),
        _ => None,
    }
}

impl DataSubject<'_, '_> {
    fn observed_inline_paths(&self) -> Vec<Vec<Segment>> {
        let mut paths = Vec::new();
        for clause in self
            .clauses
            .iter()
            .filter(|clause| self.prefix.is_empty() || self.inline_clause(clause))
        {
            clause.visit_scalar_terms(|term| {
                let Some((version, root, path)) = clause_storage(term) else {
                    return;
                };
                if version != Version::Current && !self.prefix.is_empty() {
                    return;
                }
                let owners = if matches!(term, ScalarTerm::ViewExtent { .. }) {
                    path
                } else {
                    path.split_last().map_or(&[][..], |(_, owners)| owners)
                };
                if root == self.subject && !owners.is_empty() {
                    paths.push(owners.to_vec());
                }
            });
        }
        paths.sort_unstable();
        paths.dedup();
        paths
    }

    fn inline_clause(&self, clause: &Proposition) -> bool {
        let mut inline = true;
        clause.visit_scalar_terms(|term| {
            // A nested descriptor's type grants no facts about its borrowed
            // contents. Form those in their own declaration scope instead of
            // importing them as inline default premises.
            if matches!(term, ScalarTerm::ByteSequencePredicate { .. }) {
                inline = false;
            }
            if let Some((version, place, path)) = clause_storage(term) {
                // A nested carrier does not establish the contents of
                // its borrowed backing or any case-local storage here.
                inline &= place == self.subject
                    && version == Version::Current
                    && !path
                        .iter()
                        .any(|step| matches!(step, Segment::Referent | Segment::Case(_)))
                    && !matches!(term, ScalarTerm::ViewExtent { .. });
            }
        });
        inline
    }
}

/// Discover only inline values observed by a clause. Their own requirements
/// are established at those projections, and may themselves observe another
/// nested value. Form deeper declarations first, before any enclosing clause
/// can contribute assumptions.
fn add_projected_defaults<'types, 'clauses>(
    scope: &mut Scope<'types, '_>,
    ordered: &OnceCell<Vec<&'types StructuralTypeDeclaration>>,
    mut pending: Vec<DataSubject<'types, 'clauses>>,
    default_subject: PlaceId,
) -> Checked<()>
where
    'types: 'clauses,
{
    let types = &scope.module.types.structural_types;
    let mut visited = BTreeSet::new();
    let mut defaults = Vec::new();
    while let Some(subject) = pending.pop() {
        // A finite inline value has no type repeated on one storage path.
        if subject.prefix.len() >= types.len() {
            return Err(scope.error(
                "contract projection has a cyclic inline carrier".into(),
                "data domain",
            ));
        }
        for path in subject.observed_inline_paths() {
            let declarations = ordered.get_or_init(|| {
                let mut rows = types.iter().collect::<Vec<_>>();
                rows.sort_unstable_by_key(|row| row.id);
                rows
            });
            let lookup = |id| {
                let start = declarations.partition_point(|row| row.id < id);
                let row = *declarations.get(start)?;
                (row.id == id && declarations.get(start + 1).is_none_or(|next| next.id != id))
                    .then_some(row)
            };
            let selected = terminal_semantics::visit_canonical_inline_carriers(
                declarations.iter().copied(),
                lookup,
                subject.carrier,
                &path,
                |depth, carrier| {
                    if carrier.requires.is_empty() {
                        return;
                    }
                    let prefix = [subject.prefix.as_slice(), &path[..depth]].concat();
                    if visited.insert(prefix.clone()) {
                        pending.push(DataSubject {
                            carrier,
                            subject: default_subject,
                            prefix,
                            clauses: &carrier.requires,
                        });
                    }
                },
            );
            if selected.is_none() {
                return Err(scope.error(
                    "contract projection has no exact inline carrier".into(),
                    "data domain",
                ));
            }
        }
        if !subject.prefix.is_empty() {
            defaults.push(subject);
        }
    }
    defaults.sort_unstable_by(|left, right| {
        right
            .prefix
            .len()
            .cmp(&left.prefix.len())
            .then_with(|| left.prefix.cmp(&right.prefix))
    });
    for mut default in defaults {
        scope.subject_prefix = std::mem::take(&mut default.prefix);
        let clauses = default
            .clauses
            .iter()
            .filter(|clause| default.inline_clause(clause));
        scope.clauses(clauses, "data domain")?;
    }
    scope.subject_prefix.clear();
    Ok(())
}

fn data_domains(
    module: &TerminalModule,
    diagnostic: MachineId,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let mut predicates = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| {
            let predicate = domain.predicate.as_ref()?;
            owes([&predicate.proposition]).then_some((domain.carrier, domain.id, Some(predicate)))
        })
        .collect::<Vec<_>>();
    predicates.sort_unstable_by_key(|&(carrier, domain, _)| (carrier, domain));
    let carrier_error = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    };
    let mut remaining = predicates.len();
    let ordered = OnceCell::new();
    let default_subject = PlaceId::new(1).expect("one is a place");
    for declared in &module.types.structural_types {
        let first = predicates.partition_point(|row| row.0 < declared.id);
        let end = predicates.partition_point(|row| row.0 <= declared.id);
        let domains = &mut predicates[first..end];
        if domains.is_empty() && !owes(&declared.requires) {
            continue;
        }
        let mut scope =
            Scope::data_subject(module, diagnostic, default_subject, declared.id, activity);
        let subjects = std::iter::once((default_subject, declared.requires.as_slice()))
            .chain(domains.iter().filter_map(|(_, _, predicate)| {
                let predicate = predicate.as_ref()?;
                Some((
                    predicate.subject,
                    std::slice::from_ref(&predicate.proposition),
                ))
            }))
            .map(|(subject, clauses)| DataSubject {
                carrier: declared,
                subject,
                prefix: Vec::new(),
                clauses,
            })
            .collect();
        add_projected_defaults(&mut scope, &ordered, subjects, default_subject)?;
        scope.clauses(&declared.requires, "data domain")?;
        let carrier_facts = std::mem::take(&mut scope.facts);
        for (_, _, predicate) in domains {
            let predicate = predicate
                .take()
                .ok_or_else(|| carrier_error("record domain has an ambiguous carrier"))?;
            // Both clauses constrain the same occupied carrier. Rebind its
            // source subject while observations keep the same scope slot.
            scope.roots[0].place = predicate.subject;
            scope.facts = carrier_facts.clone();
            scope.clauses(std::slice::from_ref(&predicate.proposition), "data domain")?;
            remaining -= 1;
        }
    }
    if remaining != 0 {
        return Err(carrier_error("record domain has no declared carrier"));
    }
    Ok(())
}

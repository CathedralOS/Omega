// Runs whole-module declaration formation (predicates, machines, boundaries,
// and domains) and seeds projected inline-carrier default invariants.

use std::sync::OnceLock;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, MachineId, PlaceId,
    Proposition, PropositionContext, ScalarTerm,
};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{StructuralAccess, StructuralTypeDeclaration, TerminalModule, ValueDeclaration};
use terminal_semantics::CanonicalScalarGoal;
use terminal_semantics::content_transformations::declarations as content_guarantees;
use terminal_semantics::substitution::clauses::substitute_clause;

use super::content_projections;
use super::repeated_contracts::{self, ContractWork};
use super::scope::{BindingError, Facts, FormationScopeScratch, Root, Scope};

fn borrows_indexed_input(clause: &Proposition) -> bool {
    let mut pending = Vec::new();
    let mut first = Some(clause);
    while let Some(clause) = first.take().or_else(|| pending.pop()) {
        match clause {
            Proposition::DeclarationIdentity(identity) => {
                if identity.values.iter().any(|value| {
                    matches!(
                        value.operand,
                        semantic_vocabulary::ClauseOperand::ProjectedInput(_)
                    )
                }) {
                    return true;
                }
            }
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                pending.extend(parts)
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                pending.extend([premise.as_ref(), conclusion.as_ref()]);
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => pending.push(inner),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }
    false
}

pub(super) fn owes(
    clauses: impl IntoIterator<Item = impl std::borrow::Borrow<Proposition>>,
) -> bool {
    for clause in clauses {
        let mut owes = false;
        let clause = clause.borrow();
        if borrows_indexed_input(clause) {
            return true;
        }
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
        if owes {
            return true;
        }
    }
    false
}

pub(super) fn roots(
    parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> impl Iterator<Item = Root> {
    parameters.iter().map(|formal| Root {
        place: formal.place,
        ty: formal.structural_type,
        access: formal.access,
        result: false,
        parameter_position: Some(formal.position),
    })
}

pub(super) fn crash_clauses(
    routes: &[terminal_psi::CrashRouteBucket],
) -> impl Iterator<Item = &Proposition> {
    routes
        .iter()
        .flat_map(|route| &route.alternatives)
        .filter_map(|guard| match guard {
            terminal_psi::CrashRouteGuard::Truth => None,
            terminal_psi::CrashRouteGuard::Predicate(predicate) => Some(predicate.proposition()),
        })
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
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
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
        if !module
            .identities
            .text(definition.declaration)
            .is_some_and(|text| !text.is_empty())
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
        // Record formals are universally bound in the retained definition.
        // Give their fields the declared carrier while checking the body;
        // the formula itself still supplies no assumptions.
        let mut body = body;
        let mut record_inputs = Vec::new();
        while let Proposition::Universal {
            carrier,
            binder,
            body: inner,
        } = body
        {
            if type_index.find(*carrier).is_none() {
                return Err(invalid("mathematical record input has no declared carrier"));
            }
            record_inputs.push(Root {
                place: *binder,
                ty: *carrier,
                access: StructuralAccess::Owned,
                result: false,
                parameter_position: None,
            });
            body = inner;
        }
        let mut scope = Scope {
            module,
            type_index: &type_index,
            diagnostic,
            inputs: &definition.parameters,
            result: None,
            roots: record_inputs,
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            connective_premises: false,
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
    let ordered = OrderedDeclarations::new(module);
    let contracts = &module.execution.declaration_contracts;
    let machine_count = module.machines.len();
    let contract_at = |slot: usize| {
        if let Some(machine) = module.machines.get(slot) {
            (machine.id, &machine.contract)
        } else {
            (diagnostic, &contracts[slot - machine_count])
        }
    };
    let contract_count = machine_count + contracts.len();
    let work = repeated_contracts::classify(module, contract_count, contract_at);
    // Owing contracts cluster, so divide them rather than all contracts.
    let visited = (0..contract_count)
        .filter(|&slot| work[slot] != ContractWork::NothingOwed)
        .collect::<Vec<_>>();
    super::check_in_order_with_scratch(
        visited.len(),
        activity,
        |position, scratch: &mut FormationScopeScratch, activity| {
            let slot = visited[position];
            let (owner, contract) = contract_at(slot);
            super::check_content_guarantees(module, owner, contract)?;
            let must_form = match work[slot] {
                ContractWork::NothingOwed => false,
                ContractWork::Prove => true,
                // The earlier equal contract commits first. With no allowance
                // spent it had this same full budget and refused nothing, so
                // proving this one would repeat that search step for step.
                ContractWork::RepeatsEarlier => activity.exhausted_steps() != 0,
            };
            if must_form {
                super::form_contract(
                    module,
                    &type_index,
                    &ordered,
                    owner,
                    contract,
                    scratch,
                    activity,
                )?;
            }
            Ok(())
        },
    )?;
    let boundaries = &module.interfaces.boundary_machines;
    let boundary_owes = |boundary: &terminal_psi::BoundaryMachineDeclaration| {
        owes(
            boundary
                .scalar_requires
                .iter()
                .chain(&boundary.scalar_ensures)
                .chain(crash_clauses(&boundary.crash_routes)),
        )
    };
    let visited = boundaries
        .iter()
        .filter(|boundary| {
            boundary_owes(boundary) || content_guarantees::boundary(module, boundary).is_err()
        })
        .collect::<Vec<_>>();
    super::check_in_order(visited.len(), activity, |position, activity| {
        let boundary = visited[position];
        content_guarantees::boundary(module, boundary).map_err(|detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                detail,
            )
        })?;
        let mut scope = Scope {
            module,
            type_index: &type_index,
            diagnostic,
            inputs: &boundary.scalar_contract_parameters().ok_or_else(|| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    diagnostic,
                    Construct::Machine,
                    "boundary contract formal identities overflow",
                )
            })?,
            result: boundary.scalar_contract_result(),
            roots: roots(&boundary.structural_parameters).collect(),
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            connective_premises: true,
            facts: Facts::default(),
            activity: &mut *activity,
        };
        if let Some((place, ty)) = boundary.structural_contract_result() {
            scope.roots.push(Root {
                place,
                ty,
                access: StructuralAccess::Owned,
                result: true,
                parameter_position: None,
            });
        }
        scope.clauses(&boundary.scalar_requires, "boundary requires")?;
        let entry = scope.facts.clone();
        for guard in crash_clauses(&boundary.crash_routes) {
            scope.clauses([guard], "boundary crash guard")?;
            scope.facts = entry.clone();
        }
        scope.completion = true;
        scope.clauses(&boundary.scalar_ensures, "boundary ensures")?;
        Ok(())
    })?;
    data_domains(module, &type_index, &ordered, diagnostic, activity)?;
    content_projections::form(module, &type_index, diagnostic, activity)?;
    for domain in &module.types.scalar_qualifications.domains {
        if let Some(predicate) = &domain.predicate
            && owes([&predicate.proposition])
        {
            let mut scope = Scope {
                module,
                type_index: &type_index,
                diagnostic,
                inputs: &[ValueDeclaration {
                    id: predicate.subject,
                    scalar_type: domain.carrier,
                    qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                    secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                }],
                result: None,
                roots: Vec::new(),
                subject_root: None,
                subject_prefix: Vec::new(),
                completion: false,
                connective_premises: true,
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

pub(super) struct OrderedDeclarations<'types> {
    types: &'types [StructuralTypeDeclaration],
    rows: OnceLock<Box<[&'types StructuralTypeDeclaration]>>,
}

impl<'types> OrderedDeclarations<'types> {
    pub(super) fn new(module: &'types TerminalModule) -> Self {
        Self {
            types: &module.types.structural_types,
            rows: OnceLock::new(),
        }
    }

    fn rows(&self) -> &[&'types StructuralTypeDeclaration] {
        self.rows.get_or_init(|| {
            let mut rows = self.types.iter().collect::<Box<[_]>>();
            if !rows.is_sorted_by_key(|row| row.id) {
                rows.sort_unstable_by_key(|row| row.id);
            }
            rows
        })
    }
}

fn lookup_unique_declaration<'types>(
    declarations: &[&'types StructuralTypeDeclaration],
    id: semantic_vocabulary::StructuralTypeId,
) -> Option<&'types StructuralTypeDeclaration> {
    let direct_slot = (id.get() as usize).wrapping_sub(1);
    let position = if declarations
        .get(direct_slot)
        .is_some_and(|row| row.id == id)
        && (direct_slot == 0 || declarations[direct_slot - 1].id < id)
    {
        direct_slot
    } else {
        declarations.partition_point(|row| row.id < id)
    };
    let row = *declarations.get(position)?;
    (row.id == id
        && !declarations
            .get(position + 1)
            .is_some_and(|next| next.id == id))
    .then_some(row)
}

/// Seed the declared default-domain invariants of a machine contract's
/// structural root (and any nested inline carriers observed in the contract or
/// its invariants) before checking `requires`/`ensures` totality.
pub(super) fn add_contract_root_defaults<'types>(
    scope: &mut Scope<'_, '_>,
    ordered: &OrderedDeclarations<'types>,
    root_index: usize,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    contract_clauses: &[&Proposition],
) -> Checked<()> {
    let root = scope.roots[root_index];
    let declarations = ordered.rows();
    let Some(carrier) = lookup_unique_declaration(declarations, root.ty) else {
        return Ok(());
    };
    let default_subject = PlaceId::new(1).expect("one is a place");
    let mut pending = Vec::new();
    if !carrier.requires.is_empty() {
        pending.push(DataSubject {
            carrier,
            subject: default_subject,
            prefix: (0, 0),
            clauses: SubjectClauses::Declared(&carrier.requires),
        });
    }
    if !contract_clauses.is_empty() {
        pending.push(DataSubject {
            carrier,
            subject: root.place,
            prefix: (0, 0),
            clauses: SubjectClauses::Contract(contract_clauses),
        });
    }
    if pending.is_empty() && qualifications.is_empty() {
        return Ok(());
    }
    scope.subject_root = Some((default_subject, root_index));
    let seeded = (|| {
        if !pending.is_empty() {
            add_projected_defaults(scope, ordered, pending, default_subject)?;
        }
        if !carrier.requires.is_empty() {
            let root_subject = DataSubject {
                carrier,
                subject: default_subject,
                prefix: (0, 0),
                clauses: SubjectClauses::Declared(&carrier.requires),
            };
            let clauses = carrier
                .requires
                .iter()
                .filter(|clause| root_subject.inline_clause(clause));
            scope.clauses(clauses, "data domain")?;
        }
        for &domain_id in qualifications {
            if let Some(domain) = scope
                .module
                .types
                .structural_domains
                .iter()
                .find(|domain| domain.id == domain_id && domain.carrier == root.ty)
                && let Some(predicate) = &domain.predicate
            {
                scope.subject_root = Some((predicate.subject, root_index));
                scope.clauses(
                    std::slice::from_ref(&predicate.proposition),
                    "structural domain",
                )?;
            }
        }
        Ok(())
    })();
    scope.subject_root = None;
    scope.subject_prefix.clear();
    seeded
}

/// A declaration owns its clauses; a contract lends them from several lists.
#[derive(Clone, Copy)]
enum SubjectClauses<'clauses> {
    Declared(&'clauses [Proposition]),
    Contract(&'clauses [&'clauses Proposition]),
}

impl<'clauses> SubjectClauses<'clauses> {
    fn iter(self) -> impl Iterator<Item = &'clauses Proposition> {
        let (declared, contract): (&[Proposition], &[&Proposition]) = match self {
            Self::Declared(clauses) => (clauses, &[]),
            Self::Contract(clauses) => (&[], clauses),
        };
        declared.iter().chain(contract.iter().copied())
    }
}

struct DataSubject<'types, 'clauses> {
    carrier: &'types StructuralTypeDeclaration,
    subject: PlaceId,
    prefix: (u32, u32),
    clauses: SubjectClauses<'clauses>,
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
            ..
        } => Some((*version, *root, path)),
        ScalarTerm::ViewExtent { root, path, .. } => Some((Version::Current, *root, path)),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

#[derive(Default)]
struct ObservedInlineSpans {
    segments: Vec<Segment>, // Flat backing buffer for all observed path slices.
    spans: Vec<(u32, u32)>, // `(start, len)` slices into `segments`.
}

impl ObservedInlineSpans {
    fn clear(&mut self) {
        self.segments.clear();
        self.spans.clear();
    }

    fn push(&mut self, owners: &[Segment]) {
        let start = u32::try_from(self.segments.len())
            .expect("ObservedInlineSpans segment offset fits in u32");
        let len =
            u32::try_from(owners.len()).expect("ObservedInlineSpans segment length fits in u32");
        self.segments.extend_from_slice(owners);
        self.spans.push((start, len));
    }

    fn sort_and_dedup(&mut self) {
        if self.spans.len() <= 1 {
            return;
        }
        let segments = &self.segments;
        let span_slice = |&(start, len): &(u32, u32)| {
            let start = start as usize;
            &segments[start..start + len as usize]
        };
        if !self
            .spans
            .is_sorted_by(|left, right| span_slice(left) <= span_slice(right))
        {
            self.spans
                .sort_unstable_by(|left, right| span_slice(left).cmp(span_slice(right)));
        }
        self.spans
            .dedup_by(|left, right| span_slice(left) == span_slice(right));
    }

    fn iter(&self) -> impl Iterator<Item = &[Segment]> {
        self.spans.iter().map(|&(start, len)| {
            let start = start as usize;
            &self.segments[start..start + len as usize]
        })
    }
}

impl DataSubject<'_, '_> {
    fn observed_inline_paths_into(&self, paths: &mut ObservedInlineSpans) {
        paths.clear();
        let has_prefix = self.prefix.1 != 0;
        for clause in self
            .clauses
            .iter()
            .filter(|clause| !has_prefix || self.inline_clause(clause))
        {
            clause.visit_scalar_terms(|term| {
                let Some((version, root, path)) = clause_storage(term) else {
                    return;
                };
                if version != Version::Current && has_prefix {
                    return;
                }
                let owners = if matches!(term, ScalarTerm::ViewExtent { .. }) {
                    path
                } else {
                    path.split_last().map_or(&[][..], |(_, owners)| owners)
                };
                if root == self.subject && !owners.is_empty() {
                    paths.push(owners);
                }
            });
        }
        paths.sort_and_dedup();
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
    scope: &mut Scope<'_, '_>,
    ordered: &OrderedDeclarations<'types>,
    mut pending: Vec<DataSubject<'types, 'clauses>>,
    default_subject: PlaceId,
) -> Checked<()>
where
    'types: 'clauses,
{
    let types = &scope.module.types.structural_types;
    let mut visited = VisitedCarrierPrefixes::default();
    let mut observed_paths = ObservedInlineSpans::default();
    let mut defaults = Vec::new();
    while let Some(subject) = pending.pop() {
        // A finite inline value has no type repeated on one storage path.
        if (subject.prefix.1 as usize) >= types.len() {
            return Err(scope.error(
                BindingError::Malformed("contract projection has a cyclic inline carrier"),
                "data domain",
            ));
        }
        subject.observed_inline_paths_into(&mut observed_paths);
        for path in observed_paths.iter() {
            let declarations = ordered.rows();
            let lookup = |id| lookup_unique_declaration(declarations, id);
            let selected = terminal_semantics::visit_canonical_inline_carriers(
                declarations.iter().copied(),
                lookup,
                subject.carrier,
                path,
                |depth, carrier| {
                    if carrier.requires.is_empty() {
                        return;
                    }
                    if let Some(prefix) = visited.insert_concat(subject.prefix, &path[..depth]) {
                        pending.push(DataSubject {
                            carrier,
                            subject: default_subject,
                            prefix,
                            clauses: SubjectClauses::Declared(&carrier.requires),
                        });
                    }
                },
            );
            if selected.is_none() {
                return Err(scope.error(
                    BindingError::Malformed("contract projection has no exact inline carrier"),
                    "data domain",
                ));
            }
        }
        if subject.prefix.1 != 0 {
            defaults.push(subject);
        }
    }
    // Form deepest inline carriers first so outer carriers can rely on their
    // already-established nested invariants, breaking ties lexicographically.
    if defaults.len() > 1 {
        defaults.sort_unstable_by(|left, right| {
            right
                .prefix
                .1
                .cmp(&left.prefix.1)
                .then_with(|| visited.slice(left.prefix).cmp(visited.slice(right.prefix)))
        });
    }
    for default in defaults {
        scope.subject_prefix.clear();
        scope
            .subject_prefix
            .extend_from_slice(visited.slice(default.prefix));
        let clauses = default
            .clauses
            .iter()
            .filter(|clause| default.inline_clause(clause));
        scope.clauses(clauses, "data domain")?;
    }
    scope.subject_prefix.clear();
    Ok(())
}

fn data_domains<'a>(
    module: &'a TerminalModule,
    type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    ordered: &OrderedDeclarations<'a>,
    diagnostic: MachineId,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let mut predicates = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| {
            let predicate = domain.predicate.as_ref()?;
            owes([&predicate.proposition]).then_some((domain.carrier, domain.id, predicate))
        })
        .collect::<Vec<_>>();
    if predicates.len() > 1
        && !predicates.is_sorted_by_key(|&(carrier, domain, _)| (carrier, domain))
    {
        predicates.sort_unstable_by_key(|&(carrier, domain, _)| (carrier, domain));
    }
    let carrier_error = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    };
    let mut remaining = predicates.len();
    let mut claimed = vec![false; predicates.len()];
    let mut carriers = Vec::new();
    let default_subject = PlaceId::new(1).expect("one is a place");
    for declared in &module.types.structural_types {
        let first = predicates.partition_point(|row| row.0 < declared.id);
        let end = predicates.partition_point(|row| row.0 <= declared.id);
        if first != end || owes(&declared.requires) {
            let duplicate = first != end && std::mem::replace(&mut claimed[first], true);
            if !duplicate {
                remaining -= end - first;
            }
            carriers.push((declared, first..end, duplicate));
        }
    }
    super::check_in_order(carriers.len(), activity, |slot, activity| {
        let (declared, range, duplicate) = &carriers[slot];
        let domains = &predicates[range.clone()];
        let mut scope = Scope::data_subject(
            module,
            type_index,
            diagnostic,
            default_subject,
            declared.id,
            activity,
        );
        // A duplicate carrier has no remaining predicate subjects. As in the
        // serial walk, form its own requires before reporting ambiguity.
        let subjects = std::iter::once((default_subject, declared.requires.as_slice()))
            .chain(
                domains
                    .iter()
                    .filter(|_| !duplicate)
                    .map(|(_, _, predicate)| {
                        (
                            predicate.subject,
                            std::slice::from_ref(&predicate.proposition),
                        )
                    }),
            )
            .map(|(subject, clauses)| DataSubject {
                carrier: declared,
                subject,
                prefix: (0, 0),
                clauses: SubjectClauses::Declared(clauses),
            })
            .collect();
        add_projected_defaults(&mut scope, ordered, subjects, default_subject)?;
        scope.clauses(&declared.requires, "data domain")?;
        let carrier_facts = std::mem::take(&mut scope.facts);
        if *duplicate {
            return Err(carrier_error("record domain has an ambiguous carrier"));
        }
        for (_, _, predicate) in domains {
            // Both clauses constrain the same occupied carrier. Rebind its
            // source subject while observations keep the same scope slot.
            scope.roots[0].place = predicate.subject;
            scope.facts = carrier_facts.clone();
            scope.clauses(std::slice::from_ref(&predicate.proposition), "data domain")?;
        }
        Ok(())
    })?;
    if remaining != 0 {
        return Err(carrier_error("record domain has no declared carrier"));
    }
    Ok(())
}

#[derive(Default)]
struct VisitedCarrierPrefixes {
    segments: Vec<Segment>, // Flat storage for interned carrier path prefixes.
    entries: arena::InlineProbeTable<(u32, u32)>, // `(start, len)` records into `segments`.
}

impl VisitedCarrierPrefixes {
    fn slice(&self, span: (u32, u32)) -> &[Segment] {
        let start = span.0 as usize;
        &self.segments[start..start + span.1 as usize]
    }

    fn prefix_hash_parts(head: &[Segment], tail: &[Segment]) -> u64 {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        (head.len() + tail.len()).hash(&mut hasher);
        for segment in head {
            segment.hash(&mut hasher);
        }
        for segment in tail {
            segment.hash(&mut hasher);
        }
        hasher.finish()
    }

    fn matches_parts(existing: &[Segment], head: &[Segment], tail: &[Segment]) -> bool {
        existing.len() == head.len() + tail.len()
            && existing[..head.len()] == *head
            && existing[head.len()..] == *tail
    }

    fn contains_parts(
        &self,
        head_start: usize,
        head_end: usize,
        tail: &[Segment],
        hash: u64,
    ) -> bool {
        let head = &self.segments[head_start..head_end];
        self.entries.contains(hash, |&(start, len)| {
            Self::matches_parts(
                &self.segments[start as usize..start as usize + len as usize],
                head,
                tail,
            )
        })
    }

    fn insert_concat(&mut self, head_span: (u32, u32), tail: &[Segment]) -> Option<(u32, u32)> {
        let head_start = head_span.0 as usize;
        let head_len = head_span.1 as usize;
        let head_end = head_start + head_len;
        let hash = Self::prefix_hash_parts(&self.segments[head_start..head_end], tail);
        if self.contains_parts(head_start, head_end, tail, hash) {
            return None;
        }
        let new_start = u32::try_from(self.segments.len())
            .expect("VisitedCarrierPrefixes segment offset fits in u32");
        let new_len = u32::try_from(head_len + tail.len())
            .expect("VisitedCarrierPrefixes segment length fits in u32");
        self.segments.reserve(head_len + tail.len());
        if head_len > 0 {
            self.segments.extend_from_within(head_start..head_end);
        }
        self.segments.extend_from_slice(tail);
        let _ = self.entries.push_unchecked(hash, (new_start, new_len));
        Some((new_start, new_len))
    }
}

#[test]
fn parallel_formation_preserves_first_contract_refusal() {
    let mut lowered = crate::test_pipeline::lower_entry_with_core(
        "machine leaf(input: u64) -> u64 { input } machine entry(input: u64) -> u64 { leaf(input) }",
    );
    let run = |workers, input: &crate::Elaboration| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut activity = crate::ProofSearchActivity::default();
                let verdict = module(&input.module, &input.predicate_sources, &mut activity);
                (verdict, activity.started(), activity.exhausted_steps())
            })
    };
    assert_eq!(run(1, &lowered), run(16, &lowered));
    assert!(run(1, &lowered).0.is_ok());
    for machine in &mut lowered.module.machines {
        machine.contract.requires.push(Proposition::Equal(
            ScalarTerm::byte_sequence_predicate(
                semantic_vocabulary::ByteSequencePredicate::ValidUtf8,
                PlaceId::new(99).unwrap(),
                Vec::new(),
            ),
            ScalarTerm::Boolean(true),
        ));
    }
    let serial = run(1, &lowered);
    assert_eq!(
        serial.0.as_ref().unwrap_err().site,
        terminal_check_tables::RefusalSite::Machine(
            lowered.module.machines[0].id,
            Construct::Machine
        )
    );
    assert_eq!(serial, run(16, &lowered));
}

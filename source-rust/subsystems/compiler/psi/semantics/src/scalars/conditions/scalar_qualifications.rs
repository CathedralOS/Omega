// Validates nominal scalar domain memberships, coercions, returns, atomic
// resident domains, and arithmetic-policy identities across a Terminal Psi
// module, shared by source lowering, the lowered checker, and artifact ingress.

use crate::domain_issuance::DeniedEstablishment;
use semantic_vocabulary::{EdgeId, MachineId, ScalarDomainId, ScalarQualificationSetId, ValueId};
use terminal_psi::{ScalarDomainDeclaration, TerminalMachine, TerminalModule, ValueDeclaration};

#[path = "scalar_qualifications/bodies.rs"]
mod bodies;
#[path = "scalar_qualifications/domains_and_storage.rs"]
mod domains_and_storage;
#[cfg(test)]
#[path = "scalar_qualifications/tests.rs"]
mod tests;
#[path = "scalar_qualifications/transfers.rs"]
mod transfers;

pub(crate) use domains_and_storage::retains_predicate;
use domains_and_storage::{
    atomic_resident_admits_zero, case_guarded, check_successor_prerequisites, checked_introduction,
    declared_place_memberships, map_structural_to_scalar_domains, primitive_result_domains,
    scalar_array_leaf_domains, storage_qualification_domains, storage_type_qualifications,
    validate_arguments, validate_atomic_resident, validate_predicate_binding,
};
pub use domains_and_storage::{
    field_qualifications, field_secrecy, primitive_qualifications, primitive_secrecy,
    scalar_array_leaf_projection,
};
#[cfg(test)]
use transfers::validate_field_types;
use transfers::validate_transfers;

#[derive(Debug)]
pub enum ScalarQualificationError {
    DeniedEstablishment(DeniedEstablishment),
    UnmetInputMembership {
        machine: MachineId,
        site: terminal_psi::CallSite,
        detail: &'static str,
    },
    NormalResultMembership {
        machine: Option<MachineId>,
        detail: &'static str,
    },
    /// A normal completion of `machine` does not establish the routed
    /// membership its contract promises.
    UnmetResultMembership {
        machine: MachineId,
        detail: &'static str,
    },
    MalformedStructuralFoundation(&'static str),
    /// A malformed declaration found in the body of `machine`.
    MalformedMachine {
        machine: MachineId,
        detail: &'static str,
    },
    MalformedProposition(semantic_vocabulary::PropositionError),
    MalformedScalarReturnFoundation {
        machine: Box<str>,
        domain: Box<str>,
        edge: EdgeId,
        source: ValueId,
        result: ValueId,
        reason: Box<str>,
    },
}

impl ScalarQualificationError {
    /// The same error, naming the machine whose body it was found in, so a
    /// refusal reports that machine rather than the first of the module.
    fn in_machine(self, machine: MachineId) -> Self {
        match self {
            Self::MalformedStructuralFoundation(detail) => {
                Self::MalformedMachine { machine, detail }
            }
            other => other,
        }
    }
}

fn malformed<T>(detail: &'static str) -> Result<T, ScalarQualificationError> {
    Err(ScalarQualificationError::MalformedStructuralFoundation(
        detail,
    ))
}

/// A compiler-owned policy's identity is independent of its carrier. The
/// domain declaration retains that carrier separately, including width binders
/// that later close without changing which arithmetic policy was selected.
pub fn arithmetic_policy_identity(
    policy: numerics::arithmetic::ArithmeticDomain,
) -> Option<&'static str> {
    match policy {
        numerics::arithmetic::ArithmeticDomain::Wrapping => Some("builtin:policy:Wrapping"),
        numerics::arithmetic::ArithmeticDomain::Saturating => Some("builtin:policy:Saturating"),
        numerics::arithmetic::ArithmeticDomain::Trapping => Some("builtin:policy:Trapping"),
        numerics::arithmetic::ArithmeticDomain::Exact => None,
    }
}

/// Exact toolchain-source identity for an applied core numeric policy domain
/// (`core/numeric/numeric_policy.omg::{Wrapping,Saturating,Trapping}`).
pub fn core_policy_domain_identity(
    carrier: semantic_vocabulary::ScalarType,
    policy: numerics::arithmetic::ArithmeticDomain,
) -> Option<String> {
    use application_identity::type_identity::encoding::{
        CoordinateTag, atom, bare, byte_atom, compound,
    };
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    use language_core::bundled_files::core_revision;
    if policy == numerics::arithmetic::ArithmeticDomain::Exact {
        return None;
    }
    let semantic_vocabulary::ScalarType::Integer(integer) = carrier else {
        return None;
    };
    let carrier_name = semantic_vocabulary::fixed_integer_type(integer)
        .ok()?
        .to_string();
    let policy_path = policy.name();
    let subject = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(
                NameForm::Nominal,
                [
                    bare(OwnerForm::Toolchain),
                    atom(Label::Path, &format!("{policy_path}::T")),
                ],
            ),
        )],
    );
    let declaration_path = compound(
        CoordinateTag::Declaration,
        [
            atom(CoordinateTag::Path, policy_path),
            compound(CoordinateTag::Owner, [subject]),
        ],
    );
    let declaration = compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, &core_revision::NUMERIC_POLICY),
            atom(Label::Path, &declaration_path),
        ],
    );
    let carrier_argument = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(NameForm::CompilerType, [atom(Label::Atom, &carrier_name)]),
        )],
    );
    Some(compound(
        TypeForm::Generic,
        [atom(Label::Name, &declaration), carrier_argument],
    ))
}

/// Match the compiler-owned or core-library arithmetic policy domain installed
/// for this integer carrier.
pub fn matches_arithmetic_policy(
    module: &TerminalModule,
    domain: &ScalarDomainDeclaration,
    carrier: semantic_vocabulary::ScalarType,
    policy: numerics::arithmetic::ArithmeticDomain,
) -> bool {
    let Some(identity) = arithmetic_policy_identity(policy) else {
        return false;
    };
    if !matches!(carrier, semantic_vocabulary::ScalarType::Integer(_))
        || domain.carrier != carrier
        || domain.predicate.is_some()
        || domain.establishment_routes.is_some()
        || domain.access_policy.is_some()
        || !domain
            .required_memberships
            .as_ref()
            .is_some_and(Vec::is_empty)
    {
        return false;
    }
    let actual_identity = module.identities.text(domain.identity);
    actual_identity == Some(identity)
        || core_policy_domain_identity(carrier, policy)
            .is_some_and(|core_id| actual_identity == Some(core_id.as_str()))
}

fn same_type(left: &ValueDeclaration, right: &ValueDeclaration) -> bool {
    left.scalar_type == right.scalar_type
        && left.qualifications == right.qualifications
        && left.secrecy == right.secrecy
}

struct ScalarValues<'a>(Vec<&'a ValueDeclaration>);

impl<'a> ScalarValues<'a> {
    fn new(machine: &'a TerminalMachine) -> Result<Self, ScalarQualificationError> {
        let mut rows: Vec<_> = values(machine).collect();
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0].id < pair[1].id) {
            if !rows.is_sorted_by_key(|value| value.id) {
                rows.sort_unstable_by_key(|value| value.id);
            }
            if rows.windows(2).any(|pair| pair[0].id == pair[1].id) {
                return malformed("scalar transfer has duplicate value declarations");
            }
        }
        Ok(Self(rows))
    }

    fn get(&self, id: ValueId) -> Result<&'a ValueDeclaration, ScalarQualificationError> {
        sorted_index_by_u64_id(&self.0, id.get(), |value| value.id.get())
            .map(|index| self.0[index])
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar transfer names an absent value",
            ))
    }
}

// Probe dense 1-based (`target - 1`) and shifted (`target - first`) offsets in
// O(1) before falling back to binary search, since published Psi catalogs
// usually assign contiguous IDs.
fn sorted_index_by_u64_id<T>(sorted: &[T], target: u64, key: impl Fn(&T) -> u64) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = target
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .checked_sub(first)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

fn contains_sorted_key<T, K: Ord>(sorted: &[T], target: &K, key: impl Fn(&T) -> K) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    let first_key = key(first);
    if *target <= first_key {
        return *target == first_key;
    }
    let last_index = sorted.len() - 1;
    let last_key = key(&sorted[last_index]);
    if *target >= last_key {
        return *target == last_key;
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index]
        .binary_search_by_key(target, key)
        .is_ok()
}

struct FieldSubject {
    subject: ValueId,
    term: semantic_vocabulary::ScalarTerm,
}

impl crate::substitution::clauses::ClauseBindings for FieldSubject {
    type Error = &'static str;
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
        if id != self.subject || scalar_type != self.term.scalar_type() {
            return Err("scalar field predicate has a foreign subject");
        }
        Ok(self.term.clone())
    }
    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::ScalarType,
    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
        Err("scalar domain predicate observes storage outside its subject")
    }
    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar domain predicate tests a structural case")
    }
}

struct MachineValidationView<'a> {
    values_by_id: Vec<&'a ValueDeclaration>, // Sorted, deduplicated scalar values for O(1)/O(log N) lookup.
    has_duplicate_value_ids: bool, // Forces linear scan in `value_with_carrier` if duplicate ValueIds exist.
    blocks_sorted: bool, // True when `machine.blocks` is already strictly sorted by `BlockId`.
    blocks_by_id: Vec<(semantic_vocabulary::BlockId, usize)>, // Fallback index when `blocks_sorted` is false.
    jump_edges: Vec<(EdgeId, usize)>, // Sorted `(edge, block_index)` pairs for `Terminator::Jump`.
    return_edges: Vec<(EdgeId, ValueId)>, // Sorted `(edge, source_value)` pairs for `Terminator::Return`.
    param_blocks: Vec<(ValueId, semantic_vocabulary::BlockId)>, // Sorted `(param_id, owning_block)` pairs for header-invariant lookup.
}

pub fn qualification_domains(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Option<&[ScalarDomainId]> {
    if set.is_empty() {
        return Some(&[]);
    }
    let sets = &module.types.scalar_qualifications.sets;
    sorted_index_by_u64_id(sets, set.get(), |row| row.id.get())
        .map(|index| sets[index].domains.as_slice())
}

pub fn scalar_domain(
    module: &TerminalModule,
    id: ScalarDomainId,
) -> Option<&ScalarDomainDeclaration> {
    let domains = &module.types.scalar_qualifications.domains;
    sorted_index_by_u64_id(domains, id.get(), |domain| domain.id.get()).map(|index| &domains[index])
}

pub fn values(machine: &TerminalMachine) -> impl Iterator<Item = &ValueDeclaration> {
    machine.scalar_values()
}

pub fn validate(module: &TerminalModule) -> Result<(), ScalarQualificationError> {
    let bodies = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    validate_for_bodies(module, &bodies)
}

/// Validates scalar qualifications reusing the caller's prebuilt `StructuralTypeIndex`.
pub fn validate_in(analyses: &crate::ModuleAnalyses<'_>) -> Result<(), ScalarQualificationError> {
    let module = analyses.module();
    let bodies = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    bodies::validate_bodies_into_indexed(module, analyses.types(), &bodies, &mut None)
}

/// Check the complete vocabulary and prove returned memberships for the exact
/// checked bodies. Abstract check-form requirements remain header assumptions.
pub(crate) fn validate_for_bodies(
    module: &TerminalModule,
    bodies: &[MachineId],
) -> Result<(), ScalarQualificationError> {
    bodies::validate_bodies_into(module, bodies, &mut None)
}

/// `validate_for_bodies`, keeping the membership facts it proved so the
/// structural judgment of the same module and bodies reads them instead of
/// replaying every body again
/// (`structural_qualifications::validate_shape_with_memberships`).
pub fn validate_for_bodies_keeping_memberships<'m>(
    module: &'m TerminalModule,
    bodies: &[MachineId],
) -> Result<crate::membership_facts::BodyMemberships<'m>, ScalarQualificationError> {
    let mut facts = None;
    bodies::validate_bodies_into(module, bodies, &mut facts)?;
    let facts = facts.ok_or(ScalarQualificationError::MalformedStructuralFoundation(
        "scalar qualification check kept no membership facts",
    ))?;
    Ok(crate::membership_facts::BodyMemberships::new(module, facts))
}

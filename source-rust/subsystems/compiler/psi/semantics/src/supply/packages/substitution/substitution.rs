// Checks that an instantiated package field, callable contract, or domain
// membership preserves the package's public signature under a parallel
// `(public, actual)` witness substitution.
//
// `Substitution::admits` and `Substitution::callable` drive a worklist
// (`check`) over `(Storage, Callable)` comparison pairs, deduplicated by
// `SeenComparisonSet` so recursive or shared subtypes are verified at most
// once. For callable contracts (`signature`), we clone the public contract,
// substitute witness-bearing parameters, results, and domain memberships, and
// compare the whole contract for equality so proof headers, checked effects,
// evidence lanes, and reference regions cannot drift. Structural storage
// comparison lives in `storage.rs`.
//
// Scope boundary: this module checks static type, contract, and membership
// equivalence under witness substitution; it does not check storage liveness
// or opening scope (`versions.rs` and `witnesses.rs`).

use super::*;

mod storage;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Comparison {
    Storage(StructuralTypeId, StructuralTypeId),
    Callable(CallableContractId, CallableContractId),
}

const SEEN_COMPARISON_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

fn hash_comparison(comparison: Comparison) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(comparison)
}

#[derive(Default)]
struct SeenComparisonSet {
    entries: Vec<Comparison>, // Linearly scanned up to `SEEN_COMPARISON_INLINE_LIMIT` before promoting.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index (`EMPTY_SLOT = u32::MAX`) once promoted.
}

impl SeenComparisonSet {
    fn insert(&mut self, comparison: Comparison) -> bool {
        if self.slots.is_none() {
            if self.entries.contains(&comparison) {
                return false;
            }
            self.entries.push(comparison);
            if self.entries.len() > SEEN_COMPARISON_INLINE_LIMIT {
                self.rebuild_slots((SEEN_COMPARISON_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = std::sync::Arc::get_mut(self.slots.as_mut().expect("promoted slots exist"))
            .expect("SeenComparisonSet slots uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_position = (hash_comparison(comparison) as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                self.entries.push(comparison);
                slots[slot_position] = entry_index as u32;
                return true;
            }
            if self.entries[slot_value as usize] == comparison {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &entry_comparison) in self.entries.iter().enumerate() {
            let mut slot_position = (hash_comparison(entry_comparison) as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

pub(super) struct Substitution<'a> {
    pub(super) type_index: &'a StructuralTypeIndex<'a>,
    pub(super) public: &'a [StructuralTypeId], // Abstract witness types declared on the package schema.
    pub(super) actual: &'a [StructuralTypeId], // Parallel concrete or opened witness types (same length as `public`).
}

impl Substitution<'_> {
    fn identities<'a>(&self, module: &'a TerminalModule) -> Option<Vec<(&'a str, &'a str)>> {
        let name = |id| module.identities.text(self.type_index.find(id)?.identity);
        self.public
            .iter()
            .zip(self.actual)
            .map(|(&from, &to)| Some((name(from)?, name(to)?)))
            .collect()
    }

    fn witness(&self, id: StructuralTypeId) -> Option<StructuralTypeId> {
        self.public
            .iter()
            .position(|formal| *formal == id)
            .map(|index| self.actual[index])
    }

    fn parameters(
        &self,
        module: &TerminalModule,
        parameters: &mut [StructuralParameterDeclaration],
        supplied: &[StructuralParameterDeclaration],
        nested: &mut Vec<Comparison>,
    ) -> bool {
        if parameters.len() != supplied.len() {
            return false;
        }
        for (parameter, actual) in parameters.iter_mut().zip(supplied) {
            if let Some(to) = self.witness(parameter.structural_type) {
                // Bare witness parameters must be borrowed; an abstract type
                // has no fixed inline size/layout for by-value ownership.
                if parameter.access == StructuralAccess::Owned {
                    return false;
                }
                parameter.structural_type = to;
            } else if self.public.iter().any(|witness| {
                fields::nominal_uses(module, self.type_index, parameter.structural_type, *witness)
            }) {
                nested.push(Comparison::Storage(
                    parameter.structural_type,
                    actual.structural_type,
                ));
                if !self.projected_qualifications(
                    module,
                    &parameter.projected_qualifications,
                    &actual.projected_qualifications,
                ) || !self.projected_qualifications(
                    module,
                    &parameter.additional_input_qualifications,
                    &actual.additional_input_qualifications,
                ) {
                    return false;
                }
                parameter
                    .projected_qualifications
                    .clone_from(&actual.projected_qualifications);
                parameter
                    .additional_input_qualifications
                    .clone_from(&actual.additional_input_qualifications);
                parameter.structural_type = actual.structural_type;
            }
        }
        true
    }

    pub(super) fn memberships(
        &self,
        module: &TerminalModule,
        public: &crate::structural_qualifications::Memberships,
        actual: &crate::structural_qualifications::Memberships,
    ) -> bool {
        self.membership_slices(
            module,
            &public.whole,
            &public.projected,
            &actual.whole,
            &actual.projected,
        )
    }

    pub(super) fn membership_slices(
        &self,
        module: &TerminalModule,
        public_whole: &[semantic_vocabulary::StructuralDomainId],
        public_projected: &[terminal_psi::StructuralPathQualification],
        actual_whole: &[semantic_vocabulary::StructuralDomainId],
        actual_projected: &[terminal_psi::StructuralPathQualification],
    ) -> bool {
        if public_whole.len() != actual_whole.len() {
            return false;
        }
        if public_whole != actual_whole {
            let mut remaining = actual_whole.to_vec();
            for &domain in public_whole {
                let Some(index) = remaining
                    .iter()
                    .position(|&other| self.domain(module, domain, other))
                else {
                    return false;
                };
                remaining.swap_remove(index);
            }
            if !remaining.is_empty() {
                return false;
            }
        }
        self.projected_qualifications(module, public_projected, actual_projected)
    }

    fn projected_qualifications(
        &self,
        module: &TerminalModule,
        public: &[terminal_psi::StructuralPathQualification],
        actual: &[terminal_psi::StructuralPathQualification],
    ) -> bool {
        if public == actual {
            return true;
        }
        if public.len() != actual.len() {
            return false;
        }
        // Domain IDs are local to an application. Resident<P,S> and
        // Resident<P,File> can sort on different sides of Granted. Every
        // obligation must still have one match on exactly its field path.
        let mut remaining: Vec<_> = actual.iter().collect();
        for required in public {
            let Some(index) = remaining.iter().position(|supplied| {
                required.path == supplied.path
                    && self.domain(module, required.domain, supplied.domain)
            }) else {
                return false;
            };
            remaining.swap_remove(index);
        }
        true
    }

    fn identity_application_matches(
        &self,
        public_name: &str,
        actual_name: &str,
        witnesses: &[(&str, &str)],
    ) -> bool {
        let substitutions: Vec<_> = witnesses.iter().map(|&(name, _)| name).collect();
        let Some(arguments) = application_identity::type_identity::package_applications::supplied(
            public_name,
            actual_name,
            &substitutions,
        ) else {
            return false;
        };
        !arguments.is_empty()
            && arguments.iter().all(|&(formal, argument)| {
                witnesses
                    .iter()
                    .enumerate()
                    .any(|(index, &(public, concrete))| {
                        formal == public
                            && (argument == concrete
                                || self.type_index.find(self.actual[index]).is_some_and(|row| {
                                    primitive_domain_argument(&row.shape, concrete, argument)
                                }))
                    })
            })
    }

    fn domain(
        &self,
        module: &TerminalModule,
        from: semantic_vocabulary::StructuralDomainId,
        to: semantic_vocabulary::StructuralDomainId,
    ) -> bool {
        if from == to {
            return true;
        }
        let (Some(public), Some(actual)) =
            (module.structural_domain(from), module.structural_domain(to))
        else {
            return false;
        };
        let (Some(public_name), Some(actual_name), Some(witnesses)) = (
            module.identities.text(public.identity),
            module.identities.text(actual.identity),
            self.identities(module),
        ) else {
            return false;
        };
        if public.identity == actual.identity && public.subject_identity == actual.subject_identity
        {
            return false;
        }
        let public_carrier_name = self
            .type_index
            .find(public.carrier)
            .and_then(|row| module.identities.text(row.identity));
        let actual_carrier_name = self
            .type_index
            .find(actual.carrier)
            .and_then(|row| module.identities.text(row.identity));
        let identity_matches = if public.identity == actual.identity {
            true
        } else if let (Some(public_family), Some(actual_family)) = (
            public_carrier_name.and_then(|carrier| {
                terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                    public_name,
                    carrier,
                )
            }),
            actual_carrier_name.and_then(|carrier| {
                terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                    actual_name,
                    carrier,
                )
            }),
        ) {
            public_family == actual_family
                || self.identity_application_matches(public_family, actual_family, &witnesses)
        } else {
            self.identity_application_matches(public_name, actual_name, &witnesses)
        };
        if !identity_matches {
            return false;
        }
        if public.carrier != actual.carrier
            && !self.check(
                module,
                vec![Comparison::Storage(public.carrier, actual.carrier)],
            )
        {
            return false;
        }
        if public.subject_identity != actual.subject_identity {
            let (Some(public_subject), Some(actual_subject)) = (
                module.identities.text(public.subject_identity),
                module.identities.text(actual.subject_identity),
            ) else {
                return false;
            };
            if !self.identity_application_matches(public_subject, actual_subject, &witnesses) {
                return false;
            }
        }
        // Preserve establishment routes, predicate, prerequisite memberships,
        // access policy and content contract.
        let mut expected = public.clone();
        expected.id = actual.id;
        expected.semantic_domain = actual.semantic_domain;
        expected.identity = actual.identity;
        expected.carrier = actual.carrier;
        expected.subject_identity = actual.subject_identity;
        expected == *actual
    }

    fn result(
        &self,
        module: &TerminalModule,
        expected: &mut terminal_psi::TerminalCallableContract,
        actual: &terminal_psi::TerminalCallableContract,
        nested: &mut Vec<Comparison>,
    ) -> bool {
        let (Some(public), Some(supplied)) = (
            expected.proof_result.structural(),
            actual.proof_result.structural(),
        ) else {
            return true;
        };
        if public.structural_type == supplied.structural_type {
            return true;
        }
        if !self.public.iter().any(|&witness| {
            fields::nominal_uses(module, self.type_index, public.structural_type, witness)
        }) || !expected.result.matches_structural_result(public)
            || !actual.result.matches_structural_result(supplied)
            || expected.proof.result != expected.proof_result
            || actual.proof.result != actual.proof_result
            || public.place != supplied.place
            || public.multiplicity != supplied.multiplicity
            || public.reference_sources != supplied.reference_sources
        {
            return false;
        }
        if !self.membership_slices(
            module,
            &public.qualifications,
            &public.projected_qualifications,
            &supplied.qualifications,
            &supplied.projected_qualifications,
        ) {
            return false;
        }
        nested.push(Comparison::Storage(
            public.structural_type,
            supplied.structural_type,
        ));
        expected.result.clone_from(&actual.result);
        expected.proof_result.clone_from(&actual.proof_result);
        expected.proof.result.clone_from(&actual.proof.result);
        true
    }

    fn signature(
        &self,
        module: &TerminalModule,
        from: CallableContractId,
        to: CallableContractId,
        nested: &mut Vec<Comparison>,
    ) -> bool {
        let catalog = &module.execution.callables;
        let (Some(public), Some(actual)) = (catalog.contract(from), catalog.contract(to)) else {
            return false;
        };
        if public.structural_parameters.len() != actual.structural_parameters.len()
            || public.proof.structural_parameters.len() != actual.proof.structural_parameters.len()
            || public.proof.ensures.len() != actual.proof.ensures.len()
        {
            return false;
        }
        let mut expected = public.clone();
        expected.id = actual.id;
        expected.identity = actual.identity;
        expected.proof.id = actual.proof.id;
        // Each contract owns its published guarantee IDs. Pair the clauses in
        // declaration order; equality below still compares their count and
        // every proposition, including the formal and result coordinates.
        for (public, opened) in expected.proof.ensures.iter_mut().zip(&actual.proof.ensures) {
            public.obligation = opened.obligation;
        }
        let mut changed_places: Vec<(
            semantic_vocabulary::PlaceId,
            StructuralTypeId,
            StructuralTypeId,
        )> = expected
            .proof
            .structural_parameters
            .iter()
            .zip(&actual.proof.structural_parameters)
            .filter(|(pub_param, act_param)| {
                pub_param.place == act_param.place
                    && pub_param.structural_type != act_param.structural_type
            })
            .map(|(pub_param, act_param)| {
                (
                    pub_param.place,
                    pub_param.structural_type,
                    act_param.structural_type,
                )
            })
            .collect();
        if let (Some(pub_res), Some(act_res)) = (
            expected.proof_result.structural(),
            actual.proof_result.structural(),
        ) && pub_res.place == act_res.place
            && pub_res.structural_type != act_res.structural_type
        {
            changed_places.push((
                pub_res.place,
                pub_res.structural_type,
                act_res.structural_type,
            ));
        }
        if !self.parameters(
            module,
            &mut expected.structural_parameters,
            &actual.structural_parameters,
            nested,
        ) || !self.parameters(
            module,
            &mut expected.proof.structural_parameters,
            &actual.proof.structural_parameters,
            nested,
        ) || !self.result(module, &mut expected, actual, nested)
        {
            return false;
        }
        if !changed_places.is_empty() {
            for clause in &mut expected.proof.requires {
                let Some(mapped) = requirements::remap_place_proposition(
                    module,
                    self.public,
                    self.actual,
                    &changed_places,
                    clause,
                ) else {
                    return false;
                };
                *clause = mapped;
            }
            for clause in &mut expected.proof.source_checked_requires {
                let Some(mapped) = requirements::remap_place_proposition(
                    module,
                    self.public,
                    self.actual,
                    &changed_places,
                    clause,
                ) else {
                    return false;
                };
                *clause = mapped;
            }
            for clause in &mut expected.proof.ensures {
                let Some(mapped) = requirements::remap_place_proposition(
                    module,
                    self.public,
                    self.actual,
                    &changed_places,
                    &clause.proposition,
                ) else {
                    return false;
                };
                clause.proposition = mapped;
            }
            for entry in &mut expected.proof.outcome_specific_ensures {
                let Some(mapped) = requirements::remap_place_proposition(
                    module,
                    self.public,
                    self.actual,
                    &changed_places,
                    &entry.proposition,
                ) else {
                    return false;
                };
                entry.proposition = mapped;
            }
        }
        // This equality includes the proof header, checked effects, evidence
        // lanes, reference regions, scalar qualifications and result.
        expected == *actual
    }

    fn field(
        public: &StructuralFieldType,
        actual: &StructuralFieldType,
        nested: &mut Vec<Comparison>,
    ) -> bool {
        let comparison = match (public, actual) {
            (StructuralFieldType::Structural(from), StructuralFieldType::Structural(to)) => {
                Comparison::Storage(*from, *to)
            }
            (
                StructuralFieldType::Scalar(ScalarType::Callable(from)),
                StructuralFieldType::Scalar(ScalarType::Callable(to)),
            ) => Comparison::Callable(*from, *to),
            _ => return public == actual,
        };
        nested.push(comparison);
        true
    }

    fn check(&self, module: &TerminalModule, mut pending: Vec<Comparison>) -> bool {
        // Shared subtypes occur in multiple fields and in both contract headers.
        // Each pair denotes the same comparison throughout this substitution.
        let mut seen = SeenComparisonSet::default();
        while let Some(pair) = pending.pop() {
            if !seen.insert(pair) {
                continue;
            }
            let matches = match pair {
                Comparison::Storage(from, to) => self.storage(module, from, to, &mut pending),
                Comparison::Callable(from, to) => self.signature(module, from, to, &mut pending),
            };
            if !matches {
                return false;
            }
        }
        true
    }

    pub(super) fn callable(
        &self,
        module: &TerminalModule,
        from: CallableContractId,
        to: CallableContractId,
    ) -> bool {
        self.check(module, vec![Comparison::Callable(from, to)])
    }

    pub(super) fn admits(
        &self,
        module: &TerminalModule,
        public: &StructuralFieldType,
        actual: &StructuralFieldType,
    ) -> bool {
        let mut pending = Vec::new();
        Self::field(public, actual, &mut pending) && self.check(module, pending)
    }
}

// Domain indices retain the compiler-owned identity of a builtin. A scalar
// storage row uses its source spelling. Authenticate both spellings against
// the actual primitive representation before identifying them.
fn primitive_domain_argument(shape: &StructuralTypeShape, storage: &str, argument: &str) -> bool {
    use application_identity::type_identity::encoding::{atom, compound};
    use application_identity::type_identity::vocabulary::{Label, NameForm, TypeForm};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IeeeFloatFormat, IntegerCarrier};

    let StructuralTypeShape::PrimitiveScalar(scalar) = shape else {
        return false;
    };
    let name = match scalar {
        ScalarType::BooleanBits(width) => format!("bool{}", width.bits()),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => "f32".to_owned(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => "f64".to_owned(),
        ScalarType::Integer(integer) if integer.carrier() == IntegerCarrier::Fixed => {
            let Some(fixed) = integer
                .bits()
                .and_then(|bits| FixedInteger::new(integer.sign(), u64::from(bits)))
            else {
                return false;
            };
            fixed.to_string()
        }
        ScalarType::Integer(integer) if integer.is_unbounded() => match integer.sign() {
            semantic_vocabulary::IntegerSign::Signed => "i".to_owned(),
            semantic_vocabulary::IntegerSign::Unsigned => "u".to_owned(),
        },
        _ => return false,
    };
    let named = |value: &str| compound(TypeForm::Named, [atom(Label::Name, value)]);
    storage == named(&name)
        && argument
            == named(&compound(
                NameForm::CompilerType,
                [atom(Label::Atom, &name)],
            ))
}

#[cfg(test)]
mod seen_comparison_set_tests {
    use super::{Comparison, SeenComparisonSet};
    use semantic_vocabulary::{CallableContractId, StructuralTypeId};

    #[test]
    fn seen_comparison_set_promotes_past_inline_threshold() {
        let mut seen = SeenComparisonSet::default();
        for step in 1..=48u64 {
            let pair = if step % 2 == 0 {
                Comparison::Storage(
                    StructuralTypeId::new(step).unwrap(),
                    StructuralTypeId::new(step + 100).unwrap(),
                )
            } else {
                Comparison::Callable(
                    CallableContractId::new(step).unwrap(),
                    CallableContractId::new(step + 200).unwrap(),
                )
            };
            assert!(seen.insert(pair));
            assert!(!seen.insert(pair));
        }
        assert!(seen.slots.is_some());
        for step in 1..=48u64 {
            let pair = if step % 2 == 0 {
                Comparison::Storage(
                    StructuralTypeId::new(step).unwrap(),
                    StructuralTypeId::new(step + 100).unwrap(),
                )
            } else {
                Comparison::Callable(
                    CallableContractId::new(step).unwrap(),
                    CallableContractId::new(step + 200).unwrap(),
                )
            };
            assert!(!seen.insert(pair));
        }
        assert!(seen.insert(Comparison::Storage(
            StructuralTypeId::new(999).unwrap(),
            StructuralTypeId::new(1000).unwrap(),
        )));
    }
}

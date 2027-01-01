// Decides once, before parallel formation starts, which contracts owe a proof
// and which repeat an earlier contract exactly.
//
// Formation reads a contract's scalar inputs, structural roots with their
// domain qualifications, result, and clauses. Everything else it reads (carrier
// `requires`, domain predicates, applications) belongs to the one immutable
// module and is selected by the identities compared here. Two contracts equal
// in all those parts therefore ask the prover identical questions.
//
// The checked machine's own identity matters in one place: a generic body's
// `ArrayExtent::Parameter` is readable only by its owner. Owners never share.

use std::hash::{BuildHasher, Hash, Hasher};

use semantic_vocabulary::{MachineId, Proposition};
use terminal_psi::{ArrayExtent, MachineContract, StructuralTypeShape, TerminalModule};

use super::checking::owes;
use super::{check_content_guarantees, contract_clauses};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum ContractWork {
    /// The content guarantees hold and no clause contains a partial
    /// computation or a checked observation.
    NothingOwed,
    /// The first contract of its shape, or one that may not share a proof.
    Prove,
    /// Equal to a `Prove` contract in an earlier slot.
    RepeatsEarlier,
}

fn completion_clauses(contract: &MachineContract) -> impl Iterator<Item = &Proposition> {
    contract
        .ensures
        .iter()
        .map(|clause| &clause.proposition)
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
}

/// Selects candidates only. `same_formation` decides equality.
fn formation_hash(contract: &MachineContract) -> u64 {
    let mut hasher = arena::BuildIndexHasher.build_hasher();
    contract.parameters.hash(&mut hasher);
    contract.erased_scalar_formals.hash(&mut hasher);
    contract.structural_parameters.hash(&mut hasher);
    contract.result.hash(&mut hasher);
    for clause in contract_clauses(contract) {
        clause.hash(&mut hasher);
    }
    hasher.finish()
}

fn same_formation(left: &MachineContract, right: &MachineContract) -> bool {
    left.parameters == right.parameters
        && left.erased_scalar_formals == right.erased_scalar_formals
        && left.structural_parameters == right.structural_parameters
        && left.result == right.result
        && left.requires == right.requires
        && left.source_checked_requires == right.source_checked_requires
        // An outcome ensure is formed apart from its siblings, so the split
        // between the two completion lists is part of the shape.
        && left.ensures.len() == right.ensures.len()
        && completion_clauses(left).eq(completion_clauses(right))
        && left.crash_routes == right.crash_routes
        && left.declared_crash_routes == right.declared_crash_routes
}

fn extent_owners(module: &TerminalModule) -> Vec<MachineId> {
    let mut owners = module
        .types
        .structural_types
        .iter()
        .filter_map(|declaration| {
            let StructuralTypeShape::FixedArray {
                length: ArrayExtent::Parameter { owner, .. },
                ..
            } = declaration.shape
            else {
                return None;
            };
            Some(owner)
        })
        .collect::<Vec<_>>();
    owners.sort_unstable();
    owners
}

/// Classify every contract in slot order. The result depends only on the
/// module, never on worker count.
pub(super) fn classify<'module>(
    module: &TerminalModule,
    count: usize,
    contract_at: impl Fn(usize) -> (MachineId, &'module MachineContract) + Sync,
) -> Vec<ContractWork> {
    use worker_budget::prelude::*;
    let owed = (0..count)
        .into_par_iter()
        .with_min_len(super::FORMATION_CHUNK)
        .map(|slot| {
            let (owner, contract) = contract_at(slot);
            let hash = owes(contract_clauses(contract)).then(|| formation_hash(contract));
            // A broken guarantee is reported when its slot is visited, so an
            // earlier contract's refusal still comes first.
            let visit =
                hash.is_some() || check_content_guarantees(module, owner, contract).is_err();
            (visit, hash)
        })
        .collect::<Vec<(bool, Option<u64>)>>();
    let owners = extent_owners(module);
    let mut work = vec![ContractWork::NothingOwed; count];
    let mut candidates = Vec::new();
    for (slot, (visit, hash)) in owed.into_iter().enumerate() {
        if visit {
            work[slot] = ContractWork::Prove;
        }
        if let Some(hash) = hash
            && owners.binary_search(&contract_at(slot).0).is_err()
        {
            candidates.push((hash, slot));
        }
    }
    // Ties sort by slot, so the first member of a shape is its lowest slot.
    candidates.sort_unstable();
    for bucket in candidates.chunk_by(|left, right| left.0 == right.0) {
        for (position, &(_, slot)) in bucket.iter().enumerate() {
            let repeats = bucket[..position].iter().any(|&(_, earlier)| {
                work[earlier] == ContractWork::Prove
                    && same_formation(contract_at(earlier).1, contract_at(slot).1)
            });
            if repeats {
                work[slot] = ContractWork::RepeatsEarlier;
            }
        }
    }
    work
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ProofSearchActivity;
    use semantic_vocabulary::{
        IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarReadProjection,
        ScalarTerm, ScalarType, StructuralTypeId, ValueId,
    };
    use terminal_check_tables::{Checked, Construct, RefusalReason, RefusalSite};
    use terminal_psi::StructuralAccess;

    fn quotient(divisor: u128) -> Proposition {
        let number = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        Proposition::IntegerMathLessOrEqual(
            number(0),
            IntegerMathTerm::Quotient(Box::new(number(12)), Box::new(number(divisor))),
        )
    }

    /// Two machines whose contracts are byte-for-byte the same.
    fn twin_contracts(contract: impl FnOnce(&mut MachineContract)) -> TerminalModule {
        let mut module = crate::test_pipeline::lower_entry_with_core(
            "machine leaf(input: u64) -> u64 { input } \
             machine entry(input: u64) -> u64 { leaf(input) }",
        )
        .module;
        module.execution.declaration_contracts.clear();
        assert!(module.machines.len() >= 2);
        module.machines.truncate(2);
        contract(&mut module.machines[0].contract);
        module.machines[1].contract = module.machines[0].contract.clone();
        module
    }

    fn classified(module: &TerminalModule) -> Vec<ContractWork> {
        classify(module, module.machines.len(), |slot| {
            (module.machines[slot].id, &module.machines[slot].contract)
        })
    }

    fn form(module: &TerminalModule, workers: usize) -> (Checked<()>, usize, usize) {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut activity = ProofSearchActivity::default();
                let verdict = super::super::checking::module(module, &[], &mut activity);
                (verdict, activity.started(), activity.exhausted_steps())
            })
    }

    #[test]
    fn an_exact_repeat_is_proved_once_and_a_changed_clause_is_proved_again() {
        let module = twin_contracts(|contract| contract.requires = vec![quotient(3)]);
        assert_eq!(
            classified(&module),
            [ContractWork::Prove, ContractWork::RepeatsEarlier]
        );
        let twins = form(&module, 1);
        assert_eq!(twins, form(&module, 16));
        twins.0.as_ref().unwrap();

        let mut single = module.clone();
        single.machines[1].contract.requires.clear();
        assert_eq!(
            classified(&single),
            [ContractWork::Prove, ContractWork::NothingOwed]
        );
        assert_eq!(form(&single, 1).1, twins.1, "a repeat starts no search");

        // Every difference below must keep the second contract out of the
        // first one's proof. The zero divisor must be refused on its own machine.
        let mut refused = module.clone();
        refused.machines[1].contract.requires = vec![quotient(0)];
        assert_eq!(classified(&refused), [ContractWork::Prove; 2]);
        let serial = form(&refused, 1);
        assert_eq!(serial, form(&refused, 16));
        assert_eq!(
            serial.0.unwrap_err().site,
            RefusalSite::Machine(refused.machines[1].id, Construct::Machine)
        );

        let mut moved = module.clone();
        let contract = &mut moved.machines[1].contract;
        contract.source_checked_requires = std::mem::take(&mut contract.requires);
        assert_eq!(classified(&moved), [ContractWork::Prove; 2]);

        let mut retyped = module;
        retyped.machines[1].contract.parameters[0].scalar_type =
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        assert_eq!(classified(&retyped), [ContractWork::Prove; 2]);
    }

    #[test]
    fn a_broken_content_guarantee_is_refused_in_slot_order_without_owing_a_proof() {
        use semantic_vocabulary::{
            ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentDomainId,
            ContentPlaceVersion, ContentProjectionIdentity, ContentStructuralPlace, ContentTerm,
        };
        // The law observes a structural result these machines do not declare.
        let undeclared = ContentTerm::Projection {
            projection: ContentProjectionIdentity {
                domain: ContentDomainId::new(1).unwrap(),
                projection_report_fingerprint: 2,
            },
            subject: ContentStructuralPlace {
                version: ContentPlaceVersion::Current,
                root: PlaceId::new(77).unwrap(),
                segments: Vec::new(),
            },
        };
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::IntervalSet,
            parameter: "Address".into(),
        };
        let law = terminal_psi::ContractClause {
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            proposition: Proposition::ContentConservation(ContentConservation::new(
                algebra,
                undeclared.clone(),
                undeclared,
            )),
        };
        let mut module = twin_contracts(|contract| {
            contract.requires.clear();
            contract.ensures = vec![law];
        });
        assert!(!owes(contract_clauses(&module.machines[0].contract)));
        let refused_site = |module: &TerminalModule| {
            let serial = form(module, 1);
            assert_eq!(serial, form(module, 16));
            serial.0.unwrap_err().site
        };
        let site = |slot: usize| RefusalSite::Machine(module.machines[slot].id, Construct::Machine);
        let sites = [site(0), site(1)];
        assert_eq!(refused_site(&module), sites[0]);

        // An earlier unproved clause is reported before the later guarantee.
        let contract = &mut module.machines[0].contract;
        contract.ensures.clear();
        contract.requires = vec![quotient(0)];
        assert_eq!(refused_site(&module), sites[0]);
        module.machines[0].contract.requires = vec![quotient(3)];
        assert_eq!(refused_site(&module), sites[1]);
    }

    #[test]
    fn an_extent_owner_never_lends_its_proof_to_another_machine() {
        // `row[0]` lies inside the owner's extent because the owner requires
        // `input >= 1`. The same contract on another machine has no right to
        // read that extent, whatever its clauses say.
        let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let number = |value| ScalarTerm::Integer {
            scalar_type: count,
            value: IntegerValue::Unsigned(value),
        };
        let place = PlaceId::new(1).unwrap();
        let array = StructuralTypeId::new(9_001).unwrap();
        let element = StructuralTypeId::new(9_002).unwrap();
        let mut extent = None;
        let mut module = twin_contracts(|contract| {
            let input = contract.parameters[0].id;
            extent = Some(input);
            contract
                .structural_parameters
                .push(terminal_psi::StructuralParameterDeclaration {
                    place,
                    position: 1,
                    structural_type: array,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            let read = ScalarTerm::StructuralRead {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root: place,
                path: vec![ScalarReadProjection::Index(Box::new(number(0)))],
                scalar_type: ScalarType::Integer(count),
            };
            contract.requires = vec![
                Proposition::LessOrEqual(
                    number(1),
                    ScalarTerm::value(input, ScalarType::Integer(count)),
                ),
                Proposition::LessOrEqual(number(0), read),
            ];
        });
        let owner = module.machines[0].id;
        let value: ValueId = extent.unwrap();
        let declare = |id, shape| terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity: Default::default(),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        module.types.structural_types.push(declare(
            array,
            StructuralTypeShape::FixedArray {
                element,
                length: ArrayExtent::Parameter { owner, value },
            },
        ));
        module.types.structural_types.push(declare(
            element,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(count)),
        ));
        assert_eq!(classified(&module), [ContractWork::Prove; 2]);

        let mut alone = module.clone();
        alone.machines[1].contract.requires.clear();
        form(&alone, 1).0.expect("the owner reads its own extent");

        let serial = form(&module, 1);
        assert_eq!(serial, form(&module, 16));
        let refusal = serial.0.unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.site,
            RefusalSite::Machine(module.machines[1].id, Construct::Machine)
        );
        assert!(
            refusal
                .detail
                .contains("belongs to a different declaration"),
            "{refusal:?}"
        );
    }
}

// Declaration formation checking ensures every partial computation, indexed
// read, byte predicate, and unfolded call inside a contract or domain clause
// is justified by the premises that precede it — a condition cannot justify
// arithmetic needed to state that condition.
//
// We run formation before a declaration's clauses enter proof knowledge. For
// a machine contract (`contract_indexed`), we first seed default-domain
// invariants for readable structural parameters, check `requires` in order,
// then check `source_checked_requires` and each crash guard against cloned
// entry snapshots so independent interfaces and guards cannot leak assumptions
// into one another. Flipping `scope.completion = true` unlocks the result and
// completion-phase storage versions before we check `ensures` and each
// outcome-specific ensure clause.
//
// Submodules split the work: `scope` owns symbolic observation tables and
// proof caching, `clauses` implements `ClauseBindings` over `Scope`, `checking`
// walks whole-module declarations and inline carrier defaults,
// `content_projections` checks content-projection predicates,
// `clause_applications` checks unfolded clause calls with prefix checkpointing,
// and `contract_checking` packages formed module artifacts for Stage 06.

// Scope boundary: formation judges purely symbolic local logical observations
// with no runtime representation or transferable receipt. Every partial
// computation goes through the ordinary scalar goal and proof kernel; actual
// storage availability, loans, and call-site argument substitution are checked
// later during discharge.

mod checking;
mod clause_applications;
mod clauses;
mod content_projections;
mod contract_checking;
mod scope;

use semantic_vocabulary::{ContentPlaceVersion as Version, MachineId, PlaceId, Proposition};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{MachineContract, StructuralAccess, TerminalModule};
use terminal_semantics::content_transformations::declarations as content_guarantees;
use terminal_semantics::substitution::clauses::ClauseBindings;

use scope::{BindingError, Facts, Scope};

use checking::{add_contract_root_defaults, crash_clauses, owes};
pub use contract_checking::ContractCheckingScope;
pub(crate) use contract_checking::FormedModule;
#[cfg(any(test, feature = "test-support"))]
pub use contract_checking::prepare_contract_checking;
pub(crate) use contract_checking::{CarriedPreparedAnalyses, prepare_contract_checking_collecting};

pub(crate) fn contract(
    module: &TerminalModule,
    diagnostic: MachineId,
    contract: &MachineContract,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    contract_indexed(
        module,
        &type_index,
        &checking::OrderedDeclarations::new(module),
        diagnostic,
        contract,
        activity,
    )
}

fn contract_indexed<'a>(
    module: &'a TerminalModule,
    type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    ordered: &checking::OrderedDeclarations<'_>,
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
            .chain(crash_clauses(&contract.crash_routes))
            .chain(
                contract
                    .declared_crash_routes
                    .iter()
                    .flat_map(|routes| crash_clauses(routes)),
            ),
    ) {
        return Ok(());
    }
    let guards: Vec<_> = crash_clauses(&contract.crash_routes)
        .chain(
            contract
                .declared_crash_routes
                .iter()
                .flat_map(|routes| crash_clauses(routes)),
        )
        .collect();
    // Use the declared slice directly unless erased formals extend the input domain.
    let combined;
    let inputs = if contract.erased_scalar_formals.is_empty() {
        contract.parameters.as_slice()
    } else {
        combined = contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .copied()
            .collect::<Vec<_>>();
        &combined
    };
    let mut scope = Scope::for_signature(
        module,
        type_index,
        diagnostic,
        inputs,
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
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if !root.result && root.access != StructuralAccess::WriteOnlyBorrow {
            let qualifications = contract
                .structural_parameters
                .get(root_index)
                .map(|parameter| parameter.qualifications.as_slice())
                .unwrap_or(&[]);
            add_contract_root_defaults(
                &mut scope,
                ordered,
                root_index,
                qualifications,
                &all_clauses,
            )?;
        }
    }
    scope.clauses(&contract.requires, "callable requires")?;
    // Source-checked contracts are independently retained interfaces, not an
    // additional premise that can establish the executable input contract.
    if !contract.source_checked_requires.is_empty() || !guards.is_empty() {
        let mut entry = Some(scope.facts.clone());
        if !contract.source_checked_requires.is_empty() {
            scope.clauses(&contract.source_checked_requires, "source requires")?;
            scope.facts = if guards.is_empty() {
                entry.take().expect("entry snapshot was populated")
            } else {
                entry
                    .as_ref()
                    .expect("entry snapshot was populated")
                    .clone()
            };
        }
        if let Some((&last, rest)) = guards.split_last() {
            let saved = entry.expect("entry snapshot remains for crash guards");
            for &guard in rest {
                scope.clauses(std::slice::from_ref(guard), "crash guard")?;
                scope.facts = saved.clone();
            }
            scope.clauses(std::slice::from_ref(last), "crash guard")?;
            scope.facts = saved;
        }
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
            let qualifications = if root.result {
                contract
                    .result
                    .structural()
                    .map(|result| result.qualifications.as_slice())
                    .unwrap_or(&[])
            } else {
                contract
                    .structural_parameters
                    .get(root_index)
                    .map(|parameter| parameter.qualifications.as_slice())
                    .unwrap_or(&[])
            };
            add_contract_root_defaults(
                &mut scope,
                ordered,
                root_index,
                qualifications,
                &completion_clauses,
            )?;
        }
    }
    scope.clauses(&ensures_clauses, "normal ensures")?;
    if let Some((last, rest)) = contract.outcome_specific_ensures.split_last() {
        if rest.is_empty() {
            scope.clauses(std::slice::from_ref(&last.proposition), "outcome ensures")?;
        } else {
            let normal = scope.facts.clone();
            for clause in rest {
                scope.clauses(std::slice::from_ref(&clause.proposition), "outcome ensures")?;
                scope.facts = normal.clone();
            }
            scope.clauses(std::slice::from_ref(&last.proposition), "outcome ensures")?;
        }
    }
    Ok(())
}

/// Commit chunks in source order. If a preceding proof spent search allowance,
/// later speculative results no longer have the serial starting budget.
pub(crate) fn check_in_order<T: Send>(
    count: usize,
    activity: &mut crate::ProofSearchActivity,
    check: impl Fn(usize, &mut crate::ProofSearchActivity) -> Checked<T> + Sync,
) -> Checked<Vec<T>> {
    use worker_budget::prelude::*;
    let workers = worker_budget::current_workers();
    if workers <= 1 || count < 2 {
        return (0..count).map(|slot| check(slot, activity)).collect();
    }
    let width = count.div_ceil(workers);
    let initial = activity.exhausted_steps();
    let chunks = (0..count)
        .step_by(width)
        .map(|start| (start, activity.continuation()))
        .collect::<Vec<_>>();
    let results = chunks
        .into_par_iter()
        .map(|(start, mut local)| {
            let result = (start..(start + width).min(count))
                .map(|slot| check(slot, &mut local))
                .collect::<Checked<Vec<_>>>();
            (start, local, result)
        })
        .collect::<Vec<_>>();
    let mut output = Vec::with_capacity(count);
    for (start, mut local, result) in results {
        if activity.exhausted_steps() != initial {
            for slot in start..count {
                output.push(check(slot, activity)?);
            }
            break;
        }
        local.set_exhausted_steps(local.exhausted_steps().saturating_sub(initial));
        activity.merge(local);
        output.extend(result?);
    }
    Ok(output)
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use semantic_vocabulary::{ScalarType, ValueId};
    use terminal_psi::{StructuralAccess, TerminalMachineResult, TerminalModule};

    #[test]
    fn formation_scope_distinguishes_malformed_violation_and_unsupported() {
        let machine_1 = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(machine_1);
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let mut activity = crate::ProofSearchActivity::default();
        let scope = Scope::for_signature(
            &module,
            &type_index,
            machine_1,
            &[],
            &[],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        assert_eq!(
            scope
                .error(BindingError::Malformed("bad table"), "owner")
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            scope
                .error(BindingError::Violation("write-only alignment"), "owner")
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            scope
                .error(BindingError::Unsupported("depth limit"), "owner")
                .reason,
            RefusalReason::Unsupported
        );
    }

    #[test]
    fn write_only_location_alignment_refuses_as_violation_and_missing_value_as_foreign_identity() {
        let elaboration = crate::test_pipeline::lower_entry_with_core(
            "data Word [copy] { value: u64; } machine entry(w: @Word) -> u64 { w.value }",
        );
        let module = &elaboration.module;
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let m1 = module.machines[0].id;
        let ty_id = module.machines[0].structural_parameters[0].structural_type;
        let mut activity = crate::ProofSearchActivity::default();
        let mut scope = Scope::for_signature(
            module,
            &type_index,
            m1,
            &[],
            &[terminal_psi::StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: ty_id,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::WriteOnlyBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        let u64_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let align_err = scope
            .structural_read(
                Version::Current,
                PlaceId::new(1).unwrap(),
                &[semantic_vocabulary::ScalarReadProjection::Alignment],
                u64_ty,
            )
            .expect_err("write-only root alignment must be refused");
        assert_eq!(
            scope.error(align_err, "callable requires").reason,
            RefusalReason::Violation
        );

        let missing_val = scope
            .value(
                ValueId::new(9).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )
            .expect_err("undeclared input value must be refused");
        assert_eq!(
            scope.error(missing_val, "callable requires").reason,
            RefusalReason::ForeignIdentity
        );
    }

    #[test]
    fn proved_goal_under_multi_push_disjunction_is_discarded_after_pop() {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm};
        use terminal_psi::ValueDeclaration;

        let machine_1 = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(machine_1);
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let var =
            |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u64_ty));
        let lit = |value: u128| ScalarTerm::Integer {
            scalar_type: u64_ty,
            value: IntegerValue::Unsigned(value),
        };
        let decl = |id: u64| ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Integer(u64_ty),
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        };
        let a = var(1);
        let b = var(2);
        let c = var(3);
        let div_c_b = ScalarTerm::ExactIntegerDivide {
            scalar_type: u64_ty,
            left: Box::new(c),
            right: Box::new(b.clone()),
        };
        let div_eq_one = Proposition::Equal(div_c_b, lit(1));
        // 3-way disjunction: `a == 0 || b == 0 || (c / b) == 1`.
        // Forming the third arm pushes two temporary premises (`a != 0` and
        // `b != 0`) and pops both in a single `pop_implication_premise(2)`.
        let guarded_disjunction = Proposition::Disjunction(vec![
            Proposition::Equal(a, lit(0)),
            Proposition::Equal(b.clone(), lit(0)),
            div_eq_one.clone(),
        ]);

        // Negative twin: after the disjunction pops its temporary premises, a
        // subsequent unguarded `c / b == 1` must not reuse the cached `b != 0`.
        let mut activity = crate::ProofSearchActivity::default();
        let inputs = [decl(1), decl(2), decl(3)];
        let mut negative = Scope::for_signature(
            &module,
            &type_index,
            machine_1,
            &inputs,
            &[],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        assert!(
            negative
                .clauses(
                    &[guarded_disjunction.clone(), div_eq_one.clone()],
                    "requires"
                )
                .is_err(),
            "goal proved under a popped disjunction premise must not leak"
        );

        // Positive twin: supplying `b >= 1` outside the disjunction makes both
        // occurrences form cleanly.
        let b_ge_1 = Proposition::LessOrEqual(lit(1), b);
        let mut positive = Scope::for_signature(
            &module,
            &type_index,
            machine_1,
            &inputs,
            &[],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        positive
            .clauses(&[b_ge_1, guarded_disjunction, div_eq_one], "requires")
            .expect("outer bound must allow both guarded and unguarded divisions");
    }
}

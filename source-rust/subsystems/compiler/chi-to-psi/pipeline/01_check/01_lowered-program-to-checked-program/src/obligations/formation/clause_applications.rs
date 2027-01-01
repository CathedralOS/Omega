// Verifies preconditions of source machine calls unfolded inside contract
// clauses before their return values can supply assumptions.

use super::{Facts, Scope};
use crate::ProofSearchActivity;
use semantic_vocabulary::Proposition;
use terminal_check_tables::{Checked, program::ClauseApplications};
use terminal_psi::TerminalModule;
use terminal_semantics::substitution::clauses::substitute_clause;

pub(super) fn check(
    module: &TerminalModule,
    declarations: &[ClauseApplications],
    activity: &mut ProofSearchActivity,
) -> Checked<()> {
    if declarations
        .iter()
        .all(|declaration| declaration.calls.is_empty())
    {
        return Ok(());
    }
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    for declaration in declarations {
        if declaration.calls.is_empty() {
            continue;
        }
        let mut scope = Scope::for_signature(
            module,
            &type_index,
            declaration.diagnostic,
            &declaration.inputs,
            &declaration.places,
            &declaration.result,
            activity,
        );
        // Unfolded calls in one declaration share a growing stack of enclosing
        // premises (and identical premises across consecutive requires clauses).
        // Checkpoint each completely formed prefix so later calls form only
        // their newly appended premises instead of re-proving the whole prefix.
        let mut checkpoints: Vec<(bool, &[Proposition], Facts)> = Vec::new();
        let last_call = declaration.calls.len() - 1;
        for (call_index, call) in declaration.calls.iter().enumerate() {
            while let Some(&(at_completion, prefix, _)) = checkpoints.last() {
                if at_completion == call.at_completion && call.premises.starts_with(prefix) {
                    break;
                }
                checkpoints.pop();
            }
            scope.completion = call.at_completion;
            let remainder = if let Some(&(_, prefix, ref facts)) = checkpoints.last() {
                scope.facts = facts.clone();
                &call.premises[prefix.len()..]
            } else {
                scope.facts = Facts::default();
                &call.premises[..]
            };
            let complete = scope.clauses_complete(remainder, "clause call premises")?;
            if call_index < last_call
                && complete
                && (!remainder.is_empty() || checkpoints.is_empty())
            {
                checkpoints.push((call.at_completion, &call.premises[..], scope.facts.clone()));
            }
            let form = |scope: &mut Scope<'_, '_>| {
                let requirement = substitute_clause(&call.requirement, scope)?;
                scope.prove_requirement(
                    &requirement,
                    "called machine in a clause has an unproved precondition",
                )
            };
            form(&mut scope).map_err(|error| {
                scope
                    .error(error, "clause application")
                    .with_source_span(call.source)
            })?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, MachineId, ScalarQualificationSetId, ScalarTerm,
        ScalarType, ValueId,
    };
    use terminal_check_tables::program::ClauseCall;
    use terminal_psi::{TerminalMachineResult, ValueDeclaration};

    fn u64_type() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64")
    }

    fn u64_var(id: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u64_type()))
    }

    fn u64_lit(value: u128) -> ScalarTerm {
        ScalarTerm::Integer {
            scalar_type: u64_type(),
            value: IntegerValue::Unsigned(value),
        }
    }

    fn u64_decl(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Integer(u64_type()),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        }
    }

    fn ge(left: ScalarTerm, right: ScalarTerm) -> Proposition {
        Proposition::LessOrEqual(right, left)
    }

    fn sub(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
        ScalarTerm::ExactIntegerSubtract {
            scalar_type: u64_type(),
            left: Box::new(left),
            right: Box::new(right),
        }
    }

    #[test]
    fn shared_prefix_checkpoint_reuses_prefix_and_rejects_popped_sibling_premise() {
        let machine_1 = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(machine_1);
        let a = u64_var(1);
        let b = u64_var(2);
        let a_ge_2 = ge(a.clone(), u64_lit(2));
        let b_ge_1 = ge(b.clone(), u64_lit(1));
        let a_minus_1_ge_1 = ge(sub(a.clone(), u64_lit(1)), u64_lit(1));

        // Positive: growing prefix [a >= 2] -> [a >= 2, a - 1 >= 1] -> [a >= 2, a - 1 >= 1, b >= 1]
        let positive = ClauseApplications {
            diagnostic: machine_1,
            inputs: vec![u64_decl(1), u64_decl(2)],
            places: Vec::new(),
            result: TerminalMachineResult::Unit,
            calls: vec![
                ClauseCall {
                    premises: vec![a_ge_2.clone()],
                    requirement: a_minus_1_ge_1.clone(),
                    at_completion: false,
                    source: None,
                },
                ClauseCall {
                    premises: vec![a_ge_2.clone(), a_minus_1_ge_1.clone()],
                    requirement: ge(sub(sub(a.clone(), u64_lit(1)), u64_lit(1)), u64_lit(0)),
                    at_completion: false,
                    source: None,
                },
                ClauseCall {
                    premises: vec![a_ge_2.clone(), a_minus_1_ge_1.clone(), b_ge_1.clone()],
                    requirement: ge(sub(b.clone(), u64_lit(1)), u64_lit(0)),
                    at_completion: false,
                    source: None,
                },
            ],
        };
        let mut activity = ProofSearchActivity::default();
        check(&module, &[positive], &mut activity).expect("growing prefix calls must verify");

        // Negative twin: sibling call drops `b >= 1` from its premises and must not reuse it.
        let sibling_missing_premise = ClauseApplications {
            diagnostic: machine_1,
            inputs: vec![u64_decl(1), u64_decl(2)],
            places: Vec::new(),
            result: TerminalMachineResult::Unit,
            calls: vec![
                ClauseCall {
                    premises: vec![a_ge_2.clone(), b_ge_1.clone()],
                    requirement: b_ge_1.clone(),
                    at_completion: false,
                    source: None,
                },
                ClauseCall {
                    premises: vec![a_ge_2.clone()],
                    requirement: b_ge_1.clone(),
                    at_completion: false,
                    source: None,
                },
            ],
        };
        assert!(
            check(&module, &[sibling_missing_premise], &mut activity).is_err(),
            "popped sibling premise must not leak into a later call"
        );
    }

    #[test]
    fn shared_prefix_checkpoint_respects_completion_phase() {
        let machine_1 = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(machine_1);
        let result = u64_var(2);
        let result_ge_1 = ge(result.clone(), u64_lit(1));

        let mismatched_phase = ClauseApplications {
            diagnostic: machine_1,
            inputs: vec![u64_decl(1)],
            places: Vec::new(),
            result: TerminalMachineResult::Scalar(u64_decl(2)),
            calls: vec![
                ClauseCall {
                    premises: vec![result_ge_1.clone()],
                    requirement: result_ge_1.clone(),
                    at_completion: true,
                    source: None,
                },
                ClauseCall {
                    premises: vec![result_ge_1.clone()],
                    requirement: result_ge_1,
                    at_completion: false,
                    source: None,
                },
            ],
        };
        let mut activity = ProofSearchActivity::default();
        assert!(
            check(&module, &[mismatched_phase], &mut activity).is_err(),
            "completion-phase checkpoint must not be reused at entry"
        );
    }
}

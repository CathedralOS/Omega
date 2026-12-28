// Unit tests for `known` equality transport, conjunction postorder flattening,
// acyclic definitions, shared proof cells, and branch-isolated normalization.

use super::*;
use proof_admission::ProofRule;
use semantic_vocabulary::{IntegerMathTerm, PropositionContext, ScalarTerm};
use terminal_check_tables::values::ValueOrigin;
use terminal_psi::PrimitiveJudgment;

fn node(conclusion: Proposition, rule: ProofRule) -> ProofNode {
    ProofNode { conclusion, rule }
}

fn eliminate(conclusion: Proposition, parent: ProofNode, conjunct: usize) -> ProofNode {
    node(
        conclusion,
        ProofRule::ConjunctionElimination {
            conjunction: parent.into(),
            conjunct,
        },
    )
}

fn check_all(
    known: &Known,
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
) {
    for fact in &known.facts {
        assert!(!matches!(fact.origin, Origin::PendingConjunct));
        proof_admission::accept_proof_evidence(
            context,
            fact.proposition(),
            assumptions,
            axioms,
            &fact.proof(&known.facts),
        )
        .unwrap();
    }
}

#[test]
fn nested_conjunctions_keep_postorder_and_exact_positional_evidence() {
    let first = Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(true));
    let second = Proposition::Equal(ScalarTerm::Boolean(false), ScalarTerm::Boolean(false));
    let nested = Proposition::Conjunction(vec![second.clone(), first.clone()]);
    let last = Proposition::Truth;
    let root = Proposition::Conjunction(vec![first.clone(), nested.clone(), last.clone()]);
    let context = PropositionContext::default();
    let known = Known::new(
        &context,
        std::slice::from_ref(&root),
        std::slice::from_ref(&root),
        &IdTable::default(),
    );
    assert_eq!(
        known
            .facts
            .iter()
            .take(6)
            .map(|fact| fact.proposition().clone())
            .collect::<Vec<_>>(),
        [
            first.clone(),
            second,
            first.clone(),
            nested.clone(),
            last,
            root.clone()
        ]
    );
    assert_eq!(
        known
            .facts
            .iter()
            .map(|fact| fact.axiom)
            .collect::<Vec<_>>(),
        [
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            Some(0)
        ]
    );
    let expected = eliminate(
        first.clone(),
        eliminate(
            nested,
            node(root.clone(), ProofRule::Assumption { index: 0 }),
            1,
        ),
        1,
    );
    assert_eq!(known.facts[2].proof(&known.facts), expected);
    check_all(
        &known,
        &context,
        std::slice::from_ref(&root),
        std::slice::from_ref(&root),
    );
    let mut wrong = expected;
    let ProofRule::ConjunctionElimination { conjunct, .. } = &mut wrong.rule else {
        unreachable!()
    };
    *conjunct = 0;
    assert!(
        proof_admission::accept_proof_evidence(
            &context,
            &first,
            std::slice::from_ref(&root),
            std::slice::from_ref(&root),
            &wrong
        )
        .is_err()
    );
}

#[test]
fn conjuncts_share_only_their_own_whole_premise() {
    let context = PropositionContext::default();
    let root = Proposition::Conjunction(vec![Proposition::Truth, Proposition::Falsehood]);
    let assumptions = [root.clone()];
    let axioms = [root.clone()];
    let known = Known::new(&context, &assumptions, &axioms, &IdTable::default());
    let parent = |fact: &Fact| {
        let ProofRule::ConjunctionElimination { conjunction, .. } = &fact.proof(&known.facts).rule
        else {
            panic!("expected a citation of the compound premise");
        };
        Arc::clone(conjunction)
    };
    let first = parent(&known.facts[0]);
    assert!(Arc::ptr_eq(&first, &parent(&known.facts[1])));
    assert_eq!(first.rule, ProofRule::Assumption { index: 0 });
    let axiom = parent(&known.facts[3]);
    assert!(!Arc::ptr_eq(&first, &axiom));
    assert_eq!(axiom.rule, ProofRule::SemanticAxiom { index: 0 });

    // The selected part still matches on the second branch. Its other part changed.
    let changed = Proposition::Conjunction(vec![Proposition::Truth, Proposition::Truth]);
    let branch = |premise| {
        node(
            Proposition::Implication {
                premise: Box::new(premise),
                conclusion: Box::new(Proposition::Truth),
            },
            ProofRule::ImplicationIntroduction {
                body: std::sync::Arc::new(known.facts[0].proof(&known.facts)),
            },
        )
    };
    let branches = vec![
        std::sync::Arc::new(branch(root)),
        std::sync::Arc::new(branch(changed)),
    ];
    let goal = Proposition::Conjunction(branches.iter().map(|p| p.conclusion.clone()).collect());
    let proof = node(goal.clone(), ProofRule::ConjunctionIntroduction(branches));
    assert!(matches!(
        proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof),
        Err(proof_admission::ProofError::AssumptionConclusionMismatch(
            0,
            _
        ))
    ));
}

#[test]
fn an_empty_conjunction_keeps_its_origin_and_is_still_refused_by_the_kernel() {
    let malformed = Proposition::Conjunction(Vec::new());
    let context = PropositionContext::default();
    let known = Known::new(
        &context,
        std::slice::from_ref(&malformed),
        &[],
        &IdTable::default(),
    );
    assert_eq!(known.facts.len(), 1);
    let expected = node(malformed.clone(), ProofRule::Assumption { index: 0 });
    assert_eq!(known.facts[0].proof(&known.facts), expected);
    assert!(matches!(
        proof_admission::accept_proof_evidence(
            &context,
            &malformed,
            std::slice::from_ref(&malformed),
            &[],
            &expected
        ),
        Err(proof_admission::ProofError::MalformedProposition(
            semantic_vocabulary::PropositionError::NonCanonicalConjunctionArity(0)
        ))
    ));
}

#[test]
fn repeated_equations_keep_first_definition_and_whole_axiom_identity() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let value = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let equation = Proposition::Equal(
        ScalarTerm::value(value, scalar_type),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(17)).unwrap(),
    );
    let pair = Proposition::Conjunction(vec![equation.clone(), equation.clone()]);
    let assumptions = [pair.clone(), equation.clone()];
    let axioms = [equation.clone()];
    let context = PropositionContext::from_value_types([(value, scalar_type)]).unwrap();
    let known = Known::new(&context, &assumptions, &axioms, &values);
    assert_eq!(known.equations, [0, 1, 3, 4]);
    assert_eq!(known.definitions.get(value), Some(&Some(0)));
    assert_eq!(known.facts[4].axiom, Some(0));
    assert!(known.facts[..4].iter().all(|fact| fact.axiom.is_none()));
    let expected = eliminate(
        equation.clone(),
        node(pair, ProofRule::Assumption { index: 0 }),
        0,
    );
    assert_eq!(
        known.facts[known.equations[0]].proof(&known.facts),
        expected
    );
    check_all(&known, &context, &assumptions, &axioms);
}

#[test]
fn integer_equality_lifts_keep_the_original_right_reflexive_child_in_both_orientations() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let ids: Vec<_> = (0..2)
        .map(|position| {
            values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            })
        })
        .collect();
    // Expressions on both sides need the embedding view without supplying a
    // value definition, in either orientation of the original relation.
    let expression = |id| ScalarTerm::ExactIntegerAdd {
        scalar_type: integer,
        left: Box::new(ScalarTerm::value(id, scalar_type)),
        right: Box::new(ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap()),
    };
    let left = expression(ids[0]);
    let right = expression(ids[1]);
    let context =
        PropositionContext::from_value_types(ids.iter().map(|&id| (id, scalar_type))).unwrap();
    let lifted = Proposition::IntegerMathEqual(
        IntegerMathTerm::embed(left.clone()).unwrap(),
        IntegerMathTerm::embed(right.clone()).unwrap(),
    );
    for (left, right) in [(left.clone(), right.clone()), (right, left)] {
        let equation = Proposition::Equal(left, right.clone());
        let known = Known::new(&context, std::slice::from_ref(&equation), &[], &values);
        assert!(
            known.equations.is_empty(),
            "a relation between expressions is not a value definition"
        );
        assert_eq!(known.facts.len(), 2);
        let expected = node(
            lifted.clone(),
            ProofRule::EqualityTransitivity {
                left_equals_middle: std::sync::Arc::new(node(
                    equation.clone(),
                    ProofRule::Assumption { index: 0 },
                )),
                middle_equals_right: std::sync::Arc::new(node(
                    Proposition::Equal(right.clone(), right),
                    ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                )),
            },
        );
        assert_eq!(known.facts[1].proof(&known.facts), expected);
        check_all(&known, &context, std::slice::from_ref(&equation), &[]);
    }
}

#[test]
fn transported_branch_literals_capture_only_equations_available_before_the_consequence() {
    let mut values = IdTable::default();
    let ids: Vec<_> = (0..3)
        .map(|position| {
            values.push(ValueRow {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            })
        })
        .collect();
    let term = |position| {
        ScalarTerm::value(
            ids[position],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let yes = |position| Proposition::Equal(term(position), ScalarTerm::Boolean(true));
    let compare = |position| ScalarTerm::BooleanEqual {
        left: Box::new(term(position)),
        right: Box::new(ScalarTerm::Boolean(true)),
    };
    let axioms = [
        Proposition::Equal(term(1), compare(0)),
        Proposition::Equal(term(2), compare(1)),
    ];
    let assumptions = [yes(2)];
    let context = PropositionContext::from_value_types(ids.iter().map(|&id| {
        (
            id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }))
    .unwrap();
    let known = Known::new(&context, &assumptions, &axioms, &values);
    // Normalization already indexed both input equations. Only equations
    // derived later may need indexing when the prover asks its first goal.
    assert!(known.transport.indexed_equations >= axioms.len());
    let index = known
        .facts
        .iter()
        .position(|fact| fact.proposition() == &yes(0))
        .unwrap();
    assert_eq!(
        known.facts[known.equations[known.definitions.get(ids[0]).unwrap().unwrap()]].proposition(),
        &yes(0)
    );
    let Origin::Transport {
        premise,
        equalities,
    } = &known.facts[index].origin
    else {
        panic!("the branch consequence retains its exact transport")
    };
    assert_eq!(*premise, 0);
    assert_eq!(equalities, &[1, 2]);
    for (index, fact) in known.facts.iter().enumerate() {
        if let Origin::Transport { equalities, .. } = &fact.origin {
            assert!(equalities.iter().all(|&input| input < index));
        }
    }
    check_all(&known, &context, &assumptions, &axioms);
    let false_branch = [Proposition::Equal(term(2), ScalarTerm::Boolean(false))];
    assert!(
        proof_admission::accept_proof_evidence(
            &context,
            &yes(0),
            &false_branch,
            &axioms,
            &known.facts[index].proof(&known.facts)
        )
        .is_err()
    );
}

#[test]
fn known_definitions_preserve_offset_value_identities() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let first = ValueId::new(1_000_000).unwrap();
    let second = ValueId::new(1_000_001).unwrap();
    let values = IdTable::from_rows([first, second].into_iter().enumerate().map(
        |(position, id)| {
            (
                id,
                ValueRow {
                    scalar_type,
                    origin: ValueOrigin::MachineParameter {
                        position: position as u32,
                    },
                    rigid: None,
                },
            )
        },
    ))
    .unwrap();
    let equation = Proposition::Equal(
        ScalarTerm::value(second, scalar_type),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(17)).unwrap(),
    );
    let context =
        PropositionContext::from_value_types([(first, scalar_type), (second, scalar_type)])
            .unwrap();
    let known = Known::new(&context, std::slice::from_ref(&equation), &[], &values);
    // Only the value the facts name has a row; `first` still reads as an
    // undefined member of the namespace, and value 1 as outside it.
    assert_eq!(
        known
            .definitions
            .members()
            .map(|(value, _)| value)
            .collect::<Vec<_>>(),
        [second]
    );
    assert_eq!(known.definitions.get(first), Some(&None));
    assert_eq!(known.definitions.get(second), Some(&Some(0)));
    assert_eq!(known.definitions.get(ValueId::new(1).unwrap()), None);
    check_all(&known, &context, std::slice::from_ref(&equation), &[]);
}

#[test]
fn application_transport_keeps_the_available_equation_prefix_and_carrier() {
    let application = semantic_vocabulary::ScalarApplicationId::new(1).unwrap();
    let proposition = Proposition::Equal(
        ScalarTerm::Application {
            application,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        },
        ScalarTerm::Boolean(true),
    );
    let facts = [Fact {
        proof_cell: ProofCell::new(),
        proposition: FactProp::Borrowed(&proposition),
        origin: Origin::Assumption(0),
        axiom: None,
    }];
    let defined = ValueRows::default();
    let mut scratch = TransportInputs::new(1);
    Known::transport_inputs(&facts, &[0], &proposition, &defined, &mut scratch);
    assert_eq!(scratch.selected, [0]);
    Known::transport_inputs(&facts, &[], &proposition, &defined, &mut scratch);
    assert!(
        scratch.selected.is_empty(),
        "a cached definition outside the available prefix supplies no equation"
    );
    assert_eq!(
        scratch.indexed_equations, 1,
        "shorter prefixes do not rebuild the application lookup"
    );
    let integer =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    let wrong_carrier = Proposition::Equal(
        ScalarTerm::Application {
            application,
            scalar_type: ScalarType::Integer(integer),
        },
        ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(4)).unwrap(),
    );
    // An unrelated first equality may be retained as the transport rule's
    // required input; it must never make the carrier's denotation change.
    Known::transport_inputs(&facts, &[0], &wrong_carrier, &defined, &mut scratch);
    assert_eq!(
        proof_admission::check_value_equality_substitution(
            &PropositionContext::default(),
            &wrong_carrier,
            scratch
                .selected
                .iter()
                .map(|index| facts[*index].proposition()),
        )
        .unwrap(),
        wrong_carrier,
    );
}

#[test]
fn branch_preparations_borrow_the_authored_disjunctions_and_nested_conjuncts() {
    let wide = Proposition::Disjunction(vec![Proposition::Truth; 512]);
    let assumptions = [wide.clone()];
    let axioms = [Proposition::Conjunction(vec![
        Proposition::Truth,
        Proposition::Conjunction(vec![Proposition::Falsehood, wide]),
    ])];
    let Proposition::Conjunction(outer) = &axioms[0] else {
        unreachable!()
    };
    let Proposition::Conjunction(inner) = &outer[1] else {
        unreachable!()
    };
    let original_parts = [&outer[0], &inner[0], &inner[1], &outer[1], &axioms[0]];
    let context = PropositionContext::default();
    let values = IdTable::default();
    let mut root = BranchPreparation::new(None);
    let parent = Known::prepare(
        &context,
        assumptions.iter(),
        &axioms,
        &values,
        Some(&mut root),
    );
    let mut branch = BranchPreparation::new(Some((
        &parent.facts,
        &root.prepared,
        parent.definitions.family(),
    )));
    let selected = Proposition::Truth;
    let child = Known::prepare(
        &context,
        assumptions.iter().chain(std::iter::once(&selected)),
        &axioms,
        &values,
        Some(&mut branch),
    );
    assert!(std::ptr::eq(child.facts[1].proposition(), &selected));
    for (known, first_axiom) in [(&parent, 1), (&child, 2)] {
        assert!(std::ptr::eq(known.facts[0].proposition(), &assumptions[0]));
        let axiom_facts = &known.facts[first_axiom..];
        assert_eq!(axiom_facts.len(), original_parts.len());
        for (fact, original) in axiom_facts.iter().zip(original_parts) {
            assert!(std::ptr::eq(fact.proposition(), original));
        }
        // The equal disjunction under the nested axiom must cite that axiom.
        let proof_evidence = axiom_facts[2].proof(&known.facts);
        proof_admission::accept_proof_evidence(&context, &inner[1], &[], &axioms, &proof_evidence)
            .unwrap();
        assert!(
            proof_admission::accept_proof_evidence(
                &context,
                &inner[1],
                &assumptions,
                &[],
                &proof_evidence,
            )
            .is_err()
        );
    }
}

#[test]
fn symmetric_value_equalities_do_not_cycle_definitions() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_ty = ScalarType::Integer(integer);
    let a = ValueId::new(1).unwrap();
    let b = ValueId::new(2).unwrap();
    let limit = ValueId::new(3).unwrap();
    let cond = ValueId::new(4).unwrap();
    let values = IdTable::from_rows([
        (
            a,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 0 },
                rigid: None,
            },
        ),
        (
            b,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 1 },
                rigid: None,
            },
        ),
        (
            limit,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 2 },
                rigid: None,
            },
        ),
        (
            cond,
            ValueRow {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                origin: ValueOrigin::MachineParameter { position: 3 },
                rigid: None,
            },
        ),
    ])
    .unwrap();
    let context = PropositionContext::from_value_types([
        (a, u64_ty),
        (b, u64_ty),
        (limit, u64_ty),
        (
            cond,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
    .unwrap();
    let a_term = ScalarTerm::value(a, u64_ty);
    let b_term = ScalarTerm::value(b, u64_ty);
    let limit_term = ScalarTerm::value(limit, u64_ty);
    let cond_term = ScalarTerm::value(
        cond,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let bound_lit = ScalarTerm::integer(integer, IntegerValue::Unsigned(1_000_000)).unwrap();
    let assumptions = [
        Proposition::Equal(a_term.clone(), b_term.clone()),
        Proposition::Equal(b_term.clone(), a_term.clone()),
        Proposition::Equal(cond_term.clone(), ScalarTerm::Boolean(true)),
    ];
    let axioms = [
        Proposition::Equal(limit_term.clone(), bound_lit.clone()),
        Proposition::Equal(
            cond_term,
            ScalarTerm::IntegerLessThan {
                scalar_type: integer,
                left: Box::new(a_term),
                right: Box::new(limit_term),
            },
        ),
    ];
    let known = Known::new(&context, &assumptions, &axioms, &values);
    let expected = Proposition::LessThan(b_term, bound_lit);
    assert!(
        known
            .facts
            .iter()
            .any(|fact| fact.proposition() == &expected),
        "symmetric equalities `a == b` and `b == a` must not cycle `definitions` and block normalization of `cond == true`"
    );
    check_all(&known, &context, &assumptions, &axioms);
}

#[test]
fn chained_transport_facts_share_arc_nodes_in_linear_work() {
    let depth = 24usize;
    let value_count = (depth + 1) * 2;
    let cond_count = depth * 2;
    let mut rows = Vec::with_capacity(value_count + cond_count);
    let mut context_types = Vec::with_capacity(value_count + cond_count);
    let value_ids: Vec<ValueId> = (1..=(value_count as u64))
        .map(|id| ValueId::new(id).unwrap())
        .collect();
    let cond_ids: Vec<ValueId> = ((value_count as u64 + 1)..=((value_count + cond_count) as u64))
        .map(|id| ValueId::new(id).unwrap())
        .collect();
    for (pos, &id) in value_ids.iter().chain(cond_ids.iter()).enumerate() {
        rows.push((
            id,
            ValueRow {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                origin: ValueOrigin::MachineParameter {
                    position: pos as u32,
                },
                rigid: None,
            },
        ));
        context_types.push((
            id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ));
    }
    let values = IdTable::from_rows(rows).unwrap();
    let context = PropositionContext::from_value_types(context_types).unwrap();
    let a = |i: usize| {
        ScalarTerm::value(
            value_ids[i * 2],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let b = |i: usize| {
        ScalarTerm::value(
            value_ids[i * 2 + 1],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let cond_a = |i: usize| {
        ScalarTerm::value(
            cond_ids[i * 2],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let cond_b = |i: usize| {
        ScalarTerm::value(
            cond_ids[i * 2 + 1],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let yes = ScalarTerm::Boolean(true);
    // Diamond transport chain: `cond_a_k == (a_{k+1} == (a_k == b_k))` and
    // `cond_b_k == (b_{k+1} == (a_k == b_k))` with `cond_*_k == true` down to
    // `a_0 == true, b_0 == true`. Each derived `a_{k+1} == true` and
    // `b_{k+1} == true` transports through both `a_k == true` and `b_k == true`
    // (2^24 unshared paths).
    let mut assumptions = Vec::with_capacity(2 + cond_count);
    let mut axioms = Vec::with_capacity(cond_count);
    assumptions.push(Proposition::Equal(a(0), yes.clone()));
    assumptions.push(Proposition::Equal(b(0), yes.clone()));
    for k in 0..depth {
        let eq_prev = ScalarTerm::BooleanEqual {
            left: Box::new(a(k)),
            right: Box::new(b(k)),
        };
        axioms.push(Proposition::Equal(
            cond_a(k),
            ScalarTerm::BooleanEqual {
                left: Box::new(a(k + 1)),
                right: Box::new(eq_prev.clone()),
            },
        ));
        axioms.push(Proposition::Equal(
            cond_b(k),
            ScalarTerm::BooleanEqual {
                left: Box::new(b(k + 1)),
                right: Box::new(eq_prev),
            },
        ));
        assumptions.push(Proposition::Equal(cond_a(k), yes.clone()));
        assumptions.push(Proposition::Equal(cond_b(k), yes.clone()));
    }
    let known = Known::new(&context, &assumptions, &axioms, &values);
    let final_eq = Proposition::Equal(a(depth), yes);
    let final_fact = known
        .facts
        .iter()
        .find(|fact| fact.proposition() == &final_eq)
        .expect("normalization derives final diamond value == true");
    let mut work = FactProofWork::default();
    let proof = final_fact.proof_with_work(&known.facts, &mut work);
    assert!(
        work.nodes < depth * 12,
        "shared transport diamond should materialize in linear work, got {} nodes",
        work.nodes
    );
    proof_admission::accept_proof_evidence(&context, &final_eq, &assumptions, &axioms, &proof)
        .unwrap();
}

#[test]
fn sibling_branches_share_ambient_transport_proof_arcs_and_isolate_local_assumptions() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_ty = ScalarType::Integer(integer);
    let input = ValueId::new(1).unwrap();
    let alias = ValueId::new(2).unwrap();
    let extra = ValueId::new(3).unwrap();
    let values = IdTable::from_rows([
        (
            input,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 0 },
                rigid: None,
            },
        ),
        (
            alias,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 1 },
                rigid: None,
            },
        ),
        (
            extra,
            ValueRow {
                scalar_type: u64_ty,
                origin: ValueOrigin::MachineParameter { position: 2 },
                rigid: None,
            },
        ),
    ])
    .unwrap();
    let context =
        PropositionContext::from_value_types([(input, u64_ty), (alias, u64_ty), (extra, u64_ty)])
            .unwrap();
    let input_term = ScalarTerm::value(input, u64_ty);
    let alias_term = ScalarTerm::value(alias, u64_ty);
    let extra_term = ScalarTerm::value(extra, u64_ty);
    let lit = |value: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
    let axioms = [Proposition::Equal(alias_term.clone(), input_term.clone())];
    let base_assumptions = [Proposition::LessOrEqual(alias_term, lit(5))];
    let transported = Proposition::LessOrEqual(input_term.clone(), lit(5));

    let mut root = BranchPreparation::new(None);
    let mut parent = Known::prepare(
        &context,
        base_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut root),
    );
    Fact::share_proof_cells(&mut parent.facts);

    let left_assumption = Proposition::LessOrEqual(extra_term.clone(), lit(1));
    let mut left_prep = BranchPreparation::new(Some((
        &parent.facts,
        &root.prepared,
        parent.definitions.family(),
    )));
    let left_assumptions = [base_assumptions[0].clone(), left_assumption];
    let left = Known::prepare(
        &context,
        left_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut left_prep),
    );

    let right_assumption = Proposition::LessOrEqual(extra_term.clone(), lit(2));
    let mut right_prep = BranchPreparation::new(Some((
        &parent.facts,
        &root.prepared,
        parent.definitions.family(),
    )));
    let right_assumptions = [base_assumptions[0].clone(), right_assumption];
    let right = Known::prepare(
        &context,
        right_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut right_prep),
    );

    let left_fact = left
        .facts
        .iter()
        .find(|fact| fact.proposition() == &transported)
        .expect("left branch inherits transported ambient bound");
    let right_fact = right
        .facts
        .iter()
        .find(|fact| fact.proposition() == &transported)
        .expect("right branch inherits transported ambient bound");
    let mut left_work = FactProofWork::default();
    let left_arc = left_fact.proof_arc_with_work(&left.facts, &mut left_work);
    assert!(left_work.nodes > 0);
    let mut right_work = FactProofWork::default();
    let right_arc = right_fact.proof_arc_with_work(&right.facts, &mut right_work);
    assert_eq!(
        right_work.nodes, 0,
        "sibling branch should reuse cached ambient proof without rebuilding nodes"
    );
    assert!(
        Arc::ptr_eq(&left_arc, &right_arc),
        "sibling branches should share one Arc<ProofNode> for an ambient transported fact"
    );
    proof_admission::accept_proof_evidence(
        &context,
        &transported,
        &base_assumptions,
        &axioms,
        &right_arc,
    )
    .unwrap();

    // A branch that adds a local equation `input == extra` re-transports the
    // bound using that branch-local assumption and must NOT share the parent's
    // cache.
    let local_eq = Proposition::Equal(input_term, extra_term.clone());
    let local_assumptions = [base_assumptions[0].clone(), local_eq];
    let mut local_prep = BranchPreparation::new(Some((
        &parent.facts,
        &root.prepared,
        parent.definitions.family(),
    )));
    let local = Known::prepare(
        &context,
        local_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut local_prep),
    );
    let local_reduced = Proposition::LessOrEqual(extra_term, lit(5));
    let local_fact = local
        .facts
        .iter()
        .find(|fact| fact.proposition() == &local_reduced)
        .expect("branch-local equation further normalizes the bound");
    let local_arc = local_fact.proof_arc(&local.facts);
    assert!(!Arc::ptr_eq(&local_arc, &left_arc));
    proof_admission::accept_proof_evidence(
        &context,
        &local_reduced,
        &local_assumptions,
        &axioms,
        &local_arc,
    )
    .unwrap();
    assert!(
        proof_admission::accept_proof_evidence(
            &context,
            &local_reduced,
            &base_assumptions,
            &axioms,
            &local_arc,
        )
        .is_err(),
        "branch-local transported proof must still depend on the local assumption"
    );
}

/// A clause that calls a helper machine arrives as `argument == argument =>
/// result`. Two such clauses about one field, a result guarantee and a
/// borrowed call's `new == old`, must chain: each premise holds by
/// reflexivity, so each result is a fact the kernel accepts.
#[test]
fn a_reflexive_premise_releases_its_conclusion() {
    let value = |raw: u64| ScalarTerm::Value {
        id: ValueId::new(raw).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    };
    let formed = |term: ScalarTerm| Proposition::Equal(term.clone(), term);
    let earlier = Proposition::Equal(ScalarTerm::Boolean(true), value(1));
    let unchanged = Proposition::Equal(value(2), value(1));
    let assumptions = [
        Proposition::Implication {
            premise: Box::new(formed(value(1))),
            conclusion: Box::new(earlier.clone()),
        },
        Proposition::Implication {
            premise: Box::new(Proposition::Conjunction(vec![
                formed(value(2)),
                formed(value(1)),
            ])),
            conclusion: Box::new(unchanged.clone()),
        },
        // A premise that states more than a term's equality with itself
        // stays a premise.
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(value(3), value(1))),
            conclusion: Box::new(Proposition::Equal(ScalarTerm::Boolean(false), value(3))),
        },
    ];
    let context = PropositionContext::from_value_types([1, 2, 3].map(|raw| {
        (
            ValueId::new(raw).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }))
    .unwrap();
    let known = Known::new(&context, &assumptions, &[], &IdTable::default());
    let holds = |proposition: &Proposition| {
        known
            .facts
            .iter()
            .any(|fact| fact.proposition() == proposition)
    };
    assert!(holds(&earlier));
    assert!(holds(&unchanged));
    assert!(!holds(&Proposition::Equal(
        ScalarTerm::Boolean(false),
        value(3)
    )));
    check_all(&known, &context, &assumptions, &[]);
}

#[test]
fn branch_preparation_shares_derived_disjunction_and_requeues_slab_users() {
    let flag_id = ValueId::new(1).unwrap();
    let alias_id = ValueId::new(2).unwrap();
    let out_id = ValueId::new(3).unwrap();
    let extra_id = ValueId::new(4).unwrap();
    let context = PropositionContext::from_value_types([
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            alias_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            out_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            extra_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
    .unwrap();
    let flag = ScalarTerm::value(
        flag_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let alias = ScalarTerm::value(
        alias_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let out = ScalarTerm::value(
        out_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let extra = ScalarTerm::value(
        extra_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let disj = Proposition::Disjunction(vec![
        Proposition::Equal(alias.clone(), ScalarTerm::Boolean(true)),
        Proposition::Equal(out.clone(), ScalarTerm::Boolean(true)),
    ]);
    let eq_alias = Proposition::Equal(alias, flag.clone());
    let transported_disj = Proposition::Disjunction(vec![
        Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
        Proposition::Equal(out.clone(), ScalarTerm::Boolean(true)),
    ]);
    let parent_assumptions = [disj.clone(), eq_alias.clone()];
    let mut parent_branch = BranchPreparation::new(None);
    let mut parent = Known::prepare(
        &context,
        parent_assumptions.iter(),
        [],
        &IdTable::default(),
        Some(&mut parent_branch),
    );
    Fact::share_proof_cells(&mut parent.facts);
    let parent_derived = parent
        .facts
        .iter()
        .find(|fact| fact.proposition() == &transported_disj)
        .expect("parent normalizes alias == flag into the disjunction");

    // Child branch 1 appends an unrelated assumption: it inherits the derived
    // disjunction by sharing its `Arc<Proposition>` without cloning.
    let shared_assumptions = [
        disj.clone(),
        eq_alias.clone(),
        Proposition::Equal(extra, ScalarTerm::Boolean(true)),
    ];
    let mut shared_branch = BranchPreparation::new(Some((
        &parent.facts,
        &parent_branch.prepared,
        parent.definitions.family(),
    )));
    let shared_child = Known::prepare(
        &context,
        shared_assumptions.iter(),
        [],
        &IdTable::default(),
        Some(&mut shared_branch),
    );
    let child_derived = shared_child
        .facts
        .iter()
        .find(|fact| fact.proposition() == &transported_disj)
        .expect("child inherits normalized disjunction");
    assert!(std::sync::Arc::ptr_eq(
        &parent_derived.shared_proposition(),
        &child_derived.shared_proposition()
    ));
    check_all(&shared_child, &context, &shared_assumptions, &[]);

    // Mid-loop equation derivation: `mid == true => out == true` is visited before
    // `mid` has a boolean literal equation, recorded in the flat intrusive user slab,
    // and re-queued once `flag == false` discharges `flag == false => mid == true`.
    let mid_id = ValueId::new(5).unwrap();
    let requeue_context = PropositionContext::from_value_types([
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            mid_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            out_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
    .unwrap();
    let mid = ScalarTerm::value(
        mid_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let requeued_assumptions = [
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(mid.clone(), ScalarTerm::Boolean(true))),
            conclusion: Box::new(Proposition::Equal(out.clone(), ScalarTerm::Boolean(true))),
        },
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false))),
            conclusion: Box::new(Proposition::Equal(mid, ScalarTerm::Boolean(true))),
        },
        Proposition::Equal(flag, ScalarTerm::Boolean(false)),
    ];
    let requeued_known = Known::new(
        &requeue_context,
        &requeued_assumptions,
        &[],
        &IdTable::default(),
    );
    assert!(requeued_known.facts.iter().any(|fact| {
        fact.proposition() == &Proposition::Equal(out.clone(), ScalarTerm::Boolean(true))
    }));
    check_all(
        &requeued_known,
        &requeue_context,
        &requeued_assumptions,
        &[],
    );
}

#[test]
fn child_branch_fast_equation_inheritance_keeps_untouched_equations_when_sibling_is_overridden() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let integer_type = ScalarType::Integer(integer);
    let kept_id = ValueId::new(1).unwrap();
    let alias_id = ValueId::new(2).unwrap();
    let flag_id = ValueId::new(3).unwrap();
    let flag_copy_id = ValueId::new(4).unwrap();
    let values = IdTable::from_rows([
        (
            kept_id,
            ValueRow {
                scalar_type: integer_type,
                origin: ValueOrigin::MachineParameter { position: 0 },
                rigid: None,
            },
        ),
        (
            alias_id,
            ValueRow {
                scalar_type: integer_type,
                origin: ValueOrigin::MachineParameter { position: 1 },
                rigid: None,
            },
        ),
        (
            flag_id,
            ValueRow {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                origin: ValueOrigin::MachineParameter { position: 2 },
                rigid: None,
            },
        ),
        (
            flag_copy_id,
            ValueRow {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                origin: ValueOrigin::MachineParameter { position: 3 },
                rigid: None,
            },
        ),
    ])
    .unwrap();
    let context = PropositionContext::from_value_types([
        (kept_id, integer_type),
        (alias_id, integer_type),
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            flag_copy_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
    .unwrap();
    let kept = ScalarTerm::value(kept_id, integer_type);
    let alias = ScalarTerm::value(alias_id, integer_type);
    let flag = ScalarTerm::value(
        flag_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let flag_copy = ScalarTerm::value(
        flag_copy_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let lit = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
    let axioms = [
        Proposition::Equal(alias.clone(), kept.clone()),
        Proposition::Equal(flag_copy.clone(), flag.clone()),
    ];
    let parent_assumptions = [
        Proposition::LessOrEqual(alias.clone(), lit(10)),
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(
                ScalarTerm::BooleanNot {
                    operand: Box::new(flag_copy.clone()),
                },
                ScalarTerm::Boolean(false),
            )),
            conclusion: Box::new(Proposition::LessOrEqual(kept.clone(), lit(5))),
        },
    ];
    let mut root = BranchPreparation::new(None);
    let mut parent = Known::prepare(
        &context,
        parent_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut root),
    );
    Fact::share_proof_cells(&mut parent.facts);

    let child_local = Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true));
    let mut child_assumptions = parent_assumptions.to_vec();
    child_assumptions.push(child_local);
    let mut scope = BranchPreparation::new(Some((
        &parent.facts,
        &root.prepared,
        parent.definitions.family(),
    )));
    let child = Known::prepare(
        &context,
        child_assumptions.iter(),
        &axioms,
        &values,
        Some(&mut scope),
    );
    // Untouched `alias <= 10` -> `kept <= 10` is inherited without re-checking denotation,
    // while `flag_copy == flag` re-normalizes with the newly-defined `flag == true`.
    assert!(
        child
            .facts
            .iter()
            .any(|fact| { fact.proposition() == &Proposition::LessOrEqual(kept.clone(), lit(10)) })
    );
    assert!(
        child
            .facts
            .iter()
            .any(|fact| { fact.proposition() == &Proposition::LessOrEqual(kept.clone(), lit(5)) })
    );
    // And verify untouched `alias <= 10` -> `kept <= 10` was inherited without re-checking.
    assert!(child.normalization_checks < parent.normalization_checks);
    check_all(&child, &context, &child_assumptions, &axioms);
}

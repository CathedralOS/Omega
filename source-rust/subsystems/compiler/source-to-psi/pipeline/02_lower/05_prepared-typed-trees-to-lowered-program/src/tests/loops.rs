// Call cycles lowered as loops. Each test states its machines as closed
// bodies and lowers the whole closure, because a cycle is a property of the
// call graph and not of one body.

use terminal_psi::{ScalarBlockInvariant, TerminalModule};

use super::*;
use crate::Elaboration;

fn guarded(guard: Expression, value: Expression) -> Statement {
    Statement::Arm {
        guard: ArmGuard::When(guard),
        target: Target::Value(value),
        source: nowhere(),
    }
}

fn positive(slot_index: usize) -> Expression {
    strict(
        Strict::Greater,
        slot(slot_index, u32_type()),
        integer(0),
        ScalarType::Boolean,
    )
}

fn less_one(slot_index: usize) -> Expression {
    strict(
        Strict::Subtract,
        slot(slot_index, u32_type()),
        integer(1),
        u32_type(),
    )
}

fn value(raw: u64) -> ScalarTerm {
    ScalarTerm::value(id(raw), u32_type())
}

fn zero() -> ScalarTerm {
    ScalarTerm::Integer {
        value: IntegerValue::Unsigned(0),
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    }
}

fn elaborate(machines: Vec<(Body, Signature)>) -> terminal_check_tables::Checked<Elaboration> {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    for (body, signature) in machines {
        bodies.push(body);
        signatures.push(signature);
    }
    crate::lower_bodies(id(1), &bodies, &signatures, &IdTable::default())
}

fn machine(module: &TerminalModule, raw: u64) -> &TerminalMachine {
    &module.machines[usize::try_from(raw - 1).unwrap()]
}

/// `machine countdown(remaining: u32) -> u32 { remaining > 0 -> countdown(remaining - 1); 0 }`
fn countdown(signature: Signature) -> (Body, Signature) {
    (
        Body {
            assembly_target_requirement: Default::default(),
            slots: scalars(vec![u32_type()]),
            statements: vec![
                guarded(positive(0), call(1, vec![less_one(0)], Some(u32_type()))),
                returns(integer(0)),
            ],
        },
        signature,
    )
}

fn jump_of(block: &terminal_psi::Block) -> (BlockId, &[ValueId], semantic_vocabulary::EdgeId) {
    match &block.terminator {
        Terminator::Jump {
            target,
            arguments,
            edge,
            ..
        } => (*target, arguments, *edge),
        other => panic!("expected a jump, found {other:?}"),
    }
}

#[test]
fn a_machine_that_calls_itself_in_terminal_position_is_a_head_block_and_a_jump_back() {
    let elaboration = elaborate(vec![countdown(signature(
        vec![u32_type()],
        Some(u32_type()),
    ))])
    .unwrap();
    let lowered = machine(&elaboration.module, 1);
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    assert_module_and_tables_agree(lowered, tables);
    // The entry holds the formal as machine parameter 1 and only jumps to
    // the head with it; the result pseudo-value is value 2.
    let entry = block(lowered, 1);
    assert!(entry.parameters.is_empty() && entry.operations.is_empty());
    let (head, entered, _) = jump_of(entry);
    assert_eq!((head, entered), (id(2), &[id::<ValueId>(1)][..]));
    // The head's one parameter stands for the formal on every arrival.
    let head = block(lowered, 2);
    let [remaining] = head.parameters.as_slice() else {
        panic!("the head has one parameter");
    };
    assert_eq!(
        tables.values.get(remaining.id).unwrap().origin,
        ValueOrigin::BlockParameter {
            block: id(2),
            position: 0
        }
    );
    // The body reads the parameter, never the machine's formal, and the
    // call is a jump back to the head carrying `remaining - 1`.
    let back = lowered
        .blocks
        .iter()
        .skip(2)
        .find_map(|block| match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } if *target == id(2) => Some((block, arguments.clone())),
            _ => None,
        })
        .expect("a jump back to the head");
    let [argument] = back.1.as_slice() else {
        panic!("the jump back carries one argument");
    };
    let subtract = back
        .0
        .operations
        .iter()
        .find(|operation| operation.result.scalar().map(|result| result.id) == Some(*argument))
        .expect("the argument is computed in the arm");
    assert!(matches!(
        &subtract.kind,
        OperationKind::ExactIntegerSubtract { left, .. } if *left == remaining.id
    ));
    // No call survives: the lowered form has none there.
    assert!(tables.invocations.is_empty());
    assert!(lowered.blocks.iter().all(|block| {
        block
            .operations
            .iter()
            .all(|operation| !matches!(operation.kind, OperationKind::Call { .. }))
    }));
    // A member with no `requires` has no declared invariant. Each jump into
    // its head still owes an arrival, as every edge that passes arguments
    // does; with no predicate on the head its goal is `Truth`.
    assert!(elaboration.module.proofs.scalar_block_invariants.is_empty());
    let jumps: Vec<_> = lowered
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            terminal_psi::Terminator::Jump { edge, .. } => {
                Some(ObligationKind::ArrivalInvariant { edge: *edge })
            }
            _ => None,
        })
        .collect();
    assert_eq!(jumps.len(), 2, "the entry's jump and the jump back");
    let mut expected = vec![ObligationKind::OperationSafety {
        site: terminal_check_tables::obligations::ExecutionSite::Operation(subtract.id),
    }];
    expected.extend(jumps);
    assert_eq!(obligations(tables), expected);
    assert!(lowered.ranked_scc.is_none());
}

#[test]
fn a_members_requires_is_its_heads_invariant_owed_on_every_arrival() {
    // machine countdown(remaining: u32) -> u32 requires 0 <= remaining
    let mut header = signature(vec![u32_type()], Some(u32_type()));
    header.requires = vec![Proposition::LessOrEqual(zero(), value(1))];
    let elaboration = elaborate(vec![countdown(header)]).unwrap();
    let lowered = machine(&elaboration.module, 1);
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    let head = block(lowered, 2);
    let parameter = head.parameters[0].id;
    let (_, _, entering) = jump_of(block(lowered, 1));
    let back = lowered
        .blocks
        .iter()
        .skip(2)
        .find_map(|block| match &block.terminator {
            Terminator::Jump { target, edge, .. } if *target == id(2) => Some(*edge),
            _ => None,
        })
        .unwrap();
    // One row for the head: the clause over the head's parameter, and one
    // arrival per edge into it, in edge order.
    let [
        ScalarBlockInvariant {
            machine: owner,
            header: at,
            predicate,
            arrivals,
        },
    ] = elaboration.module.proofs.scalar_block_invariants.as_slice()
    else {
        panic!("one invariant row");
    };
    assert_eq!((*owner, *at), (id(1), id(2)));
    assert_eq!(
        predicate,
        &Proposition::LessOrEqual(zero(), ScalarTerm::value(parameter, u32_type()))
    );
    assert_eq!(
        arrivals.iter().map(|row| row.edge).collect::<Vec<_>>(),
        vec![entering, back]
    );
    for arrival in arrivals {
        let row = tables.obligations.get(arrival.obligation).unwrap();
        assert_eq!(
            row.kind,
            ObligationKind::ArrivalInvariant { edge: arrival.edge }
        );
        assert_eq!(row.created_at, ProgramPoint::Edge(arrival.edge));
    }
    // Every edge into a head with a row owes it: none is left out.
    let into_head = tables
        .edges
        .iter()
        .filter(|(_, row)| row.destination == Destination::Block(id(2)))
        .count();
    assert_eq!(into_head, arrivals.len());
    // The machine's own contract still states the clause over its formal.
    assert_eq!(
        lowered.contract.requires,
        vec![Proposition::LessOrEqual(zero(), value(1))]
    );
}

/// `machine left(n: u32) -> u32 { n > 0 -> right(n); 0 }`
/// `machine right(n: u32) -> u32 requires 0 < n { left(n - 1) }`
fn mutual() -> Vec<(Body, Signature)> {
    let mut right = signature(vec![u32_type()], Some(u32_type()));
    right.requires = vec![Proposition::LessThan(zero(), value(1))];
    vec![
        (
            Body {
                assembly_target_requirement: Default::default(),
                slots: scalars(vec![u32_type()]),
                statements: vec![
                    guarded(
                        positive(0),
                        call(2, vec![slot(0, u32_type())], Some(u32_type())),
                    ),
                    returns(integer(0)),
                ],
            },
            signature(vec![u32_type()], Some(u32_type())),
        ),
        (
            Body {
                assembly_target_requirement: Default::default(),
                slots: scalars(vec![u32_type()]),
                statements: vec![returns(call(1, vec![less_one(0)], Some(u32_type())))],
            },
            right,
        ),
    ]
}

#[test]
fn recursive_entries_share_the_target_needed_by_their_loop() {
    use terminal_psi::RegisterTargetApplicability::{Aarch64, X86_64};

    // The first entry calls the second. The second emits both bodies in its loop.
    let mut entries = mutual();
    entries[0].0.assembly_target_requirement = X86_64;
    let elaboration = elaborate(entries).unwrap();
    for id in [1, 2] {
        assert_eq!(
            machine(&elaboration.module, id).assembly_target_requirement,
            X86_64
        );
    }

    let mut entries = mutual();
    entries[0].0.assembly_target_requirement = Aarch64;
    entries[1].0.assembly_target_requirement = X86_64;
    let Err(refusal) = elaborate(entries) else {
        panic!("one loop cannot run on both instruction sets");
    };
    assert!(
        refusal.detail.contains("incompatible assembly targets"),
        "{refusal:?}"
    );
}

#[test]
fn two_entries_share_a_loop_and_both_prove_the_receivers_requirement() {
    let elaboration = elaborate(mutual()).unwrap();
    let first = machine(&elaboration.module, 1);
    let receiver = machine(&elaboration.module, 2);
    let first_tables = elaboration.tables.machines.get(id(1)).unwrap();
    let receiver_tables = elaboration.tables.machines.get(id(2)).unwrap();
    assert_module_and_tables_agree(first, first_tables);
    assert_module_and_tables_agree(receiver, receiver_tables);

    // Entering left may return immediately or invoke right with the tested n.
    let [call] = first_tables.invocations.values().as_slice() else {
        panic!("one call from left to right")
    };
    assert_eq!(
        call.callee,
        terminal_check_tables::edges::Callee::Declared(id::<MachineId>(2).into())
    );
    assert_eq!(call.requirements.len(), 1);

    // Entering right starts its own head. Subsequent transfers in either
    // direction stay inside the receiver's graph and owe the head invariant.
    assert_eq!(jump_of(block(receiver, 1)).0, id(3));
    assert!(receiver_tables.invocations.is_empty());
    let [invariant] = elaboration.module.proofs.scalar_block_invariants.as_slice() else {
        panic!("one invariant for right's loop head");
    };
    assert_eq!((invariant.machine, invariant.header), (id(2), id(3)));
    assert_eq!(invariant.arrivals.len(), 2);
}

#[test]
fn a_spinning_body_ends_its_callers_path_only_with_a_published_no_return_contract() {
    // machine 1 { spin(); }   machine spin() { spin() }
    let caller = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![Statement::discard(call(2, Vec::new(), None))],
    };
    let spin = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(call(2, Vec::new(), None)),
            source: nowhere(),
        }],
    };
    let ordinary = signature(Vec::new(), None);
    for (contract, no_return) in [
        (ordinary.clone(), false),
        (no_return_signature(ordinary), true),
    ] {
        let elaboration = elaborate(vec![
            (caller.clone(), signature(Vec::new(), None)),
            (spin.clone(), contract),
        ])
        .unwrap();
        let caller = machine(&elaboration.module, 1);
        assert_eq!(caller.module_invocations().count(), 1);
        assert_eq!(
            matches!(
                block(caller, 1).terminator,
                Terminator::InvokeNoNormal { .. }
            ),
            no_return
        );
        // Either contract lowers the loop itself to the same back edge.
        let spin = machine(&elaboration.module, 2);
        assert_eq!(spin.blocks.len(), 2);
        assert_eq!(jump_of(block(spin, 2)).0, id(2));
    }
}

#[test]
fn what_the_lane_does_not_serve_yet_on_a_cycle_is_refused_by_name() {
    let plain = || signature(vec![u32_type()], Some(u32_type()));
    let refused = |machines| {
        let refusal = elaborate(machines).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Unsupported
        );
        refusal.detail
    };
    let violated = |machines| {
        let refusal = elaborate(machines).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        refusal.detail
    };
    // machine f(n: u32) -> u32 { 1 + f(n) }: the call's result is used.
    let nested = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(strict(
            Strict::Add,
            integer(1),
            call(1, vec![slot(0, u32_type())], Some(u32_type())),
            u32_type(),
        ))],
    };
    assert_eq!(
        refused(vec![(nested, plain())]),
        "call recursion outside a terminal position"
    );
    // A completed match does not turn its scrutinee into a terminal call:
    // that call must return before the selector can choose an arm.
    let tested = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(expression(
            ExpressionKind::Match {
                subjects: vec![crate::body::MatchOperand {
                    capture: arena::Handle::from_arena_index(1),
                    value: call(1, vec![slot(0, u32_type())], Some(u32_type())),
                }],
                arms: vec![(Selector::Value(integer(0)), integer(0))],
                default: Some(Box::new(integer(1))),
            },
            Some(u32_type()),
        ))],
    };
    assert_eq!(
        refused(vec![(tested, plain())]),
        "call recursion outside a terminal position"
    );
    let mut promised = plain();
    promised.termination = Termination::Promised;
    assert_eq!(
        violated(vec![countdown(promised)]),
        "recursive machine-call cycle has no ordinary termination proof"
    );
    let mut guarded_route = plain();
    guarded_route.crashes = CrashCeiling::Authored(vec![CrashRouteBucket {
        cause: CrashCause::Trap,
        alternatives: vec![CrashRouteGuard::Predicate(CrashPredicateTerm::new(
            Proposition::LessThan(zero(), value(1)),
        ))],
    }]);
    assert_eq!(
        refused(vec![countdown(guarded_route)]),
        "contract guarded crash route on a call cycle"
    );
    // A promise on a machine that only calls into a loop is refused too:
    // what it derives depends on the loop's ranking.
    let mut outer = signature(Vec::new(), Some(u32_type()));
    outer.termination = Termination::Promised;
    let caller = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(call(2, vec![integer(3)], Some(u32_type())))],
    };
    let mut looping = countdown(plain());
    looping.0.statements = vec![
        guarded(positive(0), call(2, vec![less_one(0)], Some(u32_type()))),
        returns(integer(0)),
    ];
    assert_eq!(
        violated(vec![(caller, outer), looping]),
        "recursive machine-call cycle has no ordinary termination proof"
    );
}

/// `machine countdown(remaining: u32) -> u32 terminates by remaining
///  { remaining > 0 -> countdown(remaining - 1); 0 }`
fn ranked_countdown() -> (Body, Signature) {
    let mut witnessed = signature(vec![u32_type()], Some(u32_type()));
    witnessed.termination = Termination::Promised;
    witnessed.ranking = Some(crate::body::Ranking::without_range(vec![slot(
        0,
        u32_type(),
    )]));
    countdown(witnessed)
}

#[test]
fn a_witness_writes_the_loops_ranking_and_owes_a_comparison_on_every_edge() {
    use terminal_psi::{TerminalNaturalRankComparison, TerminalRankedScc};

    let elaboration = elaborate(vec![ranked_countdown()]).unwrap();
    let lowered = machine(&elaboration.module, 1);
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    assert_eq!(
        lowered.contract.termination,
        semantic_vocabulary::Termination::Terminates
    );
    let Some(TerminalRankedScc::Natural(cycles)) = &lowered.ranked_scc else {
        panic!("the loop is ranked");
    };
    let [cycle] = cycles.as_slice() else {
        panic!("one cycle: {cycles:?}");
    };
    // The head and the block that jumps back are the cycle; the entry and
    // the returning block are outside it. Every block's rank is the head's
    // parameter, the witness's subject.
    let head = &lowered.blocks[1];
    let subject = head.parameters[0].id;
    let ranks: Vec<_> = cycle
        .ranks
        .iter()
        .map(|rank| {
            (
                rank.block,
                cycle.scalar_rank_value(rank.values).unwrap().value,
            )
        })
        .collect();
    let jump_back = lowered
        .blocks
        .iter()
        .find_map(|block| match &block.terminator {
            terminal_psi::Terminator::Jump {
                edge,
                target,
                arguments,
                ..
            } if *target == head.id && block.id != lowered.entry => {
                Some((block.id, *edge, arguments[0]))
            }
            _ => None,
        })
        .expect("the recursive call is a jump back");
    assert_eq!(ranks, vec![(head.id, subject), (jump_back.0, subject)]);
    // The edge beneath the head keeps the rank; the jump back passes the
    // call's argument and claims strict descent.
    let edges: Vec<_> = cycle
        .edges
        .iter()
        .map(|edge| {
            (
                edge.source,
                edge.target,
                cycle.scalar_rank_value(edge.successor_ranks).unwrap().value,
                edge.comparison,
            )
        })
        .collect();
    assert_eq!(
        edges,
        vec![
            (
                head.id,
                jump_back.0,
                subject,
                TerminalNaturalRankComparison::Preserving
            ),
            (
                jump_back.0,
                head.id,
                jump_back.2,
                TerminalNaturalRankComparison::Strict
            ),
        ]
    );
    // One shared well-foundedness question at the head, and one comparison
    // on each edge of the cycle, at that edge.
    let component = terminal_semantics::control_graph::control_cycle_identity(lowered, cycle);
    let owed: Vec<_> = tables
        .obligations
        .iter()
        .filter(|(_, row)| {
            matches!(
                row.kind,
                ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. }
            )
        })
        .map(|(_, row)| (row.kind, row.created_at))
        .collect();
    assert_eq!(
        owed,
        vec![
            (
                ObligationKind::WellFoundedness { component },
                ProgramPoint::BlockEntry(head.id)
            ),
            (
                ObligationKind::RankComparison {
                    component,
                    edge: cycle.edges[0].edge
                },
                ProgramPoint::Edge(cycle.edges[0].edge)
            ),
            (
                ObligationKind::RankComparison {
                    component,
                    edge: jump_back.1
                },
                ProgramPoint::Edge(jump_back.1)
            ),
        ]
    );
}

#[test]
fn a_promise_over_a_ranked_loop_is_served_and_over_an_unranked_one_refused() {
    // `machine outer() -> u32 terminates { countdown(3) }` holds when the
    // loop it calls supplies its ranking, and is refused when it does not.
    let outer = || {
        let mut promised = signature(Vec::new(), Some(u32_type()));
        promised.termination = Termination::Promised;
        (
            Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements: vec![returns(call(2, vec![integer(3)], Some(u32_type())))],
            },
            promised,
        )
    };
    let looping = |header: Signature| {
        let mut looping = countdown(header);
        looping.0.statements = vec![
            guarded(positive(0), call(2, vec![less_one(0)], Some(u32_type()))),
            returns(integer(0)),
        ];
        looping
    };
    let mut witnessed = signature(vec![u32_type()], Some(u32_type()));
    witnessed.termination = Termination::Promised;
    witnessed.ranking = Some(crate::body::Ranking::without_range(vec![slot(
        0,
        u32_type(),
    )]));
    assert!(elaborate(vec![outer(), looping(witnessed)]).is_ok());
    let Err(refusal) = elaborate(vec![
        outer(),
        looping(signature(vec![u32_type()], Some(u32_type()))),
    ]) else {
        panic!("a promise over an unranked loop is refused");
    };
    assert_eq!(
        refusal.detail,
        "recursive machine-call cycle has no ordinary termination proof"
    );
}

#[test]
fn a_promise_on_a_machine_that_reaches_no_cycle_is_served() {
    let mut promised = signature(Vec::new(), Some(u32_type()));
    promised.termination = Termination::Promised;
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(integer(7))],
    };
    assert!(elaborate(vec![(body, promised)]).is_ok());
}

#[test]
fn a_private_countdown_measure_survives_loop_lowering() {
    let mut declared = signature(vec![u32_type()], Some(u32_type()));
    declared.ranking = Some(crate::body::Ranking::without_range(vec![slot(
        0,
        u32_type(),
    )]));
    let lowered = elaborate(vec![countdown(declared)]).expect("countdown lowers with its measure");
    let machine = &lowered.module.machines[0];
    assert!(machine.ranked_scc.is_some());
    assert_eq!(
        machine.contract.termination,
        semantic_vocabulary::Termination::NoGuarantee
    );
}

#[test]
fn ranking_observations_keep_the_selected_arithmetic_policy() {
    let mut observation = less_one(0);
    let ExpressionKind::Strict { policy, right, .. } = &mut observation.kind else {
        unreachable!()
    };
    *policy = Some(crate::body::Policy::Wrapping);
    **right = integer(0);
    let mut declared = signature(vec![u32_type()], Some(u32_type()));
    declared.ranking = Some(crate::body::Ranking::without_range(vec![observation]));
    let lowered = elaborate(vec![countdown(declared)]).expect("the canonical measure lowers");
    let machine = &lowered.module.machines[0];
    let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc else {
        panic!("the loop retains its progress measure");
    };
    for cycle in cycles {
        for values in cycle
            .ranks
            .iter()
            .map(|rank| rank.values)
            .chain(cycle.edges.iter().map(|edge| edge.successor_ranks))
        {
            let value = cycle.scalar_rank_value(values).unwrap().value;
            let operation = machine
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .find(|operation| {
                    operation
                        .result
                        .scalar()
                        .is_some_and(|result| result.id == value)
                });
            assert!(
                matches!(
                    operation.map(|operation| &operation.kind),
                    Some(OperationKind::WrappingIntegerSubtract { .. })
                ),
                "the measured value must use its selected policy on every arrival"
            );
        }
    }
}

#[test]
fn a_tail_cycle_cannot_discard_a_supplied_theorem() {
    let mut recursive = call(1, Vec::new(), None);
    let ExpressionKind::Call {
        proof_arguments, ..
    } = &mut recursive.kind
    else {
        panic!("the test starts from a declared call");
    };
    proof_arguments.push(crate::body::ProofSupply::plain(
        terminal_psi::TheoremSource::Formal(0),
    ));
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(recursive),
            source: nowhere(),
        }],
    };
    let refusal = elaborate(vec![(body, signature(Vec::new(), None))]).unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
    assert!(
        refusal
            .detail
            .contains("a call around a cycle must forward each theorem formal unchanged"),
        "{refusal:?}"
    );
}

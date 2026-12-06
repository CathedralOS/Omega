//! Loop progress controls tie each comparison to the cycle and value it checks.
mod generic_slice;

use crate::reverify;
use crate::tests::*;
use terminal_check_tables::obligations::ObligationRow;
use terminal_psi::{
    TerminalBlockNaturalRank, TerminalIntegerRankValue, TerminalNaturalCycle,
    TerminalNaturalRankComparison, TerminalNaturalRankEdge, TerminalRankedScc, Terminator,
};

fn ranked(signed: bool, tuple: bool, stalls: bool) -> crate::lowering::Elaboration {
    let scalar = if signed {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
    } else {
        u32_type()
    };
    let literal = |number: i128| {
        crate::tests::literal(
            scalar,
            if signed {
                IntegerValue::Signed(number)
            } else {
                IntegerValue::Unsigned(number as u128)
            },
        )
    };
    let compare = |limit| {
        expression(
            ExpressionKind::Strict {
                operation: Strict::Greater,
                policy: None,
                left: Box::new(slot(0, scalar)),
                right: Box::new(literal(limit)),
            },
            Some(ScalarType::Boolean),
        )
    };
    let mut actuals = vec![strict(Strict::Subtract, slot(0, scalar), literal(1))];
    if tuple {
        actuals.push(literal(0));
    }
    let mut recurse = call(1, actuals);
    recurse.result = Some(ValueType::plain(scalar));
    let mut statements = vec![guarded(
        compare(if signed {
            -5
        } else if stalls {
            1
        } else {
            0
        }),
        recurse,
    )];
    if stalls {
        let mut recurse = call(1, vec![slot(0, scalar)]);
        recurse.result = Some(ValueType::plain(scalar));
        statements.push(guarded(compare(0), recurse));
    }
    statements.push(returns(literal(0)));
    let mut body = machine(vec![scalar; if tuple { 2 } else { 1 }], statements);
    body.result = scalar;
    let mut elaboration = lower(vec![body]).unwrap();
    let machine = &mut elaboration.module.machines[0];
    let members = terminal_semantics::control_graph::control_cycle_members(machine).unwrap();
    assert_eq!(members.len(), 1);
    let members = &members[0];
    let header = machine.block(&members[0]).unwrap();
    let header_id = header.id;
    let ScalarType::Integer(integer_type) = scalar else {
        unreachable!()
    };
    let ranks = header
        .parameters
        .iter()
        .map(|parameter| TerminalIntegerRankValue {
            integer_type,
            value: parameter.id,
        })
        .collect::<Vec<_>>();
    assert_eq!(ranks.len(), if tuple { 2 } else { 1 });
    let mut cycle = TerminalNaturalCycle {
        observations: Default::default(),
        ranks: Vec::new(),
        edges: Vec::new(),
    };
    for block in members {
        let values = cycle.observations.insert_many(ranks.clone());
        cycle.ranks.push(TerminalBlockNaturalRank {
            block: *block,
            values,
        });
    }
    for block in machine
        .blocks
        .iter()
        .filter(|block| members.contains(&block.id))
    {
        for (edge, target) in block
            .terminator
            .successor_edges()
            .into_iter()
            .filter(|(_, target)| members.contains(target))
        {
            let successors = if target == header_id {
                let arguments = match &block.terminator {
                    Terminator::Jump { arguments, .. } => arguments,
                    _ => panic!("tail jump"),
                };
                arguments
                    .iter()
                    .map(|value| TerminalIntegerRankValue {
                        integer_type,
                        value: *value,
                    })
                    .collect::<Vec<_>>()
            } else {
                ranks.clone()
            };
            let comparison = if target == header_id && successors[0].value != ranks[0].value {
                TerminalNaturalRankComparison::Strict
            } else {
                TerminalNaturalRankComparison::Preserving
            };
            let successor_ranks = cycle.observations.insert_many(successors);
            cycle.edges.push(TerminalNaturalRankEdge {
                edge,
                source: block.id,
                target,
                successor_ranks,
                comparison,
            });
        }
    }
    let component = terminal_semantics::control_graph::control_cycle_identity(machine, &cycle);
    let tables = elaboration.tables.machines.get_mut(machine.id).unwrap();
    tables.obligations.push(ObligationRow {
        kind: ObligationKind::WellFoundedness { component },
        created_at: ProgramPoint::BlockEntry(members[0]),
    });
    for edge in &cycle.edges {
        tables.obligations.push(ObligationRow {
            kind: ObligationKind::RankComparison {
                component,
                edge: edge.edge,
            },
            created_at: ProgramPoint::Edge(edge.edge),
        });
    }
    machine.ranked_scc = Some(TerminalRankedScc::Natural(vec![cycle]));
    machine.contract.termination = semantic_vocabulary::Termination::Terminates;
    elaboration
}

#[test]
fn finite_integer_rankings_use_real_kernel_checked_edge_goals() {
    for (signed, tuple) in [(false, false), (true, false), (false, true)] {
        let mut elaboration = ranked(signed, tuple, false);
        let discharged =
            discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap();
        let tables = elaboration.tables.machines.get(id(1)).unwrap();
        let verdicts = &discharged.machines.get(id(1)).unwrap().verdicts;
        for (obligation, row) in tables.obligations.iter() {
            match row.kind {
                ObligationKind::WellFoundedness { component } => assert!(
                    matches!(verdicts.get(obligation), Some(Ok(Discharged::FiniteIntegerRanking(relation))) if relation.component == component && relation.carriers.len() == if tuple { 2 } else { 1 })
                ),
                ObligationKind::RankComparison { .. } => {
                    let Some(Ok(Discharged::Certificate(evidence))) = verdicts.get(obligation)
                    else {
                        panic!("rank edge has no certificate")
                    };
                    assert_kernel_checked(&elaboration, 1, obligation, evidence);
                    let mut consumer = elaboration.clone();
                    let mut activity = crate::ProofSearchActivity::default();
                    let mut replay = crate::prepare_replay(&mut consumer, &mut activity).unwrap();
                    reverify(
                        &mut replay,
                        id(1),
                        obligation,
                        &evidence.certificate,
                        &mut activity,
                    )
                    .unwrap();
                }
                _ => {}
            }
        }
    }
}

#[test]
fn exact_ranking_inventory_rejects_missing_surplus_swapped_and_stale_claims() {
    for fault in 0..8 {
        let mut elaboration = ranked(false, false, false);
        let machine = &mut elaboration.module.machines[0];
        let Some(TerminalRankedScc::Natural(cycles)) = &mut machine.ranked_scc else {
            unreachable!()
        };
        let cycle = &mut cycles[0];
        match fault {
            0 => {
                cycle.ranks.pop();
            }
            1 => {
                cycle.edges.pop();
            }
            2 => cycle.ranks.swap(0, 1),
            3 => cycle.edges.reverse(),
            4 => {
                cycle.edges[0].source = cycle.edges[0].target;
            }
            5 => {
                let tables = elaboration.tables.machines.get_mut(machine.id).unwrap();
                let duplicate = *tables
                    .obligations
                    .iter()
                    .find(|(_, row)| matches!(row.kind, ObligationKind::WellFoundedness { .. }))
                    .unwrap()
                    .1;
                tables.obligations.push(duplicate);
            }
            6 => {
                let tables = elaboration.tables.machines.get_mut(machine.id).unwrap();
                let last = tables.obligations.len();
                *tables.obligations = IdTable::from_rows(
                    tables
                        .obligations
                        .iter()
                        .take(last - 1)
                        .map(|(id, row)| (id, *row)),
                )
                .expect("the retained obligation prefix remains dense");
            }
            7 => {
                let value = ranks_value(cycle);
                let wrong = cycle
                    .observations
                    .insert_many(vec![TerminalIntegerRankValue {
                        integer_type: IntegerType::supported_address_representation(),
                        value,
                    }]);
                cycle.ranks[0].values = wrong;
            }
            _ => unreachable!(),
        }
        assert!(
            discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).is_err(),
            "fault {fault} accepted"
        );
    }
}

/// Use the real catalog file and its exact source custody. Only its ranking
/// declaration prefix is needed here; unrelated Nat proofs are not this test's
/// input. Prefix parsing keeps the declaration's original source coordinates.
pub(crate) fn typed_with_ranking_catalog(text: &str) -> crate::source_state::TypedTrees {
    use std::sync::Arc;
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../source/library/core");
    let nat = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/library/core/nat.omg"
    ));
    let prefix = nat
        .split_once("// `Nat` implements `|algebra|::CommutativeSemiring<Nat>`")
        .expect("ranking declaration prefix")
        .0;
    let mut sources = crate::source_inputs::SourceMap::default();
    let imported;
    let text = if text.contains("|nat|::") && !text.contains("use {omega}/language/core/nat.omg;") {
        imported = format!("use {{omega}}/language/core/nat.omg;\n{text}");
        imported.as_str()
    } else {
        text
    };
    let source = sources
        .add_checked_instance(
            "rankings/source.omg".into(),
            text,
            "rankings".into(),
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([0x71; 32]).unwrap()),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let core = sources
        .add_with_metadata(
            core_root.join("nat.omg"),
            nat.to_owned(),
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let indexing_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/library/core/indexing/indexing.omg"
    ));
    let indexing = sources
        .add_checked_instance(
            core_root.join("indexing/indexing.omg"),
            indexing_text,
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let tokens = crate::frontend_fixture::Lexer::new(prefix)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, core, &tokens).unwrap();
    let indexing_tokens = crate::frontend_fixture::Lexer::new(indexing_text)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, indexing, &indexing_tokens).unwrap();
    if text.contains("numeric_policy") {
        for (rel, core_text) in [
            (
                "integer/integer.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/integer/integer.omg"
                )),
            ),
            (
                "numeric_policy/numeric_policy.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/numeric_policy/numeric_policy.omg"
                )),
            ),
        ] {
            let core_source = sources
                .add_checked_instance(
                    core_root.join(rel),
                    core_text,
                    core_root.clone(),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let core_tokens = crate::frontend_fixture::Lexer::new(core_text)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, core_source, &core_tokens).unwrap();
        }
    }
    let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
        &syntax, &sources, &core_root,
    );
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        })
        .unwrap();
    crate::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

#[test]
fn an_authored_countdown_measure_must_decrease_on_the_recursive_route() {
    let source = |next: &str| {
        format!(
            r#"
machine countdown(n: u32) -> u32
terminates by n -> |nat|::Nat::Descending
{{
    transition n > 0 {{
        true -> countdown({next}),
        false -> 37
    }}
}}
machine entry() -> u32 {{ countdown(4) }}
"#
        )
    };
    let verdicts = |next| {
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source(
            next,
        )))
    };
    let positive = verdicts("n - 1");
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "the authored countdown must retain and prove its measure"
    );
    for next in ["n", "n + 1"] {
        let verdicts = verdicts(next);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict, Ok(RouteVerdict::Rejected { unproved, .. })
                    if unproved.iter().any(|row| matches!(
                        row.kind,
                        ObligationKind::RankComparison { .. } | ObligationKind::WellFoundedness { .. }
                    ))
            )),
            "the {next} recursive route must fail its progress obligation"
        );
    }
}

fn ranks_value(cycle: &TerminalNaturalCycle) -> semantic_vocabulary::ValueId {
    cycle.rank_values(cycle.ranks[0].values).unwrap()[0].value
}

#[test]
fn borrowed_slice_iterations_keep_their_measure_and_backing() {
    let program = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/tests/fixtures/views/run/ranked_slice_iteration/main.omg"
    ));
    let source = format!("{program}\nmachine entry() crashes? Trap {{ main(); }}\n");
    let results =
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source));
    assert!(!results.is_empty(), "the kept program must be checked");
    for result in results {
        match result {
            Ok(RouteVerdict::Accepted(_)) => {}
            Ok(RouteVerdict::FallBack(refusal))
            | Err(crate::CompilationRefusal::Elaboration(refusal)) => {
                panic!("borrowed iteration was refused: {}", refusal.detail);
            }
            other => panic!("borrowed iteration did not pass: {other:?}"),
        }
    }
}

#[test]
fn every_complete_cycle_must_cross_a_strict_edge() {
    let mut elaboration = ranked(false, false, true);
    let discharged =
        discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap();
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    let (obligation, _) = tables
        .obligations
        .iter()
        .find(|(_, row)| matches!(row.kind, ObligationKind::WellFoundedness { .. }))
        .unwrap();
    let refused = discharged
        .machines
        .get(id(1))
        .unwrap()
        .verdicts
        .get(obligation)
        .unwrap()
        .as_ref()
        .unwrap_err();
    assert_eq!(
        refused.reason,
        RefusalReason::Unproved(UnprovedCause::NoDerivation)
    );
    assert_eq!(
        refused.detail,
        "a complete cycle preserves the measure on every edge"
    );
}

#[test]
fn a_forged_successor_cannot_substitute_a_smaller_unrelated_value() {
    let mut elaboration = ranked(false, false, false);
    let machine = &mut elaboration.module.machines[0];
    let zero = machine
        .operations()
        .find_map(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(0)
                }
            )
            .then(|| operation.result.scalar_ref().unwrap().id)
        })
        .unwrap();
    let Some(TerminalRankedScc::Natural(cycles)) = &mut machine.ranked_scc else {
        unreachable!()
    };
    let cycle = &mut cycles[0];
    let last = cycle
        .edges
        .iter()
        .position(|edge| edge.comparison == TerminalNaturalRankComparison::Strict)
        .unwrap();
    let old = cycle.edges[last].successor_ranks;
    cycle.observations.get_mut(old.start()).value = zero;
    let refusal =
        discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap_err();
    assert!(
        refusal.detail.contains("successor rank") || refusal.detail.contains("actual scope"),
        "{}",
        refusal.detail
    );
}

fn observed_verdicts(results: &[Result<RouteVerdict, crate::CompilationRefusal>]) -> Vec<String> {
    results.iter().map(|result| match result {
        Ok(RouteVerdict::Accepted(_)) => String::from("accepted"),
        Ok(RouteVerdict::FallBack(refusal)) => format!("unsupported: {}", refusal.detail),
        Err(crate::CompilationRefusal::Elaboration(refusal)) => format!("elaboration refusal: {}", refusal.detail),
        Ok(RouteVerdict::Rejected { formations, violations, unproved, unestablished, conflicts, exceeded }) => format!(
            "rejected: formations={formations:?}, violations={}, unproved={:?}, unestablished={}, conflicts={}, exceeded={}",
            violations.len(), unproved.iter().map(|row| &row.kind).collect::<Vec<_>>(), unestablished.len(), conflicts.len(), exceeded.len(),
        ),
        other => format!("{other:?}"),
    }).collect()
}

#[test]
fn an_authored_ranking_lookalike_grants_no_theory_and_cannot_change_a_default() {
    let source = |definition: &str, view: &str| {
        format!(
            r#"
{definition}
machine countdown(n: u32) -> u32 terminates by n {view} {{
    transition n > 0 {{ true -> countdown(n - 1), false -> 37 }}
}}
machine entry() -> u32 {{ countdown(4) }}
"#
        )
    };
    let lookalike = "machine Nat::Descending(value: u64) -> bool { false }";
    let verdicts = crate::tests::boundary_calls::compilation_results_of(
        &typed_with_ranking_catalog(&source(lookalike, "-> Nat::Descending")),
    );
    // A unique authored declaration lacks catalog authority; an ambiguous
    // catalog/lookalike cohort retains no selection. Neither grants a theory.
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal)) | Ok(RouteVerdict::FallBack(refusal))
                if matches!(refusal.detail.as_str(),
                    "contract selected ranking view is not an admitted compiler ranking declaration while reading the body of `countdown`"
                        | "contract ranking view has no admitted resolved selection while reading the body of `countdown`")
        )),
        "an authored bool function must not select the closed integer theory: {:?}",
        observed_verdicts(&verdicts)
    );
    let default = crate::tests::boundary_calls::compilation_results_of(
        &typed_with_ranking_catalog(&source(lookalike, "")),
    );
    assert!(
        default
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "the carrier default must not depend on an authored same-named function: {:?}",
        observed_verdicts(&default)
    );
}

#[test]
fn increasing_to_checks_the_limit_at_recursive_transfers() {
    let run = |view: &str, actuals: &str| {
        let source = format!(
            r#"
machine count(cursor: u64, limit: u64) -> u64
terminates by {view} {{
    transition cursor < limit {{
        true -> count({actuals}),
        false -> cursor
    }}
}}
machine entry() -> u64 {{ count(0, 5) }}
"#
        );
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source))
    };
    let increasing = "cursor -> |nat|::Nat::IncreasingTo(limit)";
    for (view, actuals) in [
        (increasing, "cursor + 1, limit"),
        (increasing, "cursor + 1, limit + 0"),
        (
            "(cursor, limit) -> |nat|::Nat::BoundedDistance",
            "cursor, limit - 1",
        ),
    ] {
        let results = run(view, actuals);
        assert!(
            results
                .iter()
                .all(|result| matches!(result, Ok(RouteVerdict::Accepted(_)))),
            "{view} with {actuals}: {:?}",
            observed_verdicts(&results)
        );
    }
    let changed = run(increasing, "cursor, limit - 1");
    assert!(
        changed.iter().any(|result| matches!(result,
            Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|row|
                matches!(row.kind, ObligationKind::ArrivalInvariant { .. })
            )
        )),
        "a shrinking bound cannot discharge IncreasingTo: {:?}",
        observed_verdicts(&changed)
    );
}

#[test]
fn a_ranked_loop_reads_an_array_up_to_its_const_generic_extent() {
    // `walk` and `step` each receive `Count` as a loop-head parameter, while
    // the array's extent names the `Count` the invocation entered with. Every
    // arrival passes that entered value, so the heads keep it and the guard
    // `index < Count` bounds both the read and the rank.
    let run = |guard: &str, requires: &str| {
        let source = format!(
            r#"
data Elements<const Count: u64> {{ weights: [u32; Count]; }}
machine amplitude<const Count: u64>(elements: @Elements<Count>) -> u32 {{
    transition {{ _ -> walk(elements, 0, 0) }}
    machine walk(elements: @Elements<Count>, index: u64, total: u32) -> u32
    terminates by index -> |nat|::Nat::IncreasingTo(Count) {{
        transition {guard} {{
            true -> step(elements, index, total),
            _ -> total
        }}
    }}
    machine step(elements: @Elements<Count>, index: u64, total: u32) -> u32
    {requires} terminates by index -> |nat|::Nat::IncreasingTo(Count) {{
        let next: u32 = elements.weights[index];
        transition {{ _ -> walk(elements, index + 1, next) }}
    }}
}}
machine entry() -> u32 {{
    let elements: Elements<4> = Elements {{ weights: [1, 2, 3, 4] }};
    amplitude::<4>(@elements)
}}
"#
        );
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source))
    };
    let requires = "requires index < Count";
    let results = run("index < Count", requires);
    assert!(
        !results.is_empty()
            && results
                .iter()
                .all(|result| matches!(result, Ok(RouteVerdict::Accepted(_)))),
        "`{requires}`: {:?}",
        observed_verdicts(&results)
    );
    // One step past the extent: the read and the descent both lose
    // their proof, so the program is refused.
    let past = run("index <= Count", &requires.replace('<', "<="));
    assert!(
        past.iter().any(|result| matches!(result,
            Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|row|
                matches!(row.kind, ObligationKind::CollectionRequirement { .. })
            )
        )),
        "`{requires}` one past the extent: {:?}",
        observed_verdicts(&past)
    );
}

#[test]
fn a_loop_over_a_bare_const_generic_array_tail_calls_between_its_states() {
    // `walk` and `step` each spell `@[u32; Count]` with their own copy of
    // `Count`, so the tail call's loop head and the callee name different
    // array types. The jump passes `Count` itself, which makes them equal;
    // the checker used to refuse the call as malformed. The guard still
    // decides the read: one past the extent is refused.
    let run = |guard: &str| {
        let source = format!(
            r#"
machine amplitude<const Count: u64>(weights: @[u32; Count]) -> u32 {{
    transition {{ _ -> walk(weights, 0, 0) }}
    machine walk(weights: @[u32; Count], index: u64, total: u32) -> u32
    terminates by index -> |nat|::Nat::IncreasingTo(Count) {{
        transition {guard} {{
            true -> step(weights, index, total),
            _ -> total
        }}
    }}
    machine step(weights: @[u32; Count], index: u64, total: u32) -> u32
    requires {guard}
    terminates by index -> |nat|::Nat::IncreasingTo(Count) {{
        let next: u32 = weights[index];
        transition {{ _ -> walk(weights, index + 1, next) }}
    }}
}}
machine entry() -> u32 {{
    let weights: [u32; 4] = [1, 2, 3, 4];
    amplitude::<4>(@weights)
}}
"#
        );
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source))
    };
    let results = run("Count > index");
    assert!(
        !results.is_empty()
            && results
                .iter()
                .all(|result| matches!(result, Ok(RouteVerdict::Accepted(_)))),
        "{:?}",
        observed_verdicts(&results)
    );
    let past = run("Count >= index");
    assert!(
        past.iter().any(|result| matches!(result,
            Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|row|
                matches!(row.kind, ObligationKind::CollectionRequirement { .. })
            )
        )),
        "one past the extent: {:?}",
        observed_verdicts(&past)
    );
}

#[test]
fn a_loop_over_a_borrowed_slice_keeps_its_length_across_its_states() {
    // `scan` and `keep` each receive `events` as their own block parameter,
    // and the backedges pass copies of the other state's view. Every state's
    // slice is still the one `compact` entered with, so an exit bounded by
    // the state's length proves the outer `ensures` over the formal's length.
    // A bound the loop does not keep is still refused.
    let run = |kept: &str| {
        let source = format!(
            r#"
machine compact(events: @[u32]) -> u64
ensures result <= events.length
{{
    transition {{ _ -> scan(events, 0, 0) }}
    machine scan(events: @[u32], cursor: u64, retained: u64) -> u64
    requires retained <= cursor && cursor <= events.length
    ensures result <= events.length
    terminates by cursor -> |nat|::Nat::IncreasingTo(events.length) {{
        transition cursor < events.length {{
            true -> keep(events, cursor, retained),
            _ -> ({kept})
        }}
    }}
    machine keep(events: @[u32], cursor: u64, retained: u64) -> u64
    requires retained <= cursor && cursor < events.length
    ensures result <= events.length
    terminates by cursor -> |nat|::Nat::IncreasingTo(events.length) {{
        transition {{ _ -> scan(events, cursor + 1, retained + 1) }}
    }}
}}
machine entry() -> u64 {{
    let events: [u32; 3] = [1, 2, 3];
    compact(@events[..])
}}
"#
        );
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source))
    };
    let results = run("retained");
    assert!(
        !results.is_empty()
            && results
                .iter()
                .all(|result| matches!(result, Ok(RouteVerdict::Accepted(_)))),
        "{:?}",
        observed_verdicts(&results)
    );
    let past = run("cursor + 1");
    assert!(
        past.iter()
            .any(|result| matches!(result, Ok(RouteVerdict::Rejected { .. }))),
        "one past the length: {:?}",
        observed_verdicts(&past)
    );
}

#[test]
fn increasing_to_keeps_the_extent_of_a_mutated_buffer_field() {
    let program = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../samples/spec/language/recursive_buffer_fill/main.omg"
    ));
    let program = format!("{program}\nmachine entry() crashes? Trap {{ main(); }}");
    let results =
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&program));
    assert!(
        !results.is_empty()
            && results
                .iter()
                .all(|result| matches!(result, Ok(RouteVerdict::Accepted(_)))),
        "{:?}",
        observed_verdicts(&results)
    );
}

#[test]
fn an_authored_distance_machine_does_not_select_a_sealed_view() {
    for (view, clause) in [
        (
            "Nat::BoundedDistance",
            "(lower, upper) -> Nat::BoundedDistance",
        ),
        ("Nat::IncreasingTo", "lower -> Nat::IncreasingTo(upper)"),
    ] {
        let program = typed_with_ranking_catalog(&format!(
            r#"
machine {view}(lower: u64, upper: u64) -> u64 {{ 0 }}
machine count(lower: u64, upper: u64) -> u64
terminates by {clause} {{
    transition lower < upper {{
        true -> count(lower + 1, upper),
        false -> lower
    }}
}}
machine entry() -> u64 {{ count(2, 5) }}
"#
        ));
        let verdicts = crate::tests::boundary_calls::compilation_results_of(&program);
        assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal)) | Ok(RouteVerdict::FallBack(refusal))
                if refusal.detail.contains("ranking view is not an admitted compiler ranking declaration")
                    || refusal.detail.contains("ranking view has no admitted resolved selection")
        )),
        "an authored {view} has no ranking authority: {:?}",
        observed_verdicts(&verdicts)
    );
    }
}

#[test]
fn selected_ranking_views_check_their_own_subject_and_catalog_header() {
    let scalar_length =
        typed_with_ranking_catalog("machine entry(n: u32) terminates by n -> Slice::Length {}");
    let verdicts = crate::tests::boundary_calls::compilation_results_of(&scalar_length);
    assert!(verdicts.iter().any(|verdict| matches!(verdict,
        Err(crate::CompilationRefusal::Elaboration(refusal)) | Ok(RouteVerdict::FallBack(refusal)) if refusal.detail.contains("non-collection storage")
    )), "an acyclic clause still owes collection formation: {:?}", observed_verdicts(&verdicts));
    for (text, diagnostic) in [
        (
            "machine entry(n: u128) terminates by n -> |nat|::Nat::Descending {}",
            "cannot embed exactly",
        ),
        (
            "machine entry(n: u32) terminates by n -> |nat|::Nat::IncreasingTo {}",
            "one fixed bound",
        ),
        (
            "machine entry(n: u32, m: u32) terminates by (n, m) -> |nat|::Nat::IncreasingTo(n) {}",
            "exactly one subject",
        ),
        (
            "machine entry(n: i32) terminates by n -> |nat|::Nat::Descending {}",
            "unsigned integer subject",
        ),
        (
            "machine entry(n: u32, m: u32) terminates by (n, m) -> |nat|::Nat::Descending {}",
            "exactly one subject",
        ),
    ] {
        let program = typed_with_ranking_catalog(text);
        let verdicts = crate::tests::boundary_calls::compilation_results_of(&program);
        assert!(verdicts.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal)) | Ok(RouteVerdict::FallBack(refusal)) if refusal.detail.contains(diagnostic)
        )), "a selected view still owes its argument formation: {text}: {:?}", observed_verdicts(&verdicts));
    }
    let mut program = typed_with_ranking_catalog(
        "machine entry(n: u32) terminates by n -> |nat|::Nat::Descending {}",
    );
    let declaration = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "Nat::Descending")
        .unwrap()
        .clone();
    program
        .machine_states
        .get_mut(declaration.states.handle_at(0))
        .parameters = Default::default();
    let verdicts = crate::tests::boundary_calls::compilation_results_of(&program);
    assert!(verdicts.iter().any(|verdict| matches!(verdict,
        Err(crate::CompilationRefusal::Elaboration(refusal)) | Ok(RouteVerdict::FallBack(refusal)) if refusal.detail.contains("exactly one subject")
    )), "sealed source custody cannot hide a changed selected header: {:?}", observed_verdicts(&verdicts));
}

#[test]
fn an_acyclic_ranking_expression_still_proves_its_subtraction_is_defined() {
    for (contract, actual, accepted) in [("requires n > 0", 1, true), ("", 0, false)] {
        let text = format!(
            r#"
public machine measured(n: u32)
terminates by n - 1 -> |nat|::Nat::Descending
{contract}
{{}}
machine entry() {{ measured({actual}); }}
"#
        );
        let program = typed_with_ranking_catalog(&text);
        let verdicts = crate::tests::boundary_calls::compilation_results_of(&program);
        assert!(!verdicts.is_empty());
        if accepted {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "a positive bound forms the exact n - 1 measure: {:?}",
                observed_verdicts(&verdicts)
            );
        } else {
            assert!(verdicts.iter().any(|verdict| matches!(verdict,
                Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
            )), "an acyclic measure cannot hide unproved exact subtraction: {:?}", observed_verdicts(&verdicts));
        }
    }
}

#[test]
fn a_slice_loop_must_shrink_the_slice_it_actually_passes() {
    let original = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/tests/fixtures/views/run/ranked_slice_iteration/main.omg"
    ));
    let source = original.replace("checksum(bytes[1..],", "checksum(bytes,");
    assert_ne!(source, original);
    let source = format!("{source}\nmachine entry() crashes? Trap {{ main(); }}\n");
    let results =
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source));
    assert!(results.iter().any(|result| matches!(result,
        Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|row| matches!(row.kind, ObligationKind::RankComparison { .. }))
    ) || matches!(result,
        Ok(RouteVerdict::FallBack(refusal)) | Err(crate::CompilationRefusal::Elaboration(refusal))
        if refusal.detail.contains("removing strict rank edges")
    )), "passing the unchanged slice cannot prove descent: {:?}", observed_verdicts(&results));
}

/// A ranked tail transfer that lends an element of a borrowed array
/// (`&sig.shapes[ordinal]`) builds that argument's path before its successor
/// ranking emits the next measure. The index obligation is owed by the jump,
/// so it must sit at the jump's point, after those observations, or the
/// lowered-form check refuses the table as misplaced. The negative twin lets
/// the index reach the array's length and is refused on that bound.
#[test]
fn a_ranked_tail_transfer_creates_its_element_index_obligation_at_the_jump() {
    let source = |guard: &str| {
        format!(
            r#"
data Shape {{ size: u64; }}
data Signature {{ count: u64; shapes: [Shape; 4]; }}
machine walk(sig: @Signature, ordinal: u64, remaining: u64) -> bool
terminates by remaining -> |nat|::Nat::Descending
{{
    transition {{
        ordinal == sig.count -> true,
        ordinal < sig.count && remaining > 0 -> root(sig, ordinal, remaining),
        _ -> false
    }}
    machine root(sig: @Signature, ordinal: u64, remaining: u64) -> bool
    requires remaining > 0 {{
        transition {guard} {{
            true -> shape(sig, ordinal, remaining, @sig.shapes[ordinal]),
            _ -> false
        }}
    }}
    machine shape(sig: @Signature, ordinal: u64, remaining: u64, item: @Shape) -> bool
    requires remaining > 0, ordinal < 5 {{
        transition remaining > 1 {{
            true -> walk(sig, ordinal + 1, remaining - 1),
            _ -> false
        }}
    }}
}}
machine entry(sig: @Signature) -> bool {{ walk(sig, 0, 4) }}
"#
        )
    };
    let verdicts = |guard| {
        crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(&source(
            guard,
        )))
    };
    let misplaced = |verdict: &Result<RouteVerdict, crate::CompilationRefusal>| {
        matches!(
            verdict,
            Ok(RouteVerdict::FallBack(refusal)) | Err(crate::CompilationRefusal::Elaboration(refusal))
            if refusal.detail.contains("not created at the point of what owes it")
        )
    };
    let positive = verdicts("ordinal < 4");
    assert!(!positive.is_empty());
    for verdict in &positive {
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "an index proved by its guard must be accepted: {verdict:?}"
        );
    }
    let negative = verdicts("ordinal < 5");
    assert!(!negative.iter().any(misplaced), "{negative:?}");
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict, Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CollectionRequirement { .. }))
        )),
        "an index the guard does not bound must be refused on its bound: {negative:?}"
    );
}

fn judge_all(text: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    crate::tests::boundary_calls::compilation_results_of(&typed_with_ranking_catalog(text))
}

fn assert_all_accepted(text: &str, label: &str) {
    let verdicts = judge_all(text);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{label}: {:?}",
        observed_verdicts(&verdicts)
    );
}

fn assert_rank_rejected(text: &str, label: &str) {
    let verdicts = judge_all(text);
    assert!(
        verdicts.iter().any(|verdict| {
            let Ok(RouteVerdict::Rejected { unproved, .. }) = verdict else {
                return false;
            };
            unproved.iter().any(|row| match row.kind {
                ObligationKind::RankComparison { .. } => true,
                ObligationKind::WellFoundedness { .. } => {
                    row.cause == UnprovedCause::NoDerivation
                        && row.detail == "a complete cycle preserves the measure on every edge"
                }
                _ => false,
            })
        }),
        "{label}: {:?}",
        observed_verdicts(&verdicts)
    );
}

#[test]
fn declared_computed_measure_ranks_record_fields_and_rejects_non_descent() {
    let source = r#"
data Cursor { index: u64; limit: u64; }
measure Remaining(c: Cursor) -> u64 { c.limit - c.index }
machine scan(cursor: Cursor) -> u64
requires cursor.index <= cursor.limit
terminates by cursor -> Remaining
 {
    transition cursor.index < cursor.limit {
        true -> scan(Cursor { index: cursor.index + 1, limit: cursor.limit }),
        false -> cursor.index
    }
}
machine entry() -> u64 {
    scan(Cursor { index: 0, limit: 4 })
}
"#;
    assert_all_accepted(source, "computed measure over record fields");
    assert_rank_rejected(
        &source.replace("cursor.index + 1", "cursor.index"),
        "stalled computed measure",
    );
    let wrong_type = source.replace(
        "terminates by cursor -> Remaining",
        "terminates by cursor.index -> Remaining",
    );
    let verdicts = judge_all(&wrong_type);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::FallBack(refusal)) | Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.detail.contains("does not match its parameter type")
        )),
        "wrong subject type for computed measure: {:?}",
        observed_verdicts(&verdicts)
    );
}

#[test]
fn declared_lexicographic_record_and_multi_subject_measures_prove_and_reject_order() {
    let record_lex = r#"
data Grid { r: u64; c: u64; }
measure Grid::Order lexicographic { r, c }
machine walk(grid: Grid) -> u64
terminates by grid -> Grid::Order
 {
    transition {
        grid.c > 0 -> walk(Grid { r: grid.r, c: grid.c - 1 }),
        grid.r > 0 -> walk(Grid { r: grid.r - 1, c: 10 }),
        _ -> 0
    }
}
machine entry() -> u64 {
    walk(Grid { r: 2, c: 3 })
}
"#;
    assert_all_accepted(record_lex, "record lexicographic measure");
    assert_rank_rejected(
        &record_lex.replace("r: grid.r - 1, c: 10", "r: grid.r, c: 10"),
        "record lexicographic non-descent",
    );

    let pair_lex = r#"
measure PairLex lexicographic { |nat|::Nat::Descending, |nat|::Nat::Descending }
machine ack_like(r: u64, c: u64) -> u64
terminates by (r, c) -> PairLex
 {
    transition {
        c > 0 -> ack_like(r, c - 1),
        r > 0 -> ack_like(r - 1, 10),
        _ -> 0
    }
}
machine entry() -> u64 {
    ack_like(2, 3)
}
"#;
    assert_all_accepted(pair_lex, "multi-subject lexicographic measure");
    assert_rank_rejected(
        &pair_lex.replace("ack_like(r - 1, 10)", "ack_like(r, 10)"),
        "multi-subject lexicographic non-descent",
    );
}

#[test]
fn measures_can_read_record_fields_including_nested_and_increasing_to() {
    let field_desc = r#"
data Inner { remaining: u64; }
data State { inner: Inner; }
machine walk(state: State) -> u64
terminates by state.inner.remaining
 {
    transition state.inner.remaining > 0 {
        true -> walk(State { inner: Inner { remaining: state.inner.remaining - 1 } }),
        false -> 0
    }
}
machine entry() -> u64 {
    walk(State { inner: Inner { remaining: 3 } })
}
"#;
    assert_all_accepted(field_desc, "nested record field measure");
    assert_rank_rejected(
        &field_desc.replace("state.inner.remaining - 1", "state.inner.remaining"),
        "stalled nested record field measure",
    );

    let field_increasing = r#"
data Window { cursor: u64; limit: u64; }
machine scan(w: Window) -> u64
terminates by w.cursor -> |nat|::Nat::IncreasingTo(w.limit) in 0..=w.limit
 {
    transition w.cursor < w.limit {
        true -> scan(Window { cursor: w.cursor + 1, limit: w.limit }),
        false -> w.cursor
    }
}
machine entry() -> u64 {
    scan(Window { cursor: 0, limit: 5 })
}
"#;
    assert_all_accepted(field_increasing, "field IncreasingTo with range");
    let shifted_bound = field_increasing.replace(
        "Window { cursor: w.cursor + 1, limit: w.limit }",
        "Window { cursor: w.cursor, limit: w.limit - 1 }",
    );
    let verdicts = judge_all(&shifted_bound);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { unproved, .. })
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
        )),
        "changing a field IncreasingTo limit must reject: {:?}",
        observed_verdicts(&verdicts)
    );

    let bad_range = field_increasing.replace("in 0..=w.limit", "in 1..=w.limit");
    let verdicts = judge_all(&bad_range);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved))
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
        )),
        "IncreasingTo distance reaches 0 at limit, so 1..=limit must reject: {:?}",
        observed_verdicts(&verdicts)
    );

    let slice_field = r#"
data Holder<'a> { items: @'a [u8]; }
machine drain<'a>(holder: Holder<'a>) -> u64
terminates by holder.items
 {
    transition holder.items.length > 0 {
        true -> drain(Holder { items: @holder.items[1..] }),
        false -> 0
    }
}
machine entry(bytes: @[u8]) -> u64 {
    drain(Holder { items: bytes })
}
"#;
    assert_all_accepted(slice_field, "slice record field default measure");
    assert_rank_rejected(
        &slice_field.replace("@holder.items[1..]", "holder.items"),
        "stalled slice record field measure",
    );

    let bounded_distance = r#"
machine scan(cursor: u64, limit: u64) -> u64
terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance
 {
    transition cursor < limit {
        true -> scan(cursor + 1, limit),
        false -> cursor
    }
}
machine entry() -> u64 {
    scan(0, 5)
}
"#;
    assert_all_accepted(bounded_distance, "BoundedDistance pair measure");
    assert_rank_rejected(
        &bounded_distance.replace("scan(cursor + 1, limit)", "scan(cursor, limit)"),
        "stalled BoundedDistance",
    );
}

#[test]
fn signed_measures_require_a_proved_floor_and_accept_bounded_ranges() {
    let source = r#"
machine countdown_signed(depth: i32, limit: i32) -> i32
requires depth >= 0 && depth <= limit
terminates by depth in 0..=limit
 {
    transition depth > 0 {
        true -> countdown_signed(depth - 1, limit),
        false -> 0
    }
}
machine entry() -> i32 {
    countdown_signed(4, 10)
}
"#;
    assert_all_accepted(source, "signed countdown with 0..=limit range");
    let negative_floor = r#"
machine countdown_neg(depth: i32) -> i32
requires depth >= -5 && depth <= 10
terminates by depth in -5..=10
 {
    transition depth > -5 {
        true -> countdown_neg(depth - 1),
        false -> 0
    }
}
machine entry() -> i32 {
    countdown_neg(2)
}
"#;
    assert_all_accepted(negative_floor, "signed countdown with -5..=10 floor");
    let missing_floor = source.replace(
        "requires depth >= 0 && depth <= limit",
        "requires depth <= limit",
    );
    let verdicts = judge_all(&missing_floor);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { unproved, .. })
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
        )),
        "signed countdown omitting lower floor must reject: {:?}",
        observed_verdicts(&verdicts)
    );
    assert_rank_rejected(
        &source.replace(
            "countdown_signed(depth - 1, limit)",
            "countdown_signed(depth, limit)",
        ),
        "signed countdown without descent",
    );
}

#[test]
fn address_measures_prove_descent_and_reject_non_descent() {
    let descending = r#"
machine walk_addr(addr: address, remaining: u64) -> address
requires embed(addr) >= embed(remaining)
terminates by addr
 {
    transition remaining > 0 {
        true -> walk_addr(addr - 1, remaining - 1),
        false -> addr
    }
}
machine entry(addr: address, remaining: u64) -> address
requires embed(addr) >= embed(remaining)
 {
    walk_addr(addr, remaining)
}
"#;
    assert_all_accepted(descending, "descending address measure");
    assert_rank_rejected(
        &descending.replace(
            "walk_addr(addr - 1, remaining - 1)",
            "walk_addr(addr, remaining - 1)",
        ),
        "stalled address measure",
    );

    let field_addr = r#"
data AddrState { addr: address; remaining: u64; }
machine walk_state(s: AddrState) -> address
requires embed(s.addr) >= embed(s.remaining)
terminates by s.addr
 {
    transition s.remaining > 0 {
        true -> walk_state(AddrState { addr: s.addr - 1, remaining: s.remaining - 1 }),
        false -> s.addr
    }
}
machine entry(addr: address, remaining: u64) -> address
requires embed(addr) >= embed(remaining)
 {
    walk_state(AddrState { addr: addr, remaining: remaining })
}
"#;
    assert_all_accepted(field_addr, "record field address measure");
    assert_rank_rejected(
        &field_addr.replace(
            "addr: s.addr - 1, remaining: s.remaining - 1",
            "addr: s.addr, remaining: s.remaining - 1",
        ),
        "stalled record field address measure",
    );
}

#[test]
fn width_generic_unsigned_and_bounded_signed_measures_check_under_width_proofs() {
    let judge_generic = |text: &str| {
        let typed = typed_with_ranking_catalog(text);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("width-generic ranked loop prepares");
        let entry = crate::tests::boundary_calls::entry(prepared.trees());
        let form = crate::lowering::elaborate_generic(prepared.trees(), entry)
            .expect("width-generic ranked loop elaborates");
        judge(Ok(form)).expect("width-generic ranked loop has valid reconstruction")
    };
    let unsigned = r#"
machine entry<const N: u64>(n: u<N>) -> u<N>
requires N > 0u64
terminates by n
 {
    transition n > 0 {
        true -> entry::<N>(n - 1),
        false -> n
    }
}
"#;
    assert!(
        matches!(judge_generic(unsigned), RouteVerdict::Accepted(_)),
        "width-generic u<N> countdown must be accepted: {:?}",
        judge_generic(unsigned)
    );
    let unsigned_no_width = unsigned.replace("requires N > 0u64", "");
    assert!(
        matches!(
            judge_generic(&unsigned_no_width),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::IntegerWidthPositive { .. }))
        ),
        "u<N> without N > 0 must reject on width positivity"
    );

    let signed = r#"
machine entry<const N: u64>(n: i<N>, limit: i<N>) -> i<N>
requires N > 1u64 && n >= 0 && n <= limit
terminates by n in 0..=limit
 {
    transition n > 0 {
        true -> entry::<N>(n - 1, limit),
        false -> n
    }
}
"#;
    assert!(
        matches!(judge_generic(signed), RouteVerdict::Accepted(_)),
        "width-generic i<N> bounded countdown must be accepted: {:?}",
        judge_generic(signed)
    );
    let signed_no_floor = signed.replace(
        "requires N > 1u64 && n >= 0 && n <= limit",
        "requires N > 1u64 && n <= limit",
    );
    assert!(
        matches!(
            judge_generic(&signed_no_floor),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
        ),
        "i<N> without lower floor must reject on ArrivalInvariant"
    );
}

#[test]
fn nested_machine_lexicographic_and_indexed_pure_call_measures_prove_and_reject() {
    let lex_nested = r#"
data Progress [copy] { outer: u64; inner: u64; }
measure Progress::Steps lexicographic { outer, inner }
machine count(progress: Progress) -> u64
terminates by progress -> Progress::Steps
requires progress.outer <= 1 && progress.inner <= 2
 {
    transition progress.inner > 0 {
        true -> step(progress),
        false -> next_row(progress)
    }
    machine step(progress: Progress) -> u64
    terminates by progress -> Progress::Steps
    requires progress.outer <= 1 && progress.inner > 0 && progress.inner <= 2
     {
        let next: Progress = Progress { outer: progress.outer, inner: progress.inner - 1 };
        transition { _ -> count(next) }
    }
    machine next_row(progress: Progress) -> u64
    terminates by progress -> Progress::Steps
    requires progress.outer <= 1 && progress.inner == 0
     {
        transition progress.outer > 0 {
            true -> count(Progress { outer: progress.outer - 1, inner: 2 }),
            false -> 0
        }
    }
}
machine entry() -> u64 {
    count(Progress { outer: 1, inner: 2 })
}
"#;
    assert_all_accepted(lex_nested, "nested-machine lexicographic measure");
    assert_rank_rejected(
        &lex_nested.replace("inner: progress.inner - 1", "inner: progress.inner - 0"),
        "nested-machine lexicographic non-descent",
    );

    let indexed_pure_call = r#"
data Remaining { values: [u64; 2]; }
machine complement(value: u64) -> u64
requires value <= 7
ensures result == 7 - value
 {
    7 - value
}
measure Remaining::Complement(value: u64) -> u64 { complement(value) }
machine count(remaining: @mutable Remaining, slot: u64) -> u64
terminates by remaining.values[slot] -> Remaining::Complement
requires slot < 2 && remaining.values[slot] <= 7
 {
    transition remaining.values[slot] < 7 {
        true -> forward(remaining, slot),
        false -> 0
    }
    machine forward(pending: @mutable Remaining, selected: u64) -> u64
    terminates by pending.values[selected] -> Remaining::Complement
    requires selected < 2 && pending.values[selected] < 7
     {
        pending.values[selected] = pending.values[selected] + 1;
        transition { _ -> count(pending, selected) }
    }
}
machine entry(remaining: @mutable Remaining, slot: u64) -> u64
requires slot < 2 && remaining.values[slot] <= 7
 {
    count(remaining, slot)
}
"#;
    assert_all_accepted(
        indexed_pure_call,
        "indexed array subject with pure-call declared measure",
    );
    assert_rank_rejected(
        &indexed_pure_call.replace(
            "pending.values[selected] = pending.values[selected] + 1;",
            "pending.values[selected] = pending.values[selected] + 0;",
        ),
        "indexed array pure-call non-descent",
    );

    let crashing_measure_callee = indexed_pure_call.replace(
        "ensures result == 7 - value\n {\n    7 - value",
        "ensures result == 7 - value\ncrashes Trap {\n    crash Trap;",
    );
    let verdicts = judge_all(&crashing_measure_callee);
    assert!(
        verdicts
            .iter()
            .any(|verdict| !matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "crashing callee in declared measure must be refused: {:?}",
        observed_verdicts(&verdicts)
    );
}

#[test]
fn nested_machine_signed_rank_and_indexed_array_call_requires() {
    let signed_rank = r#"
data Remaining { canary: u64; values: [u64; 2]; }
machine rank(value: u64) -> i8
requires value <= 7
ensures (result as i64) == 5i64 - (value as i64)
{ (5i64 - (value as i64)) as i8 }
measure Remaining::Complement(value: u64) -> i8 { rank(value) }
machine input(amount: u64) -> Remaining
ensures result.canary == 641 && result.values[0] == amount && result.values[1] == amount
{ Remaining { canary: 641, values: [amount, amount] } }
machine count(remaining: @mutable Remaining, slot: u64) -> u64
terminates by remaining.values[slot] -> Remaining::Complement in -128..=127
requires slot < 2 && remaining.values[slot] >= 4 && remaining.values[slot] <= 7
 {
    transition remaining.values[slot] < 7 {
        true -> forward(remaining, slot),
        false -> remaining.canary
    }
    machine forward(pending: @mutable Remaining, selected: u64) -> u64
    terminates by pending.values[selected] -> Remaining::Complement in -128..=127
    requires selected < 2 && pending.values[selected] >= 4 && pending.values[selected] < 7
     {
        pending.values[selected] = pending.values[selected] + 1;
        transition { _ -> count(pending, selected) }
    }
}
machine entry(active: bool, second: bool) -> u64 {
    let amount: u64 = match active { true -> 4, false -> 7 };
    let slot: u64 = match second { true -> 1, false -> 0 };
    mutable direct: Remaining = Remaining { canary: 641, values: [amount, amount] };
    let a: u64 = count(@mutable direct, slot);
    mutable returned: Remaining = input(amount);
    let b: u64 = count(@mutable returned, slot);
    transition a == 641 && b == 641 { true -> 0, false -> 1 }
}
"#;
    assert_all_accepted(signed_rank, "nested-machine signed rank with indexed array");
    assert_rank_rejected(
        &signed_rank.replace(
            "pending.values[selected] = pending.values[selected] + 1;",
            "pending.values[selected] = pending.values[selected] + 0;",
        ),
        "nested-machine signed rank non-descent",
    );
}

#[test]
fn boundary_provider_lexicographic_non_descent_rejects_without_foreign_identity() {
    let invalid_target_body = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Progress [copy] { outer: u64; inner: u64; canary: u64; }
measure Progress::Steps lexicographic { outer, inner }
machine count(counter: @mutable u64, progress: Progress) crashes? Trap
terminates by progress -> Progress::Steps
requires progress.outer <= 1 && progress.inner <= 2
{
    transition progress.inner > 0 {
        true -> step(counter, progress),
        false -> next_row(counter, progress)
    }
    machine step(counter: @mutable u64, progress: Progress) crashes? Trap
    terminates by progress -> Progress::Steps
    requires progress.outer <= 1 && progress.inner > 0 && progress.inner <= 2
    {
        $counter = (($counter as u64 + |numeric_policy|::Wrapping) + 1) as u64;
        let next: Progress = Progress { outer: progress.outer, inner: progress.inner - 0, canary: progress.canary };
        transition { _ -> count(counter, next) }
    }
    machine next_row(counter: @mutable u64, progress: Progress) crashes? Trap
    terminates by progress -> Progress::Steps
    requires progress.outer <= 1 && progress.inner == 0
    {
        transition progress.outer > 0 {
            true -> count(counter, Progress { outer: progress.outer - 1, inner: 2, canary: progress.canary }),
            false -> done(progress.canary)
        }
    }
    machine done(canary: u64) crashes? Trap {
        transition canary == 641 { true -> finish(), false -> bad() }
    }
    machine finish() {}
    machine bad() crashes? Trap { crash Trap; }
}
boundary trait Hosted { machine perform(counter: @mutable u64, active: bool) reaches none crashes? Trap; }
HostedBody satisfies Hosted {
    machine perform(counter: @mutable u64, active: bool) crashes? Trap { let progress: Progress = match active { true -> Progress { outer: 1, inner: 2, canary: 641 }, false -> Progress { outer: 0, inner: 0, canary: 641 } }; count(counter, progress); }
}
machine entry() crashes? Trap {
    mutable counter: u64 = 3;
    Hosted::perform(@mutable counter, true);
    let traversed: bool = counter == 7;
    Hosted::perform(@mutable counter, false);
    transition traversed && counter == 7 { true -> done(), false -> bad() }
    machine done() {} machine bad() crashes? Trap { crash Trap; }
}
"#;
    let typed = crate::prepare_fixture(typed_with_ranking_catalog(invalid_target_body));
    let entry = crate::tests::boundary_calls::entry(typed.trees());
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower");
    if let terminal_check_tables::compilation::TerminalCompilation::Prepared(ref p) =
        prepared.program
    {
        for (i, w) in p.witnesses.iter().enumerate() {
            assert!(w.is_ok(), "witness[{i}] failed in Stage 05: {w:?}");
        }
    }
    let verdicts = crate::judge_compilation(prepared.program);
    assert!(
        verdicts.iter().all(|verdict| !matches!(
            verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.reason == RefusalReason::ForeignIdentity
        )),
        "invalid boundary provider lexicographic rank must not fail with ForeignIdentity: {:?}",
        observed_verdicts(&verdicts)
    );
}

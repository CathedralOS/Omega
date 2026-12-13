//! A Product driver settles provider defaults and supplies by reading only
//! the lowered closure of each roster it tries, and lowers the rest of the
//! roster it keeps. Stage 05 therefore lowers a roster in two steps:
//! `lower_roster_closure` reads the closure and lists the conformance rows it
//! owes, and `complete` prepares those witnesses. These tests pin that the
//! closure is readable before completion, that a discarded closure hands its
//! roster back unchanged, and that completion still prepares every witness
//! the roster owes.

#[path = "../../../03_check/06_lowered-program-to-checked-program/tests/support/source_handoff.rs"]
mod program;

use lowered_source_publication::source_roster::SourceCompilationRoster;
use program::{PACKAGE, Program};
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::test_support::lowering::{RosterClosureLowering, lower};
use terminal_check_tables::compilation::TerminalCompilation;

/// One conformance of the package: `Twice::double` must refine `Doubling`'s
/// requirement, which is one witness the package owes whether or not `main`
/// calls it.
const CONFORMANCE: &str = "trait Doubling {
    machine double(x: u8) -> u8 requires x < 100u8;
}
Twice satisfies Doubling {
    machine double(x: u8) -> u8 requires x < 100u8 { x + x }
}
machine main() -> u8 { 1u8 }
";

fn roster(program: &Program) -> SourceCompilationRoster {
    SourceCompilationRoster {
        entries: vec![program.machine_symbol("main")],
        subject: Some(PackageKeyIdentity::from_digest(PACKAGE).unwrap()),
        ..Default::default()
    }
}

#[test]
fn a_roster_closure_is_read_before_its_witnesses_are_prepared() {
    let program = Program::of(CONFORMANCE);
    let roster = roster(&program);
    let closure = lower(RosterClosureLowering {
        owner: &program.prepared,
        roster: roster.clone(),
    })
    .unwrap();
    let elaboration = closure
        .closure()
        .expect("the closure lowers before any witness is prepared");
    let main = program.machine_symbol("main");
    assert!(
        elaboration
            .machines
            .iter()
            .any(|(_, symbol)| *symbol == main)
    );
    // Settlement that asks for another roster gets this one back as it was.
    assert_eq!(
        format!("{:?}", closure.into_roster()),
        format!("{roster:?}")
    );
}

#[test]
fn completing_a_roster_closure_prepares_every_witness_the_roster_owes() {
    let program = Program::of(CONFORMANCE);
    let closure = lower(RosterClosureLowering {
        owner: &program.prepared,
        roster: roster(&program),
    })
    .unwrap();
    let lowered = closure.complete();
    let TerminalCompilation::Prepared(prepared) = lowered.program() else {
        panic!("the roster binds no callable shape that could fail to form")
    };
    assert!(prepared.closure.is_ok());
    assert_eq!(prepared.witnesses.len(), 1);
    assert!(prepared.witnesses.iter().all(Result::is_ok));
    assert!(lowered.source().roster.is_some());
}

#[test]
fn modular_witness_uses_callee_headers_without_lowering_transitive_bodies() {
    let procedure = "machine helper(x: u8) requires x < 100u8 { transitive(x); }";
    let trapping_procedure =
        "machine helper(x: u8) requires x < 100u8 crashes? Trap { transitive(x); }";
    let scalar = "machine helper(x: u8) -> u8 requires x < 100u8 { transitive(x); x }";
    let scalar_with_guarantee =
        "machine helper(x: u8) -> u8 requires x < 100u8 ensures result == x { transitive(x); x }";
    for (helper, call, crash_body, expects_trap, guarantees) in [
        (
            procedure,
            "helper(x); x",
            "let value: u8 = x + 1u8;",
            false,
            0,
        ),
        (trapping_procedure, "helper(x); x", "crash Trap;", true, 0),
        (scalar, "helper(x)", "", false, 0),
        (scalar_with_guarantee, "helper(x)", "", false, 1),
    ] {
        let crashes = if expects_trap { "crashes? Trap" } else { "" };
        let program = Program::of(&format!(
            "trait Check {{
                 machine run(x: u8) -> u8 requires x > 0u8, x < 100u8 {crashes};
             }}
             machine transitive(x: u8) requires x < 100u8 {crashes} {{ {crash_body} }}
             {helper}
             Impl satisfies Check {{
                 machine run(x: u8) -> u8 requires x > 0u8, x < 100u8 {crashes} {{ {call} }}
             }}
             machine main() -> u8 {{ 1u8 }}"
        ));
        let closure = lower(RosterClosureLowering {
            owner: &program.prepared,
            roster: roster(&program),
        })
        .unwrap();
        let closure_ref = closure.closure().expect("closure must lower");
        let helper = program.machine_symbol("helper");
        let transitive = program.machine_symbol("transitive");
        assert!(closure_ref.machines.iter().any(|(_, sym)| *sym == helper));
        assert!(
            closure_ref
                .machines
                .iter()
                .any(|(_, sym)| *sym == transitive)
        );

        let lowered = closure.complete();
        let TerminalCompilation::Prepared(prepared) = lowered.program() else {
            panic!("the roster binds no callable shape that could fail to form");
        };
        assert_eq!(prepared.witnesses.len(), 1);
        let witness = prepared.witnesses[0]
            .as_ref()
            .expect("modular witness must lower cleanly");
        assert!(
            witness.machines.iter().all(|(_, sym)| *sym != transitive),
            "modular witness must not lower transitive callees"
        );
        let helper_id = witness
            .machines
            .iter()
            .find_map(|(id, sym)| (*sym == helper).then_some(id))
            .expect("witness retains direct callee header");
        assert!(
            witness.requirements.contains(&helper_id),
            "direct closed callee must be stubbed as a bodyless requirement"
        );
        let helper_machine = witness
            .module
            .machine(helper_id)
            .expect("stubbed helper machine");
        assert!(
            helper_machine.blocks.is_empty(),
            "stubbed helper must carry no lowered blocks"
        );
        assert_eq!(
            helper_machine.contract.ensures.len(),
            guarantees,
            "a scalar callee's header keeps only its written guarantees"
        );
        let has_trap = helper_machine
            .declared_crash_routes
            .as_ref()
            .is_some_and(|routes| {
                routes
                    .iter()
                    .any(|bucket| bucket.cause == semantic_vocabulary::CrashCause::Trap)
            });
        assert_eq!(has_trap, expects_trap);
    }
}

#[test]
fn mutable_witness_callees_keep_narrow_write_frames() {
    for (assignment, summary) in [
        ("$pair = Pair { first: 1u8, second: 2u8 };", true),
        ("pair.first = 1u8;", false),
    ] {
        let program = Program::of(&format!(
            "public data Pair {{ first: u8; second: u8; }}
             trait Fill {{ machine fill(pair: @mutable Pair); }}
             public machine update(pair: @mutable Pair) {{ {assignment} }}
             Impl satisfies Fill {{
                 machine fill(pair: @mutable Pair) {{ update(@mutable $pair); }}
             }}
             machine main() {{}}"
        ));
        let closure = lower(RosterClosureLowering {
            owner: &program.prepared,
            roster: roster(&program),
        })
        .unwrap();
        let lowered = closure.complete_with_mutable_stubs();
        let TerminalCompilation::Prepared(prepared) = lowered.program() else {
            panic!("the mutable witness must form")
        };
        let witness = prepared.witnesses[0].as_ref().unwrap();
        let callee = witness
            .machines
            .iter()
            .find_map(|(id, &symbol)| (symbol == program.machine_symbol("update")).then_some(id))
            .expect("the witness calls update");
        let header = witness.module.machine(callee).unwrap();
        assert!(witness.requirements.contains(&callee));
        assert!(header.blocks.is_empty());
        assert!(header.contract.published_writes.is_none());
        let link = witness
            .root_witness_callees
            .iter()
            .find(|link| link.requirement == callee);
        assert_eq!(link.is_none(), summary, "{assignment}");
        if let Some(link) = link {
            let root = prepared.closure.as_ref().unwrap();
            assert_eq!(
                root.machines.get(link.body),
                Some(&program.machine_symbol("update"))
            );
            assert!(!root.module.machine(link.body).unwrap().blocks.is_empty());
            assert!(link.declaration.is_some());
            let main = root
                .machines
                .iter()
                .find_map(|(id, &symbol)| (symbol == program.machine_symbol("main")).then_some(id))
                .unwrap();
            let mut mismatched = prepared.clone();
            mismatched.witnesses[0]
                .as_mut()
                .unwrap()
                .root_witness_callees[0]
                .body = main;
            use source_compiler::test_support::checking::{CompilationRefusal, judge_compilation};
            let verdicts = judge_compilation(TerminalCompilation::Prepared(mismatched));
            assert!(verdicts.iter().any(|verdict| matches!(verdict,
                Err(CompilationRefusal::Elaboration(refusal))
                    if refusal.detail.contains("witness helper does not match a checked root body")
            )));
        }
    }
}

#[test]
fn mutable_witness_helper_commits_to_service_identities_across_rosters() {
    use source_compiler::test_support::checking::{
        CompilationRefusal, RouteVerdict, judge_compilation,
    };

    // The root encounters Storage first. The witness learns about Display
    // before Storage. Both rows still publish the same two services.
    let source = "boundary trait Display {}
         boundary trait Storage {}
         public data Pair { first: u8; second: u8; }
         public machine read_metadata() reaches Storage {}
         trait Fill {
             machine fill(pair: @mutable Pair) reaches Display + Storage;
         }
         public machine update(pair: @mutable Pair) reaches Display + Storage {
             pair.first = 1u8;
         }
         Painter satisfies Fill {
             machine fill(pair: @mutable Pair) reaches Display + Storage {
                 update(@mutable $pair);
             }
         }
         machine main() reaches Storage { read_metadata(); }";
    let program = Program::of(source);
    let closure = lower(RosterClosureLowering {
        owner: &program.prepared,
        roster: roster(&program),
    })
    .unwrap();
    let lowered = closure.complete_with_mutable_stubs();
    let TerminalCompilation::Prepared(prepared) = lowered.program() else {
        panic!("expected an implementation witness")
    };
    let witness = prepared.witnesses[0].as_ref().unwrap();
    let root = prepared.closure.as_ref().unwrap();
    let link = witness.root_witness_callees.first().unwrap();
    let header = witness.module.machine(link.requirement).unwrap();
    let concrete = root.module.machine(link.body).unwrap();
    let names = |module: &terminal_psi::TerminalModule,
                 services: &[semantic_vocabulary::ServiceId]| {
        services
            .iter()
            .map(|service| {
                let row = module.service(*service).unwrap();
                module.identities.text(row.identity).unwrap().to_owned()
            })
            .collect::<Vec<_>>()
    };
    let header_names = names(&witness.module, &header.published_service_ceiling);
    let body_names = names(&root.module, &concrete.published_service_ceiling);
    assert_eq!(body_names.len(), 2);
    assert_eq!(
        header_names,
        body_names.into_iter().rev().collect::<Vec<_>>()
    );
    let verdicts = judge_compilation(TerminalCompilation::Prepared(prepared.clone()));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "equivalent helper reaches were rejected: {verdicts:?}"
    );

    // Replace only the commitment with one computed for a different service.
    let different = Program::of(&source.replace("Display", "Printer"));
    let other = different.machine("update").declaration.as_ref().unwrap();
    let mut changed = prepared.clone();
    let link = &mut changed.witnesses[0].as_mut().unwrap().root_witness_callees[0];
    link.declaration.as_mut().unwrap().contract = other.contract;
    let verdicts = judge_compilation(TerminalCompilation::Prepared(changed));
    assert!(verdicts.iter().any(|verdict| matches!(
        verdict,
        Err(CompilationRefusal::Elaboration(refusal))
            if refusal.reason == terminal_check_tables::RefusalReason::ForeignIdentity
    )));
}

#[test]
fn mutable_witness_callee_with_field_contract_passes_despite_reordered_structural_ids() {
    use source_compiler::test_support::checking::{
        CompilationRefusal, RouteVerdict, judge_compilation,
    };

    // `Extra` appears only in `use_extra` (a public root entry declared before
    // `update`), so the root closure allocates `Extra`'s fields before `Pair`'s
    // while the witness allocates `Pair` alone, giving `Pair.first` different
    // `StructuralFieldId`s in root vs witness.
    let program = Program::of(
        "public data Extra { a: u8; b: u8; c: u8; }
         public data Pair { first: u8; second: u8; }
         public machine use_extra(e: Extra) -> u8 { e.a }
         trait Fill {
             machine fill(pair: @mutable Pair)
             requires pair.first < 100u8
             ensures pair.first < 200u8;
         }
         public machine update(pair: @mutable Pair)
         requires pair.first < 100u8
         ensures pair.first < 200u8 {
             pair.first = pair.first + 1u8;
         }
         Impl satisfies Fill {
             machine fill(pair: @mutable Pair)
             requires pair.first < 100u8
             ensures pair.first < 200u8 {
                 update(@mutable $pair);
             }
         }
         machine main() -> u8 {
             use_extra(Extra { a: 1u8, b: 2u8, c: 3u8 })
         }",
    );
    let closure = lower(RosterClosureLowering {
        owner: &program.prepared,
        roster: roster(&program),
    })
    .unwrap();
    let lowered = closure.complete_with_mutable_stubs();
    let TerminalCompilation::Prepared(prepared) = lowered.program() else {
        panic!("the mutable witness must form")
    };
    let witness = prepared.witnesses[0].as_ref().unwrap();
    let root = prepared.closure.as_ref().unwrap();
    let link = witness
        .root_witness_callees
        .first()
        .expect("narrow mutable helper must link to its checked root body");
    let header = witness.module.machine(link.requirement).unwrap();
    let concrete = root.module.machine(link.body).unwrap();
    // Confirm the test exercises different local StructuralFieldIds in root vs witness.
    assert_ne!(header.contract.requires, concrete.contract.requires);

    // Positive: Stage 06 accepts on the first pass without a mutable-stub retry.
    let verdicts = judge_compilation(TerminalCompilation::Prepared(prepared.clone()));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "witness with reordered structural field IDs must pass: {verdicts:?}"
    );

    // Negative twin: tampering the witness header's ensures field must still refuse.
    let mut tampered = prepared.clone();
    let witness_mut = tampered.witnesses[0].as_mut().unwrap();
    let pair_decl = witness_mut
        .module
        .types
        .structural_types
        .iter()
        .find(|ty| {
            witness_mut
                .module
                .identities
                .text(ty.identity)
                .is_some_and(|s| s.contains("Pair"))
        })
        .unwrap();
    let second_field = pair_decl
        .shape
        .record_fields()
        .unwrap()
        .iter()
        .find(|f| witness_mut.module.identities.text(f.identity) == Some("second"))
        .unwrap()
        .id;
    let header_mut = witness_mut
        .module
        .machines
        .iter_mut()
        .find(|m| m.id == link.requirement)
        .unwrap();
    let semantic_vocabulary::Proposition::LessThan(
        semantic_vocabulary::ScalarTerm::IntegerField { path, .. },
        _,
    ) = &mut header_mut.contract.ensures[0].proposition
    else {
        panic!("expected LessThan over IntegerField in update ensures");
    };
    path[0] = semantic_vocabulary::CanonicalStructuralPathSegment::Field(second_field);

    let bad_verdicts = judge_compilation(TerminalCompilation::Prepared(tampered));
    assert!(
        bad_verdicts.iter().any(|verdict| matches!(
            verdict,
            Err(CompilationRefusal::Elaboration(refusal))
                if refusal.reason == terminal_check_tables::RefusalReason::ForeignIdentity
        )),
        "tampered field contract must still be refused: {bad_verdicts:?}"
    );

    // Negative twin 2: tampering the witness link's contract commitment must
    // fail `check_root_callees` against the checked root body.
    let mut bad_link = prepared.clone();
    let witness_link = &mut bad_link.witnesses[0].as_mut().unwrap().root_witness_callees[0];
    witness_link.declaration.as_mut().unwrap().contract[0] ^= 1;
    let bad_link_verdicts = judge_compilation(TerminalCompilation::Prepared(bad_link));
    assert!(
        bad_link_verdicts.iter().any(|verdict| matches!(
            verdict,
            Err(CompilationRefusal::Elaboration(refusal))
                if refusal.detail.contains("witness helper does not match a checked root body")
        )),
        "tampered link contract commitment must fail check_root_callees: {bad_link_verdicts:?}"
    );
}

#[test]
fn bodyless_mutable_slice_callee_preserves_view_extent_while_struct_holder_invalidates() {
    use source_compiler::test_support::checking::{RouteVerdict, judge_compilation};

    // Positive: a bodyless mutable slice helper (`@mutable [u8]`) may mutate
    // elements, never the caller's slice descriptor length (`out_line.length`).
    let positive = Program::of(
        "trait Reader {
             machine read(out_line: @mutable [u8]) -> u64
             ensures result <= out_line.length;
         }
         public machine fill(out_line: @mutable [u8], cap: u64) -> u64
         requires cap == out_line.length
         ensures result <= cap {
             transition cap > 0u64 {
                 true -> { out_line[0u64] = 65u8; 1u64 },
                 false -> 0u64
             }
         }
         Impl satisfies Reader {
             machine read(out_line: @mutable [u8]) -> u64
             ensures result <= out_line.length {
                 let cap: u64 = out_line.length;
                 fill(out_line, cap)
             }
         }
         machine main() -> u64 { 0u64 }",
    );
    let closure = lower(RosterClosureLowering {
        owner: &positive.prepared,
        roster: roster(&positive),
    })
    .unwrap();
    let lowered = closure.complete_with_mutable_stubs();
    let TerminalCompilation::Prepared(prepared) = lowered.program() else {
        panic!("the slice witness must form")
    };
    let witness = prepared.witnesses[0].as_ref().unwrap();
    let fill = witness
        .machines
        .iter()
        .find_map(|(id, &sym)| (sym == positive.machine_symbol("fill")).then_some(id))
        .expect("witness calls fill");
    assert!(witness.module.machine(fill).unwrap().blocks.is_empty());
    let verdicts = judge_compilation(TerminalCompilation::Prepared(prepared.clone()));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "bodyless @mutable [u8] callee must preserve out_line.length: {verdicts:?}"
    );

    // Negative twin: a `@mutable` record holding a slice field can replace
    // the descriptor itself, so a bodyless requirement must NOT preserve `h.buf.length`.
    let negative = Program::of(
        "public data Holder<'a> { buf: @'a mutable [u8]; }
         trait Mutate {
             machine mutate<'a>(h: @mutable Holder<'a>, cap: u64) -> u64
             requires cap == h.buf.length
             ensures result <= cap;
         }
         machine caller<'a, M: Mutate>(h: @mutable Holder<'a>) -> u64
         ensures result <= h.buf.length {
             let cap: u64 = h.buf.length;
             M::mutate(h, cap)
         }
         machine main() -> u64 { 0u64 }",
    );
    let mut neg_roster = roster(&negative);
    neg_roster.entries.push(negative.machine_symbol("caller"));
    let neg_closure = lower(RosterClosureLowering {
        owner: &negative.prepared,
        roster: neg_roster,
    })
    .unwrap();
    let neg_lowered = neg_closure.complete();
    let neg_verdicts = judge_compilation(neg_lowered.program().clone());
    assert!(
        neg_verdicts
            .iter()
            .any(|verdict| !matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "bodyless @mutable Holder callee must invalidate h.buf.length: {neg_verdicts:?}"
    );
}

#[test]
fn concrete_witness_retry_unstubs_only_listed_witnesses() {
    for workers in [1, 4] {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(check_witness_order);
    }
}

fn check_witness_order() {
    use prepared_typed_trees_to_lowered_program::RosterConcreteWitnessLowering;

    let program = Program::of(
        "public data Pair { first: u8; second: u8; }
         trait FillA { machine fill_a(pair: @mutable Pair); }
         trait FillB { machine fill_b(pair: @mutable Pair); }
         trait FillC { machine fill_c(pair: @mutable Pair); }
         trait FillD { machine fill_d(pair: @mutable Pair); }
         public machine update(pair: @mutable Pair) { pair.first = 1u8; }
         ImplA satisfies FillA {
             machine fill_a(pair: @mutable Pair) { update(@mutable $pair); }
         }
         ImplB satisfies FillB {
             machine fill_b(pair: @mutable Pair) { update(@mutable $pair); }
         }
         ImplC satisfies FillC {
             machine fill_c(pair: @mutable Pair) { update(@mutable $pair); }
         }
         ImplD satisfies FillD {
             machine fill_d(pair: @mutable Pair) { update(@mutable $pair); }
         }
         machine main() {}",
    );
    let update = program.machine_symbol("update");
    for concrete in [vec![], vec![1], vec![3, 0], vec![0, 1, 2, 3]] {
        let lowered = lower(RosterConcreteWitnessLowering {
            owner: program.prepared.clone(),
            roster: roster(&program),
            concrete_witnesses: concrete.clone(),
        })
        .unwrap();
        let TerminalCompilation::Prepared(prepared) = lowered.program() else {
            panic!("expected prepared compilation");
        };
        assert_eq!(prepared.witnesses.len(), 4);
        for (index, witness) in prepared.witnesses.iter().enumerate() {
            let witness = witness.as_ref().unwrap();
            let callee = witness
                .machines
                .iter()
                .find_map(|(id, &symbol)| (symbol == update).then_some(id))
                .expect("every witness calls update");
            assert_eq!(
                !witness.module.machine(callee).unwrap().blocks.is_empty(),
                concrete.contains(&index),
                "witness {index} for concrete rows {concrete:?}"
            );
        }
    }
}

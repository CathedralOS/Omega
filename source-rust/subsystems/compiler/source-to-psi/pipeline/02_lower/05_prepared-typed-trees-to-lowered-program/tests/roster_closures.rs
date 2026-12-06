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

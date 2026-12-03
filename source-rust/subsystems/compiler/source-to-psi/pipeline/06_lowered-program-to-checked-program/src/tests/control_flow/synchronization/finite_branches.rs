//! Finite branch fan-out with independent atomic cells. Timings below start
//! after publication and cover the same synchronization check used at admission.
use super::{expect_unproved_progress_at, reject_deadlock};
use crate::RouteVerdict;
use crate::tests::build_purpose::{judge_build, judge_build_published};
use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;
use terminal_semantics::synchronization::{ProgressScope, private_wait_failure};

#[derive(Clone, Copy, Debug)]
enum Branch {
    Call,
    Inline,
}

const CELL: &str = "data Cell { word:AtomicU32; }";
const WRITE: &str = "machine write(cell:@Cell, flag:bool) terminates? {
    transition flag { true -> set(cell), _ -> clear(cell) }
    machine set(cell:@Cell) terminates? { cell.word.store(1,Publish); }
    machine clear(cell:@Cell) terminates? { cell.word.store(0,Publish); }
}";
const AWAIT_CLEAR: &str = "machine await_clear(cell:@Cell) terminates? {
    let observed:u32=cell.word.load(Receive);
    transition observed == 1 { true -> await_clear(cell), _ -> done() }
    machine done() {}
}";

fn independent_cells(count: usize, gate: Option<u32>, branch: Branch) -> String {
    let mut source = String::from(CELL);
    if matches!(branch, Branch::Call) {
        source.push_str(WRITE);
    }
    let tail = gate.map(|value| {
        source.push_str(AWAIT_CLEAR);
        format!("let mutable gate:Cell; gate.word.store({value},Publish); await_clear(@gate);")
    });
    entry_with_branches(source, count, branch, "", tail.as_deref().unwrap_or(""))
}

fn entry_with_branches(
    mut source: String,
    count: usize,
    branch: Branch,
    before: &str,
    after: &str,
) -> String {
    source.push_str("machine build_entry(");
    for index in 0..count {
        if index != 0 {
            source.push(',');
        }
        write!(source, "flag{index}:bool").unwrap();
    }
    source.push_str(") terminates? {");
    source.push_str(before);
    for index in 0..count {
        write!(source, "let mutable cell{index}:Cell;").unwrap();
        match branch {
            Branch::Call => write!(source, "write(@cell{index},flag{index});"),
            Branch::Inline => write!(
                source,
                "let mark{index}:u32 = match flag{index} {{ true -> 1, false -> 0 }};
                 cell{index}.word.store(mark{index},Publish);"
            ),
        }
        .unwrap();
        write!(
            source,
            "let observed{index}:u32=cell{index}.word.load(Receive);"
        )
        .unwrap();
    }
    source.push_str(after);
    source.push('}');
    source
}

#[test]
fn independent_branches_preserve_a_later_private_wait() {
    reject_deadlock(&independent_cells(16, Some(1), Branch::Call));
    for gate in [None, Some(0)] {
        assert!(matches!(
            judge_build(&independent_cells(16, gate, Branch::Call)).unwrap(),
            RouteVerdict::Accepted(_)
        ));
    }
}

#[test]
fn inline_branches_preserve_earlier_borrows_and_separate_later_choices() {
    let program = |tail| {
        entry_with_branches(
            format!("{CELL} {AWAIT_CLEAR} data Choice<'s> {{ cell: @'s Cell; }}"),
            40,
            Branch::Inline,
            "let mutable left:Cell; let mutable right:Cell;
         left.word.store(1,Publish); right.word.store(1,Publish);
         let first:Choice = match flag0 {
             true -> Choice { cell:@left }, false -> Choice { cell:@right }
         };",
            tail,
        )
    };
    reject_deadlock(&program("await_clear(first.cell);"));
    let released = program("first.cell.word.store(0,Publish); await_clear(first.cell);");
    assert!(matches!(
        judge_build(&released).unwrap(),
        RouteVerdict::Accepted(_)
    ));

    let overlap = program(
        "let second:Choice = match flag39 {
             true -> Choice { cell:@left }, false -> Choice { cell:@right }
         }; second.cell.word.store(0,Publish); await_clear(first.cell);",
    );
    expect_unproved_progress_at(&overlap, "await_clear");
}

#[test]
#[ignore = "timing benchmark, run with --ignored --nocapture"]
fn finite_branch_timing() {
    for count in [8, 32, 128, 256] {
        for (gate, branch) in [
            (None, Branch::Call),
            (Some(0), Branch::Call),
            (None, Branch::Inline),
            (Some(0), Branch::Inline),
        ] {
            let source = independent_cells(count, gate, branch);
            let RouteVerdict::Accepted(accepted) =
                judge_build_published(&source, &[], terminal_codec::TerminalPublication::Portable)
                    .unwrap()
            else {
                panic!("benchmark source must pass");
            };
            let publication = accepted.publish().unwrap();
            let bytes = publication.artifact.to_bytes();
            let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            let module = saved.semantic_module();
            let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
                panic!("expected checked machine entry");
            };
            let mut samples = [std::time::Duration::ZERO; 11];
            for sample in &mut samples {
                let started = Instant::now();
                let failure = private_wait_failure(
                    black_box(module),
                    entry,
                    ProgressScope::Executable,
                    |_| None,
                );
                *sample = started.elapsed();
                assert!(black_box(failure).is_none());
            }
            samples.sort_unstable();
            eprintln!(
                "branches={count} shape={branch:?} reachable_wait={} median={:?}",
                gate.is_some(),
                samples[samples.len() / 2]
            );
        }
    }
}

#[test]
fn complementary_branches_release_the_same_private_wait() {
    let source = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            cell.word.store(1, Publish);
            let enabled: bool = input == 0;
            match enabled {{ true -> {{ cell.word.store(0, Publish); }}, false -> {{}}, }};
            match enabled {{ true -> {{}}, false -> {{ cell.word.store(0, Publish); }}, }};
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&source, 0);
    super::execute_with_input(&source, 1);
    let incomplete = source.replace(
        "true -> {}, false -> { cell.word.store(0, Publish); }",
        "true -> { cell.word.store(0, Publish); }, false -> {}",
    );
    expect_unproved_progress_at(&incomplete, "await_clear");
    let independent = source.replace(
        "match enabled { true -> {}, false ->",
        "match input == 1 { true -> {}, false ->",
    );
    expect_unproved_progress_at(&independent, "await_clear");
}

#[test]
fn atomic_updates_keep_the_condition_that_supplied_each_word() {
    let source = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let first: bool = input == 0;
            match first {{ true -> {{ cell.word.store(1, Publish); }}, false -> {{}}, }};
            let _: u32 = cell.word.fetch_xor(1u32, ReceivePublish);
            match first {{ true -> {{}}, false -> {{ cell.word.store(0, Publish); }}, }};
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&source, 0);
    super::execute_with_input(&source, 1);
    let blocked = source.replace("fetch_xor(1u32", "fetch_xor(0u32");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn wait_checks_each_word_returned_by_a_branch() {
    let source = format!(
        "{CELL} {AWAIT_CLEAR}
        machine choose(enabled: bool) -> u32 {{
            match enabled {{ true -> 0u32, false -> 2u32 }}
        }}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            cell.word.store(choose(input == 0), Publish);
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&source, 0);
    super::execute_with_input(&source, 1);
    let blocked = source.replace("false -> 2u32", "false -> 1u32");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn wait_checks_each_possible_comparison_argument() {
    let source = format!(
        "{CELL}
        machine wait(cell: @Cell, pivot: u32) terminates? {{
            transition cell.word.load(Receive) == pivot {{
                true -> wait(cell, pivot), _ -> done()
            }}
            machine done() {{}}
        }}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            cell.word.store(1u32, Publish);
            let pivot: u32 = match input == 0 {{ true -> 0u32, false -> 2u32 }};
            wait(@cell, pivot);
        }}"
    );
    super::execute_with_input(&source, 0);
    super::execute_with_input(&source, 1);
    let blocked = source.replace("false -> 2u32", "false -> 1u32");
    expect_unproved_progress_at(&blocked, "wait");
}

#[test]
fn a_private_atomic_update_reads_the_word_supplied_on_its_branch() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let enabled: bool = input == 0;
            let prior: u32 = match enabled {{ true -> 0u32, false -> 1u32 }};
            let operand: u32 = match enabled {{ true -> 0u32, false -> 3u32 }};
            cell.word.store(prior, Publish);
            let _: u32 = cell.word.fetch_xor(operand, ReceivePublish);
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&safe, 0);
    super::execute_with_input(&safe, 1);
    let blocked = safe.replace("false -> 3u32", "false -> 0u32");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn a_single_exchange_joins_the_possible_residents_of_each_outcome() {
    let safe = format!(
        "use {{omega}}/language/core/layout.omg;
        {CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let enabled: bool = input == 0;
            let initial: u32 = match enabled {{ true -> 3u32, false -> 5u32 }};
            let proposal: u32 = match enabled {{ true -> 2u32, false -> 1u32 }};
            cell.word.store(initial, Publish);
            let _: |layout|::AtomicTryExchangeOnceOutcome<u32> =
                cell.word.try_exchange_once(3u32, proposal, ReceivePublish, Receive);
            await_clear(@cell);
        }}"
    );
    for input in [0, 1] {
        super::execute_published_with_input(super::judge_with_atomic_layout(&safe), input);
    }
    let blocked = safe.replace("true -> 2u32", "true -> 1u32");
    super::assert_unproved_progress_at(
        super::judge_with_atomic_layout(&blocked),
        &blocked,
        "await_clear",
    );
}

#[test]
fn computing_a_private_flag_preserves_feasible_operand_pairs() {
    let source = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let enabled: bool = input == 0;
            let left: u32 = match enabled {{ true -> 0u32, false -> 1u32 }};
            let right: u32 = match enabled {{ true -> 0u32, false -> 3u32 }};
            cell.word.store(left ^ right, Publish);
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&source, 0);
    super::execute_with_input(&source, 1);
    let blocked = source.replace("false -> 3u32", "false -> 0u32");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn a_computed_branch_releases_the_flag_on_its_blocking_path() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let enabled: bool = input == 0;
            let flag: u32 = match enabled {{ true -> 1u32, false -> 0u32 }};
            let mask: u32 = match enabled {{ true -> 1u32, false -> 2u32 }};
            cell.word.store(flag, Publish);
            match (flag ^ mask) == 0u32 {{
                true -> {{ cell.word.store(0u32, Publish); }}, false -> {{}},
            }};
            await_clear(@cell);
        }}"
    );
    super::execute_with_input(&safe, 0);
    super::execute_with_input(&safe, 1);
    let blocked = safe.replace("(flag ^ mask) == 0u32", "(flag ^ mask) == 2u32");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn a_comparison_selected_on_one_path_can_only_skip_an_optional_release() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input: u32) terminates? {{
            let mutable cell: Cell;
            let held: bool = input == 0;
            let extra: bool = input == 1;
            let initial: u32 = match held {{ true -> 1u32, false -> 0u32 }};
            cell.word.store(initial, Publish);
            let clear: bool = match held {{ true -> true, false -> extra }};
            match clear {{ true -> {{ cell.word.store(0u32, Publish); }}, false -> {{}}, }};
            await_clear(@cell);
        }}"
    );
    for input in [0, 1, 2] {
        super::execute_with_input(&safe, input);
    }
    let blocked = safe.replace(
        "true -> true, false -> extra",
        "true -> extra, false -> true",
    );
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn a_store_through_the_selected_reference_clears_the_matching_cell() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input:u32) terminates? {{
            let mutable a:Cell;
            let mutable b:Cell;
            a.word.store(1,Publish);
            b.word.store(1,Publish);
            let first:bool=input==0;
            let selected:@Cell=match first {{true -> @a, false -> @b}};
            selected.word.store(0,Publish);
            match first {{true -> {{ await_clear(@a); }}, false -> {{ await_clear(@b); }},}};
        }}"
    );
    for input in [0, 1] {
        super::execute_with_input(&safe, input);
    }
    let blocked = safe.replace("true -> @a, false -> @b", "true -> @b, false -> @a");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn nested_reference_choices_keep_each_path_to_the_written_word() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input:u32) terminates? {{
            let mutable a:Cell;
            let mutable b:Cell;
            let mutable c:Cell;
            a.word.store(1,Publish); b.word.store(1,Publish); c.word.store(1,Publish);
            let left:bool=input<2;
            let inner:bool=input==0;
            let selected:@Cell=match left {{
                true -> match inner {{true -> @a, false -> @b}},
                false -> @c,
            }};
            selected.word.store(0,Publish);
            match left {{
                true -> match inner {{true -> await_clear(@a), false -> await_clear(@b)}},
                false -> await_clear(@c),
            }};
        }}"
    );
    for input in [0, 1, 2] {
        super::execute_with_input(&safe, input);
    }
    let blocked = safe.replace("true -> @a, false -> @b", "true -> @b, false -> @a");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn a_selected_atomic_swap_returns_the_word_from_the_written_cell() {
    let safe = format!(
        "{CELL} {AWAIT_CLEAR}
        machine build_entry(input:u32) terminates? {{
            let mutable a:Cell;
            let mutable b:Cell;
            let selected:@Cell=match input==0 {{true -> @a, false -> @b}};
            a.word.store(1,Publish);
            b.word.store(2,Publish);
            let prior:u32=selected.word.swap(0,ReceivePublish);
            match prior==1 {{true -> await_clear(@a), false -> await_clear(@b)}};
        }}"
    );
    for input in [0, 1] {
        super::execute_with_input(&safe, input);
    }
    let blocked = safe.replace("match prior==1", "match prior==2");
    expect_unproved_progress_at(&blocked, "await_clear");
}

#[test]
fn two_excluded_words_identify_the_third_cleared_flag() {
    let safe = format!(
        "{CELL}
        machine await_tag(cell:@Cell, tag:u32) terminates? {{
            transition cell.word.load(Receive)==tag {{ true -> await_tag(cell,tag), false -> done() }}
            machine done() {{}}
        }}
        machine build_entry(input:u32) terminates? {{
            let mutable a:Cell; let mutable b:Cell; let mutable c:Cell;
            a.word.store(3,Publish); b.word.store(5,Publish); c.word.store(9,Publish);
            let selected:@Cell=match input<2 {{true -> match input==0 {{true -> @a,false -> @b}}, false -> @c}};
            let old:u32=selected.word.swap(7,ReceivePublish);
            match old==3 {{ true -> await_tag(@a,3),false -> match old==5 {{
                true -> await_tag(@b,5),false -> await_tag(@c,9)
            }}}};
        }}"
    );
    for input in [0, 1, 2] {
        super::execute_with_input(&safe, input);
    }
    let crossed = safe.replace("false -> await_tag(@c,9)", "false -> await_tag(@b,5)");
    expect_unproved_progress_at(&crossed, "await_tag");
}

//! The ordinary bounds proof admits an array selection; the waiting resource
//! depends on the selected index and the values written to the array.
use super::{AWAIT_CHANGE, execute_with_input, expect_unproved_progress, reject_deadlock};

const INDEXED: &str = r#"
    data Flag { word: AtomicU32; }
    data Pool { flags: [Flag; 2]; }
    machine await_change(pool: @Pool, index: u32) requires index < 2 terminates? {
        let prior: u32 = pool.flags[index].word.load(Receive);
        transition prior == 1 { true -> await_change(pool, index), false -> done() }
        machine done() {}
    }
"#;

fn program(body: &str) -> String {
    format!(
        "{INDEXED} machine build_entry(index: u32) requires index < 2 terminates? {{
        let mutable pool: Pool; {body}
    }}"
    )
}

#[test]
fn a_wait_observes_the_selected_element() {
    let source = program("pool.flags[1].word.store(1, Publish); await_change(@pool, 1);");
    reject_deadlock(&source);
    execute_with_input(
        &source.replace("await_change(@pool, 1)", "await_change(@pool, 0)"),
        1,
    );
}

#[test]
fn an_unknown_index_checks_every_resident_and_the_default() {
    let mixed = program("pool.flags[1].word.store(1, Publish); await_change(@pool, index);");
    expect_unproved_progress(&mixed);
    reject_deadlock(&mixed.replace(
        "pool.flags[1]",
        "pool.flags[0].word.store(1, Publish); pool.flags[1]",
    ));
    execute_with_input(&program("await_change(@pool, index);"), 1);
}

#[test]
fn a_write_through_an_index_tracks_the_selected_element_and_weakens_other_aliases() {
    let choose = program("pool.flags[index].word.store(1, Publish); await_change(@pool, index);");
    reject_deadlock(&choose);
    expect_unproved_progress(
        &choose.replace("await_change(@pool, index)", "await_change(@pool, 0)"),
    );
    execute_with_input(
        &choose.replace(
            "await_change(@pool, index);",
            "pool.flags[index].word.store(0, Publish); await_change(@pool, index);",
        ),
        1,
    );
}

#[test]
fn a_borrowed_array_element_survives_a_forwarding_machine() {
    let source = program("pool.flags[0].word.store(1, Publish); await_change(@pool, 0);");
    let code=source.replace(
        "let prior: u32 = pool.flags[index].word.load(Receive);",
        "wait_flag(@pool.flags[index]); } machine wait_flag(flag: @Flag) terminates? { let prior: u32 = flag.word.load(Receive);"
    ).replace("true -> await_change(pool, index)","true -> wait_flag(flag)");
    reject_deadlock(&code);
    execute_with_input(
        &code.replace("await_change(@pool, 0)", "await_change(@pool, 1)"),
        0,
    );
}

#[test]
fn switching_the_index_on_retry_can_leave_the_first_held_cell() {
    let code = program("pool.flags[1].word.store(1, Publish); await_change(@pool, 1);").replace(
        "true -> await_change(pool, index)",
        "true -> await_change(pool, 0)",
    );
    execute_with_input(&code, 1);
}

#[test]
fn independent_parameters_are_independent_selections_of_the_same_array() {
    let program = program("pool.flags[index].word.store(1, Publish); await_change(@pool, other);")
        .replace(
            "machine build_entry(index: u32) requires index < 2",
            "machine build_entry(index: u32, other: u32) requires index < 2 && other < 2",
        );
    expect_unproved_progress(&program);
}

#[test]
fn two_observations_of_one_index_cannot_disagree() {
    let source = program("pool.flags[1].word.store(1, Publish); await_change(@pool, index);")
        .replace(
            "let prior: u32 =",
            "let again: u32 = pool.flags[index].word.load(Receive); let prior: u32 =",
        )
        .replace(
            "transition prior == 1",
            "transition prior == 1 && again != 1",
        );
    execute_with_input(&source, 0);
    execute_with_input(&source, 1);
}

#[test]
fn only_the_backing_element_written_through_the_slice_can_release_the_wait() {
    let bytes = include_str!(
        "../../../../tests/fixtures/synchronization/positive/overlapping_views/build.omg"
    );
    for source in [bytes.to_owned(), bytes.replace("u8", "u32")] {
        super::execute_unit(&source);
        reject_deadlock(&source.replace("notify(@bytes[2u64", "notify(@bytes[3u64"));
    }
}

#[test]
fn a_private_wait_after_a_literal_observation_still_requires_a_publisher() {
    let source = format!(
        r#"{AWAIT_CHANGE}
        machine inspect_literal() -> u64 {{
            let text: @[u8] = "check";
            text.length
        }}
        machine build_entry() terminates? {{
            let _: u64 = inspect_literal();
            let mutable signal: Signal;
            signal.word.store(1, Publish);
            await_change(@signal);
        }}"#
    );
    let super::RouteVerdict::Rejected {
        violations,
        unproved,
        ..
    } = super::judge_build(&source).unwrap()
    else {
        panic!("the literal observation cannot release the private signal");
    };
    assert!(
        violations
            .iter()
            .any(|v| v.statement.contains("synchronization deadlock"))
            || unproved.iter().any(|item| matches!(
                item.source,
                crate::ObligationSource::SynchronizationProgress(_)
            ))
    );
}

#[test]
fn a_private_wait_can_be_released_by_a_known_literal_byte() {
    let source = format!(
        r#"{AWAIT_CHANGE}
        machine release(text: @[u8], signal: @Signal) {{
            match text.length > 1u64 {{
                true -> {{
                    match text[1u64] == 98u8 {{
                        true -> {{ signal.word.store(0, Publish); }},
                        false -> {{}},
                    }};
                }},
                false -> {{}},
            }};
        }}
        machine build_entry() terminates? {{
            let mutable signal: Signal;
            signal.word.store(1, Publish);
            release("ab", @signal);
            await_change(@signal);
        }}"#
    );
    super::execute_unit(&source);
    reject_deadlock(&source.replace(r#""ab""#, r#""ac""#));
    let branches = source
        .replace("build_entry()", "build_entry(choice: u32)")
        .replace(
            r#"release("ab", @signal);"#,
            r#"
            let text: @[u8] = match choice == 0 {
                true -> "ab", false -> "cb"
            };
            release(text, @signal);"#,
        );
    execute_with_input(&branches, 0);
    execute_with_input(&branches, 1);
    reject_deadlock(&branches.replace("98u8", "99u8"));
    let lengths = branches.replace(r#""cb""#, r#""cbz""#);
    execute_with_input(&lengths, 0);
    execute_with_input(&lengths, 1);
    expect_unproved_progress(&lengths.replace("> 1u64", "== 2u64"));
    expect_unproved_progress(&lengths.replace(r#""cbz""#, r#""caz""#));
}

#[test]
fn borrowing_a_scalar_preserves_the_value_that_decides_a_wait() {
    let source = format!(
        "{AWAIT_CHANGE}
        machine observe(cell: @mutable u32) -> u32 {{ $cell }}
        machine build_entry() terminates? {{
            let mutable marker: u32 = 0;
            let observed: u32 = observe(@mutable marker);
            let mutable signal: Signal;
            signal.word.store(observed, Publish);
            await_change(@signal);
        }}"
    );
    super::execute_unit(&source);
    reject_deadlock(&source.replace("marker: u32 = 0", "marker: u32 = 1"));
}

#[test]
fn an_unknown_checked_cast_returns_before_a_later_private_wait() {
    let source = format!(
        "{AWAIT_CHANGE}
        machine narrow(value: u32) -> u8 {{ (value & 255u32) as u8 }}
        machine build_entry(value: u32) terminates? {{
            let _: u8 = narrow(value);
            let mutable signal: Signal;
            signal.word.store(0, Publish);
            await_change(@signal);
        }}"
    );
    execute_with_input(&source, 256);
    reject_deadlock(&source.replace("store(0", "store(1"));
}

#[test]
fn a_wait_observes_the_bounds_of_a_stored_slice_length() {
    let wait = AWAIT_CHANGE
        .replace("AtomicU32", "AtomicU64")
        .replace("observed: u32", "observed: u64");
    let source = format!(
        r#"{wait}
        machine build_entry(choice: u32) terminates? {{
            let text: @[u8] = match choice == 0 {{ true -> "ab", false -> "cde" }};
            let mutable signal: Signal;
            signal.word.store(text.length, Publish);
            await_change(@signal);
        }}"#
    );
    execute_with_input(&source, 0);
    execute_with_input(&source, 1);
    expect_unproved_progress(&source.replace(r#""ab""#, r#""a""#));
}

#[test]
fn reading_an_immutable_slice_twice_preserves_its_length() {
    let source = format!(
        r#"{AWAIT_CHANGE}
        machine length(text: @[u8]) -> u64 {{ text.length }}
        machine build_entry(choice: u32) terminates? {{
            let first: @[u8] = match choice == 0 {{ true -> "ab", false -> "cde" }};
            let second: @[u8] = first;
            let mutable signal: Signal;
            signal.word.store(1, Publish);
            match length(first) == length(second) {{
                true -> {{ signal.word.store(0, Publish); }},
                false -> {{}},
            }};
            await_change(@signal);
        }}"#
    );
    execute_with_input(&source, 0);
    execute_with_input(&source, 1);
    let independent = source.replace(
        "let second: @[u8] = first;",
        r#"let second: @[u8] = match choice == 1 { true -> "ab", false -> "cde" };"#,
    );
    expect_unproved_progress(&independent);
}

#[test]
fn a_branch_selected_subscript_clears_the_element_later_waited_on() {
    let safe = program(
        "pool.flags[0].word.store(1,Publish); pool.flags[1].word.store(1,Publish);
         let first:bool=index==0;
         let i:u32=match first {true -> 0u32,false -> 1u32};
         let j:u32=match first {true -> 0u32,false -> 1u32};
         match i<2 && j<2 {true -> {
             pool.flags[i].word.store(0,Publish); await_change(@pool,j);
         },false -> {},};",
    );
    for input in [0, 1] {
        execute_with_input(&safe, input);
    }
    let crossed = safe.replace(
        "let j:u32=match first {true -> 0u32,false -> 1u32}",
        "let j:u32=0",
    );
    expect_unproved_progress(&crossed);
}

#[test]
fn a_selected_slice_reads_the_byte_written_on_its_branch() {
    let code = format!(
        r#"{AWAIT_CHANGE}
        machine first(bytes: @[u8]) -> u8 {{
            match bytes.length > 0u64 {{ true -> bytes[0u64], false -> 0u8 }}
        }}
        machine build_entry(choice: u32) terminates? {{
            let mutable bytes: [u8; 4];
            let left: bool = choice == 0;
            match left {{
                true -> {{ bytes[0u64] = 1u8; }},
                false -> {{ bytes[2u64] = 1u8; }},
            }};
            let view: @[u8] = match left {{
                true -> @bytes[0u64..1u64], false -> @bytes[2u64..4u64]
            }};
            let mutable signal: Signal;
            signal.word.store(1, Publish);
            match first(view) == 1u8 {{
                true -> {{ signal.word.store(0, Publish); }}, false -> {{}}
            }};
            await_change(@signal);
        }}"#
    );
    for input in [0, 1] {
        execute_with_input(&code, input);
    }
    expect_unproved_progress(&code.replace("bytes[2u64] = 1u8", "bytes[3u64] = 1u8"));
    let length = code
        .replace("bytes[2u64] = 1u8", "bytes[2u64] = 2u8")
        .replace("match first(view) == 1u8", "let expected: u8 = match view.length == 1u64 { true -> 1u8, false -> 2u8 }; match first(view) == expected");
    for input in [0, 1] {
        execute_with_input(&length, input);
    }
    expect_unproved_progress(&length.replace("false -> 2u8", "false -> 1u8"));
}

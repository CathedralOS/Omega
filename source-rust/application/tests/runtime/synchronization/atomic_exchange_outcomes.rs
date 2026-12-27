// We verify that atomic exchange operations require exact core outcome types,
// evaluate expected and replacement operands once in source order, and survive
// saved-Psi roundtrips.

use super::program;

const OBSERVING: &str =
    include_str!("../../../../../samples/spec/language/atomic_compare_exchange_once/main.omg");
const RETAINING: &str =
    include_str!("../../../../../samples/spec/language/atomic_try_exchange_once/local/main.omg");

#[test]
fn compare_exchange_reports_its_commit_and_observation() {
    program::assert_silent_return(OBSERVING);
}

#[test]
fn try_exchange_returns_the_proposal_or_displaced_value() {
    program::assert_silent_return(RETAINING);
}

#[test]
fn a_lookalike_result_cannot_receive_an_atomic_outcome() {
    let source = OBSERVING
        .replace(
            "use {omega}/language/core/memory/layout.omg;",
            "data AtomicCompareExchangeOnceOutcome<T [copy]> [copy] {
        case Mismatched(observed: T);
        case Exchanged;
        case Uncommitted(observed: T);
    }",
        )
        .replace("|layout|::", "");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("exact core outcome"), "{report}");
}

#[test]
fn an_outcome_with_another_resident_cannot_receive_the_event() {
    let source = OBSERVING.replace("Outcome<u32>", "Outcome<u64>");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("exact core outcome"), "{report}");
}

#[test]
fn an_authored_record_can_require_a_copyable_type_argument() {
    let source = "data Envelope<T [copy]> [copy] { value: T; }
        machine read(envelope: Envelope<u32>) -> u32 { envelope.value }
        machine main() crashes? Trap {
            let envelope: Envelope<u32>;
            match read(envelope) == 0 { true -> done(), _ -> bad() };
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }";
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
}

const ORDERED_ASSIGNMENT: &str = "use {omega}/language/core/memory/layout.omg;
data Cells { value: AtomicU32; calls: AtomicU32; }
machine next(cells: @Cells) -> u32 {
    let previous: u32 = cells.calls.fetch_add(1, NoOrdering);
    previous
}
machine attempt(cells: @Cells) -> bool8 {
    mutable outcome: |layout|::AtomicCompareExchangeOnceOutcome<u32> =
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged;
    outcome = cells.value.compare_exchange_once(next(cells), next(cells), ReceivePublish, Receive);
    let selected_outcome: bool8 = match outcome {
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> (cells.value.load(NoOrdering) == 1),
        |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } -> (false),
        |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } -> (observed == 0 && cells.value.load(NoOrdering) == 0)
    };
    selected_outcome
}
machine main() crashes? Trap {
    let cells: Cells;
    match attempt(@cells) && cells.calls.load(NoOrdering) == 2 { true -> done(), _ -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}";

#[test]
fn exchange_evaluates_the_expected_and_replacement_once_in_source_order() {
    program::assert_silent_return(ORDERED_ASSIGNMENT);
}

#[test]
fn a_saved_program_can_replace_its_owned_exchange_result() {
    let outputs = platform_custody::temporary_directory::TemporaryDirectory::create(
        "saved-exchange-result",
        false,
    )
    .unwrap();
    let saved = outputs.path().join("program.psi");
    let (output, report) =
        program::invoke(ORDERED_ASSIGNMENT, &["--emit-psi", saved.to_str().unwrap()]);
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(saved).unwrap();
    let _received = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("the received artifact admits the same owned assignment as its producer");
}

#[test]
fn a_decisive_non_observing_exchange_returns_only_the_owned_operand() {
    let source = r#"
        use {omega}/language/core/memory/layout.omg;
        data State { word: AtomicU32; }
        machine check(state: @State, expected: u32) -> bool8 {
            state.word.store(17, Publish);
            let result: |layout|::AtomicTryExchangeOutcome<u32> =
                state.word.try_exchange(expected, 83, ReceivePublish, Receive);
            let outcome: bool8 = match result {
                |layout|::AtomicTryExchangeOutcome::Mismatched { proposed } ->
                    (expected != 17 && proposed == 83 && state.word.load(Receive) == 17),
                |layout|::AtomicTryExchangeOutcome::Exchanged { displaced } ->
                    (expected == 17 && displaced == 17 && state.word.load(Receive) == 83)
            };
            outcome
        }
        machine main() crashes? Trap {
            mutable state: State;
            match check(@state, 17) && check(@state, 19) {
                true -> done(), _ -> failed()
            };
            machine done() {}
            machine failed() crashes Trap { crash Trap; }
        }
    "#;
    program::assert_silent_return(source);
    let wrong = source
        .replace("AtomicTryExchangeOutcome", "AtomicCompareExchangeOutcome")
        .replace("Mismatched { proposed }", "Mismatched { observed }")
        .replace("proposed == 83", "observed == 17")
        .replace("Exchanged { displaced }", "Exchanged")
        .replace("displaced == 17 && ", "");
    let (status, diagnostic) = program::invoke(&wrong, &["--check"]);
    assert!(!status.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("exact core outcome"), "{diagnostic}");
}

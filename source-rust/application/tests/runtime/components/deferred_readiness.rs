// A suspension does not supply a measure for a subsequent raw retry.
use super::project;

#[test]
fn a_parked_call_cannot_discharge_a_later_retry() {
    let source = r#"
public data Signal { word: AtomicU32; }
public boundary trait Gate {
    machine ready(signal: @Signal) reaches none suspends?;
}
machine retry(signal: @Signal) {
    let selected_branch: bool8 = signal.word.load(Receive) == 1;
    transition selected_branch { true -> retry(signal), _ -> done() }
    machine done() {}
}
public machine work() reaches Gate suspends? {
    mutable signal: Signal;
    suspends? Gate::ready(@signal);
    retry(@signal);
}
machine main() {}
"#;
    let arguments = ["psi", "inspect", "--machine", "work", "main.omg"];
    for (program, expected) in [
        (
            source.replace("true -> retry(signal)", "true -> done()"),
            true,
        ),
        (source.to_owned(), false),
    ] {
        let (accepted, report) =
            project::check("deferred-readiness", &[("main.omg", &program)], &arguments);
        assert_eq!(accepted, expected, "{report}");
        if !expected {
            assert!(report.contains("termination proof"), "{report}");
        }
    }
}

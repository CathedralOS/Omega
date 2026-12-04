//! A callable alias without `->`, such as `data Check = machine(value: u32)
//! crashes Trap;`, can be the type of a static callable parameter:
//! `machine apply<const F: Check>(value: u32) crashes Trap { F(value) }`.
//!
//! The program passes `expect_one`, which crashes unless it receives 1, and
//! calls it through `apply` with 1, so it exits 0 only when the selected
//! machine ran with the argument it was given. Its twin differs in one name:
//! it passes `echo`, which returns a `u32`, and is refused because `Check`
//! returns nothing.
//!
//! The compiler used to refuse the alias itself ("runtime callable has no
//! complete structural type identity"): spelling the callable's identity read
//! its result type, and a signature without `->` has none. It is now spelled
//! as Unit, the same way for the alias and for the machine selected for it.
//! `wiki/spec/language/generics.md#typed-static-parameters`: "Structural
//! callable | `const F: Transform` | Static calls under the contract of the
//! named callable alias."

use super::{program, support};
use program::invoke;

fn fixture(tier: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/callables")
        .join(tier)
        .join("unit_callable_alias/main.omg");
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn a_callable_alias_without_a_result_selects_a_machine_natively_and_in_psi() {
    let source = fixture("run");
    program::assert_silent_return(&source);
}

#[test]
fn a_machine_with_a_result_does_not_satisfy_a_callable_alias_without_one() {
    // The twins differ only in the machine selected for `F`.
    assert_eq!(
        fixture("run").replace("apply::<expect_one>(1)", "apply::<echo>(1)"),
        fixture("fail")
    );
    let (output, report) = invoke(&fixture("fail"), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "`echo` does not satisfy the callback binder of `apply::F`: its result type is not the binder's"
        ),
        "{report}"
    );
    assert!(report.contains("main.omg:9:32"), "{report}");
    assert_eq!(
        &fixture("fail").lines().nth(8).unwrap()[31..42],
        "apply::<ech"
    );
}

#[test]
fn known_dynamic_selections_narrow_service_reach_and_suspension_envelopes() {
    let reach_source = r#"
public boundary trait Journal {
    machine note(value: u64) -> u64
    ensures result == value
    reaches Journal;
}

InlineJournal satisfies Journal {
    machine note(value: u64) -> u64 ensures result == value { value }
}

data SourceGet = machine(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal;

trait Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal;
}

JournaledSource satisfies Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal
    {
        let noted: u64 = Journal::note(value);
        noted + 1u64
    }
}

QuietSource satisfies Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches none
    { value }
}

SteadySource satisfies Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches none
    { value + 2u64 }
}

public machine observe(pick_steady: bool, value: u64) -> u64
requires value == 100u64
ensures result >= 100u64
reaches none
{
    let mutable selected: SourceGet = QuietSource::get;
    match pick_steady {
        true -> { selected = SteadySource::get; },
        false -> {}
    };
    selected(value)
}

machine main() crashes? Trap {
    let first: u64 = observe(false, 100u64) - 100u64;
    let second: u64 = observe(true, 100u64) - 100u64;
    transition first == 0u64 && second == 2u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(reach_source);

    let joined_journal = reach_source.replace("SteadySource::get", "JournaledSource::get");
    let (output, report) = invoke(&joined_journal, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("reaches `none`"), "{report}");

    let unknown_param = reach_source
        .replace(
            "public machine observe(pick_steady: bool, value: u64) -> u64\nrequires value == 100u64\nensures result >= 100u64\nreaches none\n{\n    let mutable selected: SourceGet = QuietSource::get;\n    match pick_steady {\n        true -> { selected = SteadySource::get; },\n        false -> {}\n    };\n    selected(value)\n}",
            "public machine observe(selected: SourceGet, value: u64) -> u64\nrequires value == 100u64\nensures result >= 100u64\nreaches none\n{\n    selected(value)\n}",
        )
        .replace("observe(false, 100u64)", "observe(QuietSource::get, 100u64)")
        .replace("observe(true, 100u64)", "observe(SteadySource::get, 100u64)");
    let (output, report) = invoke(&unknown_param, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("reaches `none`"), "{report}");

    let suspend_source = r#"
data DeferredGet = machine(value: u64) -> u64
    requires value == 100u64
    ensures result == 100u64
    suspends? reaches none;

machine pure_get(value: u64) -> u64
requires value == 100u64
ensures result == 100u64
{ value }

machine main() crashes? Trap {
    let pure_sel: DeferredGet = pure_get;
    let observed: u64 = pure_sel(100u64);
    let difference: u64 = observed - 100u64;
    transition difference == 0u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(suspend_source);

    let unknown_suspend = suspend_source.replace(
        "machine main() crashes? Trap {\n    let pure_sel: DeferredGet = pure_get;\n    let observed: u64 = pure_sel(100u64);",
        "machine invoke_unknown(sel: DeferredGet) -> u64 {\n    sel(100u64)\n}\nmachine main() crashes? Trap {\n    let observed: u64 = invoke_unknown(pure_get);",
    );
    let (output, report) = invoke(&unknown_suspend, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call may suspend but its caller's suspends ceiling is false"),
        "{report}"
    );
}

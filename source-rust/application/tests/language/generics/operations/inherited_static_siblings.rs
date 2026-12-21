// We verify that sibling helpers and copied trait defaults retain their enclosing static
// arguments, enforce published service ceilings, and refuse runtime captures or shadowed static
// value names.

use super::{program, support};

fn fixture_path(tier: &str, fixture_name: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/calls")
        .join(tier)
        .join(fixture_name)
}

#[test]
fn inherited_static_siblings_run_when_interpreted_and_built() {
    assert_runs_when_interpreted_and_built("inherited_static_siblings");
}

#[test]
fn selected_trait_defaults_keep_their_lexical_helpers() {
    assert_runs_when_interpreted_and_built("trait_default_helpers");
}

#[test]
fn selected_trait_defaults_read_distinct_const_arguments() {
    assert_runs_when_interpreted_and_built("trait_default_indices");
}

#[test]
fn a_runtime_binding_in_a_copied_default_cannot_redeclare_its_trait_value_parameter() {
    for member in [
        "machine value(Count: u64) -> u64 { Count }",
        "machine value() -> u64 { let Count: u64 = 1u64; Count }",
    ] {
        let source = format!(
            "trait Stamp<const Count: u64> {{ {member} }} Selected satisfies Stamp<7u64> {{}}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("binding `Count` conflicts with an existing name: a static value with this name is still visible"),
            "{report}"
        );
    }
}

#[test]
fn selected_maps_pass_their_own_private_callback() {
    assert_runs_when_interpreted_and_built("private_map_callback");
}

fn assert_runs_when_interpreted_and_built(fixture: &str) {
    program::assert_fixture_silent_return(&fixture_path("run", fixture));
}

#[test]
fn a_const_argument_still_owes_its_declared_requirement() {
    let (output, report) =
        program::check_fixture(&fixture_path("fail", "inherited_static_siblings"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call forward from main")
            && !report.contains("not supported yet"),
        "{report}"
    );
}

#[test]
fn a_generic_default_helper_uses_the_selected_implementations_published_service_ceiling() {
    let source = "
        public boundary trait Console {}
        trait Step { machine next(value: u64) -> u64 reaches Console; }
        trait Relay: Step {
            machine run() -> u64 reaches Console {
                forward::<bool8>()
                machine forward<U>() -> u64 reaches HELPER_REACH { next(7u64) }
            }
        }
        Numbers satisfies Relay { machine next(value: u64) -> u64 reaches IMPL_REACH { value } }
        machine main() reaches Console { _ = Numbers::run(); }
    ";
    // A written requirement reach is a ceiling (`conformances.md`, `effects.md`):
    // an ordinary implementation that writes `reaches none` publishes empty reach,
    // so the helper with `reaches none` succeeds.
    let (output, report) = program::invoke(
        &source
            .replace("IMPL_REACH", "none")
            .replace("HELPER_REACH", "none"),
        &["--check"],
    );
    assert!(output.status.success(), "{report}");

    // When the implementation publishes `Console`, the helper must allow `Console`
    // and rejects `reaches none` at the sibling call.
    let (output, report) = program::invoke(
        &source
            .replace("IMPL_REACH", "Console")
            .replace("HELPER_REACH", "Console"),
        &["--check"],
    );
    assert!(output.status.success(), "{report}");

    let (output, report) = program::invoke(
        &source
            .replace("IMPL_REACH", "Console")
            .replace("HELPER_REACH", "none"),
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "machine `forward` reaches `none` but its call of `Numbers::next` contributes"
        ) && report.contains("Console")
            && !report.contains("static reach call has no exact public contract"),
        "{report}"
    );
}

#[test]
fn default_helpers_cannot_capture_an_enclosing_value() {
    let (output, report) = program::check_fixture(&fixture_path("fail", "trait_default_helpers"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot capture enclosing runtime binding `value`"),
        "{report}"
    );
}

#[test]
fn a_private_map_callback_must_accept_every_input_its_binder_allows() {
    let (output, report) = program::check_fixture(&fixture_path("fail", "private_map_callback"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .matches("cannot prove requires contract for call local from invoke: false")
            .count()
            == 1
            && report
                .matches("cannot prove the input precondition of `local`")
                .count()
                == 1
            && !report.contains("defect of the checker")
            && !report.contains("not supported yet"),
        "{report}"
    );
}

// We host the `control_flow` integration test binary for end-to-end dispatch,
// callable, and inlining checks through the compiled `omega` CLI. Mounting
// `support/program.rs`, `support/build_manifest.rs`, and `support/mod.rs` once
// here lets every submodule share the same staging, `--check`, Psi interpreter,
// and native-build helpers so positive cases prove Psi/native agreement while
// one-edit twins prove fail-closed diagnostics.

// This binary covers CLI-level end-to-end behavior for the submodules listed
// below. Sibling files in this directory that mount their own support harnesses
// (`data_pattern_bindings.rs`, `subjectless_match.rs`) run as separate test
// targets, and stage-internal representation handoffs live under
// `source-to-psi/pipeline/` rather than here.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod block_valued_arms;
mod const_arg_specialization;
mod copied_readers;
mod entry_names;
mod incoming_reference_match;
mod inlined_multiple_returns;
mod inlined_non_leaf_wrapper;
mod inlined_scalar_arguments;
mod nested_package_alias;
mod parenthesized_guard;
mod record_callback_loop;
mod some_reader;
mod straight_line_loop_value;
mod terminal_dispatch;
mod unit_callable_alias;

pub(crate) fn assert_inlining_and_every_validator(
    directory_prefix: &str,
    product_name: &str,
    main_source: &str,
) {
    let default_build = build_manifest::hosted_application_manifest(
        product_name,
        "|app|::start",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        "",
    );
    let optimized_build = build_manifest::hosted_application_manifest(
        product_name,
        "|app|::start",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &["SelectedAcyclicCallInlining"],
        &[],
        "",
    );
    let scratch_directory = program::project::stage(
        directory_prefix,
        &[("main.omg", main_source), ("build.omg", &default_build)],
    );
    program::assert_fixture_silent_return(scratch_directory.path());
    program::assert_selected_fixture_silent_return(
        scratch_directory.path(),
        &["SelectedAcyclicCallInlining"],
    );
    std::fs::write(scratch_directory.path().join("build.omg"), optimized_build).unwrap();
    program::project::assert_omega_succeeds(
        scratch_directory.path(),
        &[
            "build",
            "--every-validator",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
}

#[test]
fn a_suspending_machine_parameter_preserves_its_argument_and_result() {
    program::assert_silent_return(include_str!(
        "../../fixtures/callables/run/suspending_parameter/main.omg"
    ));
}

use super::{
    SealedPsiExecutionOutcome, execute_sealed_psi_artifact,
    publish_additive_sample_entry_for_parity, repo_root,
};
use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus, TerminalScalarValue};

#[test]
fn imported_constant_initializers_keep_their_distinct_applications() {
    let root = repo_root();
    let inputs =
        "source-rust/subsystems/compiler/source-to-psi/tests/fixtures/constant_initializers";
    let publish = |case: &str| {
        publish_additive_sample_entry_for_parity(
            &root,
            &format!("{inputs}/{case}/main.omg"),
            &root.join("source/library"),
            true,
            "main",
        )
    };
    for case in ["run/distinct_calls", "run/nested_calls"] {
        let artifact = publish(case).expect("publish both constant applications");
        assert_eq!(
            execute_sealed_psi_artifact(&artifact),
            SealedPsiExecutionOutcome::Executed(TerminalExecutionStatus::Complete(
                TerminalExecutionResult::Scalar(TerminalScalarValue::Boolean(true))
            )),
            "{case}"
        );
    }
    for case in ["fail/precondition", "fail/nested_precondition"] {
        let errors = publish(case).expect_err("retain the initializer's precondition");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("requires")),
            "{case}: {errors:?}"
        );
    }
}

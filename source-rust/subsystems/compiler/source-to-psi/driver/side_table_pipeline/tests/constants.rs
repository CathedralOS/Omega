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
    let artifact = publish("run/distinct_calls").expect("publish both constant applications");
    assert_eq!(
        execute_sealed_psi_artifact(&artifact),
        SealedPsiExecutionOutcome::Executed(TerminalExecutionStatus::Complete(
            TerminalExecutionResult::Scalar(TerminalScalarValue::Boolean(true))
        ))
    );
    let errors = publish("fail/precondition").expect_err("retain the initializer's precondition");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("requires")),
        "{errors:?}"
    );
}

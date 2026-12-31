// End-to-end Stage 04–07 positive and negative twin tests for:
// - Callback result relations (`Callback::ensures`) over immutable erased parameters
// - Refusal of exclusive/mutable borrowed arguments in `Callback::ensures`

use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::{StageSource, compile};
use source_provenance::DependencyScope;
use source_text::SourceId;
use std::path::Path;
use std::sync::Arc;

fn compile_source(digest: u8, text: &str) -> Result<(), Vec<diagnostics::Diagnostic>> {
    let package = PackageKeyIdentity::from_digest([digest; 32]).unwrap();
    let mut files = SourceMap::default();
    let root: SourceId = files
        .add_checked_instance(
            Path::new("product").join("main.omg"),
            text,
            "product".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let stage = StageSource {
        parsed: Arc::new(source_compiler::ParsedStageSources::parse(
            Arc::new(files),
            vec![root],
            vec![],
        )?),
        product: ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms:
                lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    };
    compile(stage, None).map(|_| ())
}

#[test]
fn callback_result_relation_allows_erased_scalar_arguments_in_declaration_order() {
    // Positive 1: leading erased scalar parameter (`expected [erased]: u64, input: u64`).
    // Both the open template check and the specialized postcondition in `main` must pass.
    let leading_erased = r#"
public data Tagged = machine(
    expected [erased]: u64,
    value: u64
) -> u64
    requires value == expected
    reaches none;

public machine echo_tagged(
    expected [erased]: u64,
    value: u64
) -> u64
    requires value == expected
    ensures result == expected
    reaches none
{
    value
}

public machine forward_tagged<const Step: Tagged>(
    expected [erased]: u64,
    input: u64
) -> u64
    requires input == expected
    ensures Step::ensures(expected, input, result)
    reaches none
{
    Step(expected, input)
}

public machine main()
    crashes? Trap
{
    let out: u64 = forward_tagged::<echo_tagged>(42u64, 42u64);
    transition out == 42u64 {
        true -> done(),
        false -> bad()
    }

    machine done() {}

    machine bad()
        crashes Trap
    {
        crash Trap;
    }
}
"#;
    compile_source(0xA1, leading_erased)
        .expect("leading erased scalar parameter in Callback::ensures must pass");

    // Positive 2: trailing erased scalar parameter (`value: u64, upper [erased]: u64`).
    let trailing_erased = r#"
public data BoundedStep = machine(
    value: u64,
    upper [erased]: u64
) -> u64
    requires value < upper
    reaches none;

public machine inc_bounded(
    value: u64,
    upper [erased]: u64
) -> u64
    requires value < upper
    ensures result == value + 1u64
    ensures result <= upper
    reaches none
{
    value + 1u64
}

public machine forward_bounded<const Step: BoundedStep>(
    input: u64,
    upper [erased]: u64
) -> u64
    requires input < upper
    ensures Step::ensures(input, upper, result)
    reaches none
{
    Step(input, upper)
}

public machine main()
    crashes? Trap
{
    let out: u64 = forward_bounded::<inc_bounded>(9u64, 10u64);
    transition out <= 10u64 && out == 10u64 {
        true -> done(),
        false -> bad()
    }

    machine done() {}

    machine bad()
        crashes Trap
    {
        crash Trap;
    }
}
"#;
    compile_source(0xA2, trailing_erased)
        .expect("trailing erased scalar parameter in Callback::ensures must pass");
}

#[test]
fn callback_result_relation_rejects_wrong_erased_argument_in_stage06() {
    // Negative twin: open template calls `Step(expected, input)` but claims
    // `Step::ensures(other, input, result)` for an unrelated erased argument `other`.
    let wrong_erased_arg = r#"
public data Tagged = machine(
    expected [erased]: u64,
    value: u64
) -> u64
    requires value == expected
    reaches none;

public machine echo_tagged(
    expected [erased]: u64,
    value: u64
) -> u64
    requires value == expected
    ensures result == value
    reaches none
{
    value
}

public machine bad_forward<const Step: Tagged>(
    expected [erased]: u64,
    other [erased]: u64,
    input: u64
) -> u64
    requires input == expected
    ensures Step::ensures(other, input, result)
    reaches none
{
    Step(expected, input)
}

public machine main() {
    let _out: u64 = bad_forward::<echo_tagged>(7u64, 99u64, 7u64);
}
"#;
    let errors = compile_source(0xA3, wrong_erased_arg)
        .expect_err("wrong erased argument in Callback::ensures must be refused by Stage 06");
    assert!(!errors.is_empty(), "expected refusal diagnostics");
}

#[test]
fn callback_result_relation_still_refuses_exclusive_mutable_borrow_arguments() {
    // Negative twin: exclusive `@mutable` borrow argument in `Callback::ensures`
    // must remain refused fail-closed (`wiki/spec/language/effects.md:640-642`).
    let mutable_arg = r#"
public data MutStep = machine(
    value: @mutable u64
) -> u64
    reaches none;

public machine touch_mut(
    value: @mutable u64
) -> u64
    ensures result == $value
    reaches none
{
    $value
}

public machine forward_mut<const Step: MutStep>(
    value: @mutable u64
) -> u64
    ensures Step::ensures(value, result)
    reaches none
{
    Step(value)
}

public machine main() {
    mutable x: u64 = 1u64;
    let _out: u64 = forward_mut::<touch_mut>(@mutable x);
}
"#;
    let errors = compile_source(0xA4, mutable_arg)
        .expect_err("exclusive mutable borrow in Callback::ensures must fail closed");
    assert!(
        errors.iter().any(|diag| diag.message.contains("mutable")),
        "expected mutable callback relation refusal, got: {errors:?}"
    );
}

//! Registered packages must execute the selected adapter and use only
//! compiler-supplied operations whose source identity was admitted.
use project_build::TestExecution;
use target::TargetProfile;

const BUILD: &str = include_str!("fixtures/registered_entries/run/observations/build.omg");
const PRODUCT: &str = include_str!("fixtures/registered_entries/run/observations/main.omg");
const WORD_BUILD: &str = include_str!("fixtures/registered_entries/run/byte_words/build.omg");
const WORD_PRODUCT: &str = include_str!("fixtures/registered_entries/run/byte_words/main.omg");

#[test]
fn byte_words_use_the_lent_storage_in_little_endian_order() {
    let rows = interpret(WORD_BUILD, WORD_PRODUCT).unwrap();
    assert!(
        rows.iter().any(
            |row| row.contains("check_byte_words") && row.contains("passed on Psi interpreter")
        ),
        "{rows:?}"
    );
}

#[test]
fn byte_words_must_fit_the_view_even_when_the_backing_array_is_larger() {
    for access in [
        "store_u64_le(view, 4u64",
        "load_u64_le(@buffer[1u64..13u64], 4u64",
    ] {
        let source = WORD_PRODUCT.replace(access, &access.replace("4u64", "5u64"));
        let error = interpret(WORD_BUILD, &source).unwrap_err();
        assert!(
            error.contains("cannot prove index is within length"),
            "{access}: {error}"
        );
    }
}

#[test]
fn word_stores_require_a_mutable_view_and_the_declared_width() {
    for source in [
        WORD_PRODUCT
            .replace("view: @mutable [u8]", "view: @[u8]")
            .replace("write_words(@mutable buffer", "write_words(@buffer"),
        WORD_PRODUCT.replace("0x12345678u32);", "0x12345678u64);"),
    ] {
        let error = interpret(WORD_BUILD, &source).unwrap_err();
        assert!(error.contains("TypeMismatch"), "{error}");
    }
}

#[test]
fn an_untrusted_word_load_still_requires_provider_admission() {
    let source = format!(
        "{}\npublic boundary machine load_u32_le(view: @[u8], offset: u64) -> u32 reaches none;\n",
        WORD_PRODUCT.replace("|bytes|::load_u32_le", "load_u32_le")
    );
    let error = interpret(WORD_BUILD, &source).unwrap_err();
    assert!(
        error.contains("boundary requirement `load_u32_le` has no provider"),
        "{error}"
    );
}

fn interpret(build: &str, source: &str) -> Result<Vec<String>, String> {
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "registered_entries",
        false,
    )
    .unwrap();
    let path = directory.path().join("build.omg");
    std::fs::write(&path, build).unwrap();
    std::fs::write(directory.path().join("main.omg"), source).unwrap();
    let target = TargetProfile::host();
    let product = package_manager::project::open_product(
        &path,
        target,
        true,
        &directory.path().join(".omega-build"),
        None,
    )
    .unwrap();
    let profiles = [target];
    let stage = product.product_stage(&profiles).unwrap();
    stage
        .plan_registered_tests(target, &[], TestExecution::Interpret, &Default::default())
        .and_then(|plan| plan.execute())
        .map_err(|diagnostics| {
            diagnostics
                .into_iter()
                .map(|diagnostic| diagnostic.message)
                .collect::<Vec<_>>()
                .join("\n")
        })
}

#[test]
fn registered_adapter_lends_local_storage_and_executes_core_observations() {
    let rows = interpret(BUILD, PRODUCT).expect("run the selected adapter");
    assert!(
        rows.iter()
            .any(|row| row.contains("check_observations")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn a_mutable_parameter_alone_does_not_install_storage() {
    let error = interpret(&BUILD.replace(", |app|::with_fixture", ""), PRODUCT).unwrap_err();
    assert!(
        error.contains("no checked private RAM construction"),
        "{error}"
    );
}

#[test]
fn a_user_declaration_cannot_claim_a_core_operation_by_name() {
    for (qualified, name, signature) in [
        (
            "|integer|::trailing_zeros_u64",
            "trailing_zeros_u64",
            "(value: u64) -> u64",
        ),
        ("|bytes|::no_nul", "no_nul", "(bytes: @[u8]) -> bool"),
    ] {
        let source = format!(
            "{}\npublic boundary machine {name}{signature} reaches none;\n",
            PRODUCT.replace(qualified, name)
        );
        let error = interpret(BUILD, &source).unwrap_err();
        assert!(
            error.contains("no admitted host realization"),
            "{name}: {error}"
        );
    }
}

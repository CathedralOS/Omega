// Verifies end-to-end native and Psi agreement for `invokes` as an entry ceiling
// across provider chains, supplied callbacks, and registered handler entries.

use super::{build_manifest, program};

const HOSTED_FIVE_TARGETS: &[&str] = &[
    "windows_x86_64",
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
];

fn assert_hosted_provider_project_silent(
    directory_prefix: &str,
    product_name: &str,
    provider_pairs: &[(&str, &str)],
    main_source: &str,
) {
    let mut provider_statements = String::new();
    for target_name in HOSTED_FIVE_TARGETS {
        for (boundary_trait, provider_name) in provider_pairs {
            provider_statements.push_str(&format!(
                "    Build::select_provider::<|app|::{boundary_trait}, |app|::{provider_name}>(builder, {target_name});\n"
            ));
        }
    }
    let manifest_source = build_manifest::hosted_application_manifest(
        product_name,
        "|app|::entry_start",
        HOSTED_FIVE_TARGETS,
        &[],
        &[],
        &[],
        &provider_statements,
    );
    program::observations::assert_silent_return(
        || {
            program::project::stage(
                directory_prefix,
                &[("build.omg", &manifest_source), ("main.omg", main_source)],
            )
        },
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
}

fn assert_invokes_ceiling_refused(source: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("exceeds the callable invocation ceiling")
            || report.contains("synchronous invocation")
            || report.contains("invokes"),
        "{report}"
    );
}

#[test]
fn callable_calling_ordinary_provider_chain_fits_empty_invokes_contract_native_and_psi() {
    // A `ProgramToProvider` service whose provider calls an inner host slot
    // adds no `invokes` demand (the inner call is realization inventory, not
    // an entry), so `read_via_service` fits a callable contract omitting `invokes`.
    let main_source = r#"
public boundary trait RawHost {
    machine read(seed: u64) -> u64 reaches RawHost;
}
public LocalRawHost satisfies RawHost {
    machine read(seed: u64) -> u64 reaches RawHost {
        transition seed < 1000u64 { true -> (seed + 7u64), false -> (seed) }
    }
}
public boundary trait PortableService {
    machine fetch(seed: u64) -> u64 reaches RawHost;
}
public PortableServiceImpl satisfies PortableService {
    machine fetch(seed: u64) -> u64 reaches RawHost { RawHost::read(seed) }
}
data Reader = machine(seed: u64) -> u64 reaches RawHost;
machine read_via_service(seed: u64) -> u64 reaches RawHost { PortableService::fetch(seed) }
machine entry_start() reaches RawHost {
    let reader: Reader = read_via_service;
    let _value: u64 = invoke reader(35u64);
}
"#;
    assert_hosted_provider_project_silent(
        "invokes-entry-ceiling-provider-chain",
        "invokes_entry_ceiling_provider_chain",
        &[
            ("RawHost", "LocalRawHost"),
            ("PortableService", "PortableServiceImpl"),
        ],
        main_source,
    );
}

#[test]
fn callable_entering_supplied_callback_requires_invokes_ceiling() {
    let positive = r#"
data Leaf = machine(value: u64) -> u64 reaches none;
data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none invokes cb;
machine add_one(value: u64) -> u64 reaches none {
    transition value < 1000u64 { true -> (value + 1u64), false -> (value) }
}
machine run_cb(cb: Leaf, value: u64) -> u64 reaches none invokes cb { invoke cb(value) }
machine main() reaches none {
    let leaf: Leaf = add_one;
    let runner: Runner = run_cb;
    let _result: u64 = invoke runner(leaf, 41u64);
}
"#;
    program::assert_silent_return(positive);
    assert_invokes_ceiling_refused(&positive.replace(
        "data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none invokes cb;",
        "data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none;",
    ));
}

#[test]
fn callable_reaching_registered_handler_entry_requires_invokes_ceiling() {
    let positive = r#"
public boundary trait Handler {}
public boundary trait Dispatcher {
    machine fire(seed: u64) -> u64 reaches none invokes Handler;
}
public LocalDispatcher satisfies Dispatcher {
    machine fire(seed: u64) -> u64 reaches none invokes Handler { seed }
}
data Trigger = machine(seed: u64) -> u64 reaches none invokes Handler;
machine run_trigger(seed: u64) -> u64 reaches none invokes Handler { Dispatcher::fire(seed) }
machine entry_start() reaches none invokes Handler {
    let trigger: Trigger = run_trigger;
    let _result: u64 = invoke trigger(9u64);
}
"#;
    assert_hosted_provider_project_silent(
        "invokes-entry-ceiling-handler-pos",
        "invokes_entry_ceiling_handler",
        &[("Dispatcher", "LocalDispatcher")],
        positive,
    );
    assert_invokes_ceiling_refused(&positive.replace(
        "data Trigger = machine(seed: u64) -> u64 reaches none invokes Handler;",
        "data Trigger = machine(seed: u64) -> u64 reaches none;",
    ));
}

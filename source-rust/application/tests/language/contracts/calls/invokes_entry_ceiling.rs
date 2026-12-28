// Verifies end-to-end native and Psi agreement for `invokes` as an entry ceiling
// across provider chains, supplied callbacks, and registered handler entries.

use super::program;

#[test]
fn callable_calling_ordinary_provider_chain_fits_empty_invokes_contract_native_and_psi() {
    // A `ProgramToProvider` service whose provider calls an inner host slot
    // adds no `invokes` demand (the inner call is realization inventory, not
    // an entry), so `read_via_service` fits a callable contract omitting `invokes`.
    let build = r#"
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "invokes_entry_ceiling_provider_chain" };
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, windows_x86_64);
    Build::select_provider::<|app|::PortableService, |app|::PortableServiceImpl>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, linux_x86_64);
    Build::select_provider::<|app|::PortableService, |app|::PortableServiceImpl>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, linux_arm64);
    Build::select_provider::<|app|::PortableService, |app|::PortableServiceImpl>(builder, linux_arm64);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, macos_arm64);
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, macos_x86_64);
    Build::select_provider::<|app|::PortableService, |app|::PortableServiceImpl>(builder, macos_arm64);
    Build::select_provider::<|app|::PortableService, |app|::PortableServiceImpl>(builder, macos_x86_64);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#;
    let main_source = r#"
public boundary trait RawHost {
    machine read(seed: u64) -> u64 reaches RawHost;
}

public LocalRawHost satisfies RawHost {
    machine read(seed: u64) -> u64 reaches RawHost {
        transition seed < 1000u64 {
            true -> (seed + 7u64),
            false -> (seed)
        }
    }
}

public boundary trait PortableService {
    machine fetch(seed: u64) -> u64 reaches RawHost;
}

public PortableServiceImpl satisfies PortableService {
    machine fetch(seed: u64) -> u64 reaches RawHost {
        RawHost::read(seed)
    }
}

data Reader = machine(seed: u64) -> u64 reaches RawHost;

machine read_via_service(seed: u64) -> u64 reaches RawHost {
    PortableService::fetch(seed)
}

machine entry_start() reaches RawHost {
    let reader: Reader = read_via_service;
    let _value: u64 = invoke reader(35u64);
}
"#;
    program::observations::assert_silent_return(
        || {
            program::project::stage(
                "invokes-entry-ceiling-provider-chain",
                &[("build.omg", build), ("main.omg", main_source)],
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

#[test]
fn callable_entering_supplied_callback_requires_invokes_ceiling() {
    let positive = r#"
data Leaf = machine(value: u64) -> u64 reaches none;
data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none invokes cb;

machine add_one(value: u64) -> u64 reaches none {
    transition value < 1000u64 {
        true -> (value + 1u64),
        false -> (value)
    }
}

machine run_cb(cb: Leaf, value: u64) -> u64 reaches none invokes cb {
    invoke cb(value)
}

machine main() reaches none {
    let leaf: Leaf = add_one;
    let runner: Runner = run_cb;
    let _out: u64 = invoke runner(leaf, 41u64);
}
"#;
    program::assert_silent_return(positive);

    let negative = positive.replace(
        "data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none invokes cb;",
        "data Runner = machine(cb: Leaf, value: u64) -> u64 reaches none;",
    );
    let (output, report) = program::invoke(&negative, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("exceeds the callable invocation ceiling")
            || report.contains("synchronous invocation")
            || report.contains("invokes"),
        "{report}"
    );
}

#[test]
fn callable_reaching_registered_handler_entry_requires_invokes_ceiling() {
    let build = r#"
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "invokes_entry_ceiling_handler" };
    Build::select_provider::<|app|::Dispatcher, |app|::LocalDispatcher>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::Dispatcher, |app|::LocalDispatcher>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::Dispatcher, |app|::LocalDispatcher>(builder, linux_arm64);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::select_provider::<|app|::Dispatcher, |app|::LocalDispatcher>(builder, macos_arm64);
    Build::select_provider::<|app|::Dispatcher, |app|::LocalDispatcher>(builder, macos_x86_64);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#;
    let positive = r#"
public boundary trait Handler {}

public boundary trait Dispatcher {
    machine fire(seed: u64) -> u64 reaches none invokes Handler;
}

public LocalDispatcher satisfies Dispatcher {
    machine fire(seed: u64) -> u64 reaches none invokes Handler {
        seed
    }
}

data Trigger = machine(seed: u64) -> u64 reaches none invokes Handler;

machine run_trigger(seed: u64) -> u64 reaches none invokes Handler {
    Dispatcher::fire(seed)
}

machine entry_start() reaches none invokes Handler {
    let trigger: Trigger = run_trigger;
    let _out: u64 = invoke trigger(9u64);
}
"#;
    program::observations::assert_silent_return(
        || {
            program::project::stage(
                "invokes-entry-ceiling-handler-pos",
                &[("build.omg", build), ("main.omg", positive)],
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

    let negative = positive.replace(
        "data Trigger = machine(seed: u64) -> u64 reaches none invokes Handler;",
        "data Trigger = machine(seed: u64) -> u64 reaches none;",
    );
    let (output, report) = program::invoke(&negative, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("exceeds the callable invocation ceiling")
            || report.contains("synchronous invocation")
            || report.contains("invokes"),
        "{report}"
    );
}

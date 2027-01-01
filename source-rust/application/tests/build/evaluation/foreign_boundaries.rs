// Exercise public Build and source boundaries even when the selected ABI is foreign.
use super::project;
use std::process::{Command, Stdio};

#[test]
fn opaque_foreign_results_cross_modules_without_exposing_the_selected_carrier() {
    let build = r#"use main.omg as app;
use handles.omg as handles;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "opaque_by_value_abi" };
    Build::select_representation::<|handles|::InternetAddress, |handles|::AddressRepresentation>(builder);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|handles|::AddressParts::make>(builder, macos_arm64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib",
            symbol: "_inet_makeaddr",
        },
    });
    Build::bind_native::<|handles|::AddressParts::host>(builder, macos_arm64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib",
            symbol: "_inet_lnaof",
        },
    });
}
"#;
    let handles = r#"use {omega}/language/core/memory/representation.omg;
public boundary data InternetAddress [copy];
public data AddressWord [copy] { address: u32; }
public AddressRepresentation satisfies |representation|::OpaqueRepresentation<InternetAddress, AddressWord> {}
public boundary trait AddressParts {
    machine make(network: u32, host: u32) -> InternetAddress reaches none;
    machine host(address: InternetAddress) -> u32 reaches none;
}"#;
    let program = r#"use handles.omg as handles;
machine main() reaches |handles|::AddressParts {
    let original: |handles|::InternetAddress = |handles|::AddressParts::make(10, 66051);
    let first_host: u32 = |handles|::AddressParts::host(original);
    INSPECT
}"#;
    let compile = |build: &str, main: &str, reason: Option<&str>| {
        let project = project::stage(
            "opaque-address",
            &[
                ("build.omg", build),
                ("main.omg", main),
                ("handles.omg", handles),
            ],
        );
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(project.path())
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                "macos_arm64",
                "--every-validator",
                "--build-dir",
                "out",
                "build.omg",
            ])
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.success(),
            reason.is_none(),
            "{main}: {report}"
        );
        assert_eq!(
            project.path().join("out/opaque_by_value_abi").is_file(),
            reason.is_none()
        );
        if let Some(expected) = reason {
            assert!(report.contains(expected), "{main}: {report}");
        }
    };
    for (inspection, reason) in [
        (
            "let bytes: u64 = size_of::<|handles|::InternetAddress>();",
            None,
        ),
        ("let bits: u32 = original.address;", Some("UnknownField")),
        (
            "let word: |handles|::AddressWord = original as |handles|::AddressWord;",
            Some("a scalar operation has a record type"),
        ),
        (
            "let bits: u32 = original as u32;",
            Some("a record is used as a scalar value"),
        ),
    ] {
        compile(build, &program.replace("INSPECT", inspection), reason);
    }
    // Geometry alone demands a closed representation even without a foreign call.
    let measure = "use handles.omg as handles; machine main() { let bytes: u64 = size_of::<|handles|::InternetAddress>(); }";
    compile(build, measure, None);
    let unbound = build
        .lines()
        .filter(|line| !line.contains("select_representation"))
        .collect::<Vec<_>>()
        .join("\n");
    compile(&unbound, measure, Some("storage geometry"));
}

const INTERRUPT_BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/hardware/static_interrupt.omg;
use {omega}/language/core/hardware/interrupt.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "completion" };
    Build::select_representation::<|interrupt|::InterruptAcknowledgement, |static_interrupt|::StaticInterruptAcknowledgementRepresentation>(builder);
    Build::select_provider::<|interrupt|::InterruptAcknowledgementCompletion, |app|::Controller>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
const INTERRUPT_CONTROLLER: &str = r#"use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;
public Controller satisfies |interrupt|::InterruptAcknowledgementCompletion {
    asm machine complete(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending)
        reaches |assembly|::PortIo
        ensures |assembly_model|::port_written(0x20, 0x20)
    {
        out 0x20, 0x20;
        ret;
    }
}
"#;

#[test]
fn shared_pending_borrow_preserves_opacity_until_installation_admission() {
    let plan = INTERRUPT_BUILD.replace(
        "    Build::select_provider",
        "    Build::select_representation::<|static_interrupt|::StaticInterruptCompletionPermit, |static_interrupt|::StaticInterruptCompletionPermitRepresentation>(builder);\n    Build::select_provider",
    );
    let body = [
        "use {omega}/language/core/hardware/static_interrupt.omg;\n",
        INTERRUPT_CONTROLLER,
        r#"
machine handle(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending)
    reaches |assembly|::MachineControl + |assembly|::PortIo
{
    let rip: u64 = inspect(@token);
    |static_interrupt|::complete_installed_interrupt::<complete_shared>(token);
}
machine inspect(token: @|interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending) -> u64 {
    let frame: @[u64; 21] = |static_interrupt|::view_static_interrupt_arrival_frame(token);
    frame[16]
}
public machine complete_shared(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending)
    satisfies |interrupt|::InterruptAcknowledgementCompletion::complete
    reaches |assembly|::MachineControl + |assembly|::PortIo
{
    |interrupt|::InterruptAcknowledgementCompletion::complete(move token);
}
machine main() {}
"#,
    ]
    .concat();
    let project = project::stage(
        "opaque-interrupt-borrow",
        &[("build.omg", &plan), ("main.omg", &body)],
    );
    let output = project::observe(
        project.path(),
        &[
            "--check",
            "--every-validator",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    // The shared read followed by linear consumption must survive frame
    // verification. A helper alone still cannot authorize a callback root.
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(
        report.contains("Psi synchronization admission refused machine 0, tag 152"),
        "{report}"
    );
}

#[test]
fn interrupt_controller_must_execute_a_completion_effect() {
    let build = INTERRUPT_BUILD;
    let controller = [
        INTERRUPT_CONTROLLER,
        r#"
machine handle(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending) {
    |interrupt|::InterruptAcknowledgementCompletion::complete(move token);
}
machine main() {}
"#,
    ]
    .concat();
    for (plan, body, accepts) in [
        (build.to_owned(), controller.to_owned(), true),
        (build.to_owned(), controller.replace("out 0x20, 0x20;", ""), false),
        (build.to_owned(), controller.replace("out 0x20, 0x20;", "out 0x80, 0;"), false),
        (build.to_owned(), controller.replace("out 0x20, 0x20;", "out 0x20, 0x20; out 0x20, 0x20;"), false),
        (build.to_owned(), controller.replace("ensures |assembly_model|::port_written(0x20, 0x20)", ""), false),
        (
            build.replace("|interrupt|::InterruptAcknowledgementCompletion,", "|app|::LocalCompletion,"),
            controller.replace("public Controller satisfies |interrupt|::InterruptAcknowledgementCompletion",
                r#"public boundary trait LocalCompletion {
    machine complete(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending)
        reaches |assembly|::PortIo;
}
public Controller satisfies LocalCompletion"#),
            false,
        ),
    ] {
        let project = project::stage(
            "interrupt-controller",
            &[("build.omg", &plan), ("main.omg", &body)],
        );
        let output = project::observe(
            project.path(),
            &[
                "--check",
                "--every-validator",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), accepts, "{body}: {report}");
        if !accepts {
            assert!(
                report.contains("a linear value is still held")
                    || report.contains("unexpected, repeated or out-of-order completion write")
                    || report.contains("cannot prove ensures contract"),
                "{report}"
            );
        }
    }
}

#[test]
fn returning_interrupt_handler_consumes_its_pending_acknowledgement_once() {
    let program = r#"use {omega}/language/core/hardware/interrupt.omg;
machine handle(token: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending)
{
    |interrupt|::InterruptAcknowledgementCompletion::complete(move token);
}
machine main() {}"#;
    let complete = "|interrupt|::InterruptAcknowledgementCompletion::complete(move token);";
    for (body, reason) in [
        (complete.to_owned(), None),
        (String::new(), Some("a linear value is still held")),
        (
            format!("{complete} {complete}"),
            Some("transferred or consumed"),
        ),
    ] {
        let source = program.replace(complete, &body);
        let project = project::stage("interrupt-completion", &[("main.omg", &source)]);
        let output = project::observe(
            project.path(),
            &["--check", "--every-validator", "main.omg"],
        );
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.success(),
            reason.is_none(),
            "{body}: {report}"
        );
        if let Some(expected) = reason {
            assert!(report.contains(expected), "{body}: {report}");
        }
    }
}

#[test]
fn a_provider_view_cannot_outlive_its_anchor() {
    let program = r#"boundary trait Provider {
    machine view<'owner>(owner: @'owner u64) -> @'owner u64 reaches none;
}
machine borrow<'owner>(owner: @'owner u64) -> @'owner u64 {
    let local: u64 = 42u64;
    Provider::view(INPUT)
}
machine main() {}"#;
    for (anchor, accepted) in [("owner", true), ("@local", false)] {
        let source = program.replace("INPUT", anchor);
        let project = project::stage("provider-view", &[("main.omg", &source)]);
        let output = project::observe(
            project.path(),
            &["--check", "--every-validator", "main.omg"],
        );
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), accepted, "{anchor}: {report}");
        if !accepted {
            assert!(
                report.contains("cannot return a borrow of local `local`")
                    && !report.contains("BorrowTarget"),
                "{report}"
            );
        }
    }
}

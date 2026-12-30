// We verify end-to-end loading, native/Psi execution, layout observation, and
// wait-progress admission for separately compiled (`CompositionMode::Independent`)
// and fused supplier packages.

#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(
        target_os = "windows",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ),
))]

use super::project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, path::Path};

fn entryless_supplier_sources(root_directory: &Path) -> std::path::PathBuf {
    project::write(
        root_directory,
        &[
            (
                "supplier/build.omg",
                "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"numbers\" }; }",
            ),
            (
                "supplier/main.omg",
                "public boundary trait Reading { machine value(input: u64) -> u64 reaches none; machine unused() -> u64 reaches none; }\n\
                 public ConstantReading satisfies Reading { machine value(input: u64) -> u64 { input } machine unused() -> u64 { 11u64 } }\n",
            ),
            (
                "application/build.omg",
                r#"use {omega}/build/dependency.omg;
use main.omg as app;
use {numbers}/main.omg as numbers;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "number_application" };
    let dependency: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../supplier" }));
    Build::select_provider::<|numbers|::Reading, |numbers|::ConstantReading>(builder, independent_mode());
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
machine independent_mode() -> CompositionMode { CompositionMode::Independent }
"#,
            ),
            (
                "application/main.omg",
                "use {numbers}/main.omg as numbers;\n\
                 machine main() reaches |numbers|::Reading crashes? Trap {\n\
                     let number: u64 = |numbers|::Reading::value(73u64);\n\
                     transition number == 73u64 { true -> done(), false -> bad() }\n\
                     machine done() {}\n\
                     machine bad() crashes Trap { crash Trap; }\n\
                 }\n",
            ),
        ],
    );
    root_directory.join("application")
}

#[cfg(any(target_os = "linux", target_arch = "aarch64"))]
fn load_independent_wait_fixture() -> (String, String, String, String) {
    let fixture_directory =
        project::workspace_fixture_directory("synchronization/run/independent_wait");
    let read_file =
        |relative_path: &str| fs::read_to_string(fixture_directory.join(relative_path)).unwrap();
    (
        read_file("supplier/build.omg"),
        read_file("supplier/main.omg"),
        read_file("application/build.omg"),
        read_file("application/main.omg"),
    )
}

#[cfg(target_os = "linux")]
fn review_offline_linux_project(consumer_directory: &Path) {
    let review = project::omega(
        consumer_directory,
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--dangerously-accept-all",
            "--project",
            ".",
        ],
    );
    project::assert_output_succeeds(
        &review,
        "the receiver must be able to review its selected supplier",
    );
    assert!(consumer_directory.join("omega.lock").is_file());
}

#[cfg(target_os = "linux")]
#[test]
fn native_loads_the_separately_compiled_supplier() {
    let scratch_directory = TemporaryDirectory::create("entryless-component", false).unwrap();
    let root_directory = scratch_directory.path();
    let consumer_directory = entryless_supplier_sources(root_directory);
    review_offline_linux_project(&consumer_directory);
    require_native_suppliers(&consumer_directory, &root_directory.join("out"), 1);
}

#[cfg(target_os = "linux")]
#[test]
fn an_independent_provider_can_observe_the_layout_of_its_state() {
    let scratch_directory =
        TemporaryDirectory::create("independent-provider-layout", false).unwrap();
    let consumer_directory = entryless_supplier_sources(scratch_directory.path());
    let supplier_path = scratch_directory.path().join("supplier/main.omg");
    let supplier_source = fs::read_to_string(&supplier_path).unwrap();
    assert!(supplier_source.contains("{ input }"));
    fs::write(
        &supplier_path,
        supplier_source.replace("{ input }", "{ size_of::<[u64; 8]>() }"),
    )
    .unwrap();
    let caller_path = consumer_directory.join("main.omg");
    let caller_source = fs::read_to_string(&caller_path).unwrap();
    assert!(caller_source.contains("number == 73u64"));
    fs::write(
        &caller_path,
        caller_source.replace("number == 73u64", "number == 64u64"),
    )
    .unwrap();
    require_native_suppliers(
        &consumer_directory,
        &scratch_directory.path().join("out"),
        1,
    );
}

#[test]
fn a_win64_component_can_call_a_private_helper() {
    let scratch = TemporaryDirectory::create("win64-private-component", false).unwrap();
    let consumer = entryless_supplier_sources(scratch.path());
    let supplier = scratch.path().join("supplier/main.omg");
    let source = fs::read_to_string(&supplier).unwrap();
    // Keep the helper out of line. Its private register convention can write
    // RSI, while the exported entry still has to preserve it for Win64.
    let body = r#"{
    let first: u64 = mix(input, input);
    mix(first, input)

    machine mix(value: u64, selector: u64) -> u64 {
        transition selector & 31u64 {
            0u64 -> value ^ 7u64,
            1u64 -> value ^ 116u64,
            2u64 -> value ^ 225u64,
            3u64 -> value ^ 83u64,
            4u64 -> value ^ 192u64,
            5u64 -> value ^ 50u64,
            6u64 -> value ^ 159u64,
            7u64 -> value ^ 17u64,
            8u64 -> value ^ 126u64,
            9u64 -> value ^ 235u64,
            10u64 -> value ^ 93u64,
            11u64 -> value ^ 202u64,
            12u64 -> value ^ 60u64,
            13u64 -> value ^ 169u64,
            14u64 -> value ^ 27u64,
            15u64 -> value ^ 136u64,
            _ -> value ^ 31u64
        }
    }
}"#;
    assert!(source.contains("{ input }"));
    fs::write(supplier, source.replace("{ input }", body)).unwrap();

    let output = scratch.path().join("out");
    project::assert_omega_succeeds(
        &consumer,
        &[
            "build",
            "--offline",
            "--target",
            "windows_x86_64",
            "--build-dir",
            output.to_str().unwrap(),
            "build.omg",
        ],
    );
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        // Applying the same XOR twice must return the original input.
        let native = project::assert_executable_exit(
            &output.join("number_application.exe"),
            0,
            "Win64 independent component",
        );
        let psi = project::omega(
            &consumer,
            &["run", "--target", "windows_x86_64", "build.omg"],
        );
        project::assert_output_succeeds(&psi, "Win64 component Psi");
        assert_eq!(native.stdout, psi.stdout);
        assert_eq!(native.stderr, psi.stderr);
    }
}

#[test]
fn a_windows_arm64_consumer_imports_the_slot_exported_by_its_component() {
    let scratch_directory = TemporaryDirectory::create("windows-arm64-component", false).unwrap();
    let consumer_directory = entryless_supplier_sources(scratch_directory.path());
    let output_directory = scratch_directory.path().join("out");
    project::assert_omega_succeeds(
        &consumer_directory,
        &[
            "build",
            "--target",
            "windows_arm64",
            "--build-dir",
            output_directory.to_str().unwrap(),
            "build.omg",
        ],
    );

    let manifest = fs::read_to_string(output_directory.join("omega-components.tsv")).unwrap();
    let mut lines = manifest.lines();
    assert_eq!(lines.next(), Some("omega-native-components-v1"));
    let row = lines.next().expect("one separately compiled supplier");
    assert!(lines.next().is_none());
    let fields: Vec<_> = row.split('\t').collect();
    let [_, library_name, export_symbol] = fields.as_slice() else {
        panic!("{row}");
    };
    assert!(library_name.ends_with(".dll") && export_symbol.starts_with("__omega_slot_"));
    for (binary_name, is_dll) in [("number_application.exe", false), (*library_name, true)] {
        let bytes = fs::read(output_directory.join(binary_name)).unwrap();
        let pe_header_offset = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
        assert_eq!(&bytes[pe_header_offset..pe_header_offset + 4], b"PE\0\0");
        assert_eq!(
            u16::from_le_bytes(
                bytes[pe_header_offset + 4..pe_header_offset + 6]
                    .try_into()
                    .unwrap()
            ),
            0xaa64
        );
        let characteristics = u16::from_le_bytes(
            bytes[pe_header_offset + 22..pe_header_offset + 24]
                .try_into()
                .unwrap(),
        );
        assert_eq!(characteristics & 0x2000 != 0, is_dll);
        assert!(
            bytes
                .windows(export_symbol.len())
                .any(|window| window == export_symbol.as_bytes())
        );
    }

    #[cfg(all(target_os = "windows", target_arch = "aarch64"))]
    {
        // The source traps if the imported supplier returns the wrong value.
        let native = project::assert_executable_exit(
            &output_directory.join("number_application.exe"),
            0,
            "windows arm64 consumer",
        );
        let psi = project::omega(
            &consumer_directory,
            &["run", "--target", "windows_arm64", "build.omg"],
        );
        project::assert_output_succeeds(&psi, "windows arm64 psi");
        assert_eq!(native.stdout, psi.stdout);
        assert_eq!(native.stderr, psi.stderr);
    }
}

#[cfg(target_os = "linux")]
fn require_native_suppliers(
    consumer_directory: &Path,
    output_directory: &Path,
    expected_count: usize,
) {
    let report_path = output_directory.with_extension("report");
    project::assert_omega_succeeds(
        consumer_directory,
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            output_directory.to_str().unwrap(),
            "--report-file",
            report_path.to_str().unwrap(),
            "build.omg",
        ],
    );
    let components: Vec<_> = fs::read_dir(output_directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "so"))
        .collect();
    assert_eq!(
        components.len(),
        expected_count,
        "published suppliers: {components:?}"
    );
    let publication = fs::read_to_string(report_path).unwrap();
    let executable = Path::new(
        publication
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    );
    let run_consumer = || {
        std::process::Command::new(executable)
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .unwrap()
    };
    project::assert_output_succeeds(&run_consumer(), "consumer execution");
    for component in &components {
        let sidecar = component.with_extension("so.component");
        assert!(
            !sidecar.try_exists().unwrap(),
            "unexpected {}",
            sidecar.display()
        );
        let withheld = component.with_extension("withheld");
        fs::rename(component, &withheld).unwrap();
        let refused = run_consumer();
        assert!(
            !refused.status.success(),
            "the consumer ran with its required supplier missing"
        );
        assert!(
            String::from_utf8_lossy(&refused.stderr)
                .contains(component.file_name().unwrap().to_str().unwrap())
        );
        fs::rename(withheld, component).unwrap();
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_fused_dependency_can_select_its_own_independent_supplier() {
    let scratch_directory = TemporaryDirectory::create("nested-component", false).unwrap();
    let root_directory = scratch_directory.path();
    nested_sources(root_directory, "Fused");
    require_native_suppliers(
        &root_directory.join("application"),
        &root_directory.join("out"),
        1,
    );
}

#[cfg(target_os = "linux")]
#[test]
fn independent_packages_can_call_an_independently_compiled_supplier() {
    let scratch_directory =
        TemporaryDirectory::create("nested-independent-supplier", false).unwrap();
    let root_directory = scratch_directory.path();
    nested_sources(root_directory, "Independent");
    let consumer_directory = root_directory.join("application");
    review_offline_linux_project(&consumer_directory);
    require_native_suppliers(&consumer_directory, &root_directory.join("out"), 2);
    project::assert_omega_succeeds(
        &consumer_directory,
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
}

#[cfg(target_os = "linux")]
fn nested_sources(root_directory: &Path, composition_mode: &str) {
    let root_manifest = format!(
        r#"use {{omega}}/build/dependency.omg;
use main.omg as app;
use {{measurements}}/main.omg as measurements;
use {{numbers}}/main.omg as numbers;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "reader" }};
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../leaf" }});
    _ = |dependency|::add(builder, leaf);
    let number_dep: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../supplier" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|measurements|::Measure>(builder)];
    _ = |dependency|::add(builder, number_dep, @allowed[..]);
    Build::select_provider::<|numbers|::Reading, |numbers|::Sensor>(builder, linux_x86_64, CompositionMode::{composition_mode});
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}}"#
    );
    project::write(
        root_directory,
        &[
            (
                "leaf/build.omg",
                "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"measurements\" }; }",
            ),
            (
                "leaf/main.omg",
                "public boundary trait Measure { machine pass(input: u64) -> u64 reaches none; }\n\
                 public Device satisfies Measure { machine pass(input: u64) -> u64 { input } }",
            ),
            (
                "supplier/build.omg",
                r#"use {omega}/build/dependency.omg;
use {measurements}/main.omg as measurements;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "numbers" };
    let leaf: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../leaf" }));
    Build::select_provider::<|measurements|::Measure, |measurements|::Device>(builder, linux_x86_64, CompositionMode::Independent);
}"#,
            ),
            (
                "supplier/main.omg",
                "use {measurements}/main.omg as measurements;\n\
                 public boundary trait Reading { machine value(input: u64) -> u64 reaches |measurements|::Measure; }\n\
                 public Sensor satisfies Reading { machine value(input: u64) -> u64 reaches |measurements|::Measure { |measurements|::Measure::pass(input) } }",
            ),
            ("application/build.omg", root_manifest.as_str()),
            (
                "application/main.omg",
                "use {numbers}/main.omg as numbers;\n\
                 machine main() crashes? Trap {\n\
                     let measured: u64 = |numbers|::Reading::value(73u64);\n\
                     transition measured == 73u64 { true -> done(), false -> bad() }\n\
                     machine done() {} machine bad() crashes Trap { crash Trap; }\n\
                 }",
            ),
        ],
    );
}

#[cfg(target_os = "linux")]
fn supplier_for_poll(source: &str, require_termination: bool) -> String {
    if require_termination {
        source.replace(
            "wait_for_clear(signal: @Signal) terminates?",
            "wait_for_clear(signal: @Signal)",
        )
    } else {
        source.to_owned()
    }
}

#[cfg(target_os = "linux")]
#[test]
fn independent_poll_requires_a_ranking_even_for_a_clear_cell() {
    let (supplier_build, supplier, build, main_source) = load_independent_wait_fixture();
    for (provider, value, require_termination) in [
        ("ObservedWait", "1", true),
        ("ObservedWait", "0", true),
        ("ObservedWait", "0", false),
        ("ImmediateWait", "1", false),
    ] {
        let scratch = project::stage(
            "independent-atomic-wait",
            &[
                ("supplier/build.omg", &supplier_build),
                (
                    "supplier/main.omg",
                    &supplier_for_poll(&supplier, require_termination),
                ),
                (
                    "application/build.omg",
                    &build.replace("ObservedWait", provider),
                ),
                (
                    "application/main.omg",
                    &main_source.replace("store(0", &format!("store({value}")),
                ),
            ],
        );
        let application = scratch.path().join("application");
        for arguments in [
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "out",
                "build.omg",
            ][..],
            &[
                "run",
                "--target",
                "linux_x86_64",
                "--psi-work-budget",
                "10000",
                "build.omg",
            ][..],
        ] {
            let (succeeded, report) = project::status(&project::omega(&application, arguments));
            assert_eq!(
                succeeded, !require_termination,
                "{provider}, {value}: {report}"
            );
            if require_termination {
                assert!(report.contains("termination proof"), "{report}");
            }
        }
        if !require_termination {
            let suppliers =
                fs::read_to_string(application.join("out/omega-components.tsv")).unwrap();
            assert!(
                suppliers.contains(".so"),
                "expected an independent native supplier: {suppliers}"
            );
            project::assert_native_returns(
                &application.join("out/viewer"),
                &format!("{provider}, {value}"),
            );
        }
    }
}

#[cfg(any(target_os = "linux", target_arch = "aarch64"))]
#[test]
fn provider_calls_do_not_rank_retries_through_descriptors() {
    let (supplier_build, supplier, build, application) = load_independent_wait_fixture();
    for (requires, lend_before_wait, use_descriptor) in [
        ("", false, false),
        ("requires input != 1", false, false),
        ("requires input != 1", true, false),
        ("", false, true),
        ("requires input != 1", false, true),
        ("requires input != 1", true, true),
    ] {
        let mut work = application
            .replace("machine main()", "public machine work(input: u32)")
            .replace("terminates? {", &format!("{requires} terminates? {{"))
            .replace("store(0, Publish)", "store(input, Publish)");
        work.push_str("machine main() reaches |signals|::Wait terminates? { work(2); }");
        if lend_before_wait {
            work = work
                .replace("reaches |signals|::Wait", "reaches |signals|::Wait + Gate")
                .replace(
                    "|signals|::Wait::until_clear(@signal);",
                    "Gate::receive(@signal); |signals|::Wait::until_clear(@signal);",
                );
            work.push_str("public boundary trait Gate { machine receive(signal: @|signals|::Signal) reaches none; }");
        }
        if use_descriptor {
            work = work.replace(
                "|signals|::Wait::until_clear(@signal);",
                "let run: Action = dispatch; invoke run(@signal);",
            );
            work.push_str(
                "\ndata Action = machine(signal: @|signals|::Signal) reaches |signals|::Wait invokes |signals|::Wait terminates?;\n\
                 machine dispatch(signal: @|signals|::Signal) reaches |signals|::Wait invokes |signals|::Wait terminates? {\n\
                     |signals|::Wait::until_clear(signal);\n\
                 }",
            );
        }
        let work = work.replace(
            "signal.word.store(input, Publish);",
            "signal.word.store(input, Publish); retry(@signal);",
        ) + "\nmachine retry(signal: @|signals|::Signal) terminates? {\n\
             let selected_branch: bool8 = signal.word.load(Receive) == 1;\n\
             transition selected_branch { true -> retry(signal), _ -> done() }\n\
             machine done() {}\n\
         }";
        let scratch = project::stage(
            "selected-component-wait-progress",
            &[
                ("supplier/build.omg", &supplier_build),
                ("supplier/main.omg", &supplier),
                ("application/build.omg", &build),
                ("application/main.omg", &work),
            ],
        );
        super::reject_unranked_wait(&scratch.path().join("application"), &work);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_fused_supplier_cannot_publish_an_unranked_wait() {
    let (supplier_build, supplier, base_build, base_main) = load_independent_wait_fixture();
    let build = base_build.replace("CompositionMode::Independent", "CompositionMode::Fused");
    let main_source = base_main.replace("store(0", "store(1");
    for (provider, require_termination) in [("ObservedWait", true), ("ImmediateWait", false)] {
        let scratch = project::stage(
            "fused-selected-wait",
            &[
                ("supplier/build.omg", &supplier_build),
                (
                    "supplier/main.omg",
                    &supplier_for_poll(&supplier, require_termination),
                ),
                (
                    "application/build.omg",
                    &build.replace("ObservedWait", provider),
                ),
                ("application/main.omg", &main_source),
            ],
        );
        let project_directory = scratch.path().join("application");
        for arguments in [
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "out",
                "build.omg",
            ][..],
            &[
                "run",
                "--target",
                "linux_x86_64",
                "--psi-work-budget",
                "10000",
                "build.omg",
            ][..],
        ] {
            let (succeeded, diagnostic) =
                project::status(&project::omega(&project_directory, arguments));
            assert_eq!(
                succeeded, !require_termination,
                "{provider} {arguments:?}: {diagnostic}"
            );
            if require_termination {
                assert!(diagnostic.contains("termination proof"), "{diagnostic}");
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_separately_compiled_publisher_lends_the_same_atomic_cell_to_both_arguments() {
    let source_directory =
        project::workspace_fixture_directory("synchronization/run/independent_atomic_update");
    let scratch_directory =
        TemporaryDirectory::create("independent-atomic-publisher", false).unwrap();
    for package_name in ["application", "supplier"] {
        let target_directory = scratch_directory.path().join(package_name);
        fs::create_dir(&target_directory).unwrap();
        for filename in ["main.omg", "build.omg"] {
            fs::copy(
                source_directory.join(package_name).join(filename),
                target_directory.join(filename),
            )
            .unwrap();
        }
    }
    let application_directory = scratch_directory.path().join("application");
    require_native_suppliers(
        &application_directory,
        &scratch_directory.path().join("out"),
        1,
    );
    project::assert_omega_succeeds(
        &application_directory,
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
}

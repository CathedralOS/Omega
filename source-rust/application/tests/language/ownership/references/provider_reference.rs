// Standalone Linux integration test verifying provider-returned references and
// function-table provenance against real `cc`-compiled ELF versioned shared
// libraries, including saved-Psi replay and negative provenance twins.

#![cfg(target_os = "linux")]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::Command;

fn compile(command: &mut Command) {
    let result = command.output().unwrap();
    assert!(
        result.status.success(),
        "{command:?}: {:?}\n{}",
        result.status,
        String::from_utf8_lossy(&result.stderr)
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fixture {
    Scalar,    // Provider returns `@i32` read directly inside Omega.
    Forwarded, // Provider returns `@i32` forwarded back to a second foreign symbol.
    Pair,      // Provider returns `@Pair` with two `i32` fields read in Omega.
}

fn compile_provider(
    directory: &TemporaryDirectory,
    source: &str,
    symbols: &str,
) -> std::path::PathBuf {
    let library = directory.path().join("libomega_reference.so");
    let provider = directory.path().join("provider.c");
    let version = directory.path().join("provider.map");
    std::fs::write(&provider, source).unwrap();
    std::fs::write(&version, symbols).unwrap();
    compile(
        Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
            ])
            .arg(format!("-Wl,--version-script={}", version.display()))
            .arg(&provider)
            .arg("-o")
            .arg(&library),
    );
    library
}

/// Writes the provider library, `main.omg` and the `build.omg` that binds the
/// provider, and returns the temporary directory and the source root.
fn write_provider_fixture(fixture: Fixture) -> (TemporaryDirectory, std::path::PathBuf) {
    let forward = fixture == Fixture::Forwarded;
    let directory = TemporaryDirectory::create("provider-reference", false).unwrap();
    let root = directory.path().join("source");
    std::fs::create_dir(&root).unwrap();
    let library = compile_provider(
        &directory,
        if forward {
            "#include <stdint.h>\nstatic int32_t cell = 37;\nconst int32_t *omega_reference_cell(void) { return &cell; }\nint32_t omega_reference_read(const int32_t *value) { return *value; }\n"
        } else if fixture == Fixture::Pair {
            "#include <stdint.h>\nstruct Pair { int32_t left; int32_t right; };\nstatic const struct Pair cell = { 37, 91 };\nconst struct Pair *omega_reference_cell(void) { return &cell; }\n"
        } else {
            "#include <stdint.h>\nstatic int32_t cell = 37;\nconst int32_t *omega_reference_cell(void) { return &cell; }\n"
        },
        if forward {
            "REFERENCE_1.0 { global: omega_reference_cell; omega_reference_read; local: *; };\n"
        } else {
            "REFERENCE_1.0 { global: omega_reference_cell; local: *; };\n"
        },
    );
    std::fs::write(
        root.join("main.omg"),
        if forward {
            r#"
boundary trait Source { machine cell() -> @i32 reaches none; }
boundary trait Sink { machine read(cell: @i32) -> i32 reaches none; }
machine main() reaches Source + Sink invokes Source invokes Sink crashes? Trap {
    let observed: i32 = Sink::read(Source::cell());
    transition observed == 37i32 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
        } else if fixture == Fixture::Pair {
            r#"
data Pair { left: i32; right: i32; }
boundary trait Source { machine cell() -> @Pair reaches none; }
machine matches(pair: @Pair) -> bool8 { pair.left == 37i32 && pair.right == 91i32 }
machine main() reaches Source invokes Source crashes? Trap {
    let observed: bool8 = matches(Source::cell());
    transition observed { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
        } else {
            r#"
boundary trait Source { machine cell() -> @i32 reaches none; }
machine read(cell: @i32) -> i32 { $cell }
machine main() reaches Source invokes Source crashes? Trap {
    let observed: i32 = read(Source::cell());
    transition observed == 37i32 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
        },
    )
    .unwrap();
    let profile = target::TargetProfile::host();
    let forwarding_binding = if forward {
        format!(
            r#"    Build::bind_native::<|app|::Sink::read>(builder, {target}, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::ElfVersioned {{ object: "{library}", symbol: "omega_reference_read", version: "REFERENCE_1.0" }}
    }});
"#,
            target = profile.target_name(),
            library = library.display()
        )
    } else {
        String::new()
    };
    std::fs::write(
        root.join("build.omg"),
        format!(
            r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "provider_reference" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Source::cell>(builder, {target}, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::ElfVersioned {{ object: "{library}", symbol: "omega_reference_cell", version: "REFERENCE_1.0" }}
    }});
{forwarding_binding}}}
"#,
            target = profile.target_name(),
            library = library.display(),
        ),
    )
    .unwrap();
    (directory, root)
}

/// Exercise the emitted Linux program against the fixture's real provider library.
fn compiled_program(
    directory: &TemporaryDirectory,
    root: &std::path::Path,
    product_name: &str,
) -> std::process::Output {
    let published = directory.path().join("compiled");
    compile(
        omega_command(directory, root)
            .args(["build", "--build-dir"])
            .arg(&published)
            .arg("build.omg"),
    );
    Command::new(published.join(product_name))
        .current_dir(root)
        .output()
        .unwrap()
}

fn publish_psi(directory: &TemporaryDirectory, root: &std::path::Path) -> Vec<u8> {
    let saved = directory.path().join("program.psi");
    compile(
        omega_command(directory, root)
            .arg("--emit-psi")
            .arg(&saved)
            .arg("build.omg"),
    );
    std::fs::read(saved).unwrap()
}

// Strip ambient host package lock env vars so each test's offline review and
// saved-Psi replay only observe the lock file it explicitly passes.
fn omega_command(directory: &TemporaryDirectory, root: &std::path::Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(root)
        .env(
            "OMEGA_LIBRARY_ROOT",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library"),
        )
        .env("TMPDIR", directory.path())
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(std::process::Stdio::null());
    command
}

fn execute_provider_fixture(fixture: Fixture) {
    let forward = fixture == Fixture::Forwarded;
    let (directory, root) = write_provider_fixture(fixture);
    // The run names the Build file: `omega run <file>` selects the Build in
    // the named file and ignores a neighboring `build.omg`
    // (wiki/spec/build/command_line.md, "Build-first entry selection").
    let compiled = compiled_program(&directory, &root, "provider_reference");
    assert!(compiled.status.success(), "{compiled:?}");
    assert!(
        compiled.stdout.is_empty() && compiled.stderr.is_empty(),
        "{compiled:?}"
    );
    let bytes = publish_psi(&directory, &root);
    let program = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let boundary = program
        .view()
        .module()
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            matches!(
                boundary.result,
                terminal_psi::BoundaryMachineResult::Structural(_)
            )
        })
        .expect("the produced program retains its reference boundary");
    assert!(boundary.result_reference_regions.is_empty());
    let groups = boundary.result_lifetimes.as_ref().unwrap();
    assert_eq!(groups.len(), 1);
    assert!(groups[0].inputs.is_empty());
    assert_eq!(groups[0].results, vec![Vec::new()]);
    let _ = forward;
    // Standalone `omega run` enforces directory grants with no fallback to an
    // unconfinable native shared-library provider (`wiki/spec/build/embedding.md`,
    // "Standalone interpretation"), so the custom `.so` import is refused before
    // guest effects.
    let interpreted = omega_command(&directory, &root)
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    let report = String::from_utf8(interpreted.stderr).unwrap();
    assert!(!interpreted.status.success(), "{report}");
    assert!(interpreted.stdout.is_empty(), "{report}");
    assert!(
        report.contains("Psi: UNAVAILABLE")
            && report.contains("no trusted host implementation matches")
            && report.contains("under the granted directories"),
        "{report}"
    );
}

#[test]
fn canonical_provider_reference_reads_its_live_cell() {
    execute_provider_fixture(Fixture::Scalar);
}

#[test]
fn provider_reference_forwarding_requires_actual_pointer_authority() {
    execute_provider_fixture(Fixture::Forwarded);
}

#[test]
fn canonical_provider_reference_reads_both_fields_of_its_live_pair() {
    execute_provider_fixture(Fixture::Pair);
}

/// The negative twin of the scalar program: run from `main.omg`, the program
/// gets core's default Build, which binds no provider for `Source::cell`. The
/// neighboring `build.omg` that binds one has no effect, so the compiler must
/// refuse the unsupplied requirement rather than find the binding anyway.
#[test]
fn the_program_file_alone_supplies_no_provider() {
    let (directory, root) = write_provider_fixture(Fixture::Scalar);
    let output = omega_command(&directory, &root)
        .args(["run", "main.omg"])
        .output()
        .unwrap();
    let report = String::from_utf8(output.stderr).unwrap();
    assert!(!output.status.success(), "{report}");
    assert!(output.stdout.is_empty(), "{:?}", output.stdout);
    let target = target::TargetProfile::host().target_name();
    assert!(
        report.contains(&format!(
            "boundary requirement `Source::cell` has no provider on target `{target}`: \
             the Build selects none and the target package declares no default"
        )),
        "{report}"
    );
    assert!(!report.lines().any(|line| line == "Psi exit 0"), "{report}");
}

#[test]
fn native_table_uses_the_runtime_receiver_and_keeps_the_nonfirst_abi_argument() {
    let directory = TemporaryDirectory::create("provider-table", false).unwrap();
    let root = directory.path().join("source");
    std::fs::create_dir(&root).unwrap();
    let library = compile_provider(
        &directory,
        r"
#include <stdint.h>
struct protocol;
typedef int32_t (*operation)(int32_t, const struct protocol *);
struct protocol { uint8_t marker; operation apply; };
static int32_t add(int32_t value, const struct protocol *p) { return value + (int32_t)p->marker; }
static int32_t sub(int32_t value, const struct protocol *p) { return value - (int32_t)p->marker; }
static const struct protocol tables[] = {{7, add}, {3, sub}};
struct issued { struct protocol table; };
struct issued provide(uint32_t slot) { return (struct issued){tables[slot & 1]}; }
",
        "TABLE_1 { global: provide; local: *; };",
    );
    let program = r"
use {omega}/language/core/memory/access.omg as policy;
use {omega}/language/core/memory/c_layout.omg as abi;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflection;
public data ProtocolFields { marker: u8; apply: address; }
public data Protocol = |abi|::CLayout<ProtocolFields>;
public domain ProtocolFields::Initialized access ProtocolIssuance;
ProtocolIssuance satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |policy|::new_plan(@schema, |layout|::Issuance::Only { routes: [
            |reflection|::callable(TableSource::provide)
        ] })
    }
}
public data IssuedTable { table: Protocol in ProtocolFields::Initialized; }
public boundary trait TableSource {
    machine provide(slot: u32) -> IssuedTable reaches none ensures result.table in ProtocolFields::Initialized;
}
public boundary trait Operation {
    machine apply(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32 reaches none;
}
public machine main() reaches none crashes? Trap {
    let left: IssuedTable = TableSource::provide(0u32);
    let right: IssuedTable = TableSource::provide(1u32);
    let first: i32 = Operation::apply(25i32, @left.table);
    let second: i32 = Operation::apply(25i32, @right.table);
    transition first == 32i32 && second == 22i32 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";
    std::fs::write(root.join("main.omg"), program).unwrap();
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/types/reflect.omg as reflection;
machine build<'selection>(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "table_calls" };
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::TableSource::provide>(builder, TARGET,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "LIBRARY", symbol: "provide", version: "TABLE_1"
        } });
    let binding: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflection|::parameter(|app|::Operation::apply::table),
        field: |reflection|::field(|app|::ProtocolFields::apply),
    };
    Build::bind_native::<|app|::Operation::apply>(builder, TARGET, binding);
}
"#;
    let build = build
        .replace("TARGET", target::TargetProfile::host().target_name())
        .replace("LIBRARY", library.to_str().unwrap());
    std::fs::write(root.join("build.omg"), &build).unwrap();
    let observed = compiled_program(&directory, &root, "table_calls");
    assert!(observed.status.success(), "{observed:?}");

    // The checked table supplier and chosen dispatch field must also survive independent
    // host review and image publication after the source and SDK are unavailable.
    let saved = publish_psi(&directory, &root);
    let manifest = terminal_codec::CanonicalTerminalArtifact::from_bytes(&saved)
        .unwrap()
        .manifest()
        .identity()
        .to_string();
    let consumer = directory.path().join("consumer");
    std::fs::create_dir(&consumer).unwrap();
    std::fs::write(consumer.join("program.psi"), saved).unwrap();
    let target = target::TargetProfile::host().target_name();
    let review = omega_command(&directory, &root)
        .args([
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ])
        .output()
        .unwrap();
    assert!(review.status.success(), "{review:?}");
    let lock = directory.path().join("approved.lock");
    std::fs::rename(root.join("omega.lock"), &lock).unwrap();
    let approval = {
        wire::crypto::blake3::hash(&std::fs::read(&lock).unwrap())
            .to_hex()
            .to_string()
    };
    let unavailable = directory.path().join("unavailable-source");
    std::fs::rename(&root, &unavailable).unwrap();
    let replay = omega_command(&directory, &consumer)
        .env("OMEGA_LIBRARY_ROOT", consumer.join("absent-sdk"))
        .env("OMEGA_HOST_PACKAGE_LOCK", &lock)
        .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", approval)
        .args([
            "--trusted-artifact",
            &manifest,
            "--target",
            target,
            "--build-dir",
            "reopened",
            "program.psi",
        ])
        .output()
        .unwrap();
    assert!(replay.status.success(), "{replay:?}");
    let observed = Command::new(consumer.join("reopened/omega-program"))
        .status()
        .unwrap();
    assert!(observed.success(), "{observed}");
    std::fs::rename(unavailable, &root).unwrap();

    let other = "public data OtherTable { marker: u8; apply: address; }";
    std::fs::write(root.join("main.omg"), format!("{program}\n{other}")).unwrap();
    let wrong_owner = build.replace(
        "::field(|app|::ProtocolFields::apply)",
        "::field(|app|::OtherTable::apply)",
    );
    assert_ne!(build, wrong_owner);
    std::fs::write(root.join("build.omg"), wrong_owner).unwrap();
    let rejected = omega_command(&directory, &root)
        .args(["--target", target, "--emit-psi", "other.psi", "build.omg"])
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        !rejected.status.success() && diagnostic.contains("different field"),
        "{diagnostic}"
    );
    std::fs::write(root.join("build.omg"), &build).unwrap();

    // The custody controls construct and modify ordinary semantic records.
    let ordinary_program = program
        .replace(
            "use {omega}/language/core/memory/c_layout.omg as abi;\n",
            "",
        )
        .replace("|abi|::CLayout<ProtocolFields>", "ProtocolFields");
    let expected = "let left: IssuedTable = TableSource::provide(0u32);";
    let unissued = ordinary_program
        .replace(
            expected,
            "let left: Protocol = ProtocolFields { marker: 7, apply: 0 as address };",
        )
        .replace("@left.table)", "@left)");

    // Erasing the requirement's input qualification permits ordinary records
    // in source. Native publication must still require evidence for the table.
    let (declarations, _) = ordinary_program.split_once("machine main()").unwrap();
    let declarations = declarations.replace(
        "table: @Protocol in ProtocolFields::Initialized",
        "table: @Protocol",
    );
    let ordinary = r"machine main() reaches Operation invokes Operation {
    let marker: u64 = 42u64;
    let fake: Protocol = ProtocolFields { marker: 7u8, apply: address_of(@marker) };
    _ = Operation::apply(25i32, @fake);
}";
    let unrestricted = format!("{declarations}{ordinary}");
    std::fs::write(root.join("main.omg"), unrestricted).unwrap();
    let unchecked = omega_command(&directory, &root)
        .args(["build", "--target", target, "--build-dir"])
        .arg(directory.path().join("unchecked"))
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(!unchecked.status.success());
    let diagnostic = String::from_utf8_lossy(&unchecked.stderr);
    assert!(
        diagnostic.contains("native function table needs provenance"),
        "{diagnostic}"
    );

    let overwritten = ordinary_program
        .replace(
            expected,
            "mutable left: IssuedTable = TableSource::provide(0u32);",
        )
        .replace(
            "    let first:",
            "    left.table = (ProtocolFields { marker: 7, apply: 0 as address }) as + ProtocolFields::Initialized;\n    let first:",
        );
    for (input, reason) in [
        (unissued, "carries no domain"),
        (overwritten, "establishment routes"),
    ] {
        std::fs::write(root.join("main.omg"), input).unwrap();
        let outcome = omega_command(&directory, &root)
            .args(["--target", target, "--emit-psi", "refused.psi", "build.omg"])
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&outcome.stderr);
        assert!(
            !outcome.status.success() && diagnostic.contains(reason),
            "{diagnostic}"
        );
    }
}

/// Startup-supplied function table at a foreign export forwarded through a
/// helper, admitted both from source and from saved Psi, with negative twins
/// for lookalike tables, bad field signatures, missing operation authority, and
/// tables with no admitting entry/export.
#[test]
fn entry_supplied_function_table_forwards_through_helper_and_survives_saved_psi() {
    let directory = TemporaryDirectory::create("entry-table-provenance", false).unwrap();
    let root = directory.path().join("source");
    std::fs::create_dir(&root).unwrap();
    let target = target::TargetProfile::host().target_name();

    let program = r"
use {omega}/language/core/memory/access.omg as policy;
use {omega}/language/core/memory/c_layout.omg as abi;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflection;

public boundary trait TableService {}

public data ProtocolFields { marker: u8; apply: address; }
public data Protocol = |abi|::CLayout<ProtocolFields>;
public domain ProtocolFields::Initialized access ProtocolIssuance;
ProtocolIssuance satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |policy|::new_plan(@schema, |layout|::Issuance::Only { routes: [] })
    }
}

public boundary trait Operation {
    machine apply(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32
        reaches TableService;
}

machine forward_to_table(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32
    reaches TableService + Operation
    invokes Operation
{
    Operation::apply(value, table)
}

public machine plugin_apply(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32
    reaches TableService + Operation
    invokes Operation
{
    forward_to_table(value, table)
}
";
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
use {{omega}}/language/core/types/reflect.omg as reflection;

machine build<'selection>(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::SharedLibrary {{ name: "entry_table_plugin" }};
    let binding: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {{
        table: |reflection|::parameter(|app|::Operation::apply::table),
        field: |reflection|::field(|app|::ProtocolFields::apply),
    }};
    Build::bind_native::<|app|::Operation::apply>(builder, {target}, binding);
    Build::export_native::<|app|::plugin_apply>(
        builder,
        {target},
        |native|::ForeignExport::ElfVersioned {{
            symbol: "plugin_apply",
            version: "",
            section: "",
        }},
    );
}}
"#
    );
    std::fs::write(root.join("main.omg"), program).unwrap();
    std::fs::write(root.join("build.omg"), &build).unwrap();

    // 1. Positive: compile to a real native Linux shared library and invoke
    //    `plugin_apply` from a C host passing two distinct function tables.
    let compiled_directory = directory.path().join("compiled");
    compile(
        omega_command(&directory, &root)
            .args(["build", "--build-dir"])
            .arg(&compiled_directory)
            .arg("build.omg"),
    );
    let shared_library = compiled_directory.join("libentry_table_plugin.so");
    assert!(shared_library.is_file(), "expected {shared_library:?}");

    let host_c = directory.path().join("host.c");
    let host_binary = directory.path().join("host");
    std::fs::write(
        &host_c,
        r#"
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>

struct protocol;
typedef int32_t (*operation)(int32_t, const struct protocol *);
struct protocol { uint8_t marker; operation apply; };
typedef int32_t (*plugin_fn)(int32_t, const struct protocol *);

static int32_t add(int32_t value, const struct protocol *p) { return value + (int32_t)p->marker; }
static int32_t sub(int32_t value, const struct protocol *p) { return value - (int32_t)p->marker; }

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *handle = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!handle) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 3; }
    plugin_fn fn = (plugin_fn)dlsym(handle, "plugin_apply");
    if (!fn) { fprintf(stderr, "dlsym: %s\n", dlerror()); return 4; }
    struct protocol left = { 7, add };
    struct protocol right = { 3, sub };
    int32_t first = fn(25, &left);
    int32_t second = fn(25, &right);
    if (first != 32 || second != 22) {
        fprintf(stderr, "unexpected results: %d, %d\n", first, second);
        return 5;
    }
    dlclose(handle);
    return 0;
}
"#,
    )
    .unwrap();
    compile(
        Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&host_c)
            .arg("-o")
            .arg(&host_binary)
            .arg("-ldl"),
    );
    compile(Command::new(&host_binary).arg(&shared_library));

    // 2. Positive (saved Psi): emit canonical `.psi` and a reviewed host lock,
    //    move the source tree away, reload from wire bytes, and verify native
    //    admission and realization produce a working shared library from saved Psi alone.
    let saved_bytes = publish_psi(&directory, &root);
    let review = omega_command(&directory, &root)
        .args([
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ])
        .output()
        .unwrap();
    assert!(review.status.success(), "{review:?}");
    let lock = directory.path().join("approved.lock");
    std::fs::rename(root.join("omega.lock"), &lock).unwrap();
    let approval = {
        wire::crypto::blake3::hash(&std::fs::read(&lock).unwrap())
            .to_hex()
            .to_string()
    };
    let unavailable = directory.path().join("unavailable-source");
    std::fs::rename(&root, &unavailable).unwrap();
    let reloaded = terminal_codec::CanonicalTerminalArtifact::from_bytes(&saved_bytes).unwrap();
    let trust = psi_authorization::HostProducerTrust::accept("entry table provenance test host");
    let authorized =
        psi_authorization::authorize_terminal_artifact(std::sync::Arc::new(reloaded), Some(&trust))
            .unwrap();
    let host_profile = target::TargetProfile::host();
    let reviewed = package_manager::operations::ReviewedHostPackages::open(&lock, &approval)
        .expect("open reviewed host package lock");
    let admitted = psi_authorization::AdmittedTerminalArtifact::from(authorized.clone());
    let installation = reviewed
        .providers(host_profile)
        .expect("host providers for target")
        .for_program(&admitted);
    let saved_output = directory.path().join("reopened");
    std::fs::create_dir(&saved_output).unwrap();
    let mut application_metadata = host_profile.standalone_application_metadata();
    application_metadata.name = Some("entry_table_plugin".into());
    application_metadata.foreign_shared_library = Some(target::ForeignSharedLibraryRequest {
        library_name: b"libentry_table_plugin.so".to_vec(),
        file_name: "libentry_table_plugin.so".into(),
        exports: vec![target::ForeignSharedLibraryExportRequest {
            declaration_path: "|app|::plugin_apply".into(),
            target: target::ForeignSharedLibraryExportTarget::Unresolved,
            export_name: b"plugin_apply".to_vec(),
            ordinal: None,
            section: Vec::new(),
        }],
    });
    let saved_native = match compiler::compile(
        compiler::CompileRequest::Native {
            program: compiler::Program::Psi {
                program: authorized,
                target: compiler::NativeTarget {
                    profile: host_profile,
                    installation,
                    requested_boundaries: Vec::new(),
                    application: application_metadata,
                    optimizations: &Default::default(),
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        Default::default(),
    )
    .expect("saved Psi shared library with entry-supplied function table must compile")
    .artifact
    {
        compiler::Artifact::Native(report) => report,
        _ => panic!("expected native artifact from saved Psi"),
    };
    let saved_published = saved_native
        .publish(&saved_output.join("program.psi"), &saved_output)
        .expect("publish shared library from saved Psi");
    let saved_so = saved_published
        .checked_native_executable_path()
        .expect("saved Psi shared library path");
    compile(Command::new(&host_binary).arg(saved_so));
    std::fs::rename(&unavailable, &root).unwrap();

    // 3. Negative twin A: lookalike table constructed inside the exported entry
    //    (both raw pass and attempted `as +ProtocolFields::Initialized` cast).
    let ordinary = program.replace("|abi|::CLayout<ProtocolFields>", "ProtocolFields");
    let lookalike_raw = ordinary.replace(
        "forward_to_table(value, table)",
        "let marker: u64 = 42u64;\n    let fake: Protocol = ProtocolFields { marker: 7u8, apply: address_of(@marker) };\n    forward_to_table(value, @fake)",
    );
    let lookalike_cast = ordinary.replace(
        "forward_to_table(value, table)",
        "let marker: u64 = 42u64;\n    let fake: Protocol = ProtocolFields { marker: 7u8, apply: address_of(@marker) };\n    let forged: Protocol in ProtocolFields::Initialized = fake as +ProtocolFields::Initialized;\n    forward_to_table(value, @forged)",
    );
    for (source, reason) in [
        (lookalike_raw, "carries no domain"),
        (lookalike_cast, "establishment routes"),
    ] {
        std::fs::write(root.join("main.omg"), source).unwrap();
        let outcome = omega_command(&directory, &root)
            .args(["--target", target, "--emit-psi", "refused.psi", "build.omg"])
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&outcome.stderr);
        assert!(
            !outcome.status.success() && diagnostic.contains(reason),
            "{diagnostic}"
        );
    }

    // 4. Negative twin B: erasing the domain requirement from Operation::apply
    //    must be rejected by native provenance verification.
    let raw_operation = program.replace(
        "table: @Protocol in ProtocolFields::Initialized",
        "table: @Protocol",
    );
    std::fs::write(root.join("main.omg"), raw_operation).unwrap();
    let unchecked = omega_command(&directory, &root)
        .args(["build", "--build-dir"])
        .arg(directory.path().join("unchecked"))
        .arg("build.omg")
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&unchecked.stderr);
    assert!(
        !unchecked.status.success()
            && diagnostic.contains("native function table needs provenance"),
        "{diagnostic}"
    );

    // 5. Negative twin C: field without the promised signature (non-address field).
    let wrong_field_type = program.replace("apply: address;", "apply: u64;");
    std::fs::write(root.join("main.omg"), wrong_field_type).unwrap();
    let bad_field = omega_command(&directory, &root)
        .args(["build", "--build-dir"])
        .arg(directory.path().join("bad-field"))
        .arg("build.omg")
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&bad_field.stderr);
    assert!(
        !bad_field.status.success() && diagnostic.contains("address"),
        "{diagnostic}"
    );

    // 6. Negative twin D: call missing the operation's declared authority (`TableService`).
    let missing_authority = program.replace(
        "machine forward_to_table(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32\n    reaches TableService + Operation",
        "machine forward_to_table(value: i32, table: @Protocol in ProtocolFields::Initialized) -> i32\n    reaches Operation",
    );
    std::fs::write(root.join("main.omg"), missing_authority).unwrap();
    let bad_auth = omega_command(&directory, &root)
        .args([
            "--target",
            target,
            "--emit-psi",
            "bad_auth.psi",
            "build.omg",
        ])
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&bad_auth.stderr);
    assert!(
        !bad_auth.status.success() && diagnostic.contains("TableService"),
        "{diagnostic}"
    );

    // 7. Negative twin E: an unrestricted predicate domain (`requires true`,
    //    no `AccessPolicy` issuer restriction) allows constructing a lookalike
    //    table in source, so native provenance verification must reject it.
    let fake_predicate_program = r#"use {omega}/language/core/memory/c_layout.omg as abi;

public boundary trait TableService {}

public data ProtocolFields { marker: u8; apply: address; }
public data Protocol = ProtocolFields;
public domain ProtocolFields::FakePredicate requires true;

public boundary trait Operation {
    machine apply(value: i32, table: @Protocol in ProtocolFields::FakePredicate) -> i32
        reaches TableService;
}

public machine plugin_apply(value: i32) -> i32
    reaches TableService + Operation
    invokes Operation
{
    let marker: u64 = 42u64;
    let fake: Protocol = ProtocolFields { marker: 7u8, apply: address_of(@marker) };
    let forged: Protocol in ProtocolFields::FakePredicate = fake as +ProtocolFields::FakePredicate;
    Operation::apply(value, @forged)
}
"#;
    std::fs::write(root.join("main.omg"), fake_predicate_program).unwrap();
    std::fs::write(root.join("build.omg"), &build).unwrap();
    let unguarded = omega_command(&directory, &root)
        .args(["build", "--build-dir"])
        .arg(directory.path().join("unguarded-predicate"))
        .arg("build.omg")
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&unguarded.stderr);
    assert!(
        !unguarded.status.success()
            && diagnostic.contains("native function table needs provenance"),
        "{diagnostic}"
    );
}

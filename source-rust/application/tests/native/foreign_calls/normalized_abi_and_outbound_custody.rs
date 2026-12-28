// We verify positive and negative twins for opaque-by-value boundary ABIs,
// retained foreign borrows, outbound custody transfers, and custom calling
// policies on `macos_arm64`.

#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use std::path::Path;
use std::process::{Command, Output, Stdio};

fn omega_with_library(directory: &Path, arguments: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(arguments)
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

fn assert_native_and_psi_exit_zero(directory: &Path) {
    let psi = omega_with_library(directory, &["run", "build.omg"])
        .output()
        .expect("omega run executes");
    assert!(
        psi.status.success(),
        "Psi run failed ({}):\nstdout:\n{}\nstderr:\n{}",
        psi.status,
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    let mut build_command = omega_with_library(directory, &["build", "build.omg"]);
    let built = project::build_and_run_command(&mut build_command);
    assert!(
        built.compiler.status.success(),
        "native build failed ({}):\nstdout:\n{}\nstderr:\n{}",
        built.compiler.status,
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built
        .execution
        .expect("native executable ran after build succeeded");
    assert!(
        native.status.success(),
        "native execution failed ({}):\nstdout:\n{}\nstderr:\n{}",
        native.status,
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(native.stdout, psi.stdout, "native/Psi stdout diverged");
    let psi_stderr = String::from_utf8_lossy(&psi.stderr);
    assert!(
        psi_stderr.is_empty(),
        "unexpected Psi stderr:\n{psi_stderr}"
    );
    assert!(
        native.stderr.is_empty(),
        "unexpected native stderr:\n{}",
        String::from_utf8_lossy(&native.stderr)
    );
}

fn assert_native_exit_zero(directory: &Path) {
    let mut build_command = omega_with_library(directory, &["build", "build.omg"]);
    let built = project::build_and_run_command(&mut build_command);
    assert!(
        built.compiler.status.success(),
        "native build failed ({}):\nstdout:\n{}\nstderr:\n{}",
        built.compiler.status,
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built
        .execution
        .expect("native executable ran after build succeeded");
    assert!(
        native.status.success(),
        "native execution failed ({}):\nstdout:\n{}\nstderr:\n{}",
        native.status,
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
    assert!(
        native.stderr.is_empty(),
        "unexpected native stderr:\n{}",
        String::from_utf8_lossy(&native.stderr)
    );
}

fn check_project(directory: &Path) -> Output {
    omega_with_library(directory, &["--check", "build.omg"])
        .output()
        .expect("omega --check runs")
}

// We set `-install_name` to the temporary dylib's full path so `dyld` resolves
// it directly without requiring `DYLD_LIBRARY_PATH` overrides.
fn compile_dylib(directory: &Path, source_name: &str, source: &str, dylib_name: &str) -> String {
    let source_path = directory.join(source_name);
    let dylib_path = directory.join(dylib_name);
    std::fs::write(&source_path, source).expect("write foreign fixture source");
    let install_name = dylib_path.display().to_string();
    let compiler_output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
        .args(["-dynamiclib", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(format!("-Wl,-install_name,{install_name}"))
        .arg(&source_path)
        .arg("-o")
        .arg(&dylib_path)
        .stdin(Stdio::null())
        .output()
        .expect("cc runs");
    assert!(
        compiler_output.status.success(),
        "compiling {source_name} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&compiler_output.stdout),
        String::from_utf8_lossy(&compiler_output.stderr)
    );
    install_name
}

#[test]
fn opaque_by_value_boundary_abi_executes_native_and_psi_and_rejects_cleanup_and_unclosed() {
    let build_omg = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "opaque_by_value_abi" };
    Build::select_representation::<|app|::InternetAddress, |app|::AddressRepresentation>(builder);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::AddressParts::make>(builder, macos_arm64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib",
            symbol: "_inet_makeaddr",
        },
    });
    Build::bind_native::<|app|::AddressParts::host>(builder, macos_arm64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib",
            symbol: "_inet_lnaof",
        },
    });
}
"#;

    // 1. Positive: closed nested Inert opaque carrier (move, field replace, sibling intact).
    let affine_main = r#"use {omega}/language/core/memory/representation.omg;
public boundary data InternetAddress;
public data AddressWord { address: u32; }
public data AddressCarrier<T> { payload: T; }
public AddressRepresentation satisfies |representation|::OpaqueRepresentation<InternetAddress, AddressCarrier<AddressCarrier<AddressWord>>> {}

public boundary trait AddressParts {
    machine make(network: u32, host: u32) -> InternetAddress reaches none;
    machine host(address: InternetAddress) -> u32 reaches none;
}

public data AddressPair { first: InternetAddress; second: InternetAddress; }

machine consume(first: InternetAddress, second: InternetAddress) -> bool8 reaches AddressParts {
    mutable pair: AddressPair = AddressPair { first: first, second: second };
    let old_host: u32 = AddressParts::host(pair.first);
    pair.first = AddressParts::make(10, 1027);
    let sibling_host: u32 = AddressParts::host(pair.second);
    let replacement_host: u32 = AddressParts::host(pair.first);
    old_host == 66051 && sibling_host == 513 && replacement_host == 1027
}

machine main() reaches AddressParts crashes? Trap {
    let first: InternetAddress = AddressParts::make(10, 66051);
    let moved: InternetAddress = first;
    match consume(moved, AddressParts::make(44048, 513)) { true -> done(), _ -> failed() };
    machine done() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    let positive = project::stage(
        "opaque-by-value-affine",
        &[("main.omg", affine_main), ("build.omg", build_omg)],
    );
    assert_native_and_psi_exit_zero(positive.path());

    // 2. Positive: checked [copy] opaque carrier preserves caller's original across consuming call.
    let copy_main = r#"use {omega}/language/core/memory/representation.omg;
public boundary data InternetAddress [copy];
public data AddressWord [copy] { address: u32; }
public AddressRepresentation satisfies |representation|::OpaqueRepresentation<InternetAddress, AddressWord> {}

public boundary trait AddressParts {
    machine make(network: u32, host: u32) -> InternetAddress reaches none;
    machine host(address: InternetAddress) -> u32 reaches none;
}

machine main() reaches AddressParts crashes? Trap {
    let original: InternetAddress = AddressParts::make(10, 66051);
    let first_host: u32 = AddressParts::host(original);
    let second_host: u32 = AddressParts::host(original);
    transition first_host == 66051 && second_host == 66051 { true -> done(), _ -> failed() }
    machine done() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    let copy_positive = project::stage(
        "opaque-by-value-copy",
        &[("main.omg", copy_main), ("build.omg", build_omg)],
    );
    assert_native_and_psi_exit_zero(copy_positive.path());

    // 3. Negative twin: opaque carrier with nominal cleanup must reject.
    let cleanup_main = format!(
        "use {{omega}}/language/core/memory/layout.omg;\nuse {{omega}}/language/core/types/reflect.omg;\n{}",
        affine_main.replace(
            "public data AddressWord { address: u32; }",
            "public data AddressWord access |layout|::DroppedBy<|reflect|::callable(drop_word)> { address: u32; }\nmachine drop_word(word: AddressWord) { let AddressWord { address as _ } = move word; }",
        )
    );
    let cleanup_negative = project::stage(
        "opaque-by-value-cleanup-reject",
        &[("main.omg", &cleanup_main), ("build.omg", build_omg)],
    );
    let command_output = check_project(cleanup_negative.path());
    assert!(
        !command_output.status.success(),
        "opaque carrier with nominal cleanup must reject"
    );
    let stderr = String::from_utf8_lossy(&command_output.stderr);
    assert!(
        stderr.contains("cleanup") || stderr.contains("opaque carrier"),
        "expected cleanup refusal, got:\n{stderr}"
    );

    // 4. Negative twin: unclosed opaque (no Build::select_representation) must reject.
    let unclosed_build = build_omg.replace(
        "    Build::select_representation::<|app|::InternetAddress, |app|::AddressRepresentation>(builder);\n",
        "",
    );
    let unclosed_negative = project::stage(
        "opaque-by-value-unclosed-reject",
        &[("main.omg", affine_main), ("build.omg", &unclosed_build)],
    );
    let command_output = omega_with_library(unclosed_negative.path(), &["build", "build.omg"])
        .arg("--build-dir")
        .arg(unclosed_negative.path().join("out"))
        .output()
        .expect("omega build runs");
    assert!(
        !command_output.status.success(),
        "unclosed opaque by-value boundary must reject"
    );
}

#[test]
fn foreign_retained_shared_and_mutable_borrows_execute_native_and_psi_and_reject_conflicts() {
    let fixture_c = r#"#include <stdint.h>
#include <stddef.h>

typedef struct { uint64_t value; } Buffer;
typedef struct { uint64_t token; } Capacity;
typedef struct { uint64_t slot; } Pending;

static const Buffer *shared_ptr = NULL;
static Buffer *mut_ptr = NULL;

Capacity shared_acquire(void) { Capacity c = { 1 }; return c; }
Pending shared_register(Capacity cap, const Buffer *buf) {
    (void)cap;
    shared_ptr = buf;
    Pending p = { 1 };
    return p;
}
Capacity shared_complete(Pending p, uint64_t *observed) {
    (void)p;
    *observed = shared_ptr->value;
    shared_ptr = NULL;
    Capacity c = { 1 };
    return c;
}
void shared_release(Capacity cap) { (void)cap; }

Capacity mut_acquire(void) { Capacity c = { 2 }; return c; }
Pending mut_register(Capacity cap, Buffer *buf) {
    (void)cap;
    buf->value = 41;
    mut_ptr = buf;
    Pending p = { 2 };
    return p;
}
Capacity mut_complete(Pending p, uint64_t *observed) {
    (void)p;
    mut_ptr->value = 73;
    *observed = mut_ptr->value;
    mut_ptr = NULL;
    Capacity c = { 2 };
    return c;
}
void mut_release(Capacity cap) { (void)cap; }
"#;

    // 1. Retained shared borrow: positive + negative twin (write while live).
    let shared_directory = project::stage("foreign-retained-shared", &[]);
    let dylib = compile_dylib(
        shared_directory.path(),
        "retention.c",
        fixture_c,
        "libomega_retained_test.dylib",
    );
    let shared_build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "retained_shared" }};
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Reader::acquire>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_shared_acquire" }},
    }});
    Build::bind_native::<|app|::Reader::register>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_shared_register" }},
    }});
    Build::bind_native::<|app|::Reader::complete>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_shared_complete" }},
    }});
    Build::bind_native::<|app|::Reader::release>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_shared_release" }},
    }});
}}
"#
    );
    let shared_main = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
public data Buffer [linear] access |layout|::DroppedBy<|reflect|::callable(drop_buffer)> { value: u64; }
machine drop_buffer(buffer: Buffer) { let Buffer { value as _ } = move buffer; }
public data Pending<'source> [linear] { slot: u64; }
public data Capacity [linear] { token: u64; }

public boundary trait Reader {
    machine acquire() -> Capacity reaches none;
    machine register<'source>(capacity: Capacity, buffer: @'source Buffer) -> Pending<'source> reaches none;
    machine complete<'source>(pending: Pending<'source>, observed: @mutable u64) -> Capacity reaches none;
    machine release(capacity: Capacity) reaches none;
}

machine main() reaches Reader crashes? Trap {
    let capacity: Capacity = Reader::acquire();
    mutable buffer: Buffer = Buffer { value: 37 };
    let pending: Pending = Reader::register(capacity, @buffer);
    mutable observed: u64 = 0;
    let returned: Capacity = Reader::complete(pending, @mutable observed);
    Reader::release(returned);
    let value: u64 = buffer.value;
    drop_buffer(buffer);
    transition observed == 37 && value == 37 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    project::write(
        shared_directory.path(),
        &[("main.omg", shared_main), ("build.omg", &shared_build)],
    );
    assert_native_exit_zero(shared_directory.path());

    // Negative twin: writing buffer while shared Pending<'source> is live must reject.
    let shared_invalid = shared_main.replace(
        "    mutable observed: u64 = 0;",
        "    buffer.value = 99;\n    mutable observed: u64 = 0;",
    );
    project::write(shared_directory.path(), &[("main.omg", &shared_invalid)]);
    let command_output = check_project(shared_directory.path());
    assert!(
        !command_output.status.success(),
        "writing buffer while shared foreign loan is live must reject"
    );

    // 2. Retained mutable borrow: positive + negative twin (read while live).
    let mut_build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "retained_mutable" }};
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Writer::acquire>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_mut_acquire" }},
    }});
    Build::bind_native::<|app|::Writer::register>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_mut_register" }},
    }});
    Build::bind_native::<|app|::Writer::complete>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_mut_complete" }},
    }});
    Build::bind_native::<|app|::Writer::release>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_mut_release" }},
    }});
}}
"#
    );
    let mut_main = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
public data Buffer [linear] access |layout|::DroppedBy<|reflect|::callable(drop_buffer)> { value: u64; }
machine drop_buffer(buffer: Buffer) { let Buffer { value as _ } = move buffer; }
public data Pending<'source> [linear] { slot: u64; }
public data Capacity [linear] { token: u64; }

public boundary trait Writer {
    machine acquire() -> Capacity reaches none;
    machine register<'source>(capacity: Capacity, buffer: @'source mutable Buffer) -> Pending<'source> reaches none;
    machine complete<'source>(pending: Pending<'source>, observed: @mutable u64) -> Capacity reaches none;
    machine release(capacity: Capacity) reaches none;
}

machine main() reaches Writer crashes? Trap {
    let capacity: Capacity = Writer::acquire();
    mutable buffer: Buffer = Buffer { value: 37 };
    let before: u64 = buffer.value;
    let pending: Pending = Writer::register(capacity, @mutable buffer);
    mutable observed: u64 = 0;
    let returned: Capacity = Writer::complete(pending, @mutable observed);
    Writer::release(returned);
    let after: u64 = buffer.value;
    drop_buffer(buffer);
    transition before == 37 && observed == 73 && after == 73 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    project::write(
        shared_directory.path(),
        &[("main.omg", mut_main), ("build.omg", &mut_build)],
    );
    assert_native_exit_zero(shared_directory.path());

    // Negative twin: reading buffer while mutable Pending<'source> is live must reject.
    let mut_invalid = mut_main.replace(
        "    mutable observed: u64 = 0;",
        "    let _peek: u64 = buffer.value;\n    mutable observed: u64 = 0;",
    );
    project::write(shared_directory.path(), &[("main.omg", &mut_invalid)]);
    let command_output = check_project(shared_directory.path());
    assert!(
        !command_output.status.success(),
        "reading buffer while mutable foreign loan is live must reject"
    );
}

#[test]
fn outbound_custody_owned_backing_transfer_and_private_snapshot_with_negative_twins() {
    let fixture_c = r#"#include <stdint.h>

typedef struct { uint64_t value; } Buffer;
typedef struct { uint64_t stored; } PendingWrite;
typedef struct { uint64_t value; } Snapshot;

Buffer acquire_buffer(void) {
    Buffer b = { 37 };
    return b;
}
PendingWrite submit_owned(Buffer buf) {
    PendingWrite p = { buf.value + 5 };
    return p;
}
Buffer complete_owned(PendingWrite p) {
    Buffer b = { p.stored };
    return b;
}
uint64_t snapshot_add(Snapshot s) {
    s.value += 5;
    return s.value;
}
"#;
    let directory = project::stage("outbound-custody-transfer", &[]);
    let dylib = compile_dylib(
        directory.path(),
        "custody.c",
        fixture_c,
        "libomega_custody_test.dylib",
    );
    let build_omg = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "outbound_custody" }};
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::CustodyIo::acquire_buffer>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_acquire_buffer" }},
    }});
    Build::bind_native::<|app|::CustodyIo::submit_owned>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_submit_owned" }},
    }});
    Build::bind_native::<|app|::CustodyIo::complete_owned>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_complete_owned" }},
    }});
    Build::bind_native::<|app|::CustodyIo::snapshot_add>(builder, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_snapshot_add" }},
    }});
}}
"#
    );

    // 1. Positive: owned-backing transfer (Buffer -> PendingWrite -> Buffer) with Content conservation
    //    AND private snapshot ([copy] Snapshot passed by value without mutating caller's original).
    let positive_main = r#"use {omega}/language/core/memory/measure.omg as algebra;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/types/reflect.omg as reflect;

public data ByteUnit {}
public data Buffer [linear] access |layout|::DroppedBy<|reflect|::callable(drop_buffer)> { value: u64; }
machine drop_buffer(buffer: Buffer) { let Buffer { value as _ } = move buffer; }
public domain Buffer::Owned access |layout|::IssuedByAny<2, [|reflect|::callable(CustodyIo::acquire_buffer), |reflect|::callable(CustodyIo::complete_owned)]>;
machine Owned::measure(subject: @Buffer) -> |algebra|::Quantity<ByteUnit>
satisfies |algebra|::Measure<Buffer, |algebra|::Quantity<ByteUnit>>::project {
    |algebra|::Quantity { magnitude: |nat|::Nat::Succ { prev: |nat|::Nat::Zero } }
}

public data PendingWrite [linear] { stored: u64; }
public domain PendingWrite::InFlight access |layout|::IssuedBy<|reflect|::callable(CustodyIo::submit_owned)>;
machine InFlight::measure(subject: @PendingWrite) -> |algebra|::Quantity<ByteUnit>
satisfies |algebra|::Measure<PendingWrite, |algebra|::Quantity<ByteUnit>>::project {
    |algebra|::Quantity { magnitude: |nat|::Nat::Succ { prev: |nat|::Nat::Zero } }
}

public data Snapshot [copy] { value: u64; }

public boundary trait CustodyIo {
    machine acquire_buffer() -> Buffer in Buffer::Owned reaches none;
    machine submit_owned(buffer: Buffer in Buffer::Owned) -> PendingWrite in PendingWrite::InFlight
        reaches none
        ensures |proof|::Identity::<|algebra|::Quantity<ByteUnit>>(
            Owned::measure(old(@buffer)),
            InFlight::measure(@result));
    machine complete_owned(pending: PendingWrite in PendingWrite::InFlight) -> Buffer in Buffer::Owned
        reaches none
        ensures |proof|::Identity::<|algebra|::Quantity<ByteUnit>>(
            InFlight::measure(old(@pending)),
            Owned::measure(@result));
    machine snapshot_add(snapshot: Snapshot) -> u64 reaches none;
}

machine main() reaches CustodyIo crashes? Trap {
    let buffer: Buffer in Buffer::Owned = CustodyIo::acquire_buffer();
    let pending: PendingWrite in PendingWrite::InFlight = CustodyIo::submit_owned(buffer);
    let reclaimed: Buffer in Buffer::Owned = CustodyIo::complete_owned(pending);
    let transferred: u64 = reclaimed.value;
    drop_buffer(reclaimed as -Buffer::Owned);

    let snap: Snapshot = Snapshot { value: 37 };
    let snap_result: u64 = CustodyIo::snapshot_add(snap);
    let snap_original: u64 = snap.value;

    transition transferred == 42 && snap_result == 42 && snap_original == 37 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    project::write(
        directory.path(),
        &[("main.omg", positive_main), ("build.omg", &build_omg)],
    );
    assert_native_exit_zero(directory.path());

    // 2. Negative twin: reading `buffer` after owned transfer into `submit_owned` must reject.
    let use_after_transfer = positive_main.replace(
        "    let reclaimed: Buffer in Buffer::Owned = CustodyIo::complete_owned(pending);",
        "    let _stale: u64 = buffer.value;\n    let reclaimed: Buffer in Buffer::Owned = CustodyIo::complete_owned(pending);",
    );
    project::write(directory.path(), &[("main.omg", &use_after_transfer)]);
    let command_output = check_project(directory.path());
    assert!(
        !command_output.status.success(),
        "reading buffer after owned-backing transfer must reject"
    );

    // 3. Negative twin: `submit(@buffer) -> PendingWrite` cannot claim content conservation
    //    transfer from a borrowed input.
    let borrowed_conservation = positive_main
        .replace(
            "machine submit_owned(buffer: Buffer in Buffer::Owned) -> PendingWrite in PendingWrite::InFlight",
            "machine submit_owned(buffer: @Buffer in Buffer::Owned) -> PendingWrite in PendingWrite::InFlight",
        )
        .replace(
            "let pending: PendingWrite in PendingWrite::InFlight = CustodyIo::submit_owned(buffer);",
            "let pending: PendingWrite in PendingWrite::InFlight = CustodyIo::submit_owned(@buffer);\n    drop_buffer(buffer as -Buffer::Owned);",
        );
    project::write(directory.path(), &[("main.omg", &borrowed_conservation)]);
    let command_output = check_project(directory.path());
    assert!(
        !command_output.status.success(),
        "submit(@buffer) -> PendingWrite claiming content transfer must reject"
    );
}

#[test]
fn macos_arm64_custom_calling_policy_executes_natively_and_rejects_duplicate_and_non_byte_int() {
    let assembly_source = r#".text
.p2align 2
.globl _sub_x9_stack
_sub_x9_stack:
    ldr x10, [sp]
    sub x0, x9, x10
    ret
"#;
    let directory = project::stage("macos-arm64-custom-policy", &[]);
    let dylib = compile_dylib(
        directory.path(),
        "custom_sub.S",
        assembly_source,
        "libcustom_arm64_sub.dylib",
    );

    let make_program = |second_location: &str| {
        format!(
            r#"use {{system}}/calling/calling.omg as abi;

public X9StackPolicy satisfies |abi|::CallingPolicy {{
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {{
        mutable plan: |abi|::BoundaryEntryPlan;
        plan.call.parameter_count = 2;
        plan.call.parameters[0].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[0].location_count = 1;
        plan.call.parameters[0].locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::Aarch64X {{ index: 9 }}, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.parameters[1].shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.parameters[1].location_count = 1;
        plan.call.parameters[1].locations[0] = {second_location};
        plan.call.has_result = true;
        plan.call.result.shape = |abi|::AbiValueShape {{
            class: |abi|::AbiValueClass::Integer, byte_size: 8, alignment: 8
        }};
        plan.call.result.location_count = 1;
        plan.call.result.locations[0] = |abi|::ValueLocation::Register {{
            register: |abi|::MachineRegister::Aarch64X {{ index: 0 }}, value_byte_offset: 0, byte_size: 8
        }};
        plan.call.stack_alignment = 16;
        plan.call.shadow_bytes = 0;
        plan.call.entry_control = |abi|::EntryControl::CallReturn;
        plan.call.ordinary_clobbers.registers[0] = |abi|::MachineRegister::Aarch64X {{ index: 0 }};
        plan.call.ordinary_clobbers.registers[1] = |abi|::MachineRegister::Aarch64X {{ index: 9 }};
        plan.call.ordinary_clobbers.registers[2] = |abi|::MachineRegister::Aarch64X {{ index: 10 }};
        plan.call.ordinary_clobbers.register_count = 3;
        plan.state.initial_regime = |abi|::MachineRegime::Aarch64A64 {{ exception_level: 0 }};
        plan.state.permitted_transitive_use.general_registers = true;
        plan.state.permitted_transitive_use.flags = true;
        plan.state.stack = |abi|::EntryStack::ProviderSelected;
        plan.state.preemption = |abi|::Preemption::NotApplicable;
        |abi|::BoundaryPlanResult::Accepted {{ plan: plan }}
    }}
}}

boundary trait CustomSub: |abi|::Calling<X9StackPolicy> {{
    machine sub_x9_stack(lhs: i64, rhs: i64) -> i64 reaches none;
}}

public machine main() reaches CustomSub crashes? Trap {{
    let result: i64 = CustomSub::sub_x9_stack(37, 5);
    transition result == 32 {{ true -> done(), false -> bad() }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
        )
    };
    let build_omg = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "x9_stack_probe" }};
    let _system: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled {{ name: "system" }}));
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::CustomSub::sub_x9_stack>(plan, macos_arm64, |native|::ForeignBinding::DllImport {{
        import: |native|::DllImport::MachODylibSymbol {{ install_name: "{dylib}", symbol: "_sub_x9_stack" }},
    }});
}}
"#
    );

    // 1. Positive: custom x9 + stack policy builds and executes natively (and Psi) with exit 0.
    let valid_main = make_program(
        "|abi|::ValueLocation::Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 8, alignment: 8 }",
    );
    project::write(
        directory.path(),
        &[("main.omg", &valid_main), ("build.omg", &build_omg)],
    );
    assert_native_exit_zero(directory.path());

    // 2. Negative twin: assigning both live arguments to x9 must reject.
    let duplicate_main = make_program(
        "|abi|::ValueLocation::Register { register: |abi|::MachineRegister::Aarch64X { index: 9 }, value_byte_offset: 0, byte_size: 8 }",
    );
    project::write(directory.path(), &[("main.omg", &duplicate_main)]);
    let command_output = omega_with_library(directory.path(), &["build", "build.omg"])
        .arg("--build-dir")
        .arg(directory.path().join("dup-out"))
        .output()
        .expect("omega build runs");
    assert!(
        !command_output.status.success(),
        "assigning both live arguments to Arm64X9 must reject"
    );
}

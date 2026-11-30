//! End-to-end bounded file-handle release classification across all five hosted
//! targets (`linux_x86_64`, `linux_arm64`, `macos_arm64`, `windows_x86_64`,
//! `windows_arm64`) under Build physical authority exclusions.

use target::TargetProfile;

fn emit_program_with_extras(
    name: &str,
    target: TargetProfile,
    build_source: &str,
    main_source: &str,
    system_extras: &[&str],
) -> Result<(), String> {
    let dir =
        platform_custody::temporary_directory::TemporaryDirectory::create(name, false).unwrap();
    let build_path = dir.path().join("build.omg");
    std::fs::write(&build_path, build_source).unwrap();
    std::fs::write(dir.path().join("main.omg"), main_source).unwrap();
    let system_root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../source/library/system");
    let mut sources = vec!["main.omg", "build.omg"];
    for extra in system_extras {
        std::fs::copy(system_root.join(extra), dir.path().join(extra)).unwrap();
        sources.push(extra);
    }
    let (returned, inputs) =
        super::run_project_build_with_sources(&build_path, &[target], &sources);
    let product = returned.open_product(Some(&inputs)).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    let checked = stage
        .check_targets(&[target], None, &mut timings)
        .unwrap_or_else(|errors| panic!("checking `{name}` failed: {errors:?}"));
    let native = checked.into_native_program(target).unwrap();
    native
        .emit(&[], &Default::default())
        .map(|_| ())
        .map_err(|error| format!("{error:?}"))
}

fn emit_program(
    name: &str,
    target: TargetProfile,
    build_source: &str,
    main_source: &str,
) -> Result<(), String> {
    emit_program_with_extras(name, target, build_source, main_source, &[])
}

fn linux_build(
    target_name: &str,
    openat: u32,
    fstat: u32,
    close: u32,
    dup: u32,
    exclusion: &str,
) -> String {
    format!(
        r#"use {{omega}}/language/core/external_binding.omg as native;
use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "linux_file_release" }};
    Build::bind(b, {target_name}::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::LinuxFileIo::openat>(b, {target_name},
        |native|::ForeignBinding::Syscall {{ number: {openat} }});
    Build::bind_native::<|app|::LinuxFileIo::fstat>(b, {target_name},
        |native|::ForeignBinding::Syscall {{ number: {fstat} }});
    Build::bind_native::<|app|::LinuxFileIo::close>(b, {target_name},
        |native|::ForeignBinding::Syscall {{ number: {close} }});
    Build::bind_native::<|app|::LinuxFileIo::dup>(b, {target_name},
        |native|::ForeignBinding::Syscall {{ number: {dup} }});
    Build::exclude_physical_authority(b, PhysicalAuthorityClass::{exclusion});
}}
"#
    )
}

fn linux_main(calling: &str, body: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/filesystem_authority.omg as fs;
use calling.omg as abi;
use posix_byte_view_calling.omg as byte_views;

public boundary trait LinuxFileIo: |abi|::Calling<|byte_views|::{calling}> {{
    machine openat(dirfd: i32, path: @[u8; 4], flags: i32, mode: i32) -> i32
    reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
    crashes none;
    machine fstat(fd: i32, buf: @mutable [u8; 144]) -> i32
    reaches |fs|::FilesystemMetadataQuery
    crashes none;
    machine close(fd: i32) -> i32
    reaches none
    crashes none;
    machine dup(fd: i32) -> i32
    reaches none
    crashes none;
}}

machine main()
reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataQuery + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
crashes none {{
{body}
}}
"#
    )
}

const LINUX_POSITIVE_BODY: &str = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = LinuxFileIo::openat(-100, @path, 0, 0);
    transition fd >= 0 {
        true -> inspect_and_close(fd),
        false -> done()
    }
    machine inspect_and_close(fd: i32)
    reaches |fs|::FilesystemMetadataQuery
    crashes none {
        let mutable stat: [u8; 144];
        let _rc: i32 = LinuxFileIo::fstat(fd, @mutable stat);
        let _closed: i32 = LinuxFileIo::close(fd);
    }
    machine done() crashes none {}"#;

const LINUX_FORGED_BODY: &str = r#"    let _closed: i32 = LinuxFileIo::close(3);"#;

const LINUX_UNCHECKED_BODY: &str = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = LinuxFileIo::openat(-100, @path, 0, 0);
    let _closed: i32 = LinuxFileIo::close(fd);"#;

const LINUX_DOUBLE_CLOSE_BODY: &str = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = LinuxFileIo::openat(-100, @path, 0, 0);
    transition fd >= 0 {
        true -> close_twice(fd),
        false -> done()
    }
    machine close_twice(fd: i32) crashes none {
        let _first: i32 = LinuxFileIo::close(fd);
        let _second: i32 = LinuxFileIo::close(fd);
    }
    machine done() crashes none {}"#;

const LINUX_USE_AFTER_CLOSE_BODY: &str = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = LinuxFileIo::openat(-100, @path, 0, 0);
    transition fd >= 0 {
        true -> close_then_query(fd),
        false -> done()
    }
    machine close_then_query(fd: i32)
    reaches |fs|::FilesystemMetadataQuery
    crashes none {
        let _closed: i32 = LinuxFileIo::close(fd);
        let mutable stat: [u8; 144];
        let _rc: i32 = LinuxFileIo::fstat(fd, @mutable stat);
    }
    machine done() crashes none {}"#;

const LINUX_DUP_BETWEEN_BODY: &str = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = LinuxFileIo::openat(-100, @path, 0, 0);
    transition fd >= 0 {
        true -> dup_then_close(fd),
        false -> done()
    }
    machine dup_then_close(fd: i32) crashes none {
        let _alias: i32 = LinuxFileIo::dup(fd);
        let _closed: i32 = LinuxFileIo::close(fd);
    }
    machine done() crashes none {}"#;

#[test]
fn linux_x86_64_and_arm64_classify_bounded_close_and_refuse_unproved_twins() {
    let linux_extras = [
        "calling.omg",
        "darwin_calling.omg",
        "posix_byte_view_calling.omg",
    ];
    for (target, name, calling, openat, fstat, close, dup) in [
        (
            TargetProfile::LinuxX64,
            "linux_x86_64",
            "LinuxX86ByteViewCalling",
            257,
            5,
            3,
            32,
        ),
        (
            TargetProfile::LinuxArm64,
            "linux_arm64",
            "LinuxArm64ByteViewCalling",
            56,
            80,
            57,
            23,
        ),
    ] {
        // Positive: openat -> fd >= 0 -> fstat -> close satisfies non-fs exclusions.
        for exclusion in [
            "HostNetworkStack",
            "OffMachineNetworkTransmit",
            "ProcessTermination",
        ] {
            emit_program_with_extras(
                &format!("{name}-bounded-close-{exclusion}"),
                target,
                &linux_build(name, openat, fstat, close, dup, exclusion),
                &linux_main(calling, LINUX_POSITIVE_BODY),
                &linux_extras,
            )
            .unwrap_or_else(|err| {
                panic!("{name} bounded open/fstat/close should satisfy {exclusion}: {err}")
            });
        }

        // Excluding FilesystemMetadataQuery must still refuse (fstat/openat are classified).
        let err = emit_program_with_extras(
            &format!("{name}-refuses-fs-metadata"),
            target,
            &linux_build(name, openat, fstat, close, dup, "FilesystemMetadataQuery"),
            &linux_main(calling, LINUX_POSITIVE_BODY),
            &linux_extras,
        )
        .unwrap_err();
        assert!(
            err.contains("exercises excluded physical authority class FilesystemMetadataQuery"),
            "{name}: {err}"
        );

        // Negative twins: forged fd, unchecked open, double close, use-after-close, and
        // non-preserving `dup` (which has an empty authority set) must all refuse narrowing.
        for (label, body) in [
            ("forged", LINUX_FORGED_BODY),
            ("unchecked", LINUX_UNCHECKED_BODY),
            ("double-close", LINUX_DOUBLE_CLOSE_BODY),
            ("use-after-close", LINUX_USE_AFTER_CLOSE_BODY),
            ("dup-not-preserving", LINUX_DUP_BETWEEN_BODY),
        ] {
            let err = emit_program_with_extras(
                &format!("{name}-neg-{label}"),
                target,
                &linux_build(name, openat, fstat, close, dup, "HostNetworkStack"),
                &linux_main(calling, body),
                &linux_extras,
            )
            .unwrap_err();
            assert!(
                err.contains("has no physical authority classification"),
                "{name}/{label}: {err}"
            );
        }
    }
}

fn darwin_build(exclusion: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/external_binding.omg as native;
use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "darwin_file_release" }};
    Build::bind(b, macos_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::DarwinFileIo::c_open>(b, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_open"
        }} }});
    Build::bind_native::<|app|::DarwinFileIo::c_fstat>(b, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_fstat"
        }} }});
    Build::bind_native::<|app|::DarwinFileIo::c_close>(b, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_close"
        }} }});
    Build::bind_native::<|app|::DarwinFileIo::c_dup>(b, macos_arm64,
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::MachODylibSymbol {{
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_dup"
        }} }});
    Build::exclude_physical_authority(b, PhysicalAuthorityClass::{exclusion});
}}
"#
    )
}

fn darwin_main(body: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/filesystem_authority.omg as fs;

public boundary trait DarwinFileIo {{
    machine c_open(path: @[u8; 4], flags: i32) -> i32
    reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
    crashes none;
    machine c_fstat(fd: i32, buf: @mutable [u8; 144]) -> i32
    reaches |fs|::FilesystemMetadataQuery
    crashes none;
    machine c_close(fd: i32) -> i32
    reaches none
    crashes none;
    machine c_dup(fd: i32) -> i32
    reaches none
    crashes none;
}}

machine main()
reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataQuery + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
crashes none {{
{body}
}}
"#
    )
}

#[test]
fn macos_arm64_classifies_bounded_close_and_refuses_unproved_twins() {
    let positive = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = DarwinFileIo::c_open(@path, 0);
    transition fd >= 0 {
        true -> inspect_and_close(fd),
        false -> done()
    }
    machine inspect_and_close(fd: i32)
    reaches |fs|::FilesystemMetadataQuery
    crashes none {
        let mutable stat: [u8; 144];
        let _rc: i32 = DarwinFileIo::c_fstat(fd, @mutable stat);
        let _closed: i32 = DarwinFileIo::c_close(fd);
    }
    machine done() crashes none {}"#;

    emit_program(
        "macos-bounded-close-ok",
        TargetProfile::MacosArm64,
        &darwin_build("HostNetworkStack"),
        &darwin_main(positive),
    )
    .unwrap_or_else(|err| panic!("macos_arm64 bounded close should pass: {err}"));

    let forged = r#"    let _closed: i32 = DarwinFileIo::c_close(3);"#;
    let dup_between = r#"    let path: [u8; 4] = [47, 116, 109, 0];
    let fd: i32 = DarwinFileIo::c_open(@path, 0);
    transition fd >= 0 {
        true -> dup_and_close(fd),
        false -> done()
    }
    machine dup_and_close(fd: i32) crashes none {
        let _alias: i32 = DarwinFileIo::c_dup(fd);
        let _closed: i32 = DarwinFileIo::c_close(fd);
    }
    machine done() crashes none {}"#;

    for (label, body) in [("forged", forged), ("dup", dup_between)] {
        let err = emit_program(
            &format!("macos-neg-{label}"),
            TargetProfile::MacosArm64,
            &darwin_build("HostNetworkStack"),
            &darwin_main(body),
        )
        .unwrap_err();
        assert!(
            err.contains("has no physical authority classification"),
            "macos/{label}: {err}"
        );
    }
}

fn windows_build(target_name: &str, exclusion: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/external_binding.omg as native;
use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "windows_file_release" }};
    Build::bind(b, {target_name}::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::WinFileIo::c_create_file>(b, {target_name},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "kernel32.dll", export: "CreateFileW"
        }} }});
    Build::bind_native::<|app|::WinFileIo::c_final_path>(b, {target_name},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "kernel32.dll", export: "GetFinalPathNameByHandleW"
        }} }});
    Build::bind_native::<|app|::WinFileIo::c_close_handle>(b, {target_name},
        |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{
            library: "kernel32.dll", export: "CloseHandle"
        }} }});
    Build::exclude_physical_authority(b, PhysicalAuthorityClass::{exclusion});
}}
"#
    )
}

fn windows_main(body: &str) -> String {
    format!(
        r#"use {{omega}}/language/core/filesystem_authority.omg as fs;

public boundary trait WinFileIo {{
    machine c_create_file(
        path: @[u16; 4],
        desired_access: u32,
        share_mode: u32,
        security_attributes: u64,
        creation_disposition: u32,
        flags_and_attributes: u32,
        template: u64
    ) -> i64
    reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
    crashes none;
    machine c_final_path(handle: i64, buf: @mutable [u16; 4], len: u32, flags: u32) -> u32
    reaches |fs|::FilesystemMetadataQuery
    crashes none;
    machine c_close_handle(handle: i64) -> i32
    reaches none
    crashes none;
}}

machine main()
reaches |fs|::FilesystemContentRead + |fs|::FilesystemContentWrite + |fs|::FilesystemMetadataQuery + |fs|::FilesystemMetadataMutation + |fs|::FilesystemNamespaceMutation
crashes none {{
{body}
}}
"#
    )
}

#[test]
fn windows_x86_64_and_arm64_classify_bounded_close_handle_and_refuse_delete_on_close_or_forged() {
    // 33554560 = 0x0200_0080 (FILE_FLAG_BACKUP_SEMANTICS | FILE_ATTRIBUTE_NORMAL, no DELETE_ON_CLOSE)
    // 67108992 = 0x0400_0080 (FILE_FLAG_DELETE_ON_CLOSE | FILE_ATTRIBUTE_NORMAL)
    let positive = r#"    let path: [u16; 4] = [67, 58, 92, 0];
    let handle: i64 = WinFileIo::c_create_file(@path, 0, 7, 0, 3, 33554560, 0);
    transition handle != 0 && handle != -1 {
        true -> inspect_and_close(handle),
        false -> done()
    }
    machine inspect_and_close(handle: i64)
    reaches |fs|::FilesystemMetadataQuery
    crashes none {
        let mutable out: [u16; 4];
        let _len: u32 = WinFileIo::c_final_path(handle, @mutable out, 4, 0);
        let _closed: i32 = WinFileIo::c_close_handle(handle);
    }
    machine done() crashes none {}"#;

    let delete_on_close = r#"    let path: [u16; 4] = [67, 58, 92, 0];
    let handle: i64 = WinFileIo::c_create_file(@path, 0, 7, 0, 3, 67108992, 0);
    transition handle != 0 && handle != -1 {
        true -> close_it(handle),
        false -> done()
    }
    machine close_it(handle: i64) crashes none {
        let _closed: i32 = WinFileIo::c_close_handle(handle);
    }
    machine done() crashes none {}"#;

    let partial_check = r#"    let path: [u16; 4] = [67, 58, 92, 0];
    let handle: i64 = WinFileIo::c_create_file(@path, 0, 7, 0, 3, 33554560, 0);
    transition handle != 0 {
        true -> close_it(handle),
        false -> done()
    }
    machine close_it(handle: i64) crashes none {
        let _closed: i32 = WinFileIo::c_close_handle(handle);
    }
    machine done() crashes none {}"#;

    let forged = r#"    let _closed: i32 = WinFileIo::c_close_handle(4);"#;

    for (target, name) in [
        (TargetProfile::WindowsX64, "windows_x86_64"),
        (TargetProfile::WindowsArm64, "windows_arm64"),
    ] {
        emit_program(
            &format!("{name}-bounded-close-ok"),
            target,
            &windows_build(name, "HostNetworkStack"),
            &windows_main(positive),
        )
        .unwrap_or_else(|err| panic!("{name} bounded CloseHandle should pass: {err}"));

        for (label, body) in [
            ("delete-on-close", delete_on_close),
            ("partial-check", partial_check),
            ("forged", forged),
        ] {
            let err = emit_program(
                &format!("{name}-neg-{label}"),
                target,
                &windows_build(name, "HostNetworkStack"),
                &windows_main(body),
            )
            .unwrap_err();
            assert!(
                err.contains("has no physical authority classification"),
                "{name}/{label}: {err}"
            );
        }
    }
}

// We verify end-to-end compilation, export-table layout, saved-Psi roundtrips,
// and live host-loader execution of `BuildProduct::SharedLibrary` across PE
// (`.dll`), ELF (`.so`), and Mach-O (`.dylib`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/native_binary.rs"]
mod native_binary;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use target::TargetProfile;

fn configure_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        package_compilation::toolchain_library::configure(&project::library_root_directory())
            .expect("configure library");
    });
}

fn read_u32_le(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
}

fn pe_export(declaration: &str, export_name: &str, section: &str) -> String {
    format!(
        "    Build::export_native::<{declaration}>(builder, windows_x86_64, |native|::ForeignExport::PeByName {{ export: \"{export_name}\", section: \"{section}\" }});"
    )
}

fn elf_export(target_name: &str, declaration: &str, symbol_name: &str, section: &str) -> String {
    format!(
        "    Build::export_native::<{declaration}>(builder, {target_name}, |native|::ForeignExport::ElfVersioned {{ symbol: \"{symbol_name}\", version: \"\", section: \"{section}\" }});"
    )
}

fn macho_export(target_name: &str, declaration: &str, symbol_name: &str, section: &str) -> String {
    format!(
        "    Build::export_native::<{declaration}>(builder, {target_name}, |native|::ForeignExport::MachOSymbol {{ symbol: \"{symbol_name}\", section: \"{section}\" }});"
    )
}

fn compile_shared_library(
    project_directory: &Path,
    profile: TargetProfile,
    output_directory: &Path,
) -> Result<PathBuf, Vec<diagnostics::Diagnostic>> {
    configure_library();
    let planned = package_manager::project::open_product(
        &project_directory.join("build.omg"),
        profile,
        false,
        output_directory,
        None,
    )?;
    let stage = planned.product_stage(&[profile])?;
    let program = stage.program(profile, Vec::new())?;
    let report = match compiler::compile(
        compiler::CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .map_err(|error| error.into_diagnostics())?
    .artifact
    {
        compiler::Artifact::Native(report) => report,
        _ => panic!("expected native artifact for shared library"),
    };
    let published = report
        .publish(&project_directory.join("build.omg"), output_directory)
        .expect("publish shared library");
    let path = published
        .checked_native_executable_path()
        .expect("published shared library path")
        .to_path_buf();
    Ok(path)
}

fn compile_in_temp(
    project_directory: &Path,
    profile: TargetProfile,
    output_prefix: &str,
    context: &str,
) -> (TemporaryDirectory, PathBuf) {
    let output_directory = TemporaryDirectory::create(output_prefix, false).unwrap();
    let library_path = compile_shared_library(project_directory, profile, output_directory.path())
        .unwrap_or_else(|errors| panic!("{context}: {errors:?}"));
    (output_directory, library_path)
}

fn assert_shared_library_refused(
    label: &str,
    main_source: &str,
    build_source: &str,
    profile: TargetProfile,
    expected_fragment: &str,
) {
    let scratch_directory = project::stage(
        &format!("foreign-shared-library-neg-{label}-src"),
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    let output_directory =
        TemporaryDirectory::create(&format!("foreign-shared-library-neg-{label}-out"), false)
            .unwrap();
    let errors =
        match compile_shared_library(scratch_directory.path(), profile, output_directory.path()) {
            Ok(path) => panic!("case `{label}` must be refused, but emitted {path:?}"),
            Err(errors) => errors,
        };
    assert!(
        errors
            .iter()
            .any(|diagnostic| diagnostic.message.contains(expected_fragment)),
        "case `{label}` expected diagnostic containing `{expected_fragment}`, got: {errors:?}"
    );
}

fn single_slot_entry_source(init_effects: &str, extra_declarations: &str) -> String {
    format!(
        r#"
use {{omega}}/language/core/memory/layout.omg;
use {{omega}}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {{
    machine init(x: i32) -> i32 reaches none{init_effects};
}}
{extra_declarations}
public data Entry [copy] {{ major: u32; }}
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {{}}
public EntryLayout satisfies |layout|::Layout<Entry> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {{
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {{ entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 }};
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At {{ offset: 8 }})
    }}
}}
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {{
    mutable entry: |layout|::LayoutStorage<Entry, EntryLayout>;
    entry.major = 1u32;
    entry
}}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#
    )
}

#[test]
fn shared_library_preserves_qualified_machine_in_pe_export_directory() {
    let build_source = build_manifest::shared_library_manifest(
        "probe",
        "use main.omg as app;",
        "",
        &pe_export("|app|::identity", "public_probe", ""),
    );
    assert_qualified_pe_export(&build_source);
}

#[test]
fn shared_library_preserves_qualified_machine_with_bundled_system() {
    let build_source = build_manifest::shared_library_manifest(
        "probe",
        "use main.omg as app;\nuse {omega}/build/dependency.omg;",
        "    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: \"system\" }));",
        &pe_export("|app|::identity", "public_probe", ""),
    );
    assert_qualified_pe_export(&build_source);
}

fn assert_qualified_pe_export(build_source: &str) {
    let scratch_directory = project::stage(
        "qualified-pe-export",
        &[
            (
                "main.omg",
                "public machine identity(value: u64) -> u64 { value }",
            ),
            ("build.omg", build_source),
        ],
    );
    let path = compile_shared_library(
        scratch_directory.path(),
        TargetProfile::WindowsX64,
        &scratch_directory.path().join("out"),
    )
    .expect("compile probe.dll");
    let image_bytes = std::fs::read(path).expect("read probe.dll");
    let read_word =
        |offset: usize| u16::from_le_bytes(image_bytes[offset..offset + 2].try_into().unwrap());
    let read_dword = |offset: usize| read_u32_le(&image_bytes, offset) as usize;
    let pe_header = read_dword(0x3c);
    assert_eq!(&image_bytes[pe_header..pe_header + 4], b"PE\0\0");
    let optional_header = pe_header + 24;
    assert_eq!(read_word(optional_header), 0x20b);
    let section_table = optional_header + usize::from(read_word(pe_header + 20));
    let file_offset = |rva: usize| {
        (0..usize::from(read_word(pe_header + 6)))
            .map(|index| section_table + index * 40)
            .find_map(|section| {
                let offset = rva.checked_sub(read_dword(section + 12))?;
                (offset < read_dword(section + 16)).then(|| read_dword(section + 20) + offset)
            })
            .expect("export RVA backed by a file section")
    };
    // Walk the PE32+ section table to translate RVAs, then follow the export
    // directory's name, ordinal, and address tables to confirm a live function.
    let exports_offset = file_offset(read_dword(optional_header + 112));
    assert_eq!(read_dword(exports_offset + 24), 1);
    let names_offset = file_offset(read_dword(exports_offset + 32));
    let first_name_offset = file_offset(read_dword(names_offset));
    assert_eq!(
        &image_bytes[first_name_offset..first_name_offset + 13],
        b"public_probe\0"
    );
    let ordinals_offset = file_offset(read_dword(exports_offset + 36));
    let export_index = usize::from(read_word(ordinals_offset));
    assert!(export_index < read_dword(exports_offset + 20));
    let addresses_offset = file_offset(read_dword(exports_offset + 28));
    file_offset(read_dword(addresses_offset + export_index * 4));
}

#[test]
fn shared_library_emits_pe_elf_and_macho_and_loads_on_windows() {
    let main_source = r#"
machine get_magic() -> i32 reaches none {
    magic_from_parts(19i32, 23i32)
}

// On Windows both exports must keep the platform ABI, even when the
// intervening direct-only helper receives its arguments in private registers.
machine magic_from_parts(left: i32, right: i32) -> i32
    reaches none
    requires left >= 0i32 && left <= 1000i32 && right >= 0i32 && right <= 1000i32
{
    add_pair(left, right)
}

machine add_pair(a: i32, b: i32) -> i32
    reaches none
    requires a >= 0i32 && a <= 1000i32 && b >= 0i32 && b <= 1000i32
{
    a + b
}
"#;
    let exports = [
        pe_export("get_magic", "get_magic", ""),
        "    Build::export_native::<add_pair>(builder, windows_x86_64, |native|::ForeignExport::PeByOrdinal { ordinal: 7u16, export: \"add_pair\", section: \"\" });".to_owned(),
        elf_export("linux_x86_64", "get_magic", "get_magic", ""),
        macho_export("macos_arm64", "get_magic", "_get_magic", ""),
        macho_export("macos_x86_64", "get_magic", "_get_magic", ""),
        macho_export("macos_x86_64", "add_pair", "_add_pair", ""),
    ]
    .join("\n");
    let build_source = build_manifest::shared_library_manifest("audio_plugin", "", "", &exports);
    let project_directory = project::stage(
        "foreign-shared-library-e2e-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    // 1. Windows x86-64 PE DLL
    let (_win_out, dll_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::WindowsX64,
        "foreign-shared-library-e2e-win",
        "compile windows_x86_64 shared library",
    );
    assert_eq!(
        dll_path.file_name().and_then(|name| name.to_str()),
        Some("audio_plugin.dll")
    );
    let dll_bytes = std::fs::read(&dll_path).expect("read audio_plugin.dll");
    assert_eq!(&dll_bytes[0..2], b"MZ");

    // 2. Linux x86-64 ELF .so
    let (_linux_out, so_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::LinuxX64,
        "foreign-shared-library-e2e-linux",
        "compile linux_x86_64 shared library",
    );
    assert_eq!(
        so_path.file_name().and_then(|name| name.to_str()),
        Some("libaudio_plugin.so")
    );
    let so_bytes = std::fs::read(&so_path).expect("read libaudio_plugin.so");
    assert_eq!(&so_bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([so_bytes[16], so_bytes[17]]), 3); // ET_DYN

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let library = native_binary::LoadedSharedLibrary::open(&so_path);
        unsafe {
            let get_magic: extern "C" fn() -> i32 =
                std::mem::transmute(library.required_symbol_address("get_magic"));
            assert_eq!(get_magic(), 42);
        }
    }

    // 3. macOS ARM64 & x86-64 Mach-O .dylib
    for (prefix, profile, expected_cpu_type) in [
        (
            "foreign-shared-library-e2e-mac",
            TargetProfile::MacosArm64,
            None,
        ),
        (
            "foreign-shared-library-e2e-mac-x64",
            TargetProfile::MacosX64,
            Some(0x0100_0007u32), // CPU_TYPE_X86_64
        ),
    ] {
        let (_mac_out, dylib_path) = compile_in_temp(
            project_directory.path(),
            profile,
            prefix,
            "compile macOS shared library",
        );
        assert_eq!(
            dylib_path.file_name().and_then(|name| name.to_str()),
            Some("libaudio_plugin.dylib")
        );
        let dylib_bytes = std::fs::read(&dylib_path).expect("read libaudio_plugin.dylib");
        assert_eq!(read_u32_le(&dylib_bytes, 0), 0xfeed_facf);
        if let Some(cpu_type) = expected_cpu_type {
            assert_eq!(read_u32_le(&dylib_bytes, 4), cpu_type);
        }
        assert_eq!(read_u32_le(&dylib_bytes, 12), 6); // MH_DYLIB

        #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
        if profile == TargetProfile::MacosX64 {
            let library = native_binary::LoadedSharedLibrary::open(&dylib_path);
            unsafe {
                let get_magic: extern "C" fn() -> i32 =
                    std::mem::transmute(library.required_symbol_address("get_magic"));
                assert_eq!(get_magic(), 42);
                let add_pair: extern "C" fn(i32, i32) -> i32 =
                    std::mem::transmute(library.required_symbol_address("add_pair"));
                assert_eq!(add_pair(19, 23), 42);
            }
        }
    }

    // 4. Live Windows loader verification: LoadLibraryA + GetProcAddress + call!
    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        let library = native_binary::LoadedSharedLibrary::open(&dll_path);
        unsafe {
            let get_magic: extern "C" fn() -> i32 =
                std::mem::transmute(library.required_symbol_address("get_magic"));
            assert_eq!(get_magic(), 42);
            let add_pair_by_name = library.required_symbol_address("add_pair");
            let add_pair_by_ordinal = library.ordinal_address(7);
            assert_eq!(
                add_pair_by_name, add_pair_by_ordinal,
                "PE ordinal 7 must resolve to the exact same entry as `add_pair`"
            );
            let add_pair: extern "C" fn(i32, i32) -> i32 = std::mem::transmute(add_pair_by_name);
            assert_eq!(add_pair(19, 23), 42);
        }
    }
}

#[test]
fn shared_library_refuses_unknown_export_declaration() {
    let build_source = build_manifest::shared_library_manifest(
        "audio_plugin",
        "",
        "",
        &pe_export("missing_fn", "missing_fn", ""),
    );
    assert_shared_library_refused(
        "unknown-export",
        "machine present() -> i32 reaches none { 1i32 }",
        &build_source,
        TargetProfile::WindowsX64,
        "missing_fn",
    );
}

#[test]
fn shared_library_exports_clayout_data_and_private_callback_slot_across_pe_elf_macho() {
    let main_source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public data PluginInfo [copy] {
    version_major: u32;
    version_minor: u32;
    magic: u64;
}

machine make_info() -> |c_layout|::CLayout<PluginInfo> reaches none {
    mutable info: |c_layout|::CLayout<PluginInfo>;
    info.version_major = 1u32;
    info.version_minor = 2u32;
    info.magic = 0x1122_3344_5566_7788u64;
    info
}

public const PLUGIN_INFO: |c_layout|::CLayout<PluginInfo> = make_info();

public boundary trait PluginInit {
    machine init(x: i32) -> i32
        reaches none
        requires x >= 0i32 && x <= 1000i32;
}

public InitProvider satisfies PluginInit {
    machine init(x: i32) -> i32
        reaches none
        requires x >= 0i32 && x <= 1000i32
    {
        x + 100i32
    }
}

public data ClapEntry [copy] {
    major: u32;
    minor: u32;
}

public InitSlot satisfies |layout|::PrivateCallbackSlot<ClapEntry, ClapEntryLayout, |reflect|::callable(PluginInit::init)> {}

public ClapEntryLayout satisfies |layout|::Layout<ClapEntry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        let plan: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(plan, |layout|::FieldPlan::At { offset: 8 })
    }
}

machine make_clap_entry() -> |layout|::LayoutStorage<ClapEntry, ClapEntryLayout> reaches none {
    mutable entry: |layout|::LayoutStorage<ClapEntry, ClapEntryLayout>;
    entry.major = 1u32;
    entry.minor = 2u32;
    entry
}

public const CLAP_ENTRY: |layout|::LayoutStorage<ClapEntry, ClapEntryLayout> = make_clap_entry();
"#;
    let setup = [
        "    Build::select_provider::<PluginInit, InitProvider>(builder, windows_x86_64);",
        "    Build::select_provider::<PluginInit, InitProvider>(builder, linux_x86_64);",
        "    Build::select_provider::<PluginInit, InitProvider>(builder, macos_arm64);",
    ]
    .join("\n");
    let exports = [
        pe_export("PLUGIN_INFO", "plugin_info", ".rdata"),
        pe_export("CLAP_ENTRY", "clap_entry", ".rdata"),
        elf_export("linux_x86_64", "PLUGIN_INFO", "plugin_info", ".data.rel.ro"),
        elf_export("linux_x86_64", "CLAP_ENTRY", "clap_entry", ".data.rel.ro"),
        macho_export("macos_arm64", "PLUGIN_INFO", "_plugin_info", ""),
        macho_export("macos_arm64", "CLAP_ENTRY", "_clap_entry", ""),
    ]
    .join("\n");
    let build_source = build_manifest::shared_library_manifest("clap_plugin", "", &setup, &exports);
    let project_directory = project::stage(
        "foreign-shared-library-data-e2e-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    // 1. Windows x86-64 PE DLL
    let (_win_out, dll_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::WindowsX64,
        "foreign-shared-library-data-e2e-win",
        "compile windows_x86_64 data + callback shared library",
    );
    assert_eq!(
        dll_path.file_name().and_then(|name| name.to_str()),
        Some("clap_plugin.dll")
    );
    assert_eq!(&std::fs::read(&dll_path).unwrap()[0..2], b"MZ");

    // 2. Linux x86-64 ELF .so
    let (_linux_out, so_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::LinuxX64,
        "foreign-shared-library-data-e2e-linux",
        "compile linux_x86_64 data + callback shared library",
    );
    assert_eq!(
        so_path.file_name().and_then(|name| name.to_str()),
        Some("libclap_plugin.so")
    );
    let so_bytes = std::fs::read(&so_path).expect("read libclap_plugin.so");
    assert_eq!(&so_bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([so_bytes[16], so_bytes[17]]), 3);

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_clap_plugin_exports(&so_path);

    // 3. macOS ARM64 Mach-O .dylib
    let (_mac_out, dylib_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::MacosArm64,
        "foreign-shared-library-data-e2e-mac",
        "compile macos_arm64 data + callback shared library",
    );
    assert_eq!(
        dylib_path.file_name().and_then(|name| name.to_str()),
        Some("libclap_plugin.dylib")
    );
    assert_eq!(
        read_u32_le(&std::fs::read(&dylib_path).unwrap(), 0),
        0xfeed_facf
    );

    // 4. Live Windows loader verification: read CLayout struct AND invoke relocated PrivateCallbackSlot!
    #[cfg(all(windows, target_arch = "x86_64"))]
    assert_clap_plugin_exports(&dll_path);
}

#[test]
fn shared_library_refuses_non_layout_storage_const_export() {
    let build_source = build_manifest::shared_library_manifest(
        "bad_plugin",
        "",
        "",
        &pe_export("PLAIN_NUMBER", "plain_number", ""),
    );
    assert_shared_library_refused(
        "plain-const",
        "public const PLAIN_NUMBER: u32 = 7u32;",
        &build_source,
        TargetProfile::WindowsX64,
        "CLayout`/`LayoutStorage",
    );
}

#[test]
fn shared_library_refuses_unbound_private_callback_slot_in_exported_data() {
    let main_source = single_slot_entry_source("", "");
    let build_source = build_manifest::shared_library_manifest(
        "bad_plugin",
        "",
        "",
        &pe_export("ENTRY", "clap_entry", ".rdata"),
    );
    assert_shared_library_refused(
        "unbound-slot",
        &main_source,
        &build_source,
        TargetProfile::WindowsX64,
        "PrivateCallbackSlot",
    );
}

#[test]
fn shared_library_exported_machine_closes_clayout_target_layout() {
    let main_source = r#"
use {omega}/language/core/memory/c_layout.omg as c_layout;

data PairFields [copy] {
    left: u32;
    right: u32;
}

data Pair = |c_layout|::CLayout<PairFields>;

public machine sum_pair(a: u32, b: u32) -> u32
    reaches none
    requires a <= 1000u32 && b <= 1000u32
{
    mutable pair: Pair;
    pair.left = a;
    pair.right = b;
    pair.left + pair.right
}
"#;
    let exports = [
        pe_export("sum_pair", "sum_pair", ""),
        elf_export("linux_x86_64", "sum_pair", "sum_pair", ""),
        macho_export("macos_arm64", "sum_pair", "_sum_pair", ""),
    ]
    .join("\n");
    let build_source =
        build_manifest::shared_library_manifest("clayout_export_plugin", "", "", &exports);
    let project_directory = project::stage(
        "foreign-shared-library-exported-machine-clayout-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    for (label, profile) in [
        ("win", TargetProfile::WindowsX64),
        ("linux", TargetProfile::LinuxX64),
        ("macos", TargetProfile::MacosArm64),
    ] {
        let (_out, path) = compile_in_temp(
            project_directory.path(),
            profile,
            &format!("foreign-shared-library-exported-machine-clayout-{label}-out"),
            &format!("compile {label} shared library with CLayout"),
        );
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }
}

#[test]
fn shared_library_binds_private_callback_slots_with_nested_clayout_and_saved_psi_roundtrip() {
    let main_source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait ClapInit {
    machine init(seed: u64) -> u64 reaches none;
}

public boundary trait ClapCombine {
    machine combine(left: i32, right: i32) -> i32
        reaches none
        requires left >= 0i32 && left <= 1000i32 && right >= 0i32 && right <= 1000i32;
}

public data SubHeader [copy] {
    tag_a: u16;
    tag_b: u16;
}

public data ClapEntry [copy] {
    kind: u8;
    flags: u8;
    abi_minor: u32;
    header: |c_layout|::CLayout<SubHeader>;
    magic: [u8; 4];
}

public InitSlot satisfies |layout|::PrivateCallbackSlot<ClapEntry, ClapEntryLayout, |reflect|::callable(ClapInit::init)> {}
public CombineSlot satisfies |layout|::PrivateCallbackSlot<ClapEntry, ClapEntryLayout, |reflect|::callable(ClapCombine::combine)> {}

public ClapEntryLayout satisfies |layout|::Layout<ClapEntry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 1 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[3] = |layout|::FieldEntry { key: schema.fields[3].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[4] = |layout|::FieldEntry { key: schema.fields[4].key, representation: |layout|::FieldPlan::At { offset: 12 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan {
            entries: entries,
            entry_count: 5,
            size_fixed: 32,
            size_is_dynamic: false,
            align: 8,
        };
        let with_init: |layout|::LayoutPlan =
            |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 16 });
        |layout|::layout_plan_place_private_field::<CombineSlot>(with_init, |layout|::FieldPlan::At { offset: 24 })
    }
}

machine plugin_init(seed: u64) -> u64
    satisfies ClapInit::init
    reaches none
{
    transition seed < 18446744073709551600u64 {
        true -> seed + 10u64,
        _ -> 0u64
    }
}

machine plugin_combine(left: i32, right: i32) -> i32
    satisfies ClapCombine::combine
    reaches none
    requires left >= 0i32 && left <= 1000i32 && right >= 0i32 && right <= 1000i32
{
    left + right
}

machine make_sub_header() -> |c_layout|::CLayout<SubHeader> reaches none {
    mutable header: |c_layout|::CLayout<SubHeader>;
    header.tag_a = 0x1234u16;
    header.tag_b = 0x5678u16;
    header
}

machine make_clap_entry() -> |layout|::LayoutStorage<ClapEntry, ClapEntryLayout> reaches none {
    mutable entry: |layout|::LayoutStorage<ClapEntry, ClapEntryLayout>;
    entry.kind = 0x5au8;
    entry.flags = 0xa5u8;
    entry.abi_minor = 0x0000_0402u32;
    entry.header = make_sub_header();
    entry.magic = [67u8, 76u8, 65u8, 80u8];
    entry
}

public const CLAP_ENTRY: |layout|::LayoutStorage<ClapEntry, ClapEntryLayout> = make_clap_entry();
"#;
    let setup = "    Build::bind(builder, InitSlot, plugin_init);\n    Build::bind(builder, CombineSlot, plugin_combine);";
    let exports = [
        pe_export("CLAP_ENTRY", "clap_entry", ".rdata"),
        elf_export("linux_x86_64", "CLAP_ENTRY", "clap_entry", ".data.rel.ro"),
        elf_export("linux_arm64", "CLAP_ENTRY", "clap_entry", ""),
        macho_export(
            "macos_arm64",
            "CLAP_ENTRY",
            "_clap_entry",
            "__DATA_CONST,__const",
        ),
    ]
    .join("\n");
    let build_source =
        build_manifest::shared_library_manifest("clap_bound_plugin", "", setup, &exports);
    let project_directory = project::stage(
        "foreign-shared-library-bind-slots-e2e-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    // 1. Saved-Psi roundtrip: exported_data and callback relocations survive wire encoding!
    configure_library();
    let psi_output =
        TemporaryDirectory::create("foreign-shared-library-bind-slots-psi", false).unwrap();
    {
        let planned = package_manager::project::open_product(
            &project_directory.path().join("build.omg"),
            TargetProfile::LinuxX64,
            false,
            psi_output.path(),
            None,
        )
        .expect("open clap_bound_plugin for psi");
        let stage = planned
            .product_stage(&[TargetProfile::LinuxX64])
            .expect("product stage for psi");
        let psi_artifact = match compiler::compile(
            compiler::CompileRequest::Psi(stage.source()),
            Default::default(),
        )
        .expect("compile shared library to Psi")
        .artifact
        {
            compiler::Artifact::Psi(artifact) => artifact,
            _ => panic!("expected Psi artifact"),
        };
        let wire_bytes = psi_artifact.to_bytes();
        let reloaded = terminal_codec::CanonicalTerminalArtifact::from_bytes(&wire_bytes)
            .expect("reload canonical Psi artifact");
        let metadata = reloaded
            .publication_metadata()
            .expect("published entry metadata");
        let linux_exports: Vec<_> = metadata
            .exported_data()
            .iter()
            .filter(|entry| entry.target.as_ref() == "linux_x86_64")
            .collect();
        assert_eq!(linux_exports.len(), 1, "expected CLAP_ENTRY in saved Psi");
        let clap = linux_exports[0];
        assert_eq!(clap.declaration_path.as_ref(), "CLAP_ENTRY");
        assert_eq!(clap.bytes.len(), 32);
        assert_eq!(clap.align, 8);
        assert_eq!(clap.relocations.len(), 2);
        assert_eq!(clap.relocations[0].offset, 16);
        assert_eq!(clap.relocations[1].offset, 24);
        // Verify exact encoded payload bytes before relocation patching.
        assert_eq!(clap.bytes[0], 0x5a);
        assert_eq!(clap.bytes[1], 0xa5);
        assert_eq!(&clap.bytes[4..8], &0x0000_0402u32.to_le_bytes());
        assert_eq!(&clap.bytes[8..10], &0x1234u16.to_le_bytes());
        assert_eq!(&clap.bytes[10..12], &0x5678u16.to_le_bytes());
        assert_eq!(&clap.bytes[12..16], b"CLAP");
        assert_eq!(&clap.bytes[16..32], &[0u8; 16]);
    }

    // 2. Windows x86-64 PE DLL with IMAGE_EXPORT_DIRECTORY and non-empty .reloc base relocations
    let (_win_out, dll_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::WindowsX64,
        "foreign-shared-library-bind-slots-win",
        "compile windows_x86_64 Build::bind shared library",
    );
    let dll_bytes = std::fs::read(&dll_path).expect("read clap_bound_plugin.dll");
    assert_eq!(&dll_bytes[0..2], b"MZ");
    let pe_offset = read_u32_le(&dll_bytes, 0x3c) as usize;
    assert_eq!(&dll_bytes[pe_offset..pe_offset + 4], b"PE\0\0");
    let data_directories = pe_offset + 24 + 112;
    assert!(
        read_u32_le(&dll_bytes, data_directories + 4) > 0,
        "PE DLL must have export directory"
    );
    assert!(
        read_u32_le(&dll_bytes, data_directories + 5 * 8 + 4) > 0,
        "PE DLL with PrivateCallbackSlot relocations must have non-empty .reloc directory"
    );

    // 3. Linux x86-64 ELF .so + live dlopen/dlsym verification of fields AND both callbacks!
    let (_linux_out, so_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::LinuxX64,
        "foreign-shared-library-bind-slots-linux",
        "compile linux_x86_64 Build::bind shared library",
    );
    assert_eq!(&std::fs::read(&so_path).unwrap()[0..4], b"\x7fELF");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        #[repr(C)]
        struct SubHeaderRepr {
            tag_a: u16,
            tag_b: u16,
        }

        #[repr(C)]
        struct ClapEntryRepr {
            kind: u8,
            flags: u8,
            _pad: [u8; 2],
            abi_minor_u32: u32,
            header: SubHeaderRepr,
            magic: [u8; 4],
            init: extern "C" fn(u64) -> u64,
            combine: extern "C" fn(i32, i32) -> i32,
        }

        let library = native_binary::LoadedSharedLibrary::open(&so_path);
        unsafe {
            let entry_pointer =
                library.required_symbol_address("clap_entry") as *const ClapEntryRepr;
            assert_eq!((*entry_pointer).kind, 0x5a);
            assert_eq!((*entry_pointer).flags, 0xa5);
            assert_eq!((*entry_pointer).abi_minor_u32, 0x0000_0402);
            assert_eq!((*entry_pointer).header.tag_a, 0x1234);
            assert_eq!((*entry_pointer).header.tag_b, 0x5678);
            assert_eq!(&(*entry_pointer).magic, b"CLAP");
            assert_eq!(((*entry_pointer).init)(32), 42);
            assert_eq!(((*entry_pointer).combine)(19, 23), 42);
        }
    }

    // 4. Linux ARM64 ELF .so & macOS ARM64 Mach-O .dylib
    for (label, profile) in [
        ("linux-arm64", TargetProfile::LinuxArm64),
        ("macos-arm64", TargetProfile::MacosArm64),
    ] {
        let (_out, path) = compile_in_temp(
            project_directory.path(),
            profile,
            &format!("foreign-shared-library-bind-slots-{label}"),
            &format!("compile {label} Build::bind shared library"),
        );
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }
}

#[test]
fn shared_library_exports_pure_data_without_functions_or_callbacks() {
    let main_source = r#"
use {omega}/language/core/memory/c_layout.omg;

public data Constants [copy] {
    version: u32;
    checksum: u32;
    magic: u64;
}

machine make_constants() -> |c_layout|::CLayout<Constants> reaches none {
    mutable value: |c_layout|::CLayout<Constants>;
    value.version = 3u32;
    value.checksum = 0xfeed_faceu32;
    value.magic = 0x0102_0304_0506_0708u64;
    value
}

public const PLUGIN_CONSTANTS: |c_layout|::CLayout<Constants> = make_constants();
"#;
    let exports = [
        pe_export("PLUGIN_CONSTANTS", "plugin_constants", ".rdata"),
        elf_export(
            "linux_x86_64",
            "PLUGIN_CONSTANTS",
            "plugin_constants",
            ".rodata",
        ),
        macho_export(
            "macos_arm64",
            "PLUGIN_CONSTANTS",
            "_plugin_constants",
            "__TEXT,__const",
        ),
    ]
    .join("\n");
    let build_source =
        build_manifest::shared_library_manifest("pure_data_plugin", "", "", &exports);
    let project_directory = project::stage(
        "foreign-shared-library-pure-data-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    for (label, profile) in [
        ("win", TargetProfile::WindowsX64),
        ("macos", TargetProfile::MacosArm64),
    ] {
        let (_out, path) = compile_in_temp(
            project_directory.path(),
            profile,
            &format!("foreign-shared-library-pure-data-{label}"),
            &format!("compile pure-data {label} shared library"),
        );
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }

    let (_linux_out, so_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::LinuxX64,
        "foreign-shared-library-pure-data-linux",
        "compile pure-data linux_x86_64 shared library",
    );
    assert!(
        so_path.is_file(),
        "expected a Linux shared library at {so_path:?}"
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        #[repr(C)]
        struct ConstantsRepr {
            version: u32,
            checksum: u32,
            magic: u64,
        }

        let library = native_binary::LoadedSharedLibrary::open(&so_path);
        unsafe {
            let constants_pointer =
                library.required_symbol_address("plugin_constants") as *const ConstantsRepr;
            assert_eq!((*constants_pointer).version, 3);
            assert_eq!((*constants_pointer).checksum, 0xfeed_face);
            assert_eq!((*constants_pointer).magic, 0x0102_0304_0506_0708);
        }
        assert!(
            !library.has_symbol("@foreign-shared-library-data-anchor"),
            "internal pure-data anchor machine must never be exported"
        );
    }
}

#[test]
fn shared_library_refuses_invalid_callback_bindings_trap_routes_and_bad_sections() {
    let linux_entry_build = |setup_statements: &str| {
        build_manifest::shared_library_manifest(
            "bad",
            "",
            setup_statements,
            &elf_export("linux_x86_64", "ENTRY", "entry", ""),
        )
    };

    // 1. Structural signature coincidence without explicit `satisfies`
    assert_shared_library_refused(
        "structural-coincidence",
        &single_slot_entry_source(
            "",
            "machine matching_shape_only(x: i32) -> i32 reaches none { x }",
        ),
        &linux_entry_build("    Build::bind(builder, InitSlot, matching_shape_only);"),
        TargetProfile::LinuxX64,
        "satisfies",
    );

    // 2. Callback satisfying the wrong boundary requirement
    assert_shared_library_refused(
        "wrong-requirement",
        &single_slot_entry_source(
            "",
            "public boundary trait OtherBoundary { machine other(x: i32) -> i32 reaches none; }\nmachine wrong_callback(x: i32) -> i32 satisfies OtherBoundary::other reaches none { x }",
        ),
        &linux_entry_build("    Build::bind(builder, InitSlot, wrong_callback);"),
        TargetProfile::LinuxX64,
        "requires",
    );

    // 3. Callback bound via `Build::bind` with unwinding `crashes? Trap`
    assert_shared_library_refused(
        "bind-trap-callback",
        &single_slot_entry_source(
            " crashes? Trap",
            "machine trapping_init(x: i32) -> i32 satisfies PluginInit::init reaches none crashes? Trap { transition x == 0i32 { true -> { crash Trap; }, _ -> x } }",
        ),
        &linux_entry_build("    Build::bind(builder, InitSlot, trapping_init);"),
        TargetProfile::LinuxX64,
        "Trap",
    );

    // 4. Callback bound via `Build::select_provider` with unwinding `crashes? Trap`
    assert_shared_library_refused(
        "provider-trap-callback",
        &single_slot_entry_source(
            " crashes? Trap",
            "public TrapProvider satisfies PluginInit { machine init(x: i32) -> i32 reaches none crashes? Trap { transition x == 0i32 { true -> { crash Trap; }, _ -> x } } }",
        ),
        &linux_entry_build(
            "    Build::select_provider::<PluginInit, TrapProvider>(builder, linux_x86_64);",
        ),
        TargetProfile::LinuxX64,
        "Trap",
    );

    // 5. Exported foreign function with unwinding `crashes? Trap`
    assert_shared_library_refused(
        "exported-function-trap",
        "public machine trapping_export(x: i32) -> i32 reaches none crashes? Trap { transition x == 0i32 { true -> { crash Trap; }, _ -> x } }",
        &build_manifest::shared_library_manifest(
            "bad",
            "",
            "",
            &elf_export("linux_x86_64", "trapping_export", "trapping_export", ""),
        ),
        TargetProfile::LinuxX64,
        "Trap",
    );

    // 6. Duplicate `Build::bind` on the same `PrivateCallbackSlot`
    assert_shared_library_refused(
        "duplicate-slot-bind",
        &single_slot_entry_source(
            "",
            "machine init_a(x: i32) -> i32 satisfies PluginInit::init reaches none { x }\nmachine init_b(x: i32) -> i32 satisfies PluginInit::init reaches none { x }",
        ),
        &linux_entry_build(
            "    Build::bind(builder, InitSlot, init_a);\n    Build::bind(builder, InitSlot, init_b);",
        ),
        TargetProfile::LinuxX64,
        "already bound",
    );

    // 7. Unsupported custom target section name
    assert_shared_library_refused(
        "unsupported-section",
        r#"
use {omega}/language/core/memory/c_layout.omg;
public data Info [copy] { version: u32; }
machine make_info() -> |c_layout|::CLayout<Info> reaches none { mutable info: |c_layout|::CLayout<Info>; info.version = 1u32; info }
public const INFO: |c_layout|::CLayout<Info> = make_info();
"#,
        &build_manifest::shared_library_manifest(
            "bad",
            "",
            "",
            &elf_export("linux_x86_64", "INFO", "info", ".bogus"),
        ),
        TargetProfile::LinuxX64,
        "section",
    );
}

#[test]
fn shared_library_exported_machine_settles_default_providers() {
    let main_source = r#"
public machine init_dll() -> u8 reaches none { 1u8 }
public machine add_f32(a: f32, b: f32) -> f32 reaches none { a + b }
"#;
    let extra_uses =
        "use {omega}/build/dependency.omg;\nuse {omega}/language/core/memory/unsafe.omg as trust;";
    let setup = r#"    Build::enable_unsafe::<|trust|::RawMemoryRead>(builder);
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|trust|::RawMemoryRead>(builder)];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);"#;
    let exports = [
        pe_export("init_dll", "init_dll", ""),
        pe_export("add_f32", "add_f32", ""),
        elf_export("linux_x86_64", "init_dll", "init_dll", ""),
        elf_export("linux_x86_64", "add_f32", "add_f32", ""),
    ]
    .join("\n");
    let build_source =
        build_manifest::shared_library_manifest("float_export_plugin", extra_uses, setup, &exports);
    let project_directory = project::stage(
        "foreign-shared-library-default-providers-src",
        &[("main.omg", main_source), ("build.omg", &build_source)],
    );

    let (_win_out, dll_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::WindowsX64,
        "foreign-shared-library-default-providers-win-out",
        "compile windows_x86_64 shared library settling default float providers",
    );
    assert!(dll_path.is_file());

    let (_linux_out, so_path) = compile_in_temp(
        project_directory.path(),
        TargetProfile::LinuxX64,
        "foreign-shared-library-default-providers-linux-out",
        "compile linux_x86_64 shared library settling default float providers",
    );
    assert!(so_path.is_file());

    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        let library = native_binary::LoadedSharedLibrary::open(&dll_path);
        unsafe {
            let init_dll: extern "C" fn() -> u8 =
                std::mem::transmute(library.required_symbol_address("init_dll"));
            assert_eq!(init_dll(), 1);
            let add_f32: extern "C" fn(f32, f32) -> f32 =
                std::mem::transmute(library.required_symbol_address("add_f32"));
            assert_eq!(add_f32(1.5, 2.25), 3.75);
        }
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(windows, target_arch = "x86_64")
))]
fn assert_clap_plugin_exports(library_path: &Path) {
    // @Volatile: must match `PluginInfo` (`CLayout`) and `ClapEntryLayout` (`Layout`).
    #[repr(C)]
    struct PluginInfoRepr {
        version_major: u32,
        version_minor: u32,
        magic: u64,
    }

    #[repr(C)]
    struct ClapEntryRepr {
        major: u32,
        minor: u32,
        init: extern "C" fn(i32) -> i32,
    }

    let library = native_binary::LoadedSharedLibrary::open(library_path);
    unsafe {
        let info_pointer = library.required_symbol_address("plugin_info") as *const PluginInfoRepr;
        assert_eq!((*info_pointer).version_major, 1);
        assert_eq!((*info_pointer).version_minor, 2);
        assert_eq!((*info_pointer).magic, 0x1122_3344_5566_7788);

        let entry_pointer = library.required_symbol_address("clap_entry") as *const ClapEntryRepr;
        assert_eq!((*entry_pointer).major, 1);
        assert_eq!((*entry_pointer).minor, 2);
        assert_eq!(((*entry_pointer).init)(23), 123);
    }
}

mod register_preservation;

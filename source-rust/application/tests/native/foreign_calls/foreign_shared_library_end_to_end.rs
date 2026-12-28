// We verify end-to-end compilation, export-table layout, saved-Psi roundtrips,
// and live host-loader execution of `BuildProduct::SharedLibrary` across PE
// (`.dll`), ELF (`.so`), and Mach-O (`.dylib`).

use std::path::Path;
use std::sync::OnceLock;
use target::TargetProfile;

fn configure_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
        package_compilation::toolchain_library::configure(&library).expect("configure library");
    });
}

fn write_shared_library_project(
    directory: &std::path::Path,
    main_source: &str,
    build_source: &str,
) {
    std::fs::write(directory.join("main.omg"), main_source).expect("write main.omg");
    std::fs::write(directory.join("build.omg"), build_source).expect("write build.omg");
}

fn compile_shared_library(
    project_directory: &std::path::Path,
    profile: TargetProfile,
    output_directory: &std::path::Path,
) -> Result<std::path::PathBuf, Vec<diagnostics::Diagnostic>> {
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

#[test]
fn shared_library_preserves_qualified_machine_in_pe_export_directory() {
    assert_qualified_pe_export(
        r#"
use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "probe" };
    Build::export_native::<|app|::identity>(builder, windows_x86_64,
        |native|::ForeignExport::PeByName { export: "public_probe", section: "" });
}
"#,
    );
}

#[test]
fn shared_library_preserves_qualified_machine_with_bundled_system() {
    assert_qualified_pe_export(
        r#"
use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "probe" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::export_native::<|app|::identity>(builder, windows_x86_64,
        |native|::ForeignExport::PeByName { export: "public_probe", section: "" });
}
"#,
    );
}

fn assert_qualified_pe_export(build_source: &str) {
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "qualified-pe-export",
        false,
    )
    .expect("create source temp dir");
    write_shared_library_project(
        project.path(),
        "public machine identity(value: u64) -> u64 { value }",
        build_source,
    );
    let path = compile_shared_library(
        project.path(),
        TargetProfile::WindowsX64,
        &project.path().join("out"),
    )
    .expect("compile probe.dll");
    let image = std::fs::read(path).expect("read probe.dll");
    let word = |offset: usize| u16::from_le_bytes(image[offset..offset + 2].try_into().unwrap());
    let dword =
        |offset: usize| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap()) as usize;
    let header = dword(0x3c);
    assert_eq!(&image[header..header + 4], b"PE\0\0");
    let optional = header + 24;
    assert_eq!(word(optional), 0x20b);
    let sections = optional + usize::from(word(header + 20));
    let file_offset = |address: usize| {
        (0..usize::from(word(header + 6)))
            .map(|index| sections + index * 40)
            .find_map(|section| {
                let offset = address.checked_sub(dword(section + 12))?;
                (offset < dword(section + 16)).then(|| dword(section + 20) + offset)
            })
            .expect("export RVA backed by a file section")
    };
    // Walk the PE32+ section table to translate RVAs, then follow the export
    // directory's name, ordinal, and address tables to confirm a live function.
    let exports = file_offset(dword(optional + 112));
    assert_eq!(dword(exports + 24), 1);
    let names = file_offset(dword(exports + 32));
    let name = file_offset(dword(names));
    assert_eq!(&image[name..name + 13], b"public_probe\0");
    let ordinals = file_offset(dword(exports + 36));
    let index = usize::from(word(ordinals));
    assert!(index < dword(exports + 20));
    let addresses = file_offset(dword(exports + 28));
    file_offset(dword(addresses + index * 4));
}

#[test]
fn shared_library_emits_pe_elf_and_macho_and_loads_on_windows() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-src",
        false,
    )
    .expect("create source temp dir");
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<get_magic>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "get_magic",
            section: "",
        },
    );
    Build::export_native::<add_pair>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByOrdinal {
            ordinal: 7u16,
            export: "add_pair",
            section: "",
        },
    );
    Build::export_native::<get_magic>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "get_magic",
            version: "",
            section: "",
        },
    );
    Build::export_native::<get_magic>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_get_magic",
            section: "",
        },
    );
    Build::export_native::<get_magic>(
        builder,
        macos_x86_64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_get_magic",
            section: "",
        },
    );
    Build::export_native::<add_pair>(
        builder,
        macos_x86_64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_add_pair",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    // 1. Windows x86-64 PE DLL
    let windows_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-win",
        false,
    )
    .expect("create windows out dir");
    let dll_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        windows_output.path(),
    )
    .expect("compile windows_x86_64 shared library");
    assert_eq!(
        dll_path.file_name().and_then(|name| name.to_str()),
        Some("audio_plugin.dll")
    );
    let dll_bytes = std::fs::read(&dll_path).expect("read audio_plugin.dll");
    assert_eq!(&dll_bytes[0..2], b"MZ");

    // 2. Linux x86-64 ELF .so
    let linux_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-linux",
        false,
    )
    .expect("create linux out dir");
    let so_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::LinuxX64,
        linux_output.path(),
    )
    .expect("compile linux_x86_64 shared library");
    assert_eq!(
        so_path.file_name().and_then(|name| name.to_str()),
        Some("libaudio_plugin.so")
    );
    let so_bytes = std::fs::read(&so_path).expect("read libaudio_plugin.so");
    assert_eq!(&so_bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([so_bytes[16], so_bytes[17]]), 3); // ET_DYN

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let so_c = CString::new(so_path.to_str().expect("utf-8 so path")).expect("cstr");
        let get_magic_c = CString::new("get_magic").expect("cstr");
        unsafe {
            let handle = dlopen(so_c.as_ptr(), RTLD_NOW);
            if handle.is_null() {
                let loader_error = dlerror();
                let loader_message = if loader_error.is_null() {
                    "unknown dlopen error".to_string()
                } else {
                    CStr::from_ptr(loader_error).to_string_lossy().into_owned()
                };
                panic!("dlopen failed for {}: {loader_message}", so_path.display());
            }
            let get_magic_pointer = dlsym(handle, get_magic_c.as_ptr());
            assert!(!get_magic_pointer.is_null(), "dlsym(get_magic) failed");
            let get_magic: extern "C" fn() -> i32 = std::mem::transmute(get_magic_pointer);
            assert_eq!(get_magic(), 42);
            assert_eq!(dlclose(handle), 0, "dlclose failed");
        }
    }

    // 3. macOS ARM64 Mach-O .dylib
    let macos_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-mac",
        false,
    )
    .expect("create mac out dir");
    let dylib_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::MacosArm64,
        macos_output.path(),
    )
    .expect("compile macos_arm64 shared library");
    assert_eq!(
        dylib_path.file_name().and_then(|name| name.to_str()),
        Some("libaudio_plugin.dylib")
    );
    let dylib_bytes = std::fs::read(&dylib_path).expect("read libaudio_plugin.dylib");
    assert_eq!(
        u32::from_le_bytes([
            dylib_bytes[0],
            dylib_bytes[1],
            dylib_bytes[2],
            dylib_bytes[3]
        ]),
        0xfeed_facf
    );
    assert_eq!(
        u32::from_le_bytes([
            dylib_bytes[12],
            dylib_bytes[13],
            dylib_bytes[14],
            dylib_bytes[15]
        ]),
        6
    ); // MH_DYLIB

    // 3b. macOS x86-64 Mach-O .dylib
    let macos_x64_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-mac-x64",
        false,
    )
    .expect("create mac x64 out dir");
    let x64_dylib_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::MacosX64,
        macos_x64_output.path(),
    )
    .expect("compile macos_x86_64 shared library");
    assert_eq!(
        x64_dylib_path.file_name().and_then(|name| name.to_str()),
        Some("libaudio_plugin.dylib")
    );
    let x64_dylib_bytes =
        std::fs::read(&x64_dylib_path).expect("read macos_x86_64 libaudio_plugin.dylib");
    assert_eq!(
        u32::from_le_bytes([
            x64_dylib_bytes[0],
            x64_dylib_bytes[1],
            x64_dylib_bytes[2],
            x64_dylib_bytes[3]
        ]),
        0xfeed_facf
    );
    assert_eq!(
        u32::from_le_bytes([
            x64_dylib_bytes[4],
            x64_dylib_bytes[5],
            x64_dylib_bytes[6],
            x64_dylib_bytes[7]
        ]),
        0x0100_0007
    ); // CPU_TYPE_X86_64
    assert_eq!(
        u32::from_le_bytes([
            x64_dylib_bytes[12],
            x64_dylib_bytes[13],
            x64_dylib_bytes[14],
            x64_dylib_bytes[15]
        ]),
        6
    ); // MH_DYLIB

    // 3c. Live macOS x86-64 dyld verification: dlopen + dlsym + native call!
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let dylib_c =
            CString::new(x64_dylib_path.to_str().expect("utf-8 dylib path")).expect("cstr");
        let get_magic_c = CString::new("get_magic").expect("cstr");
        let add_pair_c = CString::new("add_pair").expect("cstr");
        unsafe {
            let handle = dlopen(dylib_c.as_ptr(), RTLD_NOW);
            if handle.is_null() {
                let loader_error = dlerror();
                let loader_message = if loader_error.is_null() {
                    "unknown dlopen error".to_string()
                } else {
                    CStr::from_ptr(loader_error).to_string_lossy().into_owned()
                };
                panic!(
                    "dlopen failed for {}: {loader_message}",
                    x64_dylib_path.display()
                );
            }

            let get_magic_pointer = dlsym(handle, get_magic_c.as_ptr());
            assert!(!get_magic_pointer.is_null(), "dlsym(get_magic) failed");
            let get_magic: extern "C" fn() -> i32 = std::mem::transmute(get_magic_pointer);
            assert_eq!(get_magic(), 42);

            let add_pair_pointer = dlsym(handle, add_pair_c.as_ptr());
            assert!(!add_pair_pointer.is_null(), "dlsym(add_pair) failed");
            let add_pair: extern "C" fn(i32, i32) -> i32 = std::mem::transmute(add_pair_pointer);
            assert_eq!(add_pair(19, 23), 42);

            assert_eq!(dlclose(handle), 0, "dlclose failed");
        }
    }

    // 4. Live Windows loader verification: LoadLibraryA + GetProcAddress + call!
    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        use std::ffi::{CString, c_void};

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(lp_lib_file_name: *const i8) -> *mut c_void;
            fn GetProcAddress(h_module: *mut c_void, lp_proc_name: *const i8) -> *const c_void;
            fn FreeLibrary(h_lib_module: *mut c_void) -> i32;
        }

        let dll_c = CString::new(dll_path.to_str().expect("utf-8 dll path")).expect("cstr");
        let get_magic_c = CString::new("get_magic").expect("cstr");
        let add_pair_c = CString::new("add_pair").expect("cstr");
        unsafe {
            let module = LoadLibraryA(dll_c.as_ptr());
            assert!(
                !module.is_null(),
                "LoadLibraryA failed for {}",
                dll_path.display()
            );

            let get_magic_pointer = GetProcAddress(module, get_magic_c.as_ptr());
            assert!(
                !get_magic_pointer.is_null(),
                "GetProcAddress(get_magic) failed"
            );
            let get_magic: extern "C" fn() -> i32 = std::mem::transmute(get_magic_pointer);
            assert_eq!(get_magic(), 42);

            let add_pair_by_name = GetProcAddress(module, add_pair_c.as_ptr());
            let add_pair_by_ordinal = GetProcAddress(module, 7usize as *const i8);
            assert!(
                !add_pair_by_name.is_null(),
                "GetProcAddress(add_pair) failed"
            );
            assert_eq!(
                add_pair_by_name, add_pair_by_ordinal,
                "PE ordinal 7 must resolve to the exact same entry as `add_pair`"
            );
            let add_pair: extern "C" fn(i32, i32) -> i32 = std::mem::transmute(add_pair_by_name);
            assert_eq!(add_pair(19, 23), 42);

            assert_ne!(FreeLibrary(module), 0, "FreeLibrary failed");
        }
    }
}

#[test]
fn shared_library_refuses_unknown_export_declaration() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-neg",
        false,
    )
    .expect("create source temp dir");
    let main_source = r#"
machine present() -> i32 reaches none {
    1i32
}
"#;
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<missing_fn>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "missing_fn",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);
    let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-e2e-neg-out",
        false,
    )
    .expect("create out dir");
    let compilation_error = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        output_directory.path(),
    )
    .expect_err("unknown export declaration must be refused");
    assert!(
        compilation_error
            .iter()
            .any(|diagnostic| diagnostic.message.contains("missing_fn")),
        "expected diagnostic naming `missing_fn`, got: {compilation_error:?}"
    );
}

#[test]
fn shared_library_exports_clayout_data_and_private_callback_slot_across_pe_elf_macho() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-data-e2e-src",
        false,
    )
    .expect("create source temp dir");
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "clap_plugin" };
    Build::select_provider::<PluginInit, InitProvider>(builder, windows_x86_64);
    Build::select_provider::<PluginInit, InitProvider>(builder, linux_x86_64);
    Build::select_provider::<PluginInit, InitProvider>(builder, macos_arm64);

    Build::export_native::<PLUGIN_INFO>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "plugin_info",
            section: ".rdata",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: ".rdata",
        },
    );

    Build::export_native::<PLUGIN_INFO>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "plugin_info",
            version: "",
            section: ".data.rel.ro",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "clap_entry",
            version: "",
            section: ".data.rel.ro",
        },
    );

    Build::export_native::<PLUGIN_INFO>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_plugin_info",
            section: "",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_clap_entry",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    // 1. Windows x86-64 PE DLL
    let windows_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-data-e2e-win",
        false,
    )
    .expect("create windows out dir");
    let dll_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        windows_output.path(),
    )
    .expect("compile windows_x86_64 data + callback shared library");
    assert_eq!(
        dll_path.file_name().and_then(|name| name.to_str()),
        Some("clap_plugin.dll")
    );
    let dll_bytes = std::fs::read(&dll_path).expect("read clap_plugin.dll");
    assert_eq!(&dll_bytes[0..2], b"MZ");

    // 2. Linux x86-64 ELF .so
    let linux_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-data-e2e-linux",
        false,
    )
    .expect("create linux out dir");
    let so_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::LinuxX64,
        linux_output.path(),
    )
    .expect("compile linux_x86_64 data + callback shared library");
    assert_eq!(
        so_path.file_name().and_then(|name| name.to_str()),
        Some("libclap_plugin.so")
    );
    let so_bytes = std::fs::read(&so_path).expect("read libclap_plugin.so");
    assert_eq!(&so_bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([so_bytes[16], so_bytes[17]]), 3);

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

        // @Volatile: must match `PluginInfo` (`CLayout`) in `main_source` above.
        #[repr(C)]
        struct PluginInfoRepr {
            version_major: u32,
            version_minor: u32,
            magic: u64,
        }

        // @Volatile: must match `ClapEntryLayout` (`Layout`) in `main_source` above.
        #[repr(C)]
        struct ClapEntryRepr {
            major: u32,
            minor: u32,
            init: extern "C" fn(i32) -> i32,
        }

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let so_c = CString::new(so_path.to_str().expect("utf-8 so path")).expect("cstr");
        let info_c = CString::new("plugin_info").expect("cstr");
        let entry_c = CString::new("clap_entry").expect("cstr");
        unsafe {
            let handle = dlopen(so_c.as_ptr(), RTLD_NOW);
            if handle.is_null() {
                let loader_error = dlerror();
                let loader_message = if loader_error.is_null() {
                    "unknown dlopen error".to_string()
                } else {
                    CStr::from_ptr(loader_error).to_string_lossy().into_owned()
                };
                panic!("dlopen failed for {}: {loader_message}", so_path.display());
            }
            let info_pointer = dlsym(handle, info_c.as_ptr()) as *const PluginInfoRepr;
            assert!(!info_pointer.is_null(), "dlsym(plugin_info) failed");
            assert_eq!((*info_pointer).version_major, 1);
            assert_eq!((*info_pointer).version_minor, 2);
            assert_eq!((*info_pointer).magic, 0x1122_3344_5566_7788);

            let entry_pointer = dlsym(handle, entry_c.as_ptr()) as *const ClapEntryRepr;
            assert!(!entry_pointer.is_null(), "dlsym(clap_entry) failed");
            assert_eq!((*entry_pointer).major, 1);
            assert_eq!((*entry_pointer).minor, 2);
            assert_eq!(((*entry_pointer).init)(23), 123);

            assert_eq!(dlclose(handle), 0, "dlclose failed");
        }
    }

    // 3. macOS ARM64 Mach-O .dylib
    let macos_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-data-e2e-mac",
        false,
    )
    .expect("create mac out dir");
    let dylib_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::MacosArm64,
        macos_output.path(),
    )
    .expect("compile macos_arm64 data + callback shared library");
    assert_eq!(
        dylib_path.file_name().and_then(|name| name.to_str()),
        Some("libclap_plugin.dylib")
    );
    let dylib_bytes = std::fs::read(&dylib_path).expect("read libclap_plugin.dylib");
    assert_eq!(
        u32::from_le_bytes([
            dylib_bytes[0],
            dylib_bytes[1],
            dylib_bytes[2],
            dylib_bytes[3]
        ]),
        0xfeed_facf
    );

    // 4. Live Windows loader verification: read CLayout struct AND invoke relocated PrivateCallbackSlot!
    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        use std::ffi::{CString, c_void};

        // @Volatile: must match `PluginInfo` (`CLayout`) in `main_source` above.
        #[repr(C)]
        struct PluginInfoRepr {
            version_major: u32,
            version_minor: u32,
            magic: u64,
        }

        // @Volatile: must match `ClapEntryLayout` (`Layout`) in `main_source` above.
        #[repr(C)]
        struct ClapEntryRepr {
            major: u32,
            minor: u32,
            init: extern "C" fn(i32) -> i32,
        }

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(lp_lib_file_name: *const i8) -> *mut c_void;
            fn GetProcAddress(h_module: *mut c_void, lp_proc_name: *const i8) -> *const c_void;
            fn FreeLibrary(h_lib_module: *mut c_void) -> i32;
        }

        let dll_c = CString::new(dll_path.to_str().expect("utf-8 dll path")).expect("cstr");
        let info_c = CString::new("plugin_info").expect("cstr");
        let entry_c = CString::new("clap_entry").expect("cstr");
        unsafe {
            let module = LoadLibraryA(dll_c.as_ptr());
            assert!(
                !module.is_null(),
                "LoadLibraryA failed for {}",
                dll_path.display()
            );

            let info_pointer = GetProcAddress(module, info_c.as_ptr()) as *const PluginInfoRepr;
            assert!(
                !info_pointer.is_null(),
                "GetProcAddress(plugin_info) failed"
            );
            assert_eq!((*info_pointer).version_major, 1);
            assert_eq!((*info_pointer).version_minor, 2);
            assert_eq!((*info_pointer).magic, 0x1122_3344_5566_7788);

            let entry_pointer = GetProcAddress(module, entry_c.as_ptr()) as *const ClapEntryRepr;
            assert!(
                !entry_pointer.is_null(),
                "GetProcAddress(clap_entry) failed"
            );
            assert_eq!((*entry_pointer).major, 1);
            assert_eq!((*entry_pointer).minor, 2);
            assert_eq!(((*entry_pointer).init)(23), 123);

            assert_ne!(FreeLibrary(module), 0, "FreeLibrary failed");
        }
    }
}

#[test]
fn shared_library_refuses_non_layout_storage_const_export() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-plain-const-neg",
        false,
    )
    .expect("create source temp dir");
    let main_source = r#"
public const PLAIN_NUMBER: u32 = 7u32;
"#;
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad_plugin" };
    Build::export_native::<PLAIN_NUMBER>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "plain_number",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);
    let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-plain-const-neg-out",
        false,
    )
    .expect("create out dir");
    let compilation_error = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        output_directory.path(),
    )
    .expect_err("non-LayoutStorage const export must be refused");
    assert!(
        compilation_error
            .iter()
            .any(|diagnostic| diagnostic.message.contains("CLayout`/`LayoutStorage")),
        "expected LayoutStorage refusal, got: {compilation_error:?}"
    );
}

#[test]
fn shared_library_refuses_unbound_private_callback_slot_in_exported_data() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-unbound-slot-neg",
        false,
    )
    .expect("create source temp dir");
    let main_source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none;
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad_plugin" };
    Build::export_native::<CLAP_ENTRY>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: ".rdata",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);
    let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-unbound-slot-neg-out",
        false,
    )
    .expect("create out dir");
    let compilation_error = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        output_directory.path(),
    )
    .expect_err("unbound PrivateCallbackSlot must be refused");
    assert!(
        compilation_error
            .iter()
            .any(|diagnostic| diagnostic.message.contains("PrivateCallbackSlot")),
        "expected PrivateCallbackSlot refusal, got: {compilation_error:?}"
    );
}

#[test]
fn shared_library_exported_machine_closes_clayout_target_layout() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-exported-machine-clayout-src",
        false,
    )
    .expect("create source temp dir");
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "clayout_export_plugin" };
    Build::export_native::<sum_pair>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "sum_pair",
            section: "",
        },
    );
    Build::export_native::<sum_pair>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "sum_pair",
            version: "",
            section: "",
        },
    );
    Build::export_native::<sum_pair>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_sum_pair",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    for (label, profile) in [
        ("win", TargetProfile::WindowsX64),
        ("linux", TargetProfile::LinuxX64),
        ("macos", TargetProfile::MacosArm64),
    ] {
        let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            &format!("foreign-shared-library-exported-machine-clayout-{label}-out"),
            false,
        )
        .expect("create out dir");
        let path =
            compile_shared_library(project_directory.path(), profile, output_directory.path())
                .unwrap_or_else(|compilation_error| {
                    panic!("compile {label} shared library with CLayout: {compilation_error:?}")
                });
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }
}

#[test]
fn shared_library_binds_private_callback_slots_with_nested_clayout_and_saved_psi_roundtrip() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-bind-slots-e2e-src",
        false,
    )
    .expect("create source temp dir");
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
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        entries[1] = |layout|::FieldEntry {
            key: schema.fields[1].key,
            representation: |layout|::FieldPlan::At { offset: 1 },
        };
        entries[2] = |layout|::FieldEntry {
            key: schema.fields[2].key,
            representation: |layout|::FieldPlan::At { offset: 4 },
        };
        entries[3] = |layout|::FieldEntry {
            key: schema.fields[3].key,
            representation: |layout|::FieldPlan::At { offset: 8 },
        };
        entries[4] = |layout|::FieldEntry {
            key: schema.fields[4].key,
            representation: |layout|::FieldPlan::At { offset: 12 },
        };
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "clap_bound_plugin" };
    Build::bind(builder, InitSlot, plugin_init);
    Build::bind(builder, CombineSlot, plugin_combine);

    Build::export_native::<CLAP_ENTRY>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: ".rdata",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "clap_entry",
            version: "",
            section: ".data.rel.ro",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        linux_arm64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "clap_entry",
            version: "",
            section: "",
        },
    );
    Build::export_native::<CLAP_ENTRY>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_clap_entry",
            section: "__DATA_CONST,__const",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    // 1. Saved-Psi roundtrip: exported_data and callback relocations survive wire encoding!
    configure_library();
    let psi_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-bind-slots-psi",
        false,
    )
    .expect("create psi out dir");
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
        let linux_exports = metadata
            .exported_data()
            .iter()
            .filter(|entry| entry.target.as_ref() == "linux_x86_64")
            .collect::<Vec<_>>();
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
    let windows_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-bind-slots-win",
        false,
    )
    .expect("create win out dir");
    let dll_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        windows_output.path(),
    )
    .expect("compile windows_x86_64 Build::bind shared library");
    let dll_bytes = std::fs::read(&dll_path).expect("read clap_bound_plugin.dll");
    assert_eq!(&dll_bytes[0..2], b"MZ");
    let pe_offset = u32::from_le_bytes(dll_bytes[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&dll_bytes[pe_offset..pe_offset + 4], b"PE\0\0");
    let data_directories = pe_offset + 24 + 112;
    let export_directory_size = u32::from_le_bytes(
        dll_bytes[data_directories + 4..data_directories + 8]
            .try_into()
            .unwrap(),
    );
    let basereloc_directory_size = u32::from_le_bytes(
        dll_bytes[data_directories + 5 * 8 + 4..data_directories + 5 * 8 + 8]
            .try_into()
            .unwrap(),
    );
    assert!(
        export_directory_size > 0,
        "PE DLL must have export directory"
    );
    assert!(
        basereloc_directory_size > 0,
        "PE DLL with PrivateCallbackSlot relocations must have non-empty .reloc directory"
    );

    // 3. Linux x86-64 ELF .so + live dlopen/dlsym verification of fields AND both callbacks!
    let linux_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-bind-slots-linux",
        false,
    )
    .expect("create linux out dir");
    let so_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::LinuxX64,
        linux_output.path(),
    )
    .expect("compile linux_x86_64 Build::bind shared library");
    let so_bytes = std::fs::read(&so_path).expect("read libclap_bound_plugin.so");
    assert_eq!(&so_bytes[0..4], b"\x7fELF");

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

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

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let so_c = CString::new(so_path.to_str().expect("utf-8 so path")).expect("cstr");
        let entry_c = CString::new("clap_entry").expect("cstr");
        unsafe {
            let handle = dlopen(so_c.as_ptr(), RTLD_NOW);
            if handle.is_null() {
                let compilation_error = dlerror();
                let loader_message = if compilation_error.is_null() {
                    "unknown dlopen error".to_string()
                } else {
                    CStr::from_ptr(compilation_error)
                        .to_string_lossy()
                        .into_owned()
                };
                panic!("dlopen failed for {}: {loader_message}", so_path.display());
            }
            let entry_pointer = dlsym(handle, entry_c.as_ptr()) as *const ClapEntryRepr;
            assert!(!entry_pointer.is_null(), "dlsym(clap_entry) failed");
            assert_eq!((*entry_pointer).kind, 0x5a);
            assert_eq!((*entry_pointer).flags, 0xa5);
            assert_eq!((*entry_pointer).abi_minor_u32, 0x0000_0402);
            assert_eq!((*entry_pointer).header.tag_a, 0x1234);
            assert_eq!((*entry_pointer).header.tag_b, 0x5678);
            assert_eq!(&(*entry_pointer).magic, b"CLAP");
            assert_eq!(((*entry_pointer).init)(32), 42);
            assert_eq!(((*entry_pointer).combine)(19, 23), 42);
            assert_eq!(dlclose(handle), 0, "dlclose failed");
        }
    }

    // 4. Linux ARM64 ELF .so & macOS ARM64 Mach-O .dylib
    for (label, profile) in [
        ("linux-arm64", TargetProfile::LinuxArm64),
        ("macos-arm64", TargetProfile::MacosArm64),
    ] {
        let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            &format!("foreign-shared-library-bind-slots-{label}"),
            false,
        )
        .expect("create out dir");
        let path =
            compile_shared_library(project_directory.path(), profile, output_directory.path())
                .unwrap_or_else(|compilation_error| {
                    panic!("compile {label} Build::bind shared library: {compilation_error:?}")
                });
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }
}

#[test]
fn shared_library_exports_pure_data_without_functions_or_callbacks() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-pure-data-src",
        false,
    )
    .expect("create source temp dir");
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
    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "pure_data_plugin" };
    Build::export_native::<PLUGIN_CONSTANTS>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "plugin_constants",
            section: ".rdata",
        },
    );
    Build::export_native::<PLUGIN_CONSTANTS>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "plugin_constants",
            version: "",
            section: ".rodata",
        },
    );
    Build::export_native::<PLUGIN_CONSTANTS>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_plugin_constants",
            section: "__TEXT,__const",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    for (label, profile) in [
        ("win", TargetProfile::WindowsX64),
        ("macos", TargetProfile::MacosArm64),
    ] {
        let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            &format!("foreign-shared-library-pure-data-{label}"),
            false,
        )
        .expect("create out dir");
        let path =
            compile_shared_library(project_directory.path(), profile, output_directory.path())
                .unwrap_or_else(|loader_error| {
                    panic!("compile pure-data {label} shared library: {loader_error:?}")
                });
        assert!(path.is_file(), "expected emitted library at {path:?}");
    }

    let linux_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-pure-data-linux",
        false,
    )
    .expect("create linux out dir");
    let so_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::LinuxX64,
        linux_output.path(),
    )
    .expect("compile pure-data linux_x86_64 shared library");
    assert!(
        so_path.is_file(),
        "expected a Linux shared library at {so_path:?}"
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

        #[repr(C)]
        struct ConstantsRepr {
            version: u32,
            checksum: u32,
            magic: u64,
        }

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let so_c = CString::new(so_path.to_str().expect("utf-8 so path")).expect("cstr");
        let symbol_name = CString::new("plugin_constants").expect("cstr");
        let anchor_c = CString::new("@foreign-shared-library-data-anchor").expect("cstr");
        unsafe {
            let handle = dlopen(so_c.as_ptr(), RTLD_NOW);
            if handle.is_null() {
                let loader_error = dlerror();
                let loader_message = if loader_error.is_null() {
                    "unknown dlopen error".to_string()
                } else {
                    CStr::from_ptr(loader_error).to_string_lossy().into_owned()
                };
                panic!("dlopen failed for {}: {loader_message}", so_path.display());
            }
            let constants_pointer = dlsym(handle, symbol_name.as_ptr()) as *const ConstantsRepr;
            assert!(
                !constants_pointer.is_null(),
                "dlsym(plugin_constants) failed"
            );
            assert_eq!((*constants_pointer).version, 3);
            assert_eq!((*constants_pointer).checksum, 0xfeed_face);
            assert_eq!((*constants_pointer).magic, 0x0102_0304_0506_0708);
            assert!(
                dlsym(handle, anchor_c.as_ptr()).is_null(),
                "internal pure-data anchor machine must never be exported"
            );
            assert_eq!(dlclose(handle), 0, "dlclose failed");
        }
    }
}

#[test]
fn shared_library_refuses_invalid_callback_bindings_trap_routes_and_bad_sections() {
    let assert_refused = |label: &str, main_source: &str, build_source: &str, needle: &str| {
        let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            &format!("foreign-shared-library-neg-{label}-src"),
            false,
        )
        .expect("create source temp dir");
        let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            &format!("foreign-shared-library-neg-{label}-out"),
            false,
        )
        .expect("create out dir");
        write_shared_library_project(project_directory.path(), main_source, build_source);
        let compilation_error = match compile_shared_library(
            project_directory.path(),
            TargetProfile::LinuxX64,
            output_directory.path(),
        ) {
            Ok(path) => panic!("case `{label}` must be refused, but emitted {path:?}"),
            Err(compilation_error) => compilation_error,
        };
        assert!(
            compilation_error
                .iter()
                .any(|diagnostic| diagnostic.message.contains(needle)),
            "case `{label}` expected diagnostic containing `{needle}`, got: {compilation_error:?}"
        );
    };

    // 1. Structural signature coincidence without explicit `satisfies`
    assert_refused(
        "structural-coincidence",
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none;
}

public data Entry [copy] { major: u32; }
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {}
public EntryLayout satisfies |layout|::Layout<Entry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 8 })
    }
}

machine matching_shape_only(x: i32) -> i32 reaches none { x }
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {
    mutable e: |layout|::LayoutStorage<Entry, EntryLayout>;
    e.major = 1u32;
    e
}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::bind(builder, InitSlot, matching_shape_only);
    Build::export_native::<ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "entry", version: "", section: "" },
    );
}
"#,
        "satisfies",
    );

    // 2. Callback satisfying the wrong boundary requirement
    assert_refused(
        "wrong-requirement",
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none;
}
public boundary trait OtherBoundary {
    machine other(x: i32) -> i32 reaches none;
}

public data Entry [copy] { major: u32; }
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {}
public EntryLayout satisfies |layout|::Layout<Entry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 8 })
    }
}

machine wrong_callback(x: i32) -> i32 satisfies OtherBoundary::other reaches none { x }
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {
    mutable e: |layout|::LayoutStorage<Entry, EntryLayout>;
    e.major = 1u32;
    e
}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::bind(builder, InitSlot, wrong_callback);
    Build::export_native::<ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "entry", version: "", section: "" },
    );
}
"#,
        "requires",
    );

    // 3. Callback bound via `Build::bind` with unwinding `crashes? Trap`
    assert_refused(
        "bind-trap-callback",
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none crashes? Trap;
}

public data Entry [copy] { major: u32; }
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {}
public EntryLayout satisfies |layout|::Layout<Entry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 8 })
    }
}

machine trapping_init(x: i32) -> i32 satisfies PluginInit::init reaches none crashes? Trap {
    transition x == 0i32 {
        true -> { crash Trap; },
        _ -> x
    }
}
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {
    mutable e: |layout|::LayoutStorage<Entry, EntryLayout>;
    e.major = 1u32;
    e
}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::bind(builder, InitSlot, trapping_init);
    Build::export_native::<ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "entry", version: "", section: "" },
    );
}
"#,
        "Trap",
    );

    // 4. Callback bound via `Build::select_provider` with unwinding `crashes? Trap`
    assert_refused(
        "provider-trap-callback",
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none crashes? Trap;
}

public TrapProvider satisfies PluginInit {
    machine init(x: i32) -> i32 reaches none crashes? Trap {
        transition x == 0i32 {
            true -> { crash Trap; },
            _ -> x
        }
    }
}

public data Entry [copy] { major: u32; }
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {}
public EntryLayout satisfies |layout|::Layout<Entry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 8 })
    }
}
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {
    mutable e: |layout|::LayoutStorage<Entry, EntryLayout>;
    e.major = 1u32;
    e
}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::select_provider::<PluginInit, TrapProvider>(builder, linux_x86_64);
    Build::export_native::<ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "entry", version: "", section: "" },
    );
}
"#,
        "Trap",
    );

    // 5. Exported foreign function with unwinding `crashes? Trap`
    assert_refused(
        "exported-function-trap",
        r#"
public machine trapping_export(x: i32) -> i32 reaches none crashes? Trap {
    transition x == 0i32 {
        true -> { crash Trap; },
        _ -> x
    }
}
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::export_native::<trapping_export>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "trapping_export", version: "", section: "" },
    );
}
"#,
        "Trap",
    );

    // 6. Duplicate `Build::bind` on the same `PrivateCallbackSlot`
    assert_refused(
        "duplicate-slot-bind",
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

public boundary trait PluginInit {
    machine init(x: i32) -> i32 reaches none;
}

public data Entry [copy] { major: u32; }
public InitSlot satisfies |layout|::PrivateCallbackSlot<Entry, EntryLayout, |reflect|::callable(PluginInit::init)> {}
public EntryLayout satisfies |layout|::Layout<Entry> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        let base: |layout|::LayoutPlan = |layout|::LayoutPlan { entries: entries, entry_count: 1, size_fixed: 16, size_is_dynamic: false, align: 8 };
        |layout|::layout_plan_place_private_field::<InitSlot>(base, |layout|::FieldPlan::At { offset: 8 })
    }
}
machine init_a(x: i32) -> i32 satisfies PluginInit::init reaches none { x }
machine init_b(x: i32) -> i32 satisfies PluginInit::init reaches none { x }
machine make_entry() -> |layout|::LayoutStorage<Entry, EntryLayout> reaches none {
    mutable e: |layout|::LayoutStorage<Entry, EntryLayout>;
    e.major = 1u32;
    e
}
public const ENTRY: |layout|::LayoutStorage<Entry, EntryLayout> = make_entry();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::bind(builder, InitSlot, init_a);
    Build::bind(builder, InitSlot, init_b);
    Build::export_native::<ENTRY>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "entry", version: "", section: "" },
    );
}
"#,
        "already bound",
    );

    // 7. Unsupported custom target section name
    assert_refused(
        "unsupported-section",
        r#"
use {omega}/language/core/memory/c_layout.omg;

public data Info [copy] { version: u32; }
machine make_info() -> |c_layout|::CLayout<Info> reaches none {
    mutable info: |c_layout|::CLayout<Info>;
    info.version = 1u32;
    info
}
public const INFO: |c_layout|::CLayout<Info> = make_info();
"#,
        r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "bad" };
    Build::export_native::<INFO>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned { symbol: "info", version: "", section: ".bogus" },
    );
}
"#,
        "section",
    );
}

#[test]
fn shared_library_exported_machine_settles_default_providers() {
    let project_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-default-providers-src",
        false,
    )
    .expect("create source temp dir");
    let main_source = r#"
public machine init_dll() -> u8 reaches none {
    1u8
}

public machine add_f32(a: f32, b: f32) -> f32 reaches none {
    a + b
}
"#;
    let build_source = r#"
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/memory/unsafe.omg as trust;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "float_export_plugin" };
    Build::enable_unsafe::<|trust|::RawMemoryRead>(builder);
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|trust|::RawMemoryRead>(builder)];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::export_native::<init_dll>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "init_dll",
            section: "",
        },
    );
    Build::export_native::<add_f32>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "add_f32",
            section: "",
        },
    );
    Build::export_native::<init_dll>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "init_dll",
            version: "",
            section: "",
        },
    );
    Build::export_native::<add_f32>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "add_f32",
            version: "",
            section: "",
        },
    );
}
"#;
    write_shared_library_project(project_directory.path(), main_source, build_source);

    let windows_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-default-providers-win-out",
        false,
    )
    .expect("create win out dir");
    let dll_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::WindowsX64,
        windows_output.path(),
    )
    .expect("compile windows_x86_64 shared library settling default float providers");
    assert!(dll_path.is_file());

    let linux_output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "foreign-shared-library-default-providers-linux-out",
        false,
    )
    .expect("create linux out dir");
    let so_path = compile_shared_library(
        project_directory.path(),
        TargetProfile::LinuxX64,
        linux_output.path(),
    )
    .expect("compile linux_x86_64 shared library settling default float providers");
    assert!(so_path.is_file());

    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        use std::ffi::{CString, c_void};

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(lp_lib_file_name: *const i8) -> *mut c_void;
            fn GetProcAddress(h_module: *mut c_void, lp_proc_name: *const i8) -> *const c_void;
            fn FreeLibrary(h_lib_module: *mut c_void) -> i32;
        }

        let dll_c = CString::new(dll_path.to_str().expect("utf-8 dll path")).expect("cstr");
        let initializer_name = CString::new("init_dll").expect("cstr");
        let add_c = CString::new("add_f32").expect("cstr");
        unsafe {
            let module = LoadLibraryA(dll_c.as_ptr());
            assert!(
                !module.is_null(),
                "LoadLibraryA failed for {}",
                dll_path.display()
            );

            let initializer_pointer = GetProcAddress(module, initializer_name.as_ptr());
            assert!(
                !initializer_pointer.is_null(),
                "GetProcAddress(init_dll) failed"
            );
            let initialize_library: extern "C" fn() -> u8 =
                std::mem::transmute(initializer_pointer);
            assert_eq!(initialize_library(), 1);

            let add_pointer = GetProcAddress(module, add_c.as_ptr());
            assert!(!add_pointer.is_null(), "GetProcAddress(add_f32) failed");
            let add_f32: extern "C" fn(f32, f32) -> f32 = std::mem::transmute(add_pointer);
            assert_eq!(add_f32(1.5, 2.25), 3.75);

            assert_ne!(FreeLibrary(module), 0, "FreeLibrary failed");
        }
    }
}

mod register_preservation;

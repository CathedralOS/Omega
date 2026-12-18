// We verify that emitted foreign-adapter shared libraries load through the host
// loader, call the C fixture provider across the fixed two-pointer ABI, and
// trap with the expected architecture signal or exit code on repeated completion.

use calling_conventions::{
    CallSignature, CallingPolicy, NativeForeignBridgeRequest, ValueShape,
    evaluate_ordinary_boundary_entry_plan,
};
use native_compiler::test_support::compile_runtime_foreign_adapter;
use std::{path::PathBuf, process::Command};
use target::{ForeignLocatorCandidate, ObjectFormat, TargetProfile, normalize_foreign_locator};

fn successful(command: &mut Command) {
    let result = command.output().unwrap();
    assert!(
        result.status.success(),
        "{command:?}: {:?}\n{}\n{}",
        result.status,
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

#[cfg(windows)]
fn use_msvc_toolchain(cc_env: Option<&std::ffi::OsStr>) -> bool {
    let explicit_msvc = cc_env.is_some_and(|cc| {
        let name = std::path::Path::new(cc)
            .file_name()
            .and_then(|file_name| file_name.to_str())
            .unwrap_or_default();
        name.eq_ignore_ascii_case("cl") || name.eq_ignore_ascii_case("cl.exe")
    });
    let clang_available =
        cc_env.is_none() && Command::new("clang").arg("--version").output().is_ok();
    explicit_msvc || (cc_env.is_none() && !clang_available)
}

#[cfg(windows)]
fn find_vcvarsall() -> Option<PathBuf> {
    let vswhere = PathBuf::from(
        std::env::var_os("ProgramFiles(x86)").unwrap_or_else(|| r"C:\Program Files (x86)".into()),
    )
    .join(r"Microsoft Visual Studio\Installer\vswhere.exe");
    let output = Command::new(vswhere)
        .args(["-latest", "-products", "*", "-property", "installationPath"])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let install = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if install.is_empty() {
        return None;
    }
    let vcvarsall = PathBuf::from(install).join(r"VC\Auxiliary\Build\vcvarsall.bat");
    vcvarsall.is_file().then_some(vcvarsall)
}

#[cfg(windows)]
fn compile_msvc(
    directory: &std::path::Path,
    output_path: &std::path::Path,
    source_path: &std::path::Path,
    shared_library: bool,
) {
    let compat = directory.join("msvc_compat.h");
    if !compat.is_file() {
        std::fs::write(
            &compat,
            "#include <intrin.h>\n#if defined(_M_AMD64) || defined(_M_IX86)\n#define __builtin_trap() __ud2()\n#else\n#define __builtin_trap() __fastfail(7)\n#endif\n",
        )
        .unwrap();
    }
    if Command::new("cl.exe").arg("/?").output().is_ok() {
        let mut command = Command::new("cl.exe");
        command
            .current_dir(directory)
            .args(["/nologo", "/std:c11", "/O2"]);
        if shared_library {
            command.arg("/LD");
        }
        command
            .arg(format!("/FI{}", compat.display()))
            .arg(format!("/Fe{}", output_path.display()))
            .arg(source_path);
        successful(&mut command);
        return;
    }
    let vcvarsall = find_vcvarsall().expect(
        "Windows C fixture compiler requires `CC`, `clang`, `cl.exe` on PATH, or Visual Studio Build Tools",
    );
    let arch = if cfg!(target_arch = "aarch64") {
        "arm64"
    } else {
        "x64"
    };
    let mode = if shared_library { " /LD" } else { "" };
    let cl_line = format!(
        "call \"{}\" {arch} >NUL && cl.exe /nologo /std:c11 /O2{mode} \"/FI{}\" \"/Fe{}\" \"{}\"",
        vcvarsall.display(),
        compat.display(),
        output_path.display(),
        source_path.display(),
    );
    use std::os::windows::process::CommandExt;
    let mut command = Command::new("cmd");
    command
        .current_dir(directory)
        .arg("/C")
        .raw_arg(format!("\"{cl_line}\""));
    successful(&mut command);
}

#[test]
fn emitted_adapters_load_and_share_the_real_provider_registration() {
    let profile = TargetProfile::host();
    let target = profile.native_target();
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "omega-foreign-image-{}-{nonce}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).unwrap();
    let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let fixture = repository
        .ancestors()
        .nth(4)
        .unwrap()
        .join("samples/spec/build/foreign_retained_shared_borrow/fixture");
    let cc_env = std::env::var_os("CC");
    let (library, extension) = match target.object_format {
        ObjectFormat::MachO => (directory.join("libomega_retention_fixture.dylib"), "dylib"),
        ObjectFormat::Elf => (directory.join("libomega_retention_fixture.so"), "so"),
        ObjectFormat::Coff => (directory.join("omega_retention_fixture.dll"), "dll"),
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            unreachable!("foreign C shared-library adapter test targets ELF/Mach-O/COFF hosts")
        }
    };
    let executable = directory.join(if cfg!(windows) {
        "driver.exe"
    } else {
        "driver"
    });
    let driver = directory.join("driver.c");
    std::fs::write(&driver, include_str!("foreign_adapter.c")).unwrap();
    let provider_source = fixture.join("provider.c");
    #[cfg(windows)]
    let compiled_with_msvc = if use_msvc_toolchain(cc_env.as_deref()) {
        compile_msvc(&directory, &library, &provider_source, true);
        compile_msvc(&directory, &executable, &driver, false);
        true
    } else {
        false
    };
    #[cfg(not(windows))]
    let compiled_with_msvc = false;
    if !compiled_with_msvc {
        let compiler = cc_env.unwrap_or_else(|| {
            if cfg!(windows) {
                "clang".into()
            } else {
                "cc".into()
            }
        });
        let mut compile = Command::new(&compiler);
        compile.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]);
        match target.object_format {
            ObjectFormat::MachO => {
                compile
                    .arg("-dynamiclib")
                    .arg(format!("-Wl,-install_name,{}", library.display()));
            }
            ObjectFormat::Elf => {
                compile.args(["-shared", "-fPIC"]).arg(format!(
                    "-Wl,--version-script={}",
                    fixture.join("provider.map").display()
                ));
            }
            ObjectFormat::Coff => {
                compile.arg("-shared");
            }
            ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
                unreachable!("foreign C shared-library adapter test targets ELF/Mach-O/COFF hosts")
            }
        }
        successful(compile.arg(&provider_source).arg("-o").arg(&library));
        let mut compile = Command::new(&compiler);
        compile
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&driver)
            .arg("-o")
            .arg(&executable);
        if target.object_format == ObjectFormat::Elf {
            compile.arg("-ldl");
        }
        successful(&mut compile);
    }
    let word = ValueShape::integer(8, 8);
    let pointer = ValueShape::borrowed_reference(8, 8);
    let mut run = Command::new(executable);
    run.current_dir(&directory);
    for (index, (function, parameters, result)) in [
        ("retention_acquire", vec![], Some(word)),
        ("retention_register", vec![word, pointer], Some(word)),
        ("retention_complete", vec![word, pointer], Some(word)),
        ("retention_release", vec![word], None),
    ]
    .into_iter()
    .enumerate()
    {
        let locator = match target.object_format {
            ObjectFormat::MachO => ForeignLocatorCandidate::MachODylibSymbol {
                install_name: library.to_str().unwrap().as_bytes().to_vec(),
                symbol: format!("_{function}").into_bytes(),
            },
            ObjectFormat::Elf => ForeignLocatorCandidate::ElfVersioned {
                object: library.to_str().unwrap().as_bytes().to_vec(),
                symbol: function.as_bytes().to_vec(),
                version: b"RETAIN_1.0".to_vec(),
            },
            ObjectFormat::Coff => ForeignLocatorCandidate::PeByName {
                library: library
                    .file_name()
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .as_bytes()
                    .to_vec(),
                export: function.as_bytes().to_vec(),
            },
            ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
                unreachable!("foreign C shared-library adapter test targets ELF/Mach-O/COFF hosts")
            }
        };
        let request = NativeForeignBridgeRequest {
            target,
            scalar_parameters: vec![None; parameters.len()],
            foreign: evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature { parameters, result },
            )
            .unwrap(),
        };
        let locator = normalize_foreign_locator(locator, profile).unwrap();
        let adapter = image_emission::emit_native_foreign_adapter(
            compile_runtime_foreign_adapter(request, locator, [index as u8 + 1; 32]).unwrap(),
        )
        .unwrap();
        let path = directory.join(format!("adapter-{index}.{extension}"));
        std::fs::write(&path, adapter.container().contents()).unwrap();
        run.arg(path).arg(adapter.export());
    }
    successful(&mut run);
    let output = run
        .env("OMEGA_FOREIGN_REPEAT_COMPLETION", "1")
        .output()
        .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        // Hardware trap signals for `__builtin_trap()`: SIGTRAP (5) on AArch64,
        // SIGILL (4) on x86-64.
        let signal = match target.architecture {
            target::Architecture::Aarch64 => 5,
            target::Architecture::X86_64 => 4,
            target::Architecture::Riscv64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha => {
                unreachable!(
                    "foreign C shared-library adapter test requires an x86-64 or AArch64 host"
                )
            }
        };
        assert_eq!(
            output.status.signal(),
            Some(signal),
            "actual C lifecycle trap: {output:?}"
        );
    }
    #[cfg(windows)]
    assert_eq!(
        output.status.code().map(|code| code as u32),
        Some(0xc000001d),
        "actual C illegal-instruction trap: {output:?}"
    );
    std::fs::remove_dir_all(directory).unwrap();
}

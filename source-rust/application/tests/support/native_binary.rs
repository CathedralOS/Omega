// Shared native binary disassembly, cross-target build validation, and host shared-library
// loader helpers for `omega` integration tests.
#![allow(dead_code)]

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

/// Disassemble the executable load segment of a static Linux ELF binary emitted by Omega.
/// Omega's static ELF has no section table; its first PT_LOAD segment includes headers and
/// padding up to the 4 KiB text offset (`0x1000`).
pub fn disassemble_linux_elf_text(
    binary_path: &Path,
    bfd_machine: &str,
    extra_objdump_arguments: &[&str],
) -> String {
    let image_bytes = fs::read(binary_path).unwrap_or_else(|error| {
        panic!(
            "failed to read ELF binary {}: {error}",
            binary_path.display()
        )
    });
    assert_eq!(
        &image_bytes[..6],
        b"\x7fELF\x02\x01",
        "expected 64-bit little-endian ELF header in {}",
        binary_path.display()
    );
    let first_program_header_offset =
        u64::from_le_bytes(image_bytes[32..40].try_into().unwrap()) as usize;
    let segment = &image_bytes[first_program_header_offset..first_program_header_offset + 56];
    let segment_type = u32::from_le_bytes(segment[0..4].try_into().unwrap());
    let segment_flags = u32::from_le_bytes(segment[4..8].try_into().unwrap());
    let segment_offset = u64::from_le_bytes(segment[8..16].try_into().unwrap());
    let segment_size = u64::from_le_bytes(segment[32..40].try_into().unwrap());
    assert_eq!(segment_type, 1);
    assert_ne!(segment_flags & 1, 0);
    assert_eq!(segment_offset, 0);

    let disassembler_output = Command::new("objdump")
        .args(["-D", "-b", "binary", "-m", bfd_machine])
        .args(extra_objdump_arguments)
        .arg("--start-address=0x1000")
        .arg(format!("--stop-address={segment_size:#x}"))
        .arg(binary_path)
        .stdin(Stdio::null())
        .output()
        .expect("objdump runs");
    assert!(
        disassembler_output.status.success(),
        "objdump failed on {}: {disassembler_output:?}",
        binary_path.display()
    );
    String::from_utf8(disassembler_output.stdout).unwrap()
}

/// Disassemble a static Linux x86-64 ELF binary in Intel syntax.
pub fn disassemble_linux_x86_64(binary_path: &Path) -> String {
    disassemble_linux_elf_text(binary_path, "i386:x86-64", &["-M", "intel"])
}

/// Disassemble a static Linux AArch64 ELF binary.
pub fn disassemble_linux_arm64(binary_path: &Path) -> String {
    disassemble_linux_elf_text(binary_path, "aarch64", &[])
}

/// Disassemble a Windows PE x86-64 executable via `objdump -d -M intel`.
pub fn disassemble_pe_x86_64(binary_path: &Path) -> String {
    let disassembler_output = Command::new("objdump")
        .args(["-d", "-M", "intel"])
        .arg(binary_path)
        .stdin(Stdio::null())
        .output()
        .expect("objdump runs");
    assert!(
        disassembler_output.status.success(),
        "objdump failed on {}: {disassembler_output:?}",
        binary_path.display()
    );
    String::from_utf8(disassembler_output.stdout).unwrap()
}

/// Use Apple's assembly syntax on every host so cross-builds exercise the
/// same mnemonic, register and stack checks as native macOS builds.
pub fn disassemble_macos_macho_text(binary_path: &Path) -> String {
    let mut disassembler = if cfg!(target_os = "macos") {
        let mut command = Command::new("otool");
        command.arg("-tV");
        command
    } else {
        // llvm-tools installs host tools beside the host target's lib directory.
        let libdir = Command::new("rustc")
            .args(["--print", "target-libdir"])
            .output()
            .expect("query the Rust host library directory");
        assert!(
            libdir.status.success(),
            "rustc --print target-libdir failed: {libdir:?}"
        );
        let path = std::str::from_utf8(&libdir.stdout).expect("UTF-8 Rust library path");
        let mut command = Command::new(
            Path::new(path.trim_end())
                .with_file_name("bin")
                .join("llvm-objdump")
                .with_extension(std::env::consts::EXE_EXTENSION),
        );
        command.args(["--macho", "--disassemble", "--no-show-raw-insn"]);
        command
    };
    let output = disassembler
        .arg(binary_path)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|error| panic!("failed to run {disassembler:?}: {error}"));
    assert!(
        output.status.success(),
        "{disassembler:?} failed: {output:?}"
    );
    String::from_utf8(output.stdout).expect("UTF-8 Mach-O disassembly")
}

/// Disassemble a macOS Mach-O executable via `otool -tvV`.
pub fn disassemble_macos_macho_verbose(binary_path: &Path) -> String {
    let disassembler_output = Command::new("otool")
        .args(["-tvV"])
        .arg(binary_path)
        .stdin(Stdio::null())
        .output()
        .expect("otool runs");
    assert!(
        disassembler_output.status.success(),
        "otool -tvV failed on {}: {disassembler_output:?}",
        binary_path.display()
    );
    String::from_utf8_lossy(&disassembler_output.stdout).into_owned()
}

/// Assert every token in `expected_tokens` appears in `disassembly`.
pub fn assert_disassembly_contains_all(disassembly: &str, expected_tokens: &[&str], context: &str) {
    for expected_token in expected_tokens {
        assert!(
            disassembly.contains(expected_token),
            "{context}: missing expected token `{expected_token}` in disassembly:\n{disassembly}"
        );
    }
}

/// Assert no token in `forbidden_tokens` appears in `disassembly`.
pub fn assert_disassembly_lacks_all(disassembly: &str, forbidden_tokens: &[&str], context: &str) {
    for forbidden_token in forbidden_tokens {
        assert!(
            !disassembly.contains(forbidden_token),
            "{context}: unexpected token `{forbidden_token}` in disassembly:\n{disassembly}"
        );
    }
}

/// Assert that `disassembly` contains at least one line matching both `mnemonic` (as a whole
/// whitespace-delimited token) and `register_prefix`.
pub fn assert_mnemonic_with_register(
    disassembly: &str,
    mnemonic: &str,
    register_prefix: &str,
    context: &str,
) {
    assert!(
        disassembly.lines().any(|line| {
            line.contains(register_prefix)
                && line.split_ascii_whitespace().any(|token| token == mnemonic)
        }),
        "{context}: missing `{mnemonic}` with `{register_prefix}` operands:\n{disassembly}"
    );
}

/// Filter `build.omg` to each target in `targets` and assert `omega build --target <target>`
/// succeeds. When `per_target_build_directory` is true, each target writes into `out-<target>`.
pub fn assert_cross_target_builds(
    project_directory: &Path,
    base_manifest: &str,
    targets: &[&str],
    extra_build_arguments: &[&str],
    per_target_build_directory: bool,
    context: &str,
) {
    let manifest_path = project_directory.join("build.omg");
    for target_name in targets {
        let filtered_manifest = base_manifest
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target_name))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&manifest_path, filtered_manifest).unwrap();

        let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
        command
            .arg("build")
            .args(extra_build_arguments)
            .args(["--target", target_name]);
        if per_target_build_directory {
            let output_directory = project_directory.join(format!("out-{target_name}"));
            command.arg("--build-dir").arg(output_directory);
        }
        let output = command
            .arg("build.omg")
            .current_dir(project_directory)
            .stdin(Stdio::null())
            .output()
            .expect("omega build runs");
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            output.status.success(),
            "{context} ({target_name}): {report}"
        );
    }
}

/// Dynamically loaded host shared library handle for native export integration tests.
#[cfg(unix)]
pub struct LoadedSharedLibrary {
    handle: *mut std::ffi::c_void,
}

#[cfg(unix)]
impl LoadedSharedLibrary {
    pub fn open(library_path: &Path) -> Self {
        use std::ffi::{CStr, CString, c_char, c_int, c_void};

        unsafe extern "C" {
            fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
            fn dlerror() -> *const c_char;
        }

        const RTLD_NOW: c_int = 2;
        let path_cstr = CString::new(library_path.to_str().expect("UTF-8 library path")).unwrap();
        let handle = unsafe { dlopen(path_cstr.as_ptr(), RTLD_NOW) };
        if handle.is_null() {
            let error_pointer = unsafe { dlerror() };
            let message = if error_pointer.is_null() {
                "unknown dlopen error".to_string()
            } else {
                unsafe { CStr::from_ptr(error_pointer) }
                    .to_string_lossy()
                    .into_owned()
            };
            panic!("dlopen failed for {}: {message}", library_path.display());
        }
        Self { handle }
    }

    pub fn symbol_address(&self, symbol_name: &str) -> *mut std::ffi::c_void {
        use std::ffi::{CString, c_char, c_void};

        unsafe extern "C" {
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
        }

        let symbol_cstr = CString::new(symbol_name).unwrap();
        unsafe { dlsym(self.handle, symbol_cstr.as_ptr()) }
    }

    pub fn required_symbol_address(&self, symbol_name: &str) -> *mut std::ffi::c_void {
        let address = self.symbol_address(symbol_name);
        assert!(!address.is_null(), "dlsym({symbol_name}) returned null");
        address
    }

    pub fn has_symbol(&self, symbol_name: &str) -> bool {
        !self.symbol_address(symbol_name).is_null()
    }
}

#[cfg(unix)]
impl Drop for LoadedSharedLibrary {
    fn drop(&mut self) {
        use std::ffi::{c_int, c_void};

        unsafe extern "C" {
            fn dlclose(handle: *mut c_void) -> c_int;
        }

        if !self.handle.is_null() {
            unsafe {
                dlclose(self.handle);
            }
        }
    }
}

/// Dynamically loaded host shared library handle on Windows (`LoadLibraryA` / `GetProcAddress`).
#[cfg(windows)]
pub struct LoadedSharedLibrary {
    module: *mut std::ffi::c_void,
}

#[cfg(windows)]
impl LoadedSharedLibrary {
    pub fn open(library_path: &Path) -> Self {
        use std::ffi::{CString, c_void};

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(library_file_name: *const i8) -> *mut c_void;
        }

        let path_cstr = CString::new(library_path.to_str().expect("UTF-8 library path")).unwrap();
        let module = unsafe { LoadLibraryA(path_cstr.as_ptr()) };
        assert!(
            !module.is_null(),
            "LoadLibraryA failed for {}",
            library_path.display()
        );
        Self { module }
    }

    pub fn symbol_address(&self, symbol_name: &str) -> *mut std::ffi::c_void {
        use std::ffi::{CString, c_void};

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetProcAddress(module: *mut c_void, procedure_name: *const i8) -> *mut c_void;
        }

        let symbol_cstr = CString::new(symbol_name).unwrap();
        unsafe { GetProcAddress(self.module, symbol_cstr.as_ptr()) }
    }

    pub fn ordinal_address(&self, ordinal: u16) -> *mut std::ffi::c_void {
        use std::ffi::c_void;

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetProcAddress(module: *mut c_void, procedure_name: *const i8) -> *mut c_void;
        }

        unsafe { GetProcAddress(self.module, usize::from(ordinal) as *const i8) }
    }

    pub fn required_symbol_address(&self, symbol_name: &str) -> *mut std::ffi::c_void {
        let address = self.symbol_address(symbol_name);
        assert!(
            !address.is_null(),
            "GetProcAddress({symbol_name}) returned null"
        );
        address
    }

    pub fn has_symbol(&self, symbol_name: &str) -> bool {
        !self.symbol_address(symbol_name).is_null()
    }
}

#[cfg(windows)]
impl Drop for LoadedSharedLibrary {
    fn drop(&mut self) {
        use std::ffi::c_void;

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn FreeLibrary(module: *mut c_void) -> i32;
        }

        if !self.module.is_null() {
            unsafe {
                FreeLibrary(self.module);
            }
        }
    }
}

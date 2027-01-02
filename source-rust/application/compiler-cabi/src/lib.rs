// In-process C-ABI shared library (`libomega_compiler`) backing
// `{omega}/compiler/compiler.omg::CompilerInvocation` for standalone native
// Omega executables (`NativeCompilerInvocation`).
//
// Security boundary:
// - Every `CHI\0` wire payload crosses as an untrusted borrowed byte view and
//   runs through Omega's sole `ToolchainCompilerInvocationHost` pipeline
//   (`chi-admission` + Stage 00 lowering + Stage 06 sole soundness checking +
//   Stage 07 publication + `psi-to-code` native/provider emission).
// - Grants zero ambient host filesystem, network, process, or provider authority.
// - Never unwinds across the FFI boundary (`catch_unwind` at every entry point)
//   and validates every pointer/length pair before constructing slices.

#![deny(clippy::wildcard_enum_match_arm)]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Mutex, OnceLock};

use omega::compiler_invocation::ToolchainCompilerInvocationHost;
use terminal_runtime::{
    CompilerChiInput, CompilerDiagnosticRecord, CompilerDiagnosticSeverity, CompilerInvocationHost,
    CompilerStatusCode, CompilerTargetArchitecture, CompilerTargetEnvironment,
    CompilerTargetOperatingSystem,
};

#[repr(C)]
pub struct OmegaBytesView {
    pub pointer: *const u8,
    pub length: u64,
}

#[repr(C)]
pub struct OmegaBytesViewMut {
    pub pointer: *mut u8,
    pub length: u64,
}

#[repr(C)]
pub struct OmegaCompilerCallBlock {
    pub session_token: u64,
    pub target_architecture: u8,
    pub target_operating_system: u8,
    pub require_deterministic: u8,
    pub status: u8,
    pub first_diagnostic_severity: u8,
    pub reserved_padding: [u8; 3],
    pub first_diagnostic_code: u32,
    pub first_diagnostic_message_len: u32,
    pub first_diagnostic_byte_offset: u64,
    pub output_bytes_written: u64,
    pub description_bytes_written: u64,
    pub diagnostic_count: u64,
    pub diagnostic_text_written: u64,
    pub artifact_digest: [u8; 32],
}

static SESSION_TABLE: OnceLock<Mutex<Vec<CompilerTargetEnvironment>>> = OnceLock::new();

fn session_table() -> &'static Mutex<Vec<CompilerTargetEnvironment>> {
    SESSION_TABLE.get_or_init(|| Mutex::new(Vec::new()))
}

fn decode_architecture(tag: u8) -> Option<CompilerTargetArchitecture> {
    match tag {
        1 => Some(CompilerTargetArchitecture::X86_64),
        2 => Some(CompilerTargetArchitecture::Arm64),
        3 => Some(CompilerTargetArchitecture::Wasm32),
        4 => Some(CompilerTargetArchitecture::Wasm64),
        _ => None,
    }
}

fn decode_operating_system(tag: u8) -> Option<CompilerTargetOperatingSystem> {
    match tag {
        1 => Some(CompilerTargetOperatingSystem::Linux),
        2 => Some(CompilerTargetOperatingSystem::MacOs),
        3 => Some(CompilerTargetOperatingSystem::Windows),
        4 => Some(CompilerTargetOperatingSystem::Wasi),
        5 => Some(CompilerTargetOperatingSystem::Freestanding),
        _ => None,
    }
}

fn decode_target_environment(arch_tag: u8, os_tag: u8) -> Option<CompilerTargetEnvironment> {
    Some(CompilerTargetEnvironment {
        architecture: decode_architecture(arch_tag)?,
        operating_system: decode_operating_system(os_tag)?,
    })
}

fn encode_status(status: CompilerStatusCode) -> u8 {
    match status {
        CompilerStatusCode::Succeeded => 0,
        CompilerStatusCode::AdmissionRefused => 1,
        CompilerStatusCode::CheckRefused => 2,
        CompilerStatusCode::EmissionRefused => 3,
        CompilerStatusCode::OutputBufferTooSmall => 4,
        CompilerStatusCode::UnsupportedTarget => 5,
    }
}

fn encode_severity(severity: CompilerDiagnosticSeverity) -> u8 {
    match severity {
        CompilerDiagnosticSeverity::Error => 1,
        CompilerDiagnosticSeverity::Warning => 2,
        CompilerDiagnosticSeverity::Note => 3,
    }
}

fn validate_session_target(
    session_token: u64,
    arch_tag: u8,
    os_tag: u8,
) -> Option<CompilerTargetEnvironment> {
    let expected = decode_target_environment(arch_tag, os_tag)?;
    let index = usize::try_from(session_token.checked_sub(1)?).ok()?;
    let guard = session_table().lock().ok()?;
    let stored = *guard.get(index)?;
    (stored == expected).then_some(stored)
}

unsafe fn read_bytes_view<'bytes>(view: *const OmegaBytesView) -> Option<&'bytes [u8]> {
    if view.is_null() {
        return None;
    }
    let header = unsafe { &*view };
    let length = usize::try_from(header.length).ok()?;
    if length == 0 {
        return Some(&[]);
    }
    if header.pointer.is_null() {
        return None;
    }
    Some(unsafe { std::slice::from_raw_parts(header.pointer, length) })
}

unsafe fn write_bytes_view<'bytes>(view: *mut OmegaBytesViewMut) -> Option<&'bytes mut [u8]> {
    if view.is_null() {
        return None;
    }
    let header = unsafe { &*view };
    let length = usize::try_from(header.length).ok()?;
    if length == 0 {
        return Some(&mut []);
    }
    if header.pointer.is_null() {
        return None;
    }
    Some(unsafe { std::slice::from_raw_parts_mut(header.pointer, length) })
}

fn reset_output_fields(block: &mut OmegaCompilerCallBlock) {
    block.status = encode_status(CompilerStatusCode::AdmissionRefused);
    block.first_diagnostic_severity = 0;
    block.reserved_padding = [0u8; 3];
    block.first_diagnostic_code = 0;
    block.first_diagnostic_message_len = 0;
    block.first_diagnostic_byte_offset = 0;
    block.output_bytes_written = 0;
    block.description_bytes_written = 0;
    block.diagnostic_count = 0;
    block.diagnostic_text_written = 0;
    block.artifact_digest = [0u8; 32];
}

fn write_diagnostics(
    diagnostics: &[CompilerDiagnosticRecord],
    diag_text_output: &mut [u8],
    block: &mut OmegaCompilerCallBlock,
) {
    block.diagnostic_count = diagnostics.len() as u64;
    let mut text_cursor = 0usize;
    for (record_index, record) in diagnostics.iter().enumerate() {
        let message_bytes = record.message.as_bytes();
        let available = diag_text_output.len().saturating_sub(text_cursor);
        let copied_len = message_bytes.len().min(available);
        if copied_len > 0 {
            diag_text_output[text_cursor..text_cursor + copied_len]
                .copy_from_slice(&message_bytes[..copied_len]);
            text_cursor += copied_len;
        }
        if record_index == 0 {
            block.first_diagnostic_severity = encode_severity(record.severity);
            block.first_diagnostic_code = record.code;
            block.first_diagnostic_byte_offset = record.byte_offset;
            block.first_diagnostic_message_len = u32::try_from(copied_len).unwrap_or(u32::MAX);
        }
    }
    block.diagnostic_text_written = text_cursor as u64;
}

/// Opens a validated compiler session for the requested `(architecture, os)` target.
/// Returns a nonzero session token on success or `0` if the target is unsupported.
#[unsafe(no_mangle)]
pub extern "C" fn omega_compiler_open_session(arch_tag: u8, os_tag: u8) -> u64 {
    catch_unwind(|| {
        let Some(target) = decode_target_environment(arch_tag, os_tag) else {
            return 0u64;
        };
        let host = ToolchainCompilerInvocationHost::new();
        if host.open_session(target) == 0 {
            return 0u64;
        }
        let Ok(mut guard) = session_table().lock() else {
            return 0u64;
        };
        guard.push(target);
        guard.len() as u64
    })
    .unwrap_or(0u64)
}

/// Validates untrusted `CHI\0` wire bytes through `chi-admission`.
///
/// # Safety
/// Every non-null view pointer and `block_ptr` must point to valid, aligned,
/// non-overlapping caller memory for the duration of the call, and each view's
/// `(pointer, length)` must describe a readable or writable byte buffer of
/// `length` bytes (or `length == 0`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn omega_compiler_admit_chi_bytes(
    chi_view: *const OmegaBytesView,
    diag_text_view: *mut OmegaBytesViewMut,
    block_ptr: *mut OmegaCompilerCallBlock,
) -> u8 {
    catch_unwind(AssertUnwindSafe(|| {
        if block_ptr.is_null() {
            return encode_status(CompilerStatusCode::AdmissionRefused);
        }
        let block = unsafe { &mut *block_ptr };
        reset_output_fields(block);
        let Some(chi_bytes) = (unsafe { read_bytes_view(chi_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(diag_text_output) = (unsafe { write_bytes_view(diag_text_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(target) = validate_session_target(
            block.session_token,
            block.target_architecture,
            block.target_operating_system,
        ) else {
            block.status = encode_status(CompilerStatusCode::UnsupportedTarget);
            return block.status;
        };
        let host = ToolchainCompilerInvocationHost::new();
        let local_token = host.open_session(target);
        let outcome = host.admit_chi_bytes(local_token, target, chi_bytes);
        block.status = encode_status(outcome.status);
        block.artifact_digest = outcome.artifact_digest;
        write_diagnostics(&outcome.diagnostics, diag_text_output, block);
        block.status
    }))
    .unwrap_or_else(|_| encode_status(CompilerStatusCode::EmissionRefused))
}

/// Compiles untrusted `CHI\0` wire bytes through admission + Stage 06 checking -> `PSITERM\0`.
///
/// # Safety
/// Every non-null view pointer and `block_ptr` must point to valid, aligned,
/// non-overlapping caller memory for the duration of the call, and each view's
/// `(pointer, length)` must describe a readable or writable byte buffer of
/// `length` bytes (or `length == 0`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn omega_compiler_compile_chi_to_psi(
    chi_view: *const OmegaBytesView,
    psi_out_view: *mut OmegaBytesViewMut,
    diag_text_view: *mut OmegaBytesViewMut,
    block_ptr: *mut OmegaCompilerCallBlock,
) -> u8 {
    catch_unwind(AssertUnwindSafe(|| {
        if block_ptr.is_null() {
            return encode_status(CompilerStatusCode::AdmissionRefused);
        }
        let block = unsafe { &mut *block_ptr };
        reset_output_fields(block);
        let Some(chi_bytes) = (unsafe { read_bytes_view(chi_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(psi_output) = (unsafe { write_bytes_view(psi_out_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(diag_text_output) = (unsafe { write_bytes_view(diag_text_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(target) = validate_session_target(
            block.session_token,
            block.target_architecture,
            block.target_operating_system,
        ) else {
            block.status = encode_status(CompilerStatusCode::UnsupportedTarget);
            return block.status;
        };
        let host = ToolchainCompilerInvocationHost::new();
        let local_token = host.open_session(target);
        let outcome = host.compile_chi_to_psi(
            local_token,
            target,
            CompilerChiInput::WireBytes(chi_bytes),
            block.require_deterministic != 0,
        );
        write_diagnostics(&outcome.diagnostics, diag_text_output, block);
        block.artifact_digest = outcome.artifact_digest;
        if outcome.status == CompilerStatusCode::Succeeded {
            if outcome.output_bytes.len() > psi_output.len() {
                block.status = encode_status(CompilerStatusCode::OutputBufferTooSmall);
                block.output_bytes_written = outcome.output_bytes.len() as u64;
                return block.status;
            }
            psi_output[..outcome.output_bytes.len()].copy_from_slice(&outcome.output_bytes);
            block.output_bytes_written = outcome.output_bytes.len() as u64;
        }
        block.status = encode_status(outcome.status);
        block.status
    }))
    .unwrap_or_else(|_| encode_status(CompilerStatusCode::EmissionRefused))
}

/// Compiles untrusted `CHI\0` wire bytes through admission + checking + native codegen -> native image.
///
/// # Safety
/// Every non-null view pointer and `block_ptr` must point to valid, aligned,
/// non-overlapping caller memory for the duration of the call, and each view's
/// `(pointer, length)` must describe a readable or writable byte buffer of
/// `length` bytes (or `length == 0`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn omega_compiler_compile_chi_to_native(
    chi_view: *const OmegaBytesView,
    native_out_view: *mut OmegaBytesViewMut,
    diag_text_view: *mut OmegaBytesViewMut,
    block_ptr: *mut OmegaCompilerCallBlock,
) -> u8 {
    catch_unwind(AssertUnwindSafe(|| {
        if block_ptr.is_null() {
            return encode_status(CompilerStatusCode::AdmissionRefused);
        }
        let block = unsafe { &mut *block_ptr };
        reset_output_fields(block);
        let Some(chi_bytes) = (unsafe { read_bytes_view(chi_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(native_output) = (unsafe { write_bytes_view(native_out_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(diag_text_output) = (unsafe { write_bytes_view(diag_text_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(target) = validate_session_target(
            block.session_token,
            block.target_architecture,
            block.target_operating_system,
        ) else {
            block.status = encode_status(CompilerStatusCode::UnsupportedTarget);
            return block.status;
        };
        let host = ToolchainCompilerInvocationHost::new();
        let local_token = host.open_session(target);
        let outcome = host.compile_chi_to_native(
            local_token,
            target,
            CompilerChiInput::WireBytes(chi_bytes),
            block.require_deterministic != 0,
        );
        write_diagnostics(&outcome.diagnostics, diag_text_output, block);
        block.artifact_digest = outcome.artifact_digest;
        if outcome.status == CompilerStatusCode::Succeeded {
            if outcome.output_bytes.len() > native_output.len() {
                block.status = encode_status(CompilerStatusCode::OutputBufferTooSmall);
                block.output_bytes_written = outcome.output_bytes.len() as u64;
                return block.status;
            }
            native_output[..outcome.output_bytes.len()].copy_from_slice(&outcome.output_bytes);
            block.output_bytes_written = outcome.output_bytes.len() as u64;
        }
        block.status = encode_status(outcome.status);
        block.status
    }))
    .unwrap_or_else(|_| encode_status(CompilerStatusCode::EmissionRefused))
}

/// Compiles untrusted `CHI\0` wire bytes into a paired self-contained native provider image
/// and cryptographically bound schema-4 `OMGCMPD\0` component description.
///
/// # Safety
/// Every non-null view pointer and `block_ptr` must point to valid, aligned,
/// non-overlapping caller memory for the duration of the call, and each view's
/// `(pointer, length)` must describe a readable or writable byte buffer of
/// `length` bytes (or `length == 0`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn omega_compiler_compile_chi_to_provider(
    chi_view: *const OmegaBytesView,
    native_out_view: *mut OmegaBytesViewMut,
    desc_out_view: *mut OmegaBytesViewMut,
    diag_text_view: *mut OmegaBytesViewMut,
    block_ptr: *mut OmegaCompilerCallBlock,
) -> u8 {
    catch_unwind(AssertUnwindSafe(|| {
        if block_ptr.is_null() {
            return encode_status(CompilerStatusCode::AdmissionRefused);
        }
        let block = unsafe { &mut *block_ptr };
        reset_output_fields(block);
        let Some(chi_bytes) = (unsafe { read_bytes_view(chi_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(native_output) = (unsafe { write_bytes_view(native_out_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(description_output) = (unsafe { write_bytes_view(desc_out_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(diag_text_output) = (unsafe { write_bytes_view(diag_text_view) }) else {
            block.status = encode_status(CompilerStatusCode::AdmissionRefused);
            return block.status;
        };
        let Some(target) = validate_session_target(
            block.session_token,
            block.target_architecture,
            block.target_operating_system,
        ) else {
            block.status = encode_status(CompilerStatusCode::UnsupportedTarget);
            return block.status;
        };
        let host = ToolchainCompilerInvocationHost::new();
        let local_token = host.open_session(target);
        let outcome = host.compile_chi_to_provider(
            local_token,
            target,
            CompilerChiInput::WireBytes(chi_bytes),
            block.require_deterministic != 0,
        );
        write_diagnostics(&outcome.diagnostics, diag_text_output, block);
        block.artifact_digest = outcome.artifact_digest;
        if outcome.status == CompilerStatusCode::Succeeded {
            if outcome.native_bytes.len() > native_output.len()
                || outcome.description_bytes.len() > description_output.len()
            {
                block.status = encode_status(CompilerStatusCode::OutputBufferTooSmall);
                block.output_bytes_written = outcome.native_bytes.len() as u64;
                block.description_bytes_written = outcome.description_bytes.len() as u64;
                return block.status;
            }
            native_output[..outcome.native_bytes.len()].copy_from_slice(&outcome.native_bytes);
            description_output[..outcome.description_bytes.len()]
                .copy_from_slice(&outcome.description_bytes);
            block.output_bytes_written = outcome.native_bytes.len() as u64;
            block.description_bytes_written = outcome.description_bytes.len() as u64;
        }
        block.status = encode_status(outcome.status);
        block.status
    }))
    .unwrap_or_else(|_| encode_status(CompilerStatusCode::EmissionRefused))
}

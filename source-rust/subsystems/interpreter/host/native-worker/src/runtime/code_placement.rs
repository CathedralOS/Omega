// OS-backed W^X `CodePlacement` (`wiki/spec/build/executable_installation.md`).
//
// Pairs real operating-system virtual memory pages (`mmap`/`mprotect`/
// `sys_icache_invalidate` on macOS/Linux; `VirtualAlloc`/`VirtualProtect`/
// `FlushInstructionCache` on Windows) with the pure linear state machine in
// `validated_placements::executable_installation::CodePlacement`:
//
//   Writable (RW-) -> Materialized (RW-) -> Frozen (R--) -> Validated (R--)
//     -> Installed (R-X + icache flush) -> Retired (RW-) | Quarantined (---)
//
// Pages are NEVER simultaneously writable and executable (strict hardware W^X).
// All final-byte verification re-hashes the live frozen R-- OS mapping with
// BLAKE3 immediately before `Validated` so no TOCTOU modification can slip in.

use std::{fmt, io, ptr::NonNull};

use access_admission::{
    AdmittedExecutableQualification, CodePlacement, CodePlacementPhase, InstallationAudience,
    InstallationProviderReport, PlacementId, RetirementCompletionFacts, WriteXorExecuteMode,
};

/// Domain-framed BLAKE3 digest for `CodePlacement` byte commitments.
pub fn compute_code_placement_digest(bytes: &[u8]) -> [u8; 32] {
    *wire::crypto::blake3::hash(bytes).as_bytes()
}

#[derive(Debug)]
pub struct OsCodePlacementError {
    pub message: String,
}

impl OsCodePlacementError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

impl fmt::Display for OsCodePlacementError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for OsCodePlacementError {}

/// Linear OS-backed W^X executable code placement.
///
/// Consuming methods enforce the strict lifecycle from
/// `wiki/spec/build/executable_installation.md#placement-lifecycle`, returning
/// the unchanged placement (or a `Quarantined` placement on incomplete
/// retirement drain) on every failure path so mappings never leak.
#[derive(Debug)]
pub struct OsCodePlacement {
    logical: CodePlacement,
    mapping: NonNull<u8>,
    mapped_len: usize,
    materialized_len: usize,
}

// SAFETY: `OsCodePlacement` uniquely owns its anonymous virtual memory region.
unsafe impl Send for OsCodePlacement {}

impl OsCodePlacement {
    /// Allocate fresh readable+writable, non-executable (`RW-`) OS pages and
    /// initialize a `CodePlacementPhase::Writable` placement.
    pub fn new_writable(
        placement_id: PlacementId,
        capacity_bytes: u64,
    ) -> Result<Self, OsCodePlacementError> {
        let logical = CodePlacement::new_writable(placement_id, capacity_bytes)
            .map_err(|diag| OsCodePlacementError::new(diag.0))?;
        let requested = usize::try_from(capacity_bytes)
            .map_err(|_| OsCodePlacementError::new("code placement capacity exceeds usize"))?;
        let mapped_len = round_up_to_os_page_size(requested)
            .ok_or_else(|| OsCodePlacementError::new("code placement page rounding overflow"))?;
        let mapping = os_alloc_rw(mapped_len)
            .map_err(|err| OsCodePlacementError::new(format!("OS RW page allocation failed: {err}")))?;
        Ok(Self {
            logical,
            mapping,
            mapped_len,
            materialized_len: 0,
        })
    }

    pub const fn placement(&self) -> PlacementId {
        self.logical.placement()
    }

    pub const fn capacity_bytes(&self) -> u64 {
        self.logical.capacity_bytes()
    }

    pub const fn mapped_len(&self) -> usize {
        self.mapped_len
    }

    pub const fn materialized_len(&self) -> usize {
        self.materialized_len
    }

    pub const fn phase(&self) -> &CodePlacementPhase {
        self.logical.phase()
    }

    /// Borrow an entry pointer inside an `Installed` placement. Returns `None`
    /// in every non-`Installed` phase or if `entry_offset >= materialized_len`.
    pub fn entry_pointer(&self, entry_offset: usize) -> Option<*const u8> {
        if !matches!(self.logical.phase(), CodePlacementPhase::Installed { .. }) {
            return None;
        }
        if entry_offset >= self.materialized_len {
            return None;
        }
        // SAFETY: `entry_offset < self.materialized_len <= self.mapped_len`.
        Some(unsafe { self.mapping.as_ptr().add(entry_offset) as *const u8 })
    }

    /// `Writable -> Materialized`: copy final code bytes from a borrowed
    /// `AdmittedExecutableQualification` into the writable (`RW-`) mapping and
    /// commit their BLAKE3 digest. Failed transitions leave the placement
    /// intact and zeroed.
    pub fn materialize(
        mut self,
        artifact: &AdmittedExecutableQualification,
        code_bytes: &[u8],
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        if code_bytes.is_empty() {
            return Err((
                self,
                OsCodePlacementError::new("materialized code bytes must be non-empty"),
            ));
        }
        if code_bytes.len() as u64 != artifact.footprint_bytes() {
            return Err((
                self,
                OsCodePlacementError::new(
                    "materialized code length differs from admitted executable footprint",
                ),
            ));
        }
        if code_bytes.len() > self.mapped_len {
            return Err((
                self,
                OsCodePlacementError::new("materialized code exceeds OS mapped placement capacity"),
            ));
        }
        let digest = compute_code_placement_digest(code_bytes);
        let next_logical = match self.logical.clone().materialize(artifact, digest) {
            Ok(next) => next,
            Err((_, diag)) => return Err((self, OsCodePlacementError::new(diag.0))),
        };
        // SAFETY: `self.logical` was verified `Writable` (`RW-`) and
        // `code_bytes.len() <= self.mapped_len`.
        unsafe {
            std::ptr::write_bytes(self.mapping.as_ptr(), 0, self.mapped_len);
            std::ptr::copy_nonoverlapping(
                code_bytes.as_ptr(),
                self.mapping.as_ptr(),
                code_bytes.len(),
            );
        }
        self.logical = next_logical;
        self.materialized_len = code_bytes.len();
        Ok(self)
    }

    /// `Materialized -> Frozen`: transition OS pages to strictly read-only,
    /// non-executable (`R--`) before final-byte validation.
    pub fn freeze(mut self) -> Result<Self, (Self, OsCodePlacementError)> {
        let next_logical = match self.logical.clone().freeze() {
            Ok(next) => next,
            Err((_, diag)) => return Err((self, OsCodePlacementError::new(diag.0))),
        };
        if let Err(err) = os_protect_ro(self.mapping, self.mapped_len) {
            return Err((
                self,
                OsCodePlacementError::new(format!("OS freeze (mprotect R--) failed: {err}")),
            ));
        }
        self.logical = next_logical;
        Ok(self)
    }

    /// `Frozen -> Validated`: re-hash the live frozen (`R--`) OS mapping bytes
    /// with BLAKE3 and verify exact equality against `expected_final_digest`
    /// and footprint before installation.
    pub fn validate_final_bytes(
        mut self,
        expected_final_digest: [u8; 32],
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        if !matches!(self.logical.phase(), CodePlacementPhase::Frozen { .. }) {
            return Err((
                self,
                OsCodePlacementError::new(
                    "only a frozen OS code placement can validate final bytes",
                ),
            ));
        }
        // SAFETY: `self` is in `Frozen` (`R--`) and `self.materialized_len <= self.mapped_len`.
        let frozen_slice =
            unsafe { std::slice::from_raw_parts(self.mapping.as_ptr(), self.materialized_len) };
        let observed_digest = compute_code_placement_digest(frozen_slice);
        if observed_digest != expected_final_digest {
            return Err((
                self,
                OsCodePlacementError::new(
                    "final-byte BLAKE3 digest mismatch on frozen OS code placement",
                ),
            ));
        }
        let next_logical = match self
            .logical
            .clone()
            .validate_final_bytes(expected_final_digest, self.materialized_len as u64)
        {
            Ok(next) => next,
            Err((_, diag)) => return Err((self, OsCodePlacementError::new(diag.0))),
        };
        self.logical = next_logical;
        Ok(self)
    }

    /// `Validated -> Installed`: enforce W^X and audience gates, transition OS
    /// pages to readable+executable (`R-X`), and invalidate instruction caches.
    pub fn install(
        self,
        audience: InstallationAudience,
        replacement_quiescence_proved: bool,
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        self.install_with_report(InstallationProviderReport {
            wx_mode: WriteXorExecuteMode::HardwareEnforced,
            audience,
            local_installation_complete: true,
            visibility_complete: true,
            replacement_quiescence_proved,
        })
    }

    /// `Validated -> Installed` with an explicit provider completion report
    /// (allows callers and negative tests to exercise `WriteXorExecuteMode::Unsupported`
    /// and incomplete audience/quiescence gates without marking pages executable).
    pub fn install_with_report(
        mut self,
        report: InstallationProviderReport,
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        let next_logical = match self.logical.clone().install(report) {
            Ok(next) => next,
            Err((_, diag)) => return Err((self, OsCodePlacementError::new(diag.0))),
        };
        if let Err(err) = os_protect_rx_and_flush_icache(
            self.mapping,
            self.mapped_len,
            self.materialized_len,
        ) {
            return Err((
                self,
                OsCodePlacementError::new(format!(
                    "OS install (mprotect R-X + icache flush) failed: {err}"
                )),
            ));
        }
        self.logical = next_logical;
        Ok(self)
    }

    /// `Installed -> Retired (Writable)` or `Quarantined`:
    /// - When `quiescent == true`: removes execute permission and restores
    ///   `RW-`, zeroes code bytes, and returns a reusable `Writable` placement.
    /// - When `quiescent == false`: transitions OS pages to `PROT_NONE` /
    ///   `PAGE_NOACCESS` so any stale jump traps immediately, and returns the
    ///   placement in `CodePlacementPhase::Quarantined`.
    pub fn retire(mut self, quiescent: bool) -> Result<Self, (Self, OsCodePlacementError)> {
        if !matches!(self.logical.phase(), CodePlacementPhase::Installed { .. }) {
            return Err((
                self,
                OsCodePlacementError::new("only an installed OS code placement can be retired"),
            ));
        }
        if !quiescent {
            let _ = os_protect_none(self.mapping, self.mapped_len);
            let (quarantined_logical, diag) = self
                .logical
                .clone()
                .retire(RetirementCompletionFacts {
                    quiescent: false,
                    execute_removed: true,
                    write_restored: false,
                    provider_completed: false,
                })
                .expect_err("non-quiescent retirement must quarantine");
            self.logical = quarantined_logical;
            return Err((self, OsCodePlacementError::new(diag.0)));
        }
        if let Err(err) = os_protect_rw(self.mapping, self.mapped_len) {
            let _ = os_protect_none(self.mapping, self.mapped_len);
            let (quarantined_logical, _) = self
                .logical
                .clone()
                .retire(RetirementCompletionFacts {
                    quiescent: true,
                    execute_removed: true,
                    write_restored: false,
                    provider_completed: false,
                })
                .expect_err("failed RW restore must quarantine");
            self.logical = quarantined_logical;
            return Err((
                self,
                OsCodePlacementError::new(format!(
                    "OS retire (mprotect RW-) failed; placement quarantined: {err}"
                )),
            ));
        }
        // SAFETY: mapping is back in `RW-` after proven quiescence.
        unsafe {
            std::ptr::write_bytes(self.mapping.as_ptr(), 0, self.mapped_len);
        }
        let next_logical = match self.logical.clone().retire(RetirementCompletionFacts {
            quiescent: true,
            execute_removed: true,
            write_restored: true,
            provider_completed: true,
        }) {
            Ok(next) => next,
            Err((quarantined, diag)) => {
                self.logical = quarantined;
                return Err((self, OsCodePlacementError::new(diag.0)));
            }
        };
        self.logical = next_logical;
        self.materialized_len = 0;
        Ok(self)
    }
}

impl Drop for OsCodePlacement {
    fn drop(&mut self) {
        os_dealloc(self.mapping, self.mapped_len);
    }
}

fn round_up_to_os_page_size(bytes: usize) -> Option<usize> {
    let page = os_page_size();
    let rem = bytes % page;
    if rem == 0 {
        Some(bytes.max(page))
    } else {
        bytes.checked_add(page - rem)
    }
}

#[cfg(unix)]
fn os_page_size() -> usize {
    let sz = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if sz <= 0 { 4096 } else { sz as usize }
}

#[cfg(unix)]
fn os_alloc_rw(mapped_len: usize) -> io::Result<NonNull<u8>> {
    let ptr = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            mapped_len,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        )
    };
    if ptr == libc::MAP_FAILED || ptr.is_null() {
        return Err(io::Error::last_os_error());
    }
    Ok(NonNull::new(ptr.cast::<u8>()).expect("non-null mmap pointer"))
}

#[cfg(unix)]
fn os_protect_ro(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    let rc = unsafe { libc::mprotect(mapping.as_ptr().cast(), mapped_len, libc::PROT_READ) };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(unix)]
fn os_protect_rw(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    let rc = unsafe {
        libc::mprotect(
            mapping.as_ptr().cast(),
            mapped_len,
            libc::PROT_READ | libc::PROT_WRITE,
        )
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(unix)]
fn os_protect_none(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    let rc = unsafe { libc::mprotect(mapping.as_ptr().cast(), mapped_len, libc::PROT_NONE) };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut std::ffi::c_void, len: libc::size_t);
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
unsafe extern "C" {
    fn __clear_cache(start: *mut std::ffi::c_void, end: *mut std::ffi::c_void);
}

#[cfg(unix)]
fn os_protect_rx_and_flush_icache(
    mapping: NonNull<u8>,
    mapped_len: usize,
    materialized_len: usize,
) -> io::Result<()> {
    let rc = unsafe {
        libc::mprotect(
            mapping.as_ptr().cast(),
            mapped_len,
            libc::PROT_READ | libc::PROT_EXEC,
        )
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    #[cfg(target_os = "macos")]
    unsafe {
        sys_icache_invalidate(mapping.as_ptr().cast(), materialized_len);
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
    unsafe {
        let start = mapping.as_ptr().cast();
        let end = mapping.as_ptr().add(materialized_len).cast();
        __clear_cache(start, end);
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm"))
    )))]
    let _ = materialized_len;
    Ok(())
}

#[cfg(unix)]
fn os_dealloc(mapping: NonNull<u8>, mapped_len: usize) {
    unsafe {
        let _ = libc::munmap(mapping.as_ptr().cast(), mapped_len);
    }
}

#[cfg(windows)]
fn os_page_size() -> usize {
    4096
}

#[cfg(windows)]
fn os_alloc_rw(mapped_len: usize) -> io::Result<NonNull<u8>> {
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc,
    };
    let ptr = unsafe {
        VirtualAlloc(
            std::ptr::null(),
            mapped_len,
            MEM_COMMIT | MEM_RESERVE,
            PAGE_READWRITE,
        )
    };
    NonNull::new(ptr.cast::<u8>()).ok_or_else(io::Error::last_os_error)
}

#[cfg(windows)]
fn os_protect(mapping: NonNull<u8>, mapped_len: usize, new_protect: u32) -> io::Result<()> {
    use windows_sys::Win32::System::Memory::VirtualProtect;
    let mut old_protect = 0u32;
    let ok = unsafe {
        VirtualProtect(
            mapping.as_ptr().cast(),
            mapped_len,
            new_protect,
            &mut old_protect,
        )
    };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(windows)]
fn os_protect_ro(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    os_protect(
        mapping,
        mapped_len,
        windows_sys::Win32::System::Memory::PAGE_READONLY,
    )
}

#[cfg(windows)]
fn os_protect_rw(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    os_protect(
        mapping,
        mapped_len,
        windows_sys::Win32::System::Memory::PAGE_READWRITE,
    )
}

#[cfg(windows)]
fn os_protect_none(mapping: NonNull<u8>, mapped_len: usize) -> io::Result<()> {
    os_protect(
        mapping,
        mapped_len,
        windows_sys::Win32::System::Memory::PAGE_NOACCESS,
    )
}

#[cfg(windows)]
fn os_protect_rx_and_flush_icache(
    mapping: NonNull<u8>,
    mapped_len: usize,
    materialized_len: usize,
) -> io::Result<()> {
    use windows_sys::Win32::System::Diagnostics::Debug::FlushInstructionCache;
    use windows_sys::Win32::System::Memory::PAGE_EXECUTE_READ;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;
    os_protect(mapping, mapped_len, PAGE_EXECUTE_READ)?;
    let ok = unsafe {
        FlushInstructionCache(
            GetCurrentProcess(),
            mapping.as_ptr().cast(),
            materialized_len,
        )
    };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(windows)]
fn os_dealloc(mapping: NonNull<u8>, _mapped_len: usize) {
    use windows_sys::Win32::System::Memory::{MEM_RELEASE, VirtualFree};
    unsafe {
        let _ = VirtualFree(mapping.as_ptr().cast(), 0, MEM_RELEASE);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use access_admission::admit_executable_artifact;
    use access_vocabulary::extent_contracts::ExtentQualificationId;

    fn sample_return_u32_machine_code(value: u16) -> Vec<u8> {
        #[cfg(target_arch = "aarch64")]
        {
            // ARM64: `movz w0, #value; ret`
            let movz: u32 = 0x5280_0000u32 | ((u32::from(value)) << 5);
            let ret: u32 = 0xD65F_03C0u32;
            let mut bytes = Vec::with_capacity(8);
            bytes.extend_from_slice(&movz.to_le_bytes());
            bytes.extend_from_slice(&ret.to_le_bytes());
            bytes
        }
        #[cfg(target_arch = "x86_64")]
        {
            // x86-64: `mov eax, imm32; ret`
            let mut bytes = vec![0xB8];
            bytes.extend_from_slice(&u32::from(value).to_le_bytes());
            bytes.push(0xC3);
            bytes
        }
    }

    #[test]
    fn os_code_placement_full_wx_lifecycle_executes_replaces_and_retires() {
        let placement_id = PlacementId::from_compatibility_fingerprint(0xC0DE_0001).unwrap();
        let qual_v1 = ExtentQualificationId::from_normalized_identity(11).unwrap();
        let qual_v2 = ExtentQualificationId::from_normalized_identity(22).unwrap();

        let code_v1 = sample_return_u32_machine_code(42);
        let digest_v1 = compute_code_placement_digest(&code_v1);
        let evidence_v1 = compute_code_placement_digest(b"ps1-tier2-evidence-v1");
        let artifact_v1 = admit_executable_artifact(
            qual_v1,
            digest_v1,
            evidence_v1,
            0,
            code_v1.len() as u64,
            placement_id,
        )
        .expect("admit v1");

        let placement = OsCodePlacement::new_writable(placement_id, 4096)
            .expect("allocate RW pages")
            .materialize(&artifact_v1, &code_v1)
            .expect("materialize v1")
            .freeze()
            .expect("freeze R--")
            .validate_final_bytes(digest_v1)
            .expect("validate final BLAKE3")
            .install(InstallationAudience::DormantOrLocal, false)
            .expect("install R-X + icache flush");

        assert!(matches!(
            placement.phase(),
            CodePlacementPhase::Installed {
                wx_mode: WriteXorExecuteMode::HardwareEnforced,
                ..
            }
        ));
        let entry_v1 = placement.entry_pointer(0).expect("installed entry pointer");
        let f_v1: extern "C" fn() -> u32 = unsafe { std::mem::transmute(entry_v1) };
        assert_eq!(f_v1(), 42);

        // Retire v1 back to Writable and reuse the same OS mapping for v2 (returns 99).
        let retired = placement.retire(true).expect("quiescent retire -> RW-");
        assert_eq!(retired.phase(), &CodePlacementPhase::Writable);
        assert!(retired.entry_pointer(0).is_none());

        let code_v2 = sample_return_u32_machine_code(99);
        let digest_v2 = compute_code_placement_digest(&code_v2);
        let evidence_v2 = compute_code_placement_digest(b"ps1-tier2-evidence-v2");
        let artifact_v2 = admit_executable_artifact(
            qual_v2,
            digest_v2,
            evidence_v2,
            0,
            code_v2.len() as u64,
            placement_id,
        )
        .expect("admit v2");

        let placement_v2 = retired
            .materialize(&artifact_v2, &code_v2)
            .expect("materialize v2")
            .freeze()
            .expect("freeze v2")
            .validate_final_bytes(digest_v2)
            .expect("validate v2")
            .install(InstallationAudience::ActiveExecutorReplacement, true)
            .expect("install v2");

        let entry_v2 = placement_v2.entry_pointer(0).expect("v2 entry pointer");
        let f_v2: extern "C" fn() -> u32 = unsafe { std::mem::transmute(entry_v2) };
        assert_eq!(f_v2(), 99);

        let _final_retired = placement_v2.retire(true).expect("retire v2");
    }

    #[test]
    fn os_code_placement_rejects_digest_mismatch_unsupported_wx_and_quarantines_unquiescent_retire() {
        let placement_id = PlacementId::from_compatibility_fingerprint(0xC0DE_0002).unwrap();
        let qual = ExtentQualificationId::from_normalized_identity(33).unwrap();
        let code = sample_return_u32_machine_code(7);
        let digest = compute_code_placement_digest(&code);
        let mut artifact = admit_executable_artifact(
            qual,
            digest,
            compute_code_placement_digest(b"evidence"),
            0,
            code.len() as u64,
            placement_id,
        )
        .expect("admit");

        let frozen = OsCodePlacement::new_writable(placement_id, 4096)
            .expect("allocate")
            .materialize(&artifact, &code)
            .expect("materialize")
            .freeze()
            .expect("freeze");
        assert!(frozen.entry_pointer(0).is_none());

        // Tampered digest must reject and preserve Frozen without marking executable.
        let mut bad_digest = digest;
        bad_digest[0] ^= 0xFF;
        let (frozen, err) = frozen
            .validate_final_bytes(bad_digest)
            .expect_err("digest mismatch must fail");
        assert!(err.message.contains("BLAKE3 digest mismatch"));

        let validated = frozen
            .validate_final_bytes(digest)
            .expect("exact digest passes");

        // Unsupported W^X must reject without marking executable.
        let (validated, err) = validated
            .install_with_report(InstallationProviderReport {
                wx_mode: WriteXorExecuteMode::Unsupported,
                audience: InstallationAudience::DormantOrLocal,
                local_installation_complete: true,
                visibility_complete: true,
                replacement_quiescence_proved: true,
            })
            .expect_err("Unsupported W^X must fail");
        assert!(err.message.contains("Unsupported"));
        assert!(validated.entry_pointer(0).is_none());

        // Install cleanly, then attempt non-quiescent retirement -> Quarantined (PROT_NONE).
        let installed = validated
            .install(InstallationAudience::DormantOrLocal, false)
            .expect("install");
        let (quarantined, err) = installed
            .retire(false)
            .expect_err("non-quiescent retire must quarantine");
        assert!(err.message.contains("quarantined"));
        assert!(matches!(
            quarantined.phase(),
            CodePlacementPhase::Quarantined { .. }
        ));
        assert!(quarantined.entry_pointer(0).is_none());

        // Mutating the artifact destroys AdmittedExecutable qualification.
        artifact.invalidate_on_mutation();
        let (_, err) = OsCodePlacement::new_writable(placement_id, 4096)
            .expect("alloc")
            .materialize(&artifact, &code)
            .expect_err("mutated artifact must reject");
        assert!(err.message.contains("AdmittedExecutable"));
    }
}

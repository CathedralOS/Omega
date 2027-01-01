// Real OS-backed W^X `OsCodePlacement` enforcing the linear placement lifecycle
// (`wiki/spec/build/executable_installation.md`):
// `Writable -> Materialized -> Frozen -> Validated -> Installed -> Writable`
// (or `Quarantined` on incomplete drain / active entry pins).
//
// All OS virtual-memory syscalls, instruction-cache invalidation, and
// entry-pinned native invocation live here behind a safe, linear, audited API
// so `terminal-runtime` stays 100% `#![forbid(unsafe_code)]`.

use std::{
    cell::{Cell, RefCell},
    fmt,
    ptr::NonNull,
    rc::Rc,
};

/// Hardware or convention-level W^X enforcement reported by the host OS.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OsWriteXorExecuteMode {
    HardwareEnforced,
    ConventionOnly,
    Unsupported,
}

/// Linear lifecycle phase of an OS-backed executable code placement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OsCodePlacementPhase {
    Writable,
    Materialized,
    Frozen,
    Validated,
    Installed,
    Quarantined,
}

/// Exhaustive fail-closed errors for OS-backed W^X `OsCodePlacement` transitions
/// and entry-pinned invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OsCodePlacementError {
    ZeroCapacity,
    Overflow,
    UnsupportedWriteXorExecute,
    OsAllocationFailed(i32),
    OsProtectionFailed(i32),
    InvalidPhase,
    EmptyBytes,
    FootprintExceedsCapacity,
    FinalBytesDigestMismatch,
    ActiveEntryPins(u64),
    IncompleteDrainQuarantined,
    PlacementQuarantined,
    PlacementMismatch,
    EntryOutOfBounds,
    EntryMisaligned,
    UnsupportedArgumentCount(usize),
}

impl fmt::Display for OsCodePlacementError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroCapacity => formatter.write_str("code placement capacity must be non-zero"),
            Self::Overflow => formatter.write_str("code placement size or address overflows"),
            Self::UnsupportedWriteXorExecute => {
                formatter.write_str("host platform does not support W^X code placement")
            }
            Self::OsAllocationFailed(code) => {
                write!(
                    formatter,
                    "OS code placement allocation failed (code {code})"
                )
            }
            Self::OsProtectionFailed(code) => {
                write!(
                    formatter,
                    "OS code placement protection change failed (code {code})"
                )
            }
            Self::InvalidPhase => formatter.write_str("invalid code placement phase transition"),
            Self::EmptyBytes => formatter.write_str("materialized code bytes must be non-empty"),
            Self::FootprintExceedsCapacity => {
                formatter.write_str("materialized code footprint exceeds placement capacity")
            }
            Self::FinalBytesDigestMismatch => {
                formatter.write_str("frozen mapped bytes digest differs from expected commitment")
            }
            Self::ActiveEntryPins(pins) => {
                write!(
                    formatter,
                    "code placement still has {pins} active entry pins"
                )
            }
            Self::IncompleteDrainQuarantined => formatter.write_str(
                "incomplete retirement drain quarantined placement without reclaiming pages",
            ),
            Self::PlacementQuarantined => {
                formatter.write_str("code placement is permanently quarantined")
            }
            Self::PlacementMismatch => {
                formatter.write_str("code placement identity does not match admitted artifact")
            }
            Self::EntryOutOfBounds => {
                formatter.write_str("entry offset lies outside materialized code bytes")
            }
            Self::EntryMisaligned => {
                formatter.write_str("entry offset violates target instruction alignment")
            }
            Self::UnsupportedArgumentCount(count) => write!(
                formatter,
                "native invocation argument count {count} exceeds maximum supported arity (6)"
            ),
        }
    }
}

impl std::error::Error for OsCodePlacementError {}

/// Single-threaded deterministic accounting for staged OS code placements.
///
/// Proves exact fail-closed custody of allocated, quarantined, and reclaimed
/// OS pages across every successful and rejected transition.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct StagedPlacementAccounting {
    pub live_placements: u64,
    pub live_bytes: u64,
    pub quarantined_placements: u64,
    pub quarantined_bytes: u64,
    pub reclaimed_placements: u64,
    pub reclaimed_bytes: u64,
    pub failed_transition_returns: u64,
}

/// Caller-owned single-threaded ledger tracking all `OsCodePlacement` pages
/// allocated through it without global atomics or locks.
#[derive(Debug, Clone, Default)]
pub struct StagedPlacementLedger {
    accounting: Rc<RefCell<StagedPlacementAccounting>>,
}

impl StagedPlacementLedger {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn snapshot(&self) -> StagedPlacementAccounting {
        *self.accounting.borrow()
    }

    fn record_allocation(&self, capacity_bytes: u64) {
        let mut accounting = self.accounting.borrow_mut();
        accounting.live_placements = accounting.live_placements.saturating_add(1);
        accounting.live_bytes = accounting.live_bytes.saturating_add(capacity_bytes);
    }

    fn record_reclamation(&self, capacity_bytes: u64) {
        let mut accounting = self.accounting.borrow_mut();
        accounting.live_placements = accounting.live_placements.saturating_sub(1);
        accounting.live_bytes = accounting.live_bytes.saturating_sub(capacity_bytes);
        accounting.reclaimed_placements = accounting.reclaimed_placements.saturating_add(1);
        accounting.reclaimed_bytes = accounting.reclaimed_bytes.saturating_add(capacity_bytes);
    }

    fn record_quarantine(&self, capacity_bytes: u64) {
        let mut accounting = self.accounting.borrow_mut();
        accounting.live_placements = accounting.live_placements.saturating_sub(1);
        accounting.live_bytes = accounting.live_bytes.saturating_sub(capacity_bytes);
        accounting.quarantined_placements = accounting.quarantined_placements.saturating_add(1);
        accounting.quarantined_bytes = accounting.quarantined_bytes.saturating_add(capacity_bytes);
    }

    fn record_failed_transition(&self) {
        let mut accounting = self.accounting.borrow_mut();
        accounting.failed_transition_returns =
            accounting.failed_transition_returns.saturating_add(1);
    }
}

/// Linear RAII pin proving an active entry borrow against an installed
/// `OsCodePlacement`. While any `EntryPinGuard` is alive, retirement fails
/// closed and quarantines the placement.
#[derive(Debug)]
pub struct EntryPinGuard {
    active_entry_pins: Rc<Cell<u64>>,
}

impl Drop for EntryPinGuard {
    fn drop(&mut self) {
        let current = self.active_entry_pins.get();
        debug_assert!(current > 0);
        self.active_entry_pins.set(current.saturating_sub(1));
    }
}

/// Return the host OS W^X enforcement mode.
pub const fn host_write_xor_execute_mode() -> OsWriteXorExecuteMode {
    platform::HOST_WX_MODE
}

/// Linear, non-`Clone` OS-backed W^X executable code placement.
///
/// Dropping a non-quarantined placement unmaps its OS pages and records
/// reclamation in its `StagedPlacementLedger`. A quarantined placement stays
/// mapped `PROT_NONE`/`PAGE_NOACCESS` without reusing its virtual address range.
pub struct OsCodePlacement {
    base: NonNull<u8>,
    capacity_bytes: usize,
    materialized_len: usize,
    phase: OsCodePlacementPhase,
    wx_mode: OsWriteXorExecuteMode,
    validated_digest: Option<[u8; 32]>,
    active_entry_pins: Rc<Cell<u64>>,
    ledger: StagedPlacementLedger,
}

impl fmt::Debug for OsCodePlacement {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("OsCodePlacement")
            .field("capacity_bytes", &self.capacity_bytes)
            .field("materialized_len", &self.materialized_len)
            .field("phase", &self.phase)
            .field("wx_mode", &self.wx_mode)
            .field("active_entry_pins", &self.active_entry_pins.get())
            .finish()
    }
}

impl OsCodePlacement {
    /// Allocate a fresh page-aligned writable (non-executable) OS mapping.
    pub fn allocate_writable(
        capacity_bytes: usize,
        ledger: StagedPlacementLedger,
    ) -> Result<Self, OsCodePlacementError> {
        if capacity_bytes == 0 {
            return Err(OsCodePlacementError::ZeroCapacity);
        }
        let wx_mode = platform::HOST_WX_MODE;
        match wx_mode {
            OsWriteXorExecuteMode::HardwareEnforced | OsWriteXorExecuteMode::ConventionOnly => {}
            OsWriteXorExecuteMode::Unsupported => {
                return Err(OsCodePlacementError::UnsupportedWriteXorExecute);
            }
        }
        let page_size = platform::os_page_size()?;
        let aligned_capacity = align_up_to_page(capacity_bytes, page_size)?;
        let base = platform::os_allocate_writable(aligned_capacity)?;
        ledger.record_allocation(aligned_capacity as u64);
        Ok(Self {
            base,
            capacity_bytes: aligned_capacity,
            materialized_len: 0,
            phase: OsCodePlacementPhase::Writable,
            wx_mode,
            validated_digest: None,
            active_entry_pins: Rc::new(Cell::new(0)),
            ledger,
        })
    }

    pub const fn phase(&self) -> OsCodePlacementPhase {
        self.phase
    }

    pub const fn capacity_bytes(&self) -> usize {
        self.capacity_bytes
    }

    pub const fn materialized_len(&self) -> usize {
        self.materialized_len
    }

    pub const fn wx_mode(&self) -> OsWriteXorExecuteMode {
        self.wx_mode
    }

    pub const fn validated_digest(&self) -> Option<[u8; 32]> {
        self.validated_digest
    }

    pub fn active_entry_pins(&self) -> u64 {
        self.active_entry_pins.get()
    }

    pub fn ledger(&self) -> &StagedPlacementLedger {
        &self.ledger
    }

    /// Copy code bytes into a `Writable` placement without granting execute
    /// permission. Failed transitions return `self` untouched and increment
    /// `failed_transition_returns`.
    pub fn materialize(mut self, bytes: &[u8]) -> Result<Self, (Self, OsCodePlacementError)> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::PlacementQuarantined));
        }
        if self.phase != OsCodePlacementPhase::Writable {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::InvalidPhase));
        }
        if bytes.is_empty() {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::EmptyBytes));
        }
        if bytes.len() > self.capacity_bytes {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::FootprintExceedsCapacity));
        }
        // SAFETY: `self.base` is an exclusively owned OS mapping of at least
        // `self.capacity_bytes >= bytes.len()` bytes in the `Writable` phase.
        unsafe {
            platform::os_write_materialized(self.base, bytes);
        }
        self.materialized_len = bytes.len();
        self.validated_digest = None;
        self.phase = OsCodePlacementPhase::Materialized;
        Ok(self)
    }

    /// Freeze materialized bytes into immutable read-only, non-executable memory.
    pub fn freeze(mut self) -> Result<Self, (Self, OsCodePlacementError)> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::PlacementQuarantined));
        }
        if self.phase != OsCodePlacementPhase::Materialized {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::InvalidPhase));
        }
        if let Err(error) = unsafe { platform::os_freeze(self.base, self.capacity_bytes) } {
            self.ledger.record_failed_transition();
            return Err((self, error));
        }
        self.phase = OsCodePlacementPhase::Frozen;
        Ok(self)
    }

    /// Hash the actual mapped frozen OS bytes with BLAKE3 and verify exact
    /// equality against `expected_digest` before execute permission may be
    /// granted.
    pub fn validate_frozen_bytes(
        mut self,
        expected_digest: [u8; 32],
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::PlacementQuarantined));
        }
        if self.phase != OsCodePlacementPhase::Frozen {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::InvalidPhase));
        }
        // SAFETY: `self.base` is mapped readable in the `Frozen` phase with
        // `self.materialized_len <= self.capacity_bytes` initialized bytes.
        let frozen_slice = unsafe {
            std::slice::from_raw_parts(self.base.as_ptr().cast_const(), self.materialized_len)
        };
        let actual_digest = *::wire::crypto::blake3::hash(frozen_slice).as_bytes();
        if actual_digest != expected_digest {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::FinalBytesDigestMismatch));
        }
        self.validated_digest = Some(actual_digest);
        self.phase = OsCodePlacementPhase::Validated;
        Ok(self)
    }

    /// Transition a `Validated` placement to readable, executable memory and
    /// complete host instruction-cache visibility invalidation.
    pub fn install(mut self) -> Result<Self, (Self, OsCodePlacementError)> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::PlacementQuarantined));
        }
        if self.phase != OsCodePlacementPhase::Validated {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::InvalidPhase));
        }
        if let Err(error) = unsafe {
            platform::os_install_executable(self.base, self.capacity_bytes, self.materialized_len)
        } {
            self.ledger.record_failed_transition();
            return Err((self, error));
        }
        self.phase = OsCodePlacementPhase::Installed;
        Ok(self)
    }

    /// Retire installed code back to zeroed `Writable` custody.
    ///
    /// If any entry pin remains active or any retirement fact is unproven, the
    /// mapping is immediately revoked to `PROT_NONE`/`PAGE_NOACCESS`, moved to
    /// `Quarantined` in the ledger, and returned inside the error carrier so
    /// its virtual address range is never reused.
    pub fn retire(
        mut self,
        quiescent: bool,
        execute_removed: bool,
        write_restored: bool,
        provider_completed: bool,
    ) -> Result<Self, (Self, OsCodePlacementError)> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::PlacementQuarantined));
        }
        if self.phase != OsCodePlacementPhase::Installed {
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::InvalidPhase));
        }
        let drain_complete = self.active_entry_pins.get() == 0
            && quiescent
            && execute_removed
            && write_restored
            && provider_completed;
        if !drain_complete {
            let _ = unsafe { platform::os_quarantine(self.base, self.capacity_bytes) };
            self.phase = OsCodePlacementPhase::Quarantined;
            self.validated_digest = None;
            self.ledger.record_quarantine(self.capacity_bytes as u64);
            self.ledger.record_failed_transition();
            return Err((self, OsCodePlacementError::IncompleteDrainQuarantined));
        }
        if let Err(error) = unsafe {
            platform::os_retire_to_writable(self.base, self.capacity_bytes, self.materialized_len)
        } {
            self.ledger.record_failed_transition();
            return Err((self, error));
        }
        self.materialized_len = 0;
        self.validated_digest = None;
        self.phase = OsCodePlacementPhase::Writable;
        Ok(self)
    }

    /// Explicitly release a non-quarantined placement and unmap its OS pages.
    pub fn reclaim(self) {
        drop(self);
    }

    /// Pin an active entry against this `Installed` placement.
    pub fn pin_entry(&mut self) -> Result<EntryPinGuard, OsCodePlacementError> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            return Err(OsCodePlacementError::PlacementQuarantined);
        }
        if self.phase != OsCodePlacementPhase::Installed {
            return Err(OsCodePlacementError::InvalidPhase);
        }
        let current = self.active_entry_pins.get();
        let next = current
            .checked_add(1)
            .ok_or(OsCodePlacementError::Overflow)?;
        self.active_entry_pins.set(next);
        Ok(EntryPinGuard {
            active_entry_pins: Rc::clone(&self.active_entry_pins),
        })
    }

    /// Return the live executable entry address for `entry_offset` when this
    /// placement is `Installed` and `entry_offset` is in-bounds and aligned.
    pub fn installed_entry_address(
        &self,
        entry_offset: usize,
    ) -> Result<usize, OsCodePlacementError> {
        let entry_pointer = self.checked_entry_pointer(entry_offset)?;
        Ok(entry_pointer as usize)
    }

    fn checked_entry_pointer(
        &self,
        entry_offset: usize,
    ) -> Result<*const u8, OsCodePlacementError> {
        if self.phase == OsCodePlacementPhase::Quarantined {
            return Err(OsCodePlacementError::PlacementQuarantined);
        }
        if self.phase != OsCodePlacementPhase::Installed {
            return Err(OsCodePlacementError::InvalidPhase);
        }
        if entry_offset >= self.materialized_len {
            return Err(OsCodePlacementError::EntryOutOfBounds);
        }
        if cfg!(target_arch = "aarch64") && !entry_offset.is_multiple_of(4) {
            return Err(OsCodePlacementError::EntryMisaligned);
        }
        // SAFETY: `entry_offset < self.materialized_len <= self.capacity_bytes`,
        // so the pointer stays strictly within the allocated OS mapping.
        Ok(unsafe { self.base.as_ptr().cast_const().add(entry_offset) })
    }

    /// Invoke a 0-argument `extern "C" fn() -> u64` entry inside this installed
    /// placement while holding an RAII entry pin.
    pub fn invoke_u64_0(&mut self, entry_offset: usize) -> Result<u64, OsCodePlacementError> {
        self.invoke_ptr_args(entry_offset, &[])
    }

    /// Invoke a 1-argument `extern "C" fn(u64) -> u64` entry inside this
    /// installed placement while holding an RAII entry pin.
    pub fn invoke_u64_1(
        &mut self,
        entry_offset: usize,
        argument_0: u64,
    ) -> Result<u64, OsCodePlacementError> {
        self.invoke_ptr_args(entry_offset, &[argument_0])
    }

    /// Invoke a 2-argument `extern "C" fn(u64, u64) -> u64` entry inside this
    /// installed placement while holding an RAII entry pin.
    pub fn invoke_u64_2(
        &mut self,
        entry_offset: usize,
        argument_0: u64,
        argument_1: u64,
    ) -> Result<u64, OsCodePlacementError> {
        self.invoke_ptr_args(entry_offset, &[argument_0, argument_1])
    }

    /// Invoke a 3-argument `extern "C" fn(u64, u64, u64) -> u64` entry inside
    /// this installed placement while holding an RAII entry pin.
    pub fn invoke_u64_3(
        &mut self,
        entry_offset: usize,
        argument_0: u64,
        argument_1: u64,
        argument_2: u64,
    ) -> Result<u64, OsCodePlacementError> {
        self.invoke_ptr_args(entry_offset, &[argument_0, argument_1, argument_2])
    }

    /// Invoke a 4-argument `extern "C" fn(u64, u64, u64, u64) -> u64` entry
    /// inside this installed placement while holding an RAII entry pin.
    pub fn invoke_u64_4(
        &mut self,
        entry_offset: usize,
        argument_0: u64,
        argument_1: u64,
        argument_2: u64,
        argument_3: u64,
    ) -> Result<u64, OsCodePlacementError> {
        self.invoke_ptr_args(
            entry_offset,
            &[argument_0, argument_1, argument_2, argument_3],
        )
    }

    /// Invoke an admitted `extern "C"` entry taking 0..=6 integer/pointer
    /// arguments and returning `u64`, pinning the placement across the call.
    pub fn invoke_ptr_args(
        &mut self,
        entry_offset: usize,
        arguments: &[u64],
    ) -> Result<u64, OsCodePlacementError> {
        if arguments.len() > 6 {
            return Err(OsCodePlacementError::UnsupportedArgumentCount(
                arguments.len(),
            ));
        }
        let entry_pointer = self.checked_entry_pointer(entry_offset)?;
        let _entry_pin = self.pin_entry()?;
        // SAFETY: The placement is `Installed` (read-execute, I-cache
        // invalidated), `entry_pointer` was bounds- and alignment-checked above,
        // and `_entry_pin` keeps the placement pinned across the call.
        let result = unsafe {
            match arguments {
                [] => {
                    let function: unsafe extern "C" fn() -> u64 =
                        std::mem::transmute(entry_pointer);
                    function()
                }
                [argument_0] => {
                    let function: unsafe extern "C" fn(u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(*argument_0)
                }
                [argument_0, argument_1] => {
                    let function: unsafe extern "C" fn(u64, u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(*argument_0, *argument_1)
                }
                [argument_0, argument_1, argument_2] => {
                    let function: unsafe extern "C" fn(u64, u64, u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(*argument_0, *argument_1, *argument_2)
                }
                [argument_0, argument_1, argument_2, argument_3] => {
                    let function: unsafe extern "C" fn(u64, u64, u64, u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(*argument_0, *argument_1, *argument_2, *argument_3)
                }
                [argument_0, argument_1, argument_2, argument_3, argument_4] => {
                    let function: unsafe extern "C" fn(u64, u64, u64, u64, u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(
                        *argument_0,
                        *argument_1,
                        *argument_2,
                        *argument_3,
                        *argument_4,
                    )
                }
                [
                    argument_0,
                    argument_1,
                    argument_2,
                    argument_3,
                    argument_4,
                    argument_5,
                ] => {
                    let function: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64) -> u64 =
                        std::mem::transmute(entry_pointer);
                    function(
                        *argument_0,
                        *argument_1,
                        *argument_2,
                        *argument_3,
                        *argument_4,
                        *argument_5,
                    )
                }
                _ => unreachable!("argument length checked <= 6 above"),
            }
        };
        Ok(result)
    }
}

impl Drop for OsCodePlacement {
    fn drop(&mut self) {
        match self.phase {
            OsCodePlacementPhase::Quarantined => {
                // Intentionally retain the `PROT_NONE`/`PAGE_NOACCESS` mapping
                // so quarantined virtual addresses are never reused while stale
                // references may still exist.
            }
            OsCodePlacementPhase::Writable
            | OsCodePlacementPhase::Materialized
            | OsCodePlacementPhase::Frozen
            | OsCodePlacementPhase::Validated
            | OsCodePlacementPhase::Installed => {
                // SAFETY: `self.base` is an owned mapping of `self.capacity_bytes`
                // bytes not in the `Quarantined` state.
                unsafe {
                    platform::os_unmap(self.base, self.capacity_bytes);
                }
                self.ledger.record_reclamation(self.capacity_bytes as u64);
            }
        }
    }
}

fn align_up_to_page(
    requested_bytes: usize,
    page_size: usize,
) -> Result<usize, OsCodePlacementError> {
    if page_size == 0 || !page_size.is_power_of_two() {
        return Err(OsCodePlacementError::Overflow);
    }
    let mask = page_size - 1;
    requested_bytes
        .checked_add(mask)
        .map(|rounded| rounded & !mask)
        .ok_or(OsCodePlacementError::Overflow)
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod platform {
    use super::{OsCodePlacementError, OsWriteXorExecuteMode};
    use std::{ffi::c_void, ptr::NonNull};

    pub(super) const HOST_WX_MODE: OsWriteXorExecuteMode = OsWriteXorExecuteMode::HardwareEnforced;

    unsafe extern "C" {
        fn pthread_jit_write_protect_np(enabled: libc::c_int);
        fn sys_icache_invalidate(start: *mut c_void, len: usize);
    }

    pub(super) fn os_page_size() -> Result<usize, OsCodePlacementError> {
        let raw_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if raw_size <= 0 {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        usize::try_from(raw_size).map_err(|_| OsCodePlacementError::Overflow)
    }

    pub(super) fn os_allocate_writable(
        aligned_capacity: usize,
    ) -> Result<NonNull<u8>, OsCodePlacementError> {
        let mapped = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_JIT,
                -1,
                0,
            )
        };
        if mapped == libc::MAP_FAILED || mapped.is_null() {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        // Immediately enforce APRR write-protect so pages are never left
        // simultaneously writable and executable on Apple Silicon.
        unsafe {
            pthread_jit_write_protect_np(1);
        }
        NonNull::new(mapped.cast()).ok_or(OsCodePlacementError::OsAllocationFailed(0))
    }

    pub(super) unsafe fn os_write_materialized(base: NonNull<u8>, bytes: &[u8]) {
        unsafe {
            pthread_jit_write_protect_np(0);
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base.as_ptr(), bytes.len());
            pthread_jit_write_protect_np(1);
        }
    }

    pub(super) unsafe fn os_freeze(
        _base: NonNull<u8>,
        _aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        unsafe {
            pthread_jit_write_protect_np(1);
        }
        Ok(())
    }

    pub(super) unsafe fn os_install_executable(
        base: NonNull<u8>,
        _aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        unsafe {
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(base.as_ptr().cast(), materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_retire_to_writable(
        base: NonNull<u8>,
        _aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        unsafe {
            pthread_jit_write_protect_np(0);
            std::ptr::write_bytes(base.as_ptr(), 0, materialized_len);
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(base.as_ptr().cast(), materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_quarantine(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status =
            unsafe { libc::mprotect(base.as_ptr().cast(), aligned_capacity, libc::PROT_NONE) };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_unmap(base: NonNull<u8>, aligned_capacity: usize) {
        let _ = unsafe { libc::munmap(base.as_ptr().cast(), aligned_capacity) };
    }

    fn last_errno() -> i32 {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
}

#[cfg(all(target_os = "macos", target_arch = "x86_64"))]
mod platform {
    use super::{OsCodePlacementError, OsWriteXorExecuteMode};
    use std::{ffi::c_void, ptr::NonNull};

    pub(super) const HOST_WX_MODE: OsWriteXorExecuteMode = OsWriteXorExecuteMode::HardwareEnforced;

    unsafe extern "C" {
        fn sys_icache_invalidate(start: *mut c_void, len: usize);
    }

    pub(super) fn os_page_size() -> Result<usize, OsCodePlacementError> {
        let raw_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if raw_size <= 0 {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        usize::try_from(raw_size).map_err(|_| OsCodePlacementError::Overflow)
    }

    pub(super) fn os_allocate_writable(
        aligned_capacity: usize,
    ) -> Result<NonNull<u8>, OsCodePlacementError> {
        let mapped = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            )
        };
        if mapped == libc::MAP_FAILED || mapped.is_null() {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        NonNull::new(mapped.cast()).ok_or(OsCodePlacementError::OsAllocationFailed(0))
    }

    pub(super) unsafe fn os_write_materialized(base: NonNull<u8>, bytes: &[u8]) {
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base.as_ptr(), bytes.len());
        }
    }

    pub(super) unsafe fn os_freeze(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status =
            unsafe { libc::mprotect(base.as_ptr().cast(), aligned_capacity, libc::PROT_READ) };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_install_executable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status = unsafe {
            libc::mprotect(
                base.as_ptr().cast(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_EXEC,
            )
        };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        unsafe {
            sys_icache_invalidate(base.as_ptr().cast(), materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_retire_to_writable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status = unsafe {
            libc::mprotect(
                base.as_ptr().cast(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        unsafe {
            std::ptr::write_bytes(base.as_ptr(), 0, materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_quarantine(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status =
            unsafe { libc::mprotect(base.as_ptr().cast(), aligned_capacity, libc::PROT_NONE) };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_unmap(base: NonNull<u8>, aligned_capacity: usize) {
        let _ = unsafe { libc::munmap(base.as_ptr().cast(), aligned_capacity) };
    }

    fn last_errno() -> i32 {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod platform {
    use super::{OsCodePlacementError, OsWriteXorExecuteMode};
    use std::ptr::NonNull;

    pub(super) const HOST_WX_MODE: OsWriteXorExecuteMode = OsWriteXorExecuteMode::HardwareEnforced;

    pub(super) fn os_page_size() -> Result<usize, OsCodePlacementError> {
        let raw_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if raw_size <= 0 {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        usize::try_from(raw_size).map_err(|_| OsCodePlacementError::Overflow)
    }

    pub(super) fn os_allocate_writable(
        aligned_capacity: usize,
    ) -> Result<NonNull<u8>, OsCodePlacementError> {
        let mapped = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if mapped == libc::MAP_FAILED || mapped.is_null() {
            return Err(OsCodePlacementError::OsAllocationFailed(last_errno()));
        }
        NonNull::new(mapped.cast()).ok_or(OsCodePlacementError::OsAllocationFailed(0))
    }

    pub(super) unsafe fn os_write_materialized(base: NonNull<u8>, bytes: &[u8]) {
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base.as_ptr(), bytes.len());
        }
    }

    pub(super) unsafe fn os_freeze(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status =
            unsafe { libc::mprotect(base.as_ptr().cast(), aligned_capacity, libc::PROT_READ) };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_install_executable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status = unsafe {
            libc::mprotect(
                base.as_ptr().cast(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_EXEC,
            )
        };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            sync_aarch64_instruction_cache(base.as_ptr() as usize, materialized_len);
        }
        #[cfg(not(target_arch = "aarch64"))]
        let _ = materialized_len;
        Ok(())
    }

    #[cfg(target_arch = "aarch64")]
    unsafe fn sync_aarch64_instruction_cache(start_address: usize, byte_count: usize) {
        if byte_count == 0 {
            return;
        }
        let cache_type_register: u64;
        unsafe {
            std::arch::asm!(
                "mrs {ctr}, ctr_el0",
                ctr = out(reg) cache_type_register,
                options(nomem, nostack, preserves_flags)
            );
        }
        let dcache_line_bytes = 4usize << ((cache_type_register >> 16) & 0xf);
        let icache_line_bytes = 4usize << (cache_type_register & 0xf);
        let end_address = start_address.saturating_add(byte_count);

        let mut data_address = start_address & !(dcache_line_bytes - 1);
        while data_address < end_address {
            unsafe {
                std::arch::asm!(
                    "dc cvau, {address}",
                    address = in(reg) data_address,
                    options(nostack, preserves_flags)
                );
            }
            data_address = data_address.saturating_add(dcache_line_bytes);
        }
        unsafe {
            std::arch::asm!("dsb ish", options(nostack, preserves_flags));
        }

        let mut instruction_address = start_address & !(icache_line_bytes - 1);
        while instruction_address < end_address {
            unsafe {
                std::arch::asm!(
                    "ic ivau, {address}",
                    address = in(reg) instruction_address,
                    options(nostack, preserves_flags)
                );
            }
            instruction_address = instruction_address.saturating_add(icache_line_bytes);
        }
        unsafe {
            std::arch::asm!("dsb ish", "isb", options(nostack, preserves_flags));
        }
    }

    pub(super) unsafe fn os_retire_to_writable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status = unsafe {
            libc::mprotect(
                base.as_ptr().cast(),
                aligned_capacity,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        unsafe {
            std::ptr::write_bytes(base.as_ptr(), 0, materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_quarantine(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let status =
            unsafe { libc::mprotect(base.as_ptr().cast(), aligned_capacity, libc::PROT_NONE) };
        if status != 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_errno()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_unmap(base: NonNull<u8>, aligned_capacity: usize) {
        let _ = unsafe { libc::munmap(base.as_ptr().cast(), aligned_capacity) };
    }

    fn last_errno() -> i32 {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
}

#[cfg(all(
    target_os = "windows",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod platform {
    use super::{OsCodePlacementError, OsWriteXorExecuteMode};
    use std::ptr::NonNull;
    use windows_sys::Win32::System::{
        Diagnostics::Debug::FlushInstructionCache,
        Memory::{
            MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_EXECUTE_READ, PAGE_NOACCESS, PAGE_READONLY,
            PAGE_READWRITE, VirtualAlloc, VirtualFree, VirtualProtect,
        },
        Threading::GetCurrentProcess,
    };

    pub(super) const HOST_WX_MODE: OsWriteXorExecuteMode = OsWriteXorExecuteMode::HardwareEnforced;
    const WINDOWS_PAGE_SIZE: usize = 4096;

    pub(super) fn os_page_size() -> Result<usize, OsCodePlacementError> {
        Ok(WINDOWS_PAGE_SIZE)
    }

    pub(super) fn os_allocate_writable(
        aligned_capacity: usize,
    ) -> Result<NonNull<u8>, OsCodePlacementError> {
        let mapped = unsafe {
            VirtualAlloc(
                std::ptr::null(),
                aligned_capacity,
                MEM_COMMIT | MEM_RESERVE,
                PAGE_READWRITE,
            )
        };
        NonNull::new(mapped.cast())
            .ok_or_else(|| OsCodePlacementError::OsAllocationFailed(last_error()))
    }

    pub(super) unsafe fn os_write_materialized(base: NonNull<u8>, bytes: &[u8]) {
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base.as_ptr(), bytes.len());
        }
    }

    pub(super) unsafe fn os_freeze(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let mut previous_protection = 0u32;
        let ok = unsafe {
            VirtualProtect(
                base.as_ptr().cast(),
                aligned_capacity,
                PAGE_READONLY,
                &mut previous_protection,
            )
        };
        if ok == 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_error()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_install_executable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let mut previous_protection = 0u32;
        let ok = unsafe {
            VirtualProtect(
                base.as_ptr().cast(),
                aligned_capacity,
                PAGE_EXECUTE_READ,
                &mut previous_protection,
            )
        };
        if ok == 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_error()));
        }
        let flushed = unsafe {
            FlushInstructionCache(GetCurrentProcess(), base.as_ptr().cast(), materialized_len)
        };
        if flushed == 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_error()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_retire_to_writable(
        base: NonNull<u8>,
        aligned_capacity: usize,
        materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        let mut previous_protection = 0u32;
        let ok = unsafe {
            VirtualProtect(
                base.as_ptr().cast(),
                aligned_capacity,
                PAGE_READWRITE,
                &mut previous_protection,
            )
        };
        if ok == 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_error()));
        }
        unsafe {
            std::ptr::write_bytes(base.as_ptr(), 0, materialized_len);
        }
        Ok(())
    }

    pub(super) unsafe fn os_quarantine(
        base: NonNull<u8>,
        aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        let mut previous_protection = 0u32;
        let ok = unsafe {
            VirtualProtect(
                base.as_ptr().cast(),
                aligned_capacity,
                PAGE_NOACCESS,
                &mut previous_protection,
            )
        };
        if ok == 0 {
            return Err(OsCodePlacementError::OsProtectionFailed(last_error()));
        }
        Ok(())
    }

    pub(super) unsafe fn os_unmap(base: NonNull<u8>, _aligned_capacity: usize) {
        let _ = unsafe { VirtualFree(base.as_ptr().cast(), 0, MEM_RELEASE) };
    }

    fn last_error() -> i32 {
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
}

#[cfg(not(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "macos", target_arch = "x86_64"),
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
        target_os = "windows",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
)))]
mod platform {
    use super::{OsCodePlacementError, OsWriteXorExecuteMode};
    use std::ptr::NonNull;

    pub(super) const HOST_WX_MODE: OsWriteXorExecuteMode = OsWriteXorExecuteMode::Unsupported;

    pub(super) fn os_page_size() -> Result<usize, OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) fn os_allocate_writable(
        _aligned_capacity: usize,
    ) -> Result<NonNull<u8>, OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) unsafe fn os_write_materialized(_base: NonNull<u8>, _bytes: &[u8]) {}

    pub(super) unsafe fn os_freeze(
        _base: NonNull<u8>,
        _aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) unsafe fn os_install_executable(
        _base: NonNull<u8>,
        _aligned_capacity: usize,
        _materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) unsafe fn os_retire_to_writable(
        _base: NonNull<u8>,
        _aligned_capacity: usize,
        _materialized_len: usize,
    ) -> Result<(), OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) unsafe fn os_quarantine(
        _base: NonNull<u8>,
        _aligned_capacity: usize,
    ) -> Result<(), OsCodePlacementError> {
        Err(OsCodePlacementError::UnsupportedWriteXorExecute)
    }

    pub(super) unsafe fn os_unmap(_base: NonNull<u8>, _aligned_capacity: usize) {}
}

#[cfg(test)]
mod tests {
    use super::*;

    fn host_add_two_u64_machine_code() -> Vec<u8> {
        #[cfg(target_arch = "aarch64")]
        {
            // add x0, x0, x1; ret
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&0x8b01_0000_u32.to_le_bytes());
            bytes.extend_from_slice(&0xd65f_03c0_u32.to_le_bytes());
            bytes
        }
        #[cfg(all(target_arch = "x86_64", not(windows)))]
        {
            // lea rax, [rdi + rsi]; ret
            vec![0x48, 0x8d, 0x04, 0x37, 0xc3]
        }
        #[cfg(all(target_arch = "x86_64", windows))]
        {
            // lea rax, [rcx + rdx]; ret
            vec![0x48, 0x8d, 0x04, 0x11, 0xc3]
        }
    }

    #[test]
    fn os_code_placement_full_lifecycle_executes_retires_and_reclaims() {
        let ledger = StagedPlacementLedger::new();
        let machine_code = host_add_two_u64_machine_code();
        let expected_digest = *::wire::crypto::blake3::hash(&machine_code).as_bytes();

        let placement = OsCodePlacement::allocate_writable(machine_code.len(), ledger.clone())
            .expect("allocate writable placement");
        let allocated_capacity = placement.capacity_bytes() as u64;
        assert_eq!(placement.phase(), OsCodePlacementPhase::Writable);
        assert_eq!(placement.wx_mode(), OsWriteXorExecuteMode::HardwareEnforced);
        assert_eq!(ledger.snapshot().live_placements, 1);
        assert_eq!(ledger.snapshot().live_bytes, allocated_capacity);

        let mut installed = placement
            .materialize(&machine_code)
            .expect("materialize")
            .freeze()
            .expect("freeze")
            .validate_frozen_bytes(expected_digest)
            .expect("validate frozen mapped bytes")
            .install()
            .expect("install RX + icache sync");
        assert_eq!(installed.phase(), OsCodePlacementPhase::Installed);
        assert_eq!(installed.active_entry_pins(), 0);
        assert!(installed.installed_entry_address(0).is_ok());

        let sum = installed
            .invoke_u64_2(0, 19, 23)
            .expect("invoke native add");
        assert_eq!(sum, 42);
        assert_eq!(installed.active_entry_pins(), 0);

        let retired = installed
            .retire(true, true, true, true)
            .expect("quiescent retirement restores writable placement");
        assert_eq!(retired.phase(), OsCodePlacementPhase::Writable);
        assert_eq!(retired.materialized_len(), 0);
        retired.reclaim();

        let snapshot = ledger.snapshot();
        assert_eq!(snapshot.live_placements, 0);
        assert_eq!(snapshot.live_bytes, 0);
        assert_eq!(snapshot.quarantined_placements, 0);
        assert_eq!(snapshot.reclaimed_placements, 1);
        assert_eq!(snapshot.reclaimed_bytes, allocated_capacity);
        assert_eq!(snapshot.failed_transition_returns, 0);
    }

    #[test]
    fn os_code_placement_rejects_digest_mismatch_and_leaks_zero_pages() {
        let ledger = StagedPlacementLedger::new();
        let machine_code = host_add_two_u64_machine_code();
        let mut wrong_digest = *::wire::crypto::blake3::hash(&machine_code).as_bytes();
        wrong_digest[0] ^= 0xff;

        let frozen = OsCodePlacement::allocate_writable(machine_code.len(), ledger.clone())
            .expect("allocate")
            .materialize(&machine_code)
            .expect("materialize")
            .freeze()
            .expect("freeze");
        let allocated_capacity = frozen.capacity_bytes() as u64;

        let (still_frozen, error) = frozen
            .validate_frozen_bytes(wrong_digest)
            .expect_err("wrong digest must reject");
        assert_eq!(error, OsCodePlacementError::FinalBytesDigestMismatch);
        assert_eq!(still_frozen.phase(), OsCodePlacementPhase::Frozen);
        assert_eq!(ledger.snapshot().failed_transition_returns, 1);

        drop(still_frozen);
        let snapshot = ledger.snapshot();
        assert_eq!(snapshot.live_placements, 0);
        assert_eq!(snapshot.live_bytes, 0);
        assert_eq!(snapshot.reclaimed_placements, 1);
        assert_eq!(snapshot.reclaimed_bytes, allocated_capacity);
    }

    #[test]
    fn os_code_placement_quarantines_on_active_entry_pin_or_incomplete_drain() {
        let ledger = StagedPlacementLedger::new();
        let machine_code = host_add_two_u64_machine_code();
        let expected_digest = *::wire::crypto::blake3::hash(&machine_code).as_bytes();

        let mut installed = OsCodePlacement::allocate_writable(machine_code.len(), ledger.clone())
            .expect("allocate")
            .materialize(&machine_code)
            .expect("materialize")
            .freeze()
            .expect("freeze")
            .validate_frozen_bytes(expected_digest)
            .expect("validate")
            .install()
            .expect("install");
        let allocated_capacity = installed.capacity_bytes() as u64;

        let active_pin = installed.pin_entry().expect("pin entry");
        assert_eq!(installed.active_entry_pins(), 1);

        let (mut quarantined, error) = installed
            .retire(true, true, true, true)
            .expect_err("active entry pin must quarantine on retire");
        assert_eq!(error, OsCodePlacementError::IncompleteDrainQuarantined);
        assert_eq!(quarantined.phase(), OsCodePlacementPhase::Quarantined);
        assert_eq!(
            quarantined.invoke_u64_2(0, 1, 2),
            Err(OsCodePlacementError::PlacementQuarantined)
        );
        drop(active_pin);
        drop(quarantined);

        let snapshot = ledger.snapshot();
        assert_eq!(snapshot.live_placements, 0);
        assert_eq!(snapshot.live_bytes, 0);
        assert_eq!(snapshot.quarantined_placements, 1);
        assert_eq!(snapshot.quarantined_bytes, allocated_capacity);
        assert_eq!(snapshot.reclaimed_placements, 0);
        assert_eq!(snapshot.failed_transition_returns, 1);
    }
}

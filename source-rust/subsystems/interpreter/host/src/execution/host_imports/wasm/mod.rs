// We host the WebAssembly compiler intrinsics (`WasmMemory::grow_pages`,
// `WasmThreads::*`) and WASI Preview 1 / Preview 2 (`WasmImportAdapter`) for
// Psi execution. All Wasm adapters in an instance share one `WasmHostState`
// behind `Rc<RefCell<...>>` so file descriptors, directory streams, pollables,
// clocks, stdio streams, and the Component Model CABI bump heap stay coherent
// across calls. Guest memory reads/writes check the interpreter's guest linear
// memory first, then our CABI return heap (`0x4000_0000..=0x7FFF_FFFF`), then
// `AllocationValues` backing storage. File descriptors 0/1/2 are reserved for
// stdin/stdout/stderr; `fds` starts at fd 3 (the preopened root directory when
// a filesystem root is configured).

// We intentionally keep raw host filesystem access out of contained execution:
// `serves_contained_execution` requires `host_directory.is_none()` alongside
// charged allocations, bounded output limits, and contained clocks. Every
// relative path passes through `normalize_rel_path`, which rejects `..`
// escapes, absolute paths, and `:` drive/stream prefixes before touching any
// backend.

mod admission;
mod fs;
mod intrinsics;
mod wasi_p1;
mod wasi_p2;

use std::cell::RefCell;
use std::fs::File;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use native_provider_runtime::LINUX_AT_FDCWD;
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use target::ForeignLocatorCandidate;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectRejection, TerminalGuestMemory, TerminalImportAdapter,
    TerminalImportSignature, TerminalScalarValue,
};
use terminal_psi::BoundaryMachineDeclaration;

use super::TerminalRuntimeError;
use super::clock::TerminalClockEnvironment;
use super::filesystem::FilesystemContext;
use super::io::buffered_output::BufferedStreams;
use super::storage::allocation::AllocationValues;

pub(in crate::execution::host_imports) use intrinsics::WasmIntrinsicImport;

// Dedicated 32-bit address window for Component Model (`wasi_p2`) return
// buffers allocated by the host; disjoint from low guest linear memory.
const CABI_HEAP_BASE: u32 = 0x4000_0000;
const CABI_HEAP_LIMIT: u32 = 0x7FFF_FFFF;

// Hard upper bounds on single-call host scratch buffers and open WASI resource
// tables so untrusted Wasm guests cannot exhaust host memory or descriptors.
pub(super) const MAXIMUM_WASI_TRANSFER_BYTES: usize = 16 << 20;
pub(super) const MAXIMUM_WASI_READLINK_BYTES: usize = 4096;
pub(super) const MAXIMUM_WASI_PATH_BYTES: usize = 65536;
pub(super) const MAXIMUM_WASI_IOVECS: u32 = 1024;
pub(super) const MAXIMUM_WASI_POLL_SUBSCRIPTIONS: u32 = 1024;
const MAXIMUM_WASI_OPEN_FDS: usize = 1024;
const MAXIMUM_WASI_DIR_STREAMS: usize = 1024;
const MAXIMUM_WASI_POLLABLES: usize = 1024;

pub(in crate::execution::host_imports) struct WasmHostState<'host> {
    pub(super) output: BufferedStreams,
    pub(super) input: Option<Arc<Mutex<crate::execution::TerminalStandardInput<'host>>>>,
    pub(super) clock: Option<Arc<Mutex<TerminalClockEnvironment>>>,
    pub(super) filesystem: FilesystemContext,
    pub(super) host_directory: Option<Arc<Path>>, // Uncontained host root; `None` in contained runs.
    pub(super) mapped_directories: Option<DirectoryMappings>,
    pub(super) guest_arguments: Vec<Arc<str>>,
    pub(super) allocations: Arc<Mutex<AllocationValues>>,
    cabi_cursor: u32, // Monotonic bump pointer within `CABI_HEAP_BASE..=CABI_HEAP_LIMIT`.
    cabi_allocs: Vec<(u32, Vec<u8>)>, // Sorted by base address; @Leak bump-allocated for the instance lifetime.
    fds: Vec<Option<OpenEntry>>, // Slot `i` corresponds to WASI fd `i + 3`; slot 0 is the preopen root.
    dir_streams: Vec<Option<DirStreamState>>, // 1-based WASI P2 directory-entry-stream handles.
    pollables: Vec<Option<u64>>, // 1-based WASI P2 pollable handles storing sleep duration in ns.
    next_error: u32,             // Monotonic WASI P2 `io/error` resource handle counter.
}

enum OpenEntry {
    PreopenRoot,
    PrivateFd(i32),
    HostDir {
        rel_path: Arc<Path>,
    },
    HostFile {
        file: File,
        readable: bool,
        writable: bool,
        append: bool,
        offset: u64,
    },
}

struct DirStreamState {
    entries: Vec<(Arc<str>, u8)>,
    cursor: usize,
}

impl<'host> WasmHostState<'host> {
    pub(in crate::execution::host_imports) fn new(
        output: BufferedStreams,
        input: Option<Arc<Mutex<crate::execution::TerminalStandardInput<'host>>>>,
        clock: Option<Arc<Mutex<TerminalClockEnvironment>>>,
        filesystem: &FilesystemContext,
        host_directory: Option<Arc<Path>>,
        mapped_directories: Option<DirectoryMappings>,
        guest_arguments: Vec<Arc<str>>,
        allocations: Arc<Mutex<AllocationValues>>,
    ) -> Self {
        let preopen = if filesystem.private().is_some()
            || host_directory.is_some()
            || mapped_directories.is_some()
        {
            Some(OpenEntry::PreopenRoot)
        } else {
            None
        };
        Self {
            output,
            input,
            clock,
            filesystem: filesystem.clone(),
            host_directory,
            mapped_directories,
            guest_arguments,
            allocations,
            cabi_cursor: CABI_HEAP_BASE,
            cabi_allocs: Vec::new(),
            fds: vec![preopen],
            dir_streams: Vec::new(),
            pollables: Vec::new(),
            next_error: 1,
        }
    }

    // Bump-allocate a host-populated CABI return buffer; zero-length allocations
    // still advance the cursor by 1 so every base address in `cabi_allocs` stays
    // strictly increasing for binary search in `cabi_alloc_index`.
    pub(super) fn cabi_alloc(
        &mut self,
        bytes: Vec<u8>,
        align: u32,
    ) -> Result<u32, TerminalEffectRejection> {
        let align = align.max(1);
        let remainder = self.cabi_cursor % align;
        let base = if remainder == 0 {
            self.cabi_cursor
        } else {
            self.cabi_cursor
                .checked_add(align - remainder)
                .ok_or_else(|| TerminalEffectRejection::new("wasm cabi heap overflow"))?
        };
        let len = u32::try_from(bytes.len())
            .map_err(|_| TerminalEffectRejection::new("wasm cabi allocation too large"))?;
        let next = base
            .checked_add(len.max(1))
            .filter(|&next_cursor| next_cursor <= CABI_HEAP_LIMIT)
            .ok_or_else(|| TerminalEffectRejection::new("wasm cabi heap exhausted"))?;
        self.cabi_cursor = next;
        self.cabi_allocs.push((base, bytes));
        Ok(base)
    }

    fn cabi_alloc_index(&self, addr: u32) -> Option<usize> {
        let &(first_base, _) = self.cabi_allocs.first()?;
        if addr < first_base {
            return None;
        }
        let last_index = self.cabi_allocs.len() - 1;
        if last_index == 0 {
            return Some(0);
        }
        if addr >= self.cabi_allocs[last_index].0 {
            return Some(last_index);
        }
        if last_index <= 1 {
            return Some(0);
        }
        Some(self.cabi_allocs[1..last_index].partition_point(|(base, _)| *base <= addr))
    }

    fn read_cabi_bytes(&self, address: u64, len: usize) -> Option<Vec<u8>> {
        let addr = u32::try_from(address).ok()?;
        let len_u32 = u32::try_from(len).ok()?;
        let end = addr.checked_add(len_u32)?;
        let (base, data) = &self.cabi_allocs[self.cabi_alloc_index(addr)?];
        let alloc_end = base.checked_add(u32::try_from(data.len()).ok()?)?;
        if end <= alloc_end {
            let byte_offset = (addr - *base) as usize;
            Some(data[byte_offset..byte_offset + len].to_vec())
        } else {
            None
        }
    }

    fn write_cabi_bytes(&mut self, address: u64, bytes: &[u8]) -> Option<bool> {
        let addr = u32::try_from(address).ok()?;
        let len_u32 = u32::try_from(bytes.len()).ok()?;
        let end = addr.checked_add(len_u32)?;
        let allocation_index = self.cabi_alloc_index(addr)?;
        let (base, data) = &mut self.cabi_allocs[allocation_index];
        let alloc_end = base.checked_add(u32::try_from(data.len()).ok()?)?;
        if end <= alloc_end {
            let byte_offset = (addr - *base) as usize;
            data[byte_offset..byte_offset + bytes.len()].copy_from_slice(bytes);
            Some(true)
        } else {
            None
        }
    }

    pub(super) fn read_guest(
        &self,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        address: u64,
        len: usize,
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        if let Some(bytes) = guest_memory.read_bytes(address, len)? {
            return Ok(bytes);
        }
        if let Some(bytes) = self.read_cabi_bytes(address, len) {
            return Ok(bytes);
        }
        if let Ok(allocs) = self.allocations.lock()
            && let Some(bytes) = allocs.read_backing_bytes(address, len)?
        {
            return Ok(bytes);
        }
        Err(TerminalEffectRejection::new(format!(
            "wasm import read outside live guest linear memory at {address:#x} (len {len})"
        )))
    }

    pub(super) fn write_guest(
        &mut self,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        address: u64,
        bytes: &[u8],
    ) -> Result<(), TerminalEffectRejection> {
        if guest_memory.write_bytes(address, bytes)? {
            return Ok(());
        }
        if self.write_cabi_bytes(address, bytes) == Some(true) {
            return Ok(());
        }
        if let Ok(allocs) = self.allocations.lock()
            && allocs.write_backing_bytes(address, bytes)?
        {
            return Ok(());
        }
        Err(TerminalEffectRejection::new(format!(
            "wasm import write outside live guest linear memory at {address:#x} (len {})",
            bytes.len()
        )))
    }

    pub(super) fn read_u32(
        &self,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        address: u64,
    ) -> Result<u32, TerminalEffectRejection> {
        let bytes = self.read_guest(guest_memory, address, 4)?;
        Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
    }

    pub(super) fn write_u32(
        &mut self,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        address: u64,
        value: u32,
    ) -> Result<(), TerminalEffectRejection> {
        self.write_guest(guest_memory, address, &value.to_le_bytes())
    }

    pub(super) fn write_u64(
        &mut self,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        address: u64,
        value: u64,
    ) -> Result<(), TerminalEffectRejection> {
        self.write_guest(guest_memory, address, &value.to_le_bytes())
    }

    pub(super) fn read_stdin_bytes(
        &mut self,
        max: usize,
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        let Some(input) = self.input.as_ref() else {
            return Ok(Vec::new());
        };
        let bounded = max.min(MAXIMUM_WASI_TRANSFER_BYTES);
        if bounded == 0 {
            return Ok(Vec::new());
        }
        let mut reader = input
            .lock()
            .map_err(|_| TerminalEffectRejection::new("stdin lock poisoned"))?;
        let mut buffer = vec![0u8; bounded];
        let bytes_read = reader
            .read(&mut buffer)
            .map_err(|error| TerminalEffectRejection::new(format!("stdin read failed: {error}")))?;
        buffer.truncate(bytes_read);
        Ok(buffer)
    }

    fn fd_entry(&self, fd: u32) -> Option<&OpenEntry> {
        fd.checked_sub(3)
            .and_then(|slot_index| self.fds.get(slot_index as usize))
            .and_then(Option::as_ref)
    }

    fn fd_entry_mut(&mut self, fd: u32) -> Option<&mut OpenEntry> {
        fd.checked_sub(3)
            .and_then(|slot_index| self.fds.get_mut(slot_index as usize))
            .and_then(Option::as_mut)
    }

    fn has_fd(&self, fd: u32) -> bool {
        self.fd_entry(fd).is_some()
    }

    fn take_fd(&mut self, fd: u32) -> Option<OpenEntry> {
        fd.checked_sub(3)
            .and_then(|slot_index| self.fds.get_mut(slot_index as usize))
            .and_then(Option::take)
    }

    fn alloc_fd(&mut self, entry: OpenEntry) -> Result<u32, i32> {
        // Slot 0 (fd 3) stays reserved for the preopened root directory; reuse
        // freed slots starting at index 1 before growing up to the cap.
        if let Some(offset) = self.fds[1..].iter().position(Option::is_none) {
            let slot_index = offset + 1;
            self.fds[slot_index] = Some(entry);
            return Ok(3u32 + slot_index as u32);
        }
        if self.fds.len() >= MAXIMUM_WASI_OPEN_FDS {
            return Err(wasi_p1::WASI_EMFILE);
        }
        let fd = 3u32 + self.fds.len() as u32;
        self.fds.push(Some(entry));
        Ok(fd)
    }

    fn alloc_dir_stream(&mut self, entries: Vec<(Arc<str>, u8)>) -> Result<u32, i32> {
        let state = DirStreamState { entries, cursor: 0 };
        if let Some(slot_index) = self.dir_streams.iter().position(Option::is_none) {
            self.dir_streams[slot_index] = Some(state);
            return Ok(1u32 + slot_index as u32);
        }
        if self.dir_streams.len() >= MAXIMUM_WASI_DIR_STREAMS {
            return Err(wasi_p1::WASI_EMFILE);
        }
        let id = 1u32 + self.dir_streams.len() as u32;
        self.dir_streams.push(Some(state));
        Ok(id)
    }

    fn dir_stream_mut(&mut self, stream: u32) -> Option<&mut DirStreamState> {
        stream
            .checked_sub(1)
            .and_then(|slot_index| self.dir_streams.get_mut(slot_index as usize))
            .and_then(Option::as_mut)
    }

    fn drop_dir_stream(&mut self, stream: u32) {
        if let Some(slot) = stream
            .checked_sub(1)
            .and_then(|slot_index| self.dir_streams.get_mut(slot_index as usize))
        {
            *slot = None;
        }
    }

    fn alloc_pollable(&mut self, duration: u64) -> Result<u32, TerminalEffectRejection> {
        if let Some(slot_index) = self.pollables.iter().position(Option::is_none) {
            self.pollables[slot_index] = Some(duration);
            return Ok(1u32 + slot_index as u32);
        }
        if self.pollables.len() >= MAXIMUM_WASI_POLLABLES {
            return Err(TerminalEffectRejection::new(
                "wasm pollable table exhausted",
            ));
        }
        let id = 1u32 + self.pollables.len() as u32;
        self.pollables.push(Some(duration));
        Ok(id)
    }

    fn pollable(&self, id: u32) -> Option<u64> {
        id.checked_sub(1)
            .and_then(|slot_index| self.pollables.get(slot_index as usize))
            .and_then(|slot| *slot)
    }

    fn drop_pollable(&mut self, id: u32) {
        if let Some(slot) = id
            .checked_sub(1)
            .and_then(|slot_index| self.pollables.get_mut(slot_index as usize))
        {
            *slot = None;
        }
    }

    fn alloc_error_handle(&mut self) -> u32 {
        let handle = self.next_error;
        self.next_error = self.next_error.saturating_add(1);
        handle
    }
}

pub(in crate::execution::host_imports) fn scalar_i32(
    args: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<i32, TerminalEffectRejection> {
    match args.get(argument_index) {
        Some(TerminalScalarValue::Integer { scalar_type, value }) => {
            if !scalar_type.admits(*value) {
                return Err(TerminalEffectRejection::new("wasm scalar i32 not admitted"));
            }
            match value {
                semantic_vocabulary::IntegerValue::Signed(raw_value) => i32::try_from(*raw_value),
                semantic_vocabulary::IntegerValue::Unsigned(raw_value) => i32::try_from(*raw_value),
            }
            .map_err(|_| TerminalEffectRejection::new("wasm scalar i32 out of range"))
        }
        _ => Err(TerminalEffectRejection::new("expected i32 argument")),
    }
}

pub(in crate::execution::host_imports) fn scalar_u32(
    args: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u32, TerminalEffectRejection> {
    match args.get(argument_index) {
        Some(TerminalScalarValue::Integer { scalar_type, value }) => {
            if !scalar_type.admits(*value) {
                return Err(TerminalEffectRejection::new("wasm scalar u32 not admitted"));
            }
            match value {
                semantic_vocabulary::IntegerValue::Unsigned(raw_value) => u32::try_from(*raw_value),
                semantic_vocabulary::IntegerValue::Signed(raw_value) => u32::try_from(*raw_value),
            }
            .map_err(|_| TerminalEffectRejection::new("wasm scalar u32 out of range"))
        }
        _ => Err(TerminalEffectRejection::new("expected u32 argument")),
    }
}

pub(in crate::execution::host_imports) fn scalar_u64(
    args: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u64, TerminalEffectRejection> {
    match args.get(argument_index) {
        Some(TerminalScalarValue::Integer { scalar_type, value }) => {
            if !scalar_type.admits(*value) {
                return Err(TerminalEffectRejection::new("wasm scalar u64 not admitted"));
            }
            match value {
                semantic_vocabulary::IntegerValue::Unsigned(raw_value) => u64::try_from(*raw_value),
                semantic_vocabulary::IntegerValue::Signed(raw_value) => u64::try_from(*raw_value),
            }
            .map_err(|_| TerminalEffectRejection::new("wasm scalar u64 out of range"))
        }
        _ => Err(TerminalEffectRejection::new("expected u64 argument")),
    }
}

pub(in crate::execution::host_imports) fn i32_result(
    value: i32,
) -> Result<terminal_interpreter::TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
            .map_err(|_| TerminalEffectRejection::new("invalid i32 type"))?;
    Ok(terminal_interpreter::TerminalEffectResult::Scalar(
        TerminalScalarValue::Integer {
            scalar_type,
            value: semantic_vocabulary::IntegerValue::Signed(i128::from(value)),
        },
    ))
}

pub(in crate::execution::host_imports) fn u32_result(
    value: u32,
) -> Result<terminal_interpreter::TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .map_err(|_| TerminalEffectRejection::new("invalid u32 type"))?;
    Ok(terminal_interpreter::TerminalEffectResult::Scalar(
        TerminalScalarValue::Integer {
            scalar_type,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
        },
    ))
}

pub(in crate::execution::host_imports) fn u64_result(
    value: u64,
) -> Result<terminal_interpreter::TerminalEffectResult, TerminalEffectRejection> {
    let scalar_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| TerminalEffectRejection::new("invalid u64 type"))?;
    Ok(terminal_interpreter::TerminalEffectResult::Scalar(
        TerminalScalarValue::Integer {
            scalar_type,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
        },
    ))
}

enum WasmImportKind {
    WasiP1(wasi_p1::WasiP1Op),
    WasiP2(wasi_p2::WasiP2Op),
}

pub(in crate::execution::host_imports) struct WasmImportAdapter<'host> {
    boundary: semantic_vocabulary::BoundaryMachineId,
    signature: TerminalImportSignature,
    kind: WasmImportKind,
    access: admission::DescriptorAccess,
    state: Rc<RefCell<WasmHostState<'host>>>,
}

impl<'host> WasmImportAdapter<'host> {
    pub(in crate::execution::host_imports) fn admit(
        program: &terminal_interpreter::TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        state: Rc<RefCell<WasmHostState<'host>>>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        if !locator.target().is_wasm() {
            return Ok(None);
        }
        let ForeignLocatorCandidate::WasmImport { module, name } = locator.locator() else {
            return Ok(None);
        };
        let module_str = std::str::from_utf8(module).map_err(|_| {
            TerminalRuntimeError::InvalidProvision("WasmImport module name must be UTF-8")
        })?;
        let name_str = std::str::from_utf8(name).map_err(|_| {
            TerminalRuntimeError::InvalidProvision("WasmImport function name must be UTF-8")
        })?;
        let kind = if module_str == "wasi_snapshot_preview1" {
            let Some(operation) = wasi_p1::WasiP1Op::from_name(name_str) else {
                return Ok(None);
            };
            WasmImportKind::WasiP1(operation)
        } else if let Some(operation) = wasi_p2::WasiP2Op::from_module_name(module_str, name_str) {
            WasmImportKind::WasiP2(operation)
        } else {
            return Ok(None);
        };
        if !declaration.structural_parameters.is_empty()
            || matches!(
                declaration.result,
                terminal_psi::BoundaryMachineResult::Structural(_)
            )
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "WasmImport declaration must use scalar parameters and a scalar or unit result",
            ));
        }
        let access = kind.admit_services(
            program.module(),
            declaration,
            locator.target(),
            &state.borrow(),
        )?;
        let signature = super::host_services::admit_platform_call(program, declaration, binding)?;
        Ok(Some(Self {
            boundary: declaration.id,
            signature,
            kind,
            access,
            state,
        }))
    }
}

impl TerminalImportAdapter for WasmImportAdapter<'_> {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        let state = self.state.borrow();
        let alloc_ok = state
            .allocations
            .lock()
            .is_ok_and(|allocations| allocations.charged());
        let clock_ok = !state.clock.as_ref().is_some_and(|clock| {
            !clock
                .lock()
                .is_ok_and(|environment| environment.serves_contained_execution())
        });
        let fs_ok = state.host_directory.is_none();
        state.output.limits.is_some() && alloc_ok && clock_ok && fs_ok
    }
}

impl terminal_interpreter::TerminalEffectHandler for WasmImportAdapter<'_> {
    fn uses_wasm_guest_memory(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        boundary == self.boundary
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<terminal_interpreter::TerminalEffectResult, TerminalEffectRejection> {
        let terminal_interpreter::TerminalEffectMemory::Wasm(guest_memory) = memory else {
            return Err(TerminalEffectRejection::new(
                "wasm import requires guest memory dispatch",
            ));
        };
        let TerminalEffect::BoundaryCall {
            site,
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(TerminalEffectRejection::new(
                "expected boundary call effect",
            ));
        };
        if site.boundary != self.boundary {
            return Err(TerminalEffectRejection::new(
                "wasm import boundary id does not match admitted declaration",
            ));
        }
        if *result != self.signature.result {
            return Err(TerminalEffectRejection::new(
                "wasm import result type does not match admitted declaration",
            ));
        }
        if !structural_arguments.is_empty() || !byte_sequence_arguments.is_empty() {
            return Err(TerminalEffectRejection::new(
                "wasm import expects no structural or byte sequence arguments",
            ));
        }
        if arguments.len() != self.signature.scalar_parameters.len() {
            return Err(TerminalEffectRejection::new(
                "wasm import scalar argument count does not match admitted declaration",
            ));
        }
        self.access.check(arguments)?;
        let mut state = self.state.borrow_mut();
        match self.kind {
            WasmImportKind::WasiP1(operation) => {
                operation.execute(&mut state, guest_memory, arguments)
            }
            WasmImportKind::WasiP2(operation) => {
                operation.execute(&mut state, guest_memory, arguments)
            }
        }
    }
}

// Re-export helpers for filesystem access across Wasm adapters.
pub(super) fn normalize_rel_path(raw: &str) -> Result<String, i32> {
    if raw.contains('\0') {
        return Err(wasi_p1::WASI_EINVAL);
    }
    if raw.contains('\\') {
        return Err(wasi_p1::WASI_EACCES);
    }
    let mut parts: Vec<&str> = Vec::new();
    for comp in Path::new(raw).components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(segment) => {
                let segment_text = segment.to_str().ok_or(wasi_p1::WASI_EINVAL)?;
                if segment_text.contains(':') {
                    return Err(wasi_p1::WASI_EACCES);
                }
                parts.push(segment_text);
            }
            Component::ParentDir => {
                if parts.pop().is_none() {
                    return Err(wasi_p1::WASI_EACCES);
                }
            }
            Component::RootDir | Component::Prefix(_) => return Err(wasi_p1::WASI_EACCES),
        }
    }
    if parts.is_empty() {
        Ok("/".to_owned())
    } else {
        let total_bytes: usize = parts.iter().map(|segment| 1 + segment.len()).sum();
        let mut normalized = String::with_capacity(total_bytes);
        for segment in parts {
            normalized.push('/');
            normalized.push_str(segment);
        }
        Ok(normalized)
    }
}

pub(super) fn host_resolve_path(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    raw_path: &str,
    write: bool,
) -> Result<ResolvedFsTarget, i32> {
    if state.filesystem.private().is_some() {
        let linux_at = match state.fd_entry(dir_fd) {
            Some(OpenEntry::PreopenRoot) => LINUX_AT_FDCWD,
            Some(OpenEntry::PrivateFd(fd)) => *fd,
            _ => return Err(wasi_p1::WASI_EBADF),
        };
        let normalized = normalize_rel_path(raw_path)?;
        let linux_rel = normalized.trim_start_matches('/');
        let path_str = if linux_rel.is_empty() { "." } else { linux_rel };
        let cstr = std::ffi::CString::new(path_str).map_err(|_| wasi_p1::WASI_EINVAL)?;
        return Ok(ResolvedFsTarget::Private {
            at_fd: linux_at,
            c_path: cstr,
        });
    }
    let rel_dir = match state.fd_entry(dir_fd) {
        Some(OpenEntry::PreopenRoot) => PathBuf::new(),
        Some(OpenEntry::HostDir { rel_path }) => rel_path.to_path_buf(),
        _ => return Err(wasi_p1::WASI_EBADF),
    };
    let normalized = normalize_rel_path(raw_path)?;
    let rel_tail = normalized.trim_start_matches('/');
    let combined = if rel_tail.is_empty() {
        rel_dir
    } else {
        rel_dir.join(rel_tail)
    };
    if let Some(root) = state.host_directory.as_ref() {
        let host_path = if combined.as_os_str().is_empty() {
            Arc::clone(root)
        } else {
            Arc::from(root.join(&combined))
        };
        return Ok(ResolvedFsTarget::Host {
            host_path,
            rel_path: Arc::from(combined),
        });
    }
    if let Some(mappings) = state.mapped_directories.as_ref() {
        let mut combined_guest = String::with_capacity(combined.as_os_str().len() + 1);
        for component in combined.iter().filter_map(|segment| segment.to_str()) {
            combined_guest.push('/');
            combined_guest.push_str(component);
        }
        if combined_guest.is_empty() {
            combined_guest.push('/');
        }
        let (entry, _) = mappings
            .resolve_entry(combined_guest.as_bytes())
            .map_err(|_| wasi_p1::WASI_EACCES)?;
        if write && entry.access() != DirectoryAccess::ReadWrite {
            return Err(wasi_p1::WASI_EACCES);
        }
        return Ok(ResolvedFsTarget::Mapped {
            guest_path: Arc::from(combined_guest),
            rel_path: Arc::from(combined),
        });
    }
    Err(wasi_p1::WASI_ENOTCAPABLE)
}

pub(super) enum ResolvedFsTarget {
    Private {
        at_fd: i32,
        c_path: std::ffi::CString,
    },
    Host {
        host_path: Arc<Path>,
        rel_path: Arc<Path>,
    },
    Mapped {
        guest_path: Arc<str>,
        rel_path: Arc<Path>,
    },
}

pub(super) fn linux_errno_to_wasi(errno: i64) -> i32 {
    let positive_errno = if errno < 0 { -errno } else { errno };
    match positive_errno {
        0 => 0,
        1 => wasi_p1::WASI_EPERM,
        2 => wasi_p1::WASI_ENOENT,
        9 => wasi_p1::WASI_EBADF,
        11 => wasi_p1::WASI_EAGAIN,
        13 => wasi_p1::WASI_EACCES,
        17 => wasi_p1::WASI_EEXIST,
        20 => wasi_p1::WASI_ENOTDIR,
        21 => wasi_p1::WASI_EISDIR,
        22 => wasi_p1::WASI_EINVAL,
        24 => wasi_p1::WASI_EMFILE,
        27 => wasi_p1::WASI_EFBIG,
        28 => wasi_p1::WASI_ENOSPC,
        36 => wasi_p1::WASI_ENAMETOOLONG,
        39 => wasi_p1::WASI_ENOTEMPTY,
        40 => wasi_p1::WASI_ELOOP,
        _ => wasi_p1::WASI_EIO,
    }
}

pub(super) fn io_error_to_wasi(error: &std::io::Error) -> i32 {
    use std::io::ErrorKind;
    const MAPPING: &[(ErrorKind, i32)] = &[
        (ErrorKind::NotFound, wasi_p1::WASI_ENOENT),
        (ErrorKind::PermissionDenied, wasi_p1::WASI_EACCES),
        (ErrorKind::AlreadyExists, wasi_p1::WASI_EEXIST),
        (ErrorKind::InvalidInput, wasi_p1::WASI_EINVAL),
        (ErrorKind::WouldBlock, wasi_p1::WASI_EAGAIN),
        (ErrorKind::IsADirectory, wasi_p1::WASI_EISDIR),
        (ErrorKind::NotADirectory, wasi_p1::WASI_ENOTDIR),
        (ErrorKind::DirectoryNotEmpty, wasi_p1::WASI_ENOTEMPTY),
    ];
    let kind = error.kind();
    MAPPING
        .iter()
        .find_map(|&(expected, code)| (expected == kind).then_some(code))
        .unwrap_or(wasi_p1::WASI_EIO)
}

pub(super) fn wasi_clock_now(
    clock: Option<&Arc<Mutex<TerminalClockEnvironment>>>,
    clock_id: u32,
) -> Result<(u64, u64), TerminalEffectRejection> {
    if let Some(clock) = clock {
        let guard = clock
            .try_lock()
            .map_err(|_| TerminalEffectRejection::new("WASI clock busy or poisoned"))?;
        match &*guard {
            TerminalClockEnvironment::Snapshot(snap) => {
                return Ok((snap.monotonic_nanoseconds, snap.unix_nanoseconds));
            }
            TerminalClockEnvironment::Host | TerminalClockEnvironment::HostWithin { .. } => {}
        }
    }
    let _ = clock_id;
    let mono = native_provider_runtime::read_host_monotonic_nanoseconds().map_err(|error| {
        TerminalEffectRejection::new(format!("WASI monotonic clock observation failed: {error}"))
    })?;
    let wall = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|_| TerminalEffectRejection::new("WASI wall clock precedes the Unix epoch"))?
        .as_nanos();
    let wall = u64::try_from(wall)
        .map_err(|_| TerminalEffectRejection::new("WASI wall clock exceeds u64 nanoseconds"))?;
    Ok((mono, wall))
}

pub(super) fn wasi_sleep_ns(
    clock: Option<&Arc<Mutex<TerminalClockEnvironment>>>,
    ns: u64,
) -> Result<(), TerminalEffectRejection> {
    if let Some(clock) = clock {
        let mut guard = clock
            .try_lock()
            .map_err(|_| TerminalEffectRejection::new("WASI clock busy or poisoned"))?;
        return guard.wait(ns);
    }
    if ns > 0 {
        std::thread::sleep(std::time::Duration::from_nanos(ns));
    }
    Ok(())
}

pub(super) fn read_guest_utf8(
    state: &WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    pointer: u32,
    length: u32,
) -> Result<String, i32> {
    if (length as usize) > MAXIMUM_WASI_PATH_BYTES {
        return Err(wasi_p1::WASI_ENAMETOOLONG);
    }
    let bytes = state
        .read_guest(guest_memory, u64::from(pointer), length as usize)
        .map_err(|_| wasi_p1::WASI_EFAULT)?;
    String::from_utf8(bytes).map_err(|_| wasi_p1::WASI_EINVAL)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn busy_wasi_clock_rejects_before_read_or_wait() {
        let clock = Arc::new(Mutex::new(TerminalClockEnvironment::Host));
        let _held = clock.lock().unwrap();
        assert!(wasi_clock_now(Some(&clock), 0).is_err());
        assert!(wasi_sleep_ns(Some(&clock), 0).is_err());
    }

    #[test]
    fn live_wasi_clock_returns_nonzero_monotonic_and_wall_readings() {
        let (mono1, wall1) = wasi_clock_now(None, 1).unwrap();
        let (mono2, wall2) = wasi_clock_now(None, 0).unwrap();
        assert!(mono1 > 0);
        assert!(mono2 >= mono1);
        assert!(wall1 > 0);
        assert!(wall2 > 0);
    }

    #[test]
    fn normalize_rel_path_collapses_dots_and_refuses_escapes() {
        assert_eq!(normalize_rel_path("").as_deref(), Ok("/"));
        assert_eq!(normalize_rel_path("./").as_deref(), Ok("/"));
        assert_eq!(normalize_rel_path(".//a").as_deref(), Ok("/a"));
        assert_eq!(normalize_rel_path("./a/b/../c").as_deref(), Ok("/a/c"));
        assert_eq!(normalize_rel_path("../escape"), Err(wasi_p1::WASI_EACCES));
        assert_eq!(normalize_rel_path("/abs"), Err(wasi_p1::WASI_EACCES));
        assert_eq!(normalize_rel_path("a\\b"), Err(wasi_p1::WASI_EACCES));
        assert_eq!(normalize_rel_path("\\abs"), Err(wasi_p1::WASI_EACCES));
        assert_eq!(normalize_rel_path("a:b"), Err(wasi_p1::WASI_EACCES));
        assert_eq!(normalize_rel_path("a\0b"), Err(wasi_p1::WASI_EINVAL));
        assert_eq!(normalize_rel_path("/a\0b"), Err(wasi_p1::WASI_EINVAL));
    }

    struct EmptyGuestMemory;

    impl TerminalGuestMemory for EmptyGuestMemory {
        fn read_bytes(
            &mut self,
            _address: u64,
            _length: usize,
        ) -> Result<Option<Vec<u8>>, TerminalEffectRejection> {
            Ok(None)
        }

        fn write_bytes(
            &mut self,
            _address: u64,
            _bytes: &[u8],
        ) -> Result<bool, TerminalEffectRejection> {
            Ok(false)
        }
    }

    #[test]
    fn wasi_bounds_reject_oversized_paths_iovecs_polls_and_flags() {
        let mut state = private_wasm_state();
        let mut memory = EmptyGuestMemory;
        let u32_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap();
        let i32_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                .unwrap();
        let u64_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap();
        let u32_scalar = |value: u32| TerminalScalarValue::Integer {
            scalar_type: u32_ty,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
        };
        let i32_scalar = |value: i32| TerminalScalarValue::Integer {
            scalar_type: i32_ty,
            value: semantic_vocabulary::IntegerValue::Signed(i128::from(value)),
        };
        let u64_scalar = |value: u64| TerminalScalarValue::Integer {
            scalar_type: u64_ty,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
        };

        assert_eq!(
            read_guest_utf8(&state, &mut memory, 0, (MAXIMUM_WASI_PATH_BYTES + 1) as u32),
            Err(wasi_p1::WASI_ENAMETOOLONG)
        );
        assert_eq!(
            wasi_p1::WasiP1Op::PollOneoff
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        u32_scalar(0),
                        u32_scalar(0),
                        u32_scalar(MAXIMUM_WASI_POLL_SUBSCRIPTIONS + 1),
                        u32_scalar(0),
                    ],
                )
                .unwrap(),
            i32_result(wasi_p1::WASI_EINVAL).unwrap()
        );
        assert_eq!(
            wasi_p1::WasiP1Op::FdWrite
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        i32_scalar(1),
                        u32_scalar(0),
                        u32_scalar(MAXIMUM_WASI_IOVECS + 1),
                        u32_scalar(0),
                    ],
                )
                .unwrap(),
            i32_result(wasi_p1::WASI_EINVAL).unwrap()
        );
        assert_eq!(
            wasi_p1::WasiP1Op::FdRead
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        i32_scalar(0),
                        u32_scalar(0),
                        u32_scalar(MAXIMUM_WASI_IOVECS + 1),
                        u32_scalar(0),
                    ],
                )
                .unwrap(),
            i32_result(wasi_p1::WASI_EINVAL).unwrap()
        );
        assert_eq!(
            wasi_p1::WasiP1Op::PathOpen
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        i32_scalar(3),
                        i32_scalar(0),
                        u32_scalar(0),
                        u32_scalar(0),
                        i32_scalar(0x100), // unknown oflags bit
                        u64_scalar(0),
                        u64_scalar(0),
                        i32_scalar(0),
                        u32_scalar(0),
                    ],
                )
                .unwrap(),
            i32_result(wasi_p1::WASI_EINVAL).unwrap()
        );
        assert!(
            wasi_p2::WasiP2Op::CabiCopyBytes
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        u32_scalar(0),
                        u32_scalar(0),
                        u32_scalar((MAXIMUM_WASI_TRANSFER_BYTES + 1) as u32),
                    ],
                )
                .is_err()
        );
        assert!(
            wasi_p2::WasiP2Op::StreamBlockingWriteAndFlush
                .execute(
                    &mut state,
                    &mut memory,
                    &[
                        u32_scalar(1),
                        u32_scalar(0),
                        u32_scalar((MAXIMUM_WASI_TRANSFER_BYTES + 1) as u32),
                        u32_scalar(0),
                    ],
                )
                .is_err()
        );
    }

    fn private_wasm_state() -> WasmHostState<'static> {
        let filesystem =
            FilesystemContext::new(crate::execution::TerminalFilesystemDelegation::Private {
                initial_files: Default::default(),
                output_paths: std::sync::Arc::from([]),
                capture_bytes: 0,
            })
            .unwrap();
        WasmHostState::new(
            BufferedStreams::new(None),
            Some(Arc::new(Mutex::new(
                crate::execution::TerminalStandardInput::Owned(std::io::Cursor::new(
                    b"stdin-ok".to_vec(),
                )),
            ))),
            None,
            &filesystem,
            None,
            None,
            Vec::new(),
            Arc::new(Mutex::new(AllocationValues::default())),
        )
    }

    #[test]
    fn private_subdirectory_listing_rewinds_and_symlink_follow_and_bounds_hold() {
        let mut state = private_wasm_state();
        fs::path_create_directory(&state, 3, "sub").unwrap();
        for name in ["sub/a.txt", "sub/b.txt"] {
            let fd = fs::path_open(
                &mut state,
                3,
                name,
                fs::PathOpenOptions {
                    oflags: 1,
                    read: false,
                    write: true,
                    append: false,
                    follow_symlinks: true,
                },
            )
            .unwrap();
            fs::fd_write(&mut state, fd, b"hi", None).unwrap();
            fs::fd_close(&mut state, fd).unwrap();
        }

        // Opening a subdirectory and calling `list_directory` repeatedly must
        // rewind the private directory descriptor so pagination never loses entries.
        let dir_fd = fs::path_open(
            &mut state,
            3,
            "sub",
            fs::PathOpenOptions {
                oflags: 2,
                read: true,
                write: false,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        let expected = vec![
            ("a.txt".to_owned(), wasi_p1::WASI_FILETYPE_REGULAR_FILE),
            ("b.txt".to_owned(), wasi_p1::WASI_FILETYPE_REGULAR_FILE),
        ];
        assert_eq!(fs::list_directory(&mut state, dir_fd).unwrap(), expected);
        assert_eq!(fs::list_directory(&mut state, dir_fd).unwrap(), expected);
        fs::fd_close(&mut state, dir_fd).unwrap();

        // `path_open` must honor `follow_symlinks = false` via `O_NOFOLLOW`
        // (`ELOOP`) and follow when `follow_symlinks = true`.
        fs::path_symlink(&state, "sub/a.txt", 3, "alias").unwrap();
        assert_eq!(
            fs::path_open(
                &mut state,
                3,
                "alias",
                fs::PathOpenOptions {
                    oflags: 0,
                    read: true,
                    write: false,
                    append: false,
                    follow_symlinks: false,
                },
            ),
            Err(wasi_p1::WASI_ELOOP)
        );
        let followed = fs::path_open(
            &mut state,
            3,
            "alias",
            fs::PathOpenOptions {
                oflags: 0,
                read: true,
                write: false,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        let mut buf = [0u8; 8];
        assert_eq!(
            fs::fd_read(&mut state, followed, &mut buf, None).unwrap(),
            2
        );
        assert_eq!(&buf[..2], b"hi");
        // Oversized u64 offsets/sizes must fail with EINVAL instead of wrapping to negative i64.
        assert_eq!(
            fs::fd_read(&mut state, followed, &mut buf, Some(u64::MAX)),
            Err(wasi_p1::WASI_EINVAL)
        );
        assert_eq!(
            fs::fd_set_size(&mut state, followed, u64::MAX),
            Err(wasi_p1::WASI_EINVAL)
        );
        fs::fd_close(&mut state, followed).unwrap();

        // Huge guest stdin read requests must clamp cleanly without OOM or panic.
        assert_eq!(state.read_stdin_bytes(usize::MAX).unwrap(), b"stdin-ok");
    }

    #[test]
    fn wasi_handle_tables_reuse_freed_slots_and_enforce_caps() {
        let mut state = private_wasm_state();
        let seed = fs::path_open(
            &mut state,
            3,
            "seed.txt",
            fs::PathOpenOptions {
                oflags: 1,
                read: false,
                write: true,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        assert_eq!(seed, 4);
        fs::fd_close(&mut state, seed).unwrap();

        // Closing fd 4 must return slot 4 on the next open instead of growing unboundedly.
        let reused = fs::path_open(
            &mut state,
            3,
            "seed.txt",
            fs::PathOpenOptions {
                oflags: 0,
                read: true,
                write: false,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        assert_eq!(reused, 4);
        fs::fd_close(&mut state, reused).unwrap();

        // Directory stream and pollable tables also reuse freed slots and refuse exhaustion.
        let stream_one = state.alloc_dir_stream(Vec::new()).unwrap();
        assert_eq!(stream_one, 1);
        state.drop_dir_stream(stream_one);
        assert_eq!(state.alloc_dir_stream(Vec::new()).unwrap(), 1);
        state.drop_dir_stream(1);

        let poll_one = state.alloc_pollable(10).unwrap();
        assert_eq!(poll_one, 1);
        state.drop_pollable(poll_one);
        assert_eq!(state.alloc_pollable(20).unwrap(), 1);
        state.drop_pollable(1);

        for _ in 0..MAXIMUM_WASI_POLLABLES {
            state.alloc_pollable(0).unwrap();
        }
        assert!(state.alloc_pollable(0).is_err());
    }

    #[test]
    fn mapped_directory_fd_stat_and_host_file_rights_are_enforced() {
        let temp =
            platform_custody::temporary_directory::TemporaryDirectory::create("wasi-mapped", false)
                .unwrap();
        std::fs::create_dir(temp.path().join("sub")).unwrap();
        std::fs::write(temp.path().join("sub/note.txt"), b"hello").unwrap();

        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(temp.path(), "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let filesystem =
            FilesystemContext::new(crate::execution::TerminalFilesystemDelegation::Unprovided)
                .unwrap();
        let mut state = WasmHostState::new(
            BufferedStreams::new(None),
            None,
            None,
            &filesystem,
            None,
            Some(mappings),
            Vec::new(),
            Arc::new(Mutex::new(AllocationValues::default())),
        );

        let dir_fd = fs::path_open(
            &mut state,
            3,
            "sub",
            fs::PathOpenOptions {
                oflags: 2,
                read: true,
                write: false,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        let stat = fs::fd_stat(&state, dir_fd).unwrap();
        assert_eq!(stat.filetype, wasi_p1::WASI_FILETYPE_DIRECTORY);
        fs::fd_close(&mut state, dir_fd).unwrap();

        let ro_fd = fs::path_open(
            &mut state,
            3,
            "sub/note.txt",
            fs::PathOpenOptions {
                oflags: 0,
                read: true,
                write: false,
                append: false,
                follow_symlinks: true,
            },
        )
        .unwrap();
        assert_eq!(
            fs::fd_write(&mut state, ro_fd, b"x", None),
            Err(wasi_p1::WASI_EBADF)
        );
        assert_eq!(
            fs::fd_set_size(&mut state, ro_fd, 0),
            Err(wasi_p1::WASI_EBADF)
        );
        assert_eq!(
            fs::fd_set_times(&mut state, ro_fd, 0, 0, 2),
            Err(wasi_p1::WASI_EBADF)
        );
        fs::fd_close(&mut state, ro_fd).unwrap();

        let wo_fd = fs::path_open(
            &mut state,
            3,
            "sub/out.txt",
            fs::PathOpenOptions {
                oflags: 1,
                read: false,
                write: true,
                append: true,
                follow_symlinks: true,
            },
        )
        .unwrap();
        let mut buf = [0u8; 4];
        assert_eq!(
            fs::fd_read(&mut state, wo_fd, &mut buf, None),
            Err(wasi_p1::WASI_EBADF)
        );
        assert_eq!(fs::fd_write(&mut state, wo_fd, b"ab", None).unwrap(), 2);
        assert_eq!(fs::fd_write(&mut state, wo_fd, b"cd", None).unwrap(), 2);
        fs::fd_close(&mut state, wo_fd).unwrap();
        assert_eq!(
            std::fs::read(temp.path().join("sub/out.txt")).unwrap(),
            b"abcd"
        );
    }

    #[test]
    fn wasm_scalars_reject_unadmitted_values_and_adapter_checks_boundary_and_shape() {
        use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId};
        use terminal_interpreter::{TerminalEffectHandler as _, TerminalEffectWait};
        use terminal_psi::{
            BoundaryCompletion, BoundaryMachineResult, SemanticFingerprint, TerminalModule,
            TerminalPsiIdentity,
        };

        let u8_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap();
        let unadmitted = [TerminalScalarValue::Integer {
            scalar_type: u8_ty,
            value: semantic_vocabulary::IntegerValue::Unsigned(300),
        }];
        assert!(scalar_i32(&unadmitted, 0).is_err());
        assert!(scalar_u32(&unadmitted, 0).is_err());
        assert!(scalar_u64(&unadmitted, 0).is_err());

        let u32_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap();
        let boundary = BoundaryMachineId::new(11).unwrap();
        let other_boundary = BoundaryMachineId::new(12).unwrap();
        let result =
            BoundaryMachineResult::Scalar(semantic_vocabulary::ScalarType::Integer(u32_ty).into());
        let mut adapter = WasmImportAdapter {
            boundary,
            signature: TerminalImportSignature {
                scalar_parameters: Vec::new(),
                structural_parameters: Vec::new(),
                result: result.clone(),
                completion: BoundaryCompletion::NormalReturn,
                normal_qualifications: Vec::new(),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
            },
            access: admission::DescriptorAccess::Independent,
            kind: WasmImportKind::WasiP2(wasi_p2::WasiP2Op::CliGetStdout),
            state: Rc::new(RefCell::new(private_wasm_state())),
        };
        assert!(adapter.uses_wasm_guest_memory(boundary));
        assert!(!adapter.uses_wasm_guest_memory(other_boundary));

        let make_site = |target: BoundaryMachineId| TerminalEffectWait {
            program: terminal_codec::TerminalExecutionIdentity::portable(TerminalPsiIdentity {
                vocabulary_marker: TerminalModule::for_entry(MachineId::new(1).unwrap())
                    .vocabulary_marker,
                program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
            }),
            machine: MachineId::new(1).unwrap(),
            block: BlockId::new(1).unwrap(),
            operation: OperationId::new(1).unwrap(),
            boundary: target,
        };

        let mut memory = EmptyGuestMemory;
        let ok_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: make_site(boundary),
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            byte_sequence_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            result: result.clone(),
        };
        assert!(
            adapter
                .handle_effect(
                    &ok_effect,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        assert!(
            terminal_interpreter::TerminalEffectMemory::Wasm(&mut memory)
                .into_buffers()
                .is_err()
        );
        assert_eq!(
            adapter
                .handle_effect(
                    &ok_effect,
                    terminal_interpreter::TerminalEffectMemory::Wasm(&mut memory)
                )
                .unwrap(),
            u32_result(1).unwrap()
        );

        let extra_arg_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: make_site(boundary),
            arguments: vec![TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            }],
            structural_arguments: Vec::new(),
            byte_sequence_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            result: result.clone(),
        };
        assert!(
            adapter
                .handle_effect(
                    &extra_arg_effect,
                    terminal_interpreter::TerminalEffectMemory::Wasm(&mut memory)
                )
                .is_err()
        );

        let wrong_boundary_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: make_site(other_boundary),
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            byte_sequence_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            result,
        };
        assert!(
            adapter
                .handle_effect(
                    &wrong_boundary_effect,
                    terminal_interpreter::TerminalEffectMemory::Wasm(&mut memory)
                )
                .is_err()
        );
    }
}

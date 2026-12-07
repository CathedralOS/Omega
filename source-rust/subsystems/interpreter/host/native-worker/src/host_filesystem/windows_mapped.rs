//! Resolve guest Windows filesystem calls under retained directory handles
//! (`DirectoryMappings`) without falling back to the raw host namespace.
//!
//! Every path operand is decoded from UTF-16, normalized into a canonical guest
//! path (rejecting drive letters, UNC/extended prefixes, alternate data streams,
//! and `..` traversal), and resolved through `DirectoryMappings::resolve_entry`
//! to a retained parent directory handle plus one leaf component. NT relative
//! opens (`NtCreateFile` with `RootDirectory` and `FILE_OPEN_REPARSE_POINT`)
//! prevent symlink/junction traversal and concurrent ancestor renames from
//! escaping the granted directory tree.

use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMapping, DirectoryMappings};
use std::{
    collections::BTreeMap,
    ffi::c_void,
    fs::File,
    io,
    os::windows::io::{AsRawHandle, FromRawHandle, IntoRawHandle, OwnedHandle},
};
use windows_sys::Win32::{
    Foundation::{
        CloseHandle, DUPLICATE_SAME_ACCESS, DuplicateHandle, ERROR_ACCESS_DENIED,
        ERROR_ALREADY_EXISTS, ERROR_FILE_EXISTS, ERROR_FILE_NOT_FOUND, ERROR_GEN_FAILURE,
        ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_HANDLE, ERROR_INVALID_NAME,
        ERROR_INVALID_PARAMETER, ERROR_NO_UNICODE_TRANSLATION, ERROR_NOT_SAME_DEVICE,
        ERROR_PATH_NOT_FOUND, FILETIME, GetLastError, HANDLE, INVALID_HANDLE_VALUE,
    },
    Storage::FileSystem::{
        CREATE_ALWAYS, CREATE_NEW, FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_NORMAL,
        FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_DELETE_ON_CLOSE,
        FILE_FLAG_NO_BUFFERING, FILE_FLAG_OPEN_REPARSE_POINT, FILE_FLAG_OVERLAPPED,
        FILE_FLAG_RANDOM_ACCESS, FILE_FLAG_SEQUENTIAL_SCAN, FILE_FLAG_WRITE_THROUGH,
        FILE_TYPE_DISK, FlushFileBuffers, GetFileInformationByHandleEx, GetFileTime, GetFileType,
        LockFileEx, OPEN_ALWAYS, OPEN_EXISTING, ReOpenFile, ReadFile, SetFileInformationByHandle,
        SetFilePointerEx, SetFileTime, TRUNCATE_EXISTING, UnlockFile, WriteFile,
    },
    System::{IO::OVERLAPPED, Threading::GetCurrentProcess},
};

const FILE_READ_DATA: u32 = 0x0001;
const FILE_WRITE_DATA: u32 = 0x0002;
const FILE_APPEND_DATA: u32 = 0x0004;
const FILE_READ_EA: u32 = 0x0008;
const FILE_WRITE_EA: u32 = 0x0010;
const FILE_EXECUTE: u32 = 0x0020;
const FILE_READ_ATTRIBUTES: u32 = 0x0080;
const FILE_WRITE_ATTRIBUTES: u32 = 0x0100;
const DELETE_ACCESS: u32 = 0x0001_0000;
const READ_CONTROL: u32 = 0x0002_0000;
const WRITE_DAC: u32 = 0x0004_0000;
const WRITE_OWNER: u32 = 0x0008_0000;
const SYNCHRONIZE: u32 = 0x0010_0000;
const MAXIMUM_ALLOWED: u32 = 0x0200_0000;
const GENERIC_ALL: u32 = 0x1000_0000;
const GENERIC_EXECUTE: u32 = 0x2000_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const GENERIC_READ: u32 = 0x8000_0000;

const STANDARD_RIGHTS_ALL: u32 = 0x001F_0000;
const FILE_GENERIC_READ: u32 =
    READ_CONTROL | FILE_READ_DATA | FILE_READ_ATTRIBUTES | FILE_READ_EA | SYNCHRONIZE;
const FILE_GENERIC_WRITE: u32 = READ_CONTROL
    | FILE_WRITE_DATA
    | FILE_WRITE_ATTRIBUTES
    | FILE_WRITE_EA
    | FILE_APPEND_DATA
    | SYNCHRONIZE;
const FILE_GENERIC_EXECUTE: u32 = READ_CONTROL | FILE_READ_ATTRIBUTES | FILE_EXECUTE | SYNCHRONIZE;
const FILE_ALL_ACCESS: u32 = STANDARD_RIGHTS_ALL | 0x01FF;

const WRITE_ACCESS_MASK: u32 = GENERIC_WRITE
    | GENERIC_ALL
    | MAXIMUM_ALLOWED
    | FILE_WRITE_DATA
    | FILE_APPEND_DATA
    | FILE_WRITE_EA
    | FILE_WRITE_ATTRIBUTES
    | DELETE_ACCESS
    | WRITE_DAC
    | WRITE_OWNER;

const FILE_OPEN: u32 = 1;
const FILE_CREATE: u32 = 2;

const FILE_DIRECTORY_FILE: u32 = 0x0000_0001;
const FILE_WRITE_THROUGH: u32 = 0x0000_0002;
const FILE_SEQUENTIAL_ONLY: u32 = 0x0000_0004;
const FILE_NO_INTERMEDIATE_BUFFERING: u32 = 0x0000_0008;
const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x0000_0020;
const FILE_NON_DIRECTORY_FILE: u32 = 0x0000_0040;
const FILE_RANDOM_ACCESS: u32 = 0x0000_0800;
const FILE_DELETE_ON_CLOSE: u32 = 0x0000_1000;
const FILE_OPEN_FOR_BACKUP_INTENT: u32 = 0x0000_4000;
const FILE_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

const OBJ_CASE_INSENSITIVE: u32 = 0x0000_0040;
const OBJ_DONT_REPARSE: u32 = 0x0000_1000;

const FILE_RENAME_INFORMATION: u32 = 10;
const FILE_LINK_INFORMATION: u32 = 11;
const FILE_DISPOSITION_INFORMATION: u32 = 13;

const STATUS_OBJECT_NAME_NOT_FOUND: i32 = -1073741772; // 0xC0000034
const STATUS_OBJECT_NAME_COLLISION: i32 = -1073741771; // 0xC0000035
const STATUS_ACCESS_DENIED: i32 = -1073741790; // 0xC0000022
const STATUS_INVALID_HANDLE: i32 = -1073741816; // 0xC0000008
const STATUS_INVALID_PARAMETER: i32 = -1073741811; // 0xC000000D
const STATUS_OBJECT_PATH_NOT_FOUND: i32 = -1073741766; // 0xC000003A
const STATUS_NOT_SAME_DEVICE: i32 = -1073741612; // 0xC00000D4

const FILE_BASIC_INFO_CLASS: i32 = 0;
const FILE_DISPOSITION_INFO_CLASS: i32 = 4;
const FILE_END_OF_FILE_INFO_CLASS: i32 = 6;
const FILE_ATTRIBUTE_TAG_INFO_CLASS: i32 = 9;

const MOVEFILE_REPLACE_EXISTING: u32 = 0x0000_0001;
const MOVEFILE_WRITE_THROUGH: u32 = 0x0000_0008;
const ALLOWED_MOVE_FLAGS: u32 = MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH;

#[repr(C)]
struct UnicodeString {
    length: u16,
    maximum_length: u16,
    buffer: *mut u16,
}

#[repr(C)]
struct ObjectAttributes {
    length: u32,
    root_directory: HANDLE,
    object_name: *const UnicodeString,
    attributes: u32,
    security_descriptor: *mut c_void,
    security_quality_of_service: *mut c_void,
}

#[repr(C)]
union IoStatusUnion {
    status: i32,
    pointer: *mut c_void,
}

#[repr(C)]
struct IoStatusBlock {
    u: IoStatusUnion,
    information: usize,
}

impl Default for IoStatusBlock {
    fn default() -> Self {
        Self {
            u: IoStatusUnion { status: 0 },
            information: 0,
        }
    }
}

#[repr(C)]
struct FileAttributeTagInfo {
    file_attributes: u32,
    reparse_tag: u32,
}

#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtCreateFile(
        file_handle: *mut HANDLE,
        desired_access: u32,
        object_attributes: *const ObjectAttributes,
        io_status_block: *mut IoStatusBlock,
        allocation_size: *const i64,
        file_attributes: u32,
        share_access: u32,
        create_disposition: u32,
        create_options: u32,
        ea_buffer: *mut c_void,
        ea_length: u32,
    ) -> i32;

    fn NtOpenFile(
        file_handle: *mut HANDLE,
        desired_access: u32,
        object_attributes: *const ObjectAttributes,
        io_status_block: *mut IoStatusBlock,
        share_access: u32,
        open_options: u32,
    ) -> i32;

    fn NtQueryInformationFile(
        file_handle: HANDLE,
        io_status_block: *mut IoStatusBlock,
        file_information: *mut c_void,
        length: u32,
        file_information_class: u32,
    ) -> i32;

    fn NtSetInformationFile(
        file_handle: HANDLE,
        io_status_block: *mut IoStatusBlock,
        file_information: *const c_void,
        length: u32,
        file_information_class: u32,
    ) -> i32;

    fn NtQueryDirectoryFile(
        file_handle: HANDLE,
        event: HANDLE,
        apc_routine: *mut c_void,
        apc_context: *mut c_void,
        io_status_block: *mut IoStatusBlock,
        file_information: *mut c_void,
        length: u32,
        file_information_class: u32,
        return_single_entry: u8,
        file_name: *const UnicodeString,
        restart_scan: u8,
    ) -> i32;

    fn NtQueryObject(
        handle: HANDLE,
        object_information_class: u32,
        object_information: *mut c_void,
        object_information_length: u32,
        return_length: *mut u32,
    ) -> i32;

    fn RtlNtStatusToDosError(status: i32) -> u32;
}

pub struct WindowsFilesystem {
    roots: DirectoryMappings,
    handles: BTreeMap<i64, HandleState>,
    last_error: u32,
}

enum HandleState {
    Open(IssuedHandle),
    /// A failed close may have retired the OS handle; keep the guest number
    /// occupied so reuse never revives a stale guest handle.
    Uncertain,
}

struct IssuedHandle {
    handle: OwnedHandle,
    access: DirectoryAccess,
    guest_path: Vec<u8>,
    root: bool,
}

struct ResolvedEntry {
    guest_path: Vec<u8>,
    parent: File,
    leaf: Vec<u16>,
    mapping: DirectoryMapping,
    root: bool,
}

impl ResolvedEntry {
    fn require_writable(&self) -> Result<(), u32> {
        if self.mapping.access() == DirectoryAccess::ReadOnly {
            return Err(ERROR_ACCESS_DENIED);
        }
        Ok(())
    }

    fn require_mutable_name(&self) -> Result<(), u32> {
        self.require_writable()?;
        if self.root {
            return Err(ERROR_ACCESS_DENIED);
        }
        Ok(())
    }

    fn parent_handle(&self) -> HANDLE {
        self.parent.as_raw_handle() as HANDLE
    }
}

impl WindowsFilesystem {
    pub fn mapped(roots: DirectoryMappings) -> Self {
        Self {
            roots,
            handles: BTreeMap::new(),
            last_error: 0,
        }
    }

    pub fn last_error(&self) -> u32 {
        self.last_error
    }

    pub fn set_last_error(&mut self, code: u32) {
        self.last_error = code;
    }

    pub fn current_process(&self) -> i64 {
        -1
    }

    pub fn nt_status_to_dos_error(&self, status: i32) -> u32 {
        // SAFETY: `RtlNtStatusToDosError` is a pure status-code conversion.
        unsafe { RtlNtStatusToDosError(status) }
    }

    fn record_error(&mut self, code: u32) {
        self.last_error = if code == 0 { ERROR_GEN_FAILURE } else { code };
    }

    fn record_os_error(&mut self) {
        // SAFETY: reads the current OS thread's last Win32 error immediately after a Win32 call.
        let code = unsafe { GetLastError() };
        self.record_error(code);
    }

    fn issue(&mut self, entry: IssuedHandle) -> Result<i64, u32> {
        let guest = (3..=i64::MAX)
            .find(|candidate| !self.handles.contains_key(candidate))
            .ok_or(ERROR_GEN_FAILURE)?;
        self.handles.insert(guest, HandleState::Open(entry));
        Ok(guest)
    }

    fn lookup(&self, guest: i64) -> Result<&IssuedHandle, u32> {
        match self.handles.get(&guest) {
            Some(HandleState::Open(entry)) => Ok(entry),
            Some(HandleState::Uncertain) | None => Err(ERROR_INVALID_HANDLE),
        }
    }

    fn resolve_guest_path(&self, guest_path: &[u8]) -> Result<ResolvedEntry, u32> {
        let (mapping, suffix) = self
            .roots
            .resolve_entry(guest_path)
            .map_err(io_error_to_win32)?;
        let (mut parent, _) = mapping.bound_parent(b"").map_err(parent_io_to_win32)?;
        if suffix.is_empty() {
            return Ok(ResolvedEntry {
                guest_path: guest_path.to_vec(),
                parent,
                leaf: Vec::new(),
                mapping: mapping.clone(),
                root: true,
            });
        }
        let spelling = std::str::from_utf8(suffix).map_err(|_| ERROR_INVALID_NAME)?;
        let mut components = spelling.split('/');
        let leaf = components.next_back().ok_or(ERROR_INVALID_NAME)?;
        // Traverse intermediate directories relative to the retained mount root with
        // full share access (including FILE_SHARE_DELETE) so open directory handles
        // carrying DELETE rights (such as remove_dir_all) do not cause sharing violations.
        for name in components {
            let wide: Vec<u16> = name.encode_utf16().collect();
            let child = nt_create_relative(
                parent.as_raw_handle() as HANDLE,
                &wide,
                OBJ_CASE_INSENSITIVE,
                FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                FILE_ATTRIBUTE_NORMAL,
                7,
                FILE_OPEN,
                FILE_DIRECTORY_FILE
                    | FILE_OPEN_FOR_BACKUP_INTENT
                    | FILE_OPEN_REPARSE_POINT
                    | FILE_SYNCHRONOUS_IO_NONALERT,
            )
            .map_err(|code| {
                if code == ERROR_FILE_NOT_FOUND {
                    ERROR_PATH_NOT_FOUND
                } else {
                    code
                }
            })?;
            verify_opened_object(&child, false)?;
            parent = File::from(child);
        }
        Ok(ResolvedEntry {
            guest_path: guest_path.to_vec(),
            parent,
            leaf: leaf.encode_utf16().collect(),
            mapping: mapping.clone(),
            root: false,
        })
    }

    fn resolve_utf16_path(&self, wide: &[u16]) -> Result<ResolvedEntry, u32> {
        let guest_path = normalize_guest_path(wide)?;
        self.resolve_guest_path(&guest_path)
    }

    pub fn create_file(
        &mut self,
        path: &[u16],
        desired_access: u32,
        share_mode: u32,
        creation_disposition: u32,
        flags_and_attributes: u32,
    ) -> i64 {
        match self.create_file_inner(
            path,
            desired_access,
            share_mode,
            creation_disposition,
            flags_and_attributes,
        ) {
            Ok((guest, success_error)) => {
                self.last_error = success_error;
                guest
            }
            Err(code) => {
                self.record_error(code);
                -1
            }
        }
    }

    fn create_file_inner(
        &mut self,
        path: &[u16],
        desired_access: u32,
        share_mode: u32,
        creation_disposition: u32,
        flags_and_attributes: u32,
    ) -> Result<(i64, u32), u32> {
        if flags_and_attributes & FILE_FLAG_OVERLAPPED != 0 {
            return Err(ERROR_INVALID_PARAMETER);
        }
        let entry = self.resolve_utf16_path(path)?;
        let requests_write = desired_access & WRITE_ACCESS_MASK != 0
            || creation_disposition != OPEN_EXISTING
            || flags_and_attributes & FILE_FLAG_DELETE_ON_CLOSE != 0;
        if requests_write {
            entry.require_writable()?;
        }
        if entry.root && (requests_write || flags_and_attributes & FILE_FLAG_BACKUP_SEMANTICS == 0)
        {
            return Err(ERROR_ACCESS_DENIED);
        }

        let nt_access = translate_access(desired_access) | FILE_READ_ATTRIBUTES | SYNCHRONIZE;
        let file_attributes = {
            let attrs = flags_and_attributes & 0x0000_7FFF;
            if attrs == 0 {
                FILE_ATTRIBUTE_NORMAL
            } else {
                attrs
            }
        };
        let mut create_options = FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT;
        if flags_and_attributes & FILE_FLAG_BACKUP_SEMANTICS != 0 {
            create_options |= FILE_OPEN_FOR_BACKUP_INTENT;
        } else {
            create_options |= FILE_NON_DIRECTORY_FILE;
        }
        if flags_and_attributes & FILE_FLAG_WRITE_THROUGH != 0 {
            create_options |= FILE_WRITE_THROUGH;
        }
        if flags_and_attributes & FILE_FLAG_NO_BUFFERING != 0 {
            create_options |= FILE_NO_INTERMEDIATE_BUFFERING;
        }
        if flags_and_attributes & FILE_FLAG_RANDOM_ACCESS != 0 {
            create_options |= FILE_RANDOM_ACCESS;
        }
        if flags_and_attributes & FILE_FLAG_SEQUENTIAL_SCAN != 0 {
            create_options |= FILE_SEQUENTIAL_ONLY;
        }
        if flags_and_attributes & FILE_FLAG_DELETE_ON_CLOSE != 0 {
            if entry.root {
                return Err(ERROR_ACCESS_DENIED);
            }
            create_options |= FILE_DELETE_ON_CLOSE;
        }

        // Only a metadata-only query (FILE_READ_ATTRIBUTES) with explicit
        // FILE_FLAG_OPEN_REPARSE_POINT may inspect a reparse point without
        // following it. Ordinary opens always refuse reparse points.
        let allow_reparse_metadata = desired_access == FILE_READ_ATTRIBUTES
            && creation_disposition == OPEN_EXISTING
            && flags_and_attributes & FILE_FLAG_OPEN_REPARSE_POINT != 0;

        let (handle, success_error) = match creation_disposition {
            CREATE_NEW => {
                let handle = nt_create_relative(
                    entry.parent_handle(),
                    &entry.leaf,
                    OBJ_CASE_INSENSITIVE,
                    nt_access,
                    file_attributes,
                    share_mode,
                    FILE_CREATE,
                    create_options,
                )?;
                (handle, 0)
            }
            OPEN_EXISTING => {
                let handle = nt_create_relative(
                    entry.parent_handle(),
                    &entry.leaf,
                    OBJ_CASE_INSENSITIVE,
                    nt_access,
                    file_attributes,
                    share_mode,
                    FILE_OPEN,
                    create_options,
                )?;
                verify_opened_object(&handle, allow_reparse_metadata)?;
                (handle, 0)
            }
            OPEN_ALWAYS => match nt_create_relative(
                entry.parent_handle(),
                &entry.leaf,
                OBJ_CASE_INSENSITIVE,
                nt_access,
                file_attributes,
                share_mode,
                FILE_OPEN,
                create_options,
            ) {
                Ok(handle) => {
                    verify_opened_object(&handle, false)?;
                    (handle, ERROR_ALREADY_EXISTS)
                }
                Err(code) if code == ERROR_FILE_NOT_FOUND => {
                    let handle = nt_create_relative(
                        entry.parent_handle(),
                        &entry.leaf,
                        OBJ_CASE_INSENSITIVE,
                        nt_access,
                        file_attributes,
                        share_mode,
                        FILE_CREATE,
                        create_options,
                    )?;
                    (handle, 0)
                }
                Err(code) => return Err(code),
            },
            CREATE_ALWAYS => match nt_create_relative(
                entry.parent_handle(),
                &entry.leaf,
                OBJ_CASE_INSENSITIVE,
                nt_access,
                file_attributes,
                share_mode,
                FILE_CREATE,
                create_options,
            ) {
                Ok(handle) => (handle, 0),
                Err(code) if code == ERROR_FILE_EXISTS || code == ERROR_ALREADY_EXISTS => {
                    let handle = nt_create_relative(
                        entry.parent_handle(),
                        &entry.leaf,
                        OBJ_CASE_INSENSITIVE,
                        nt_access,
                        file_attributes,
                        share_mode,
                        FILE_OPEN,
                        create_options | FILE_NON_DIRECTORY_FILE,
                    )?;
                    verify_opened_object(&handle, false)?;
                    truncate_to_zero(&handle)?;
                    (handle, ERROR_ALREADY_EXISTS)
                }
                Err(code) => return Err(code),
            },
            TRUNCATE_EXISTING => {
                let handle = nt_create_relative(
                    entry.parent_handle(),
                    &entry.leaf,
                    OBJ_CASE_INSENSITIVE,
                    nt_access,
                    file_attributes,
                    share_mode,
                    FILE_OPEN,
                    create_options | FILE_NON_DIRECTORY_FILE,
                )?;
                verify_opened_object(&handle, false)?;
                truncate_to_zero(&handle)?;
                (handle, 0)
            }
            _ => return Err(ERROR_INVALID_PARAMETER),
        };

        let guest = self.issue(IssuedHandle {
            handle,
            access: entry.mapping.access(),
            guest_path: entry.guest_path,
            root: entry.root,
        })?;
        Ok((guest, success_error))
    }

    pub fn close_handle(&mut self, guest: i64) -> i32 {
        match self.handles.remove(&guest) {
            Some(HandleState::Open(issued)) => {
                let raw = issued.handle.into_raw_handle() as HANDLE;
                // SAFETY: `raw` was owned exclusively by `issued.handle`.
                let ok = unsafe { CloseHandle(raw) };
                if ok == 0 {
                    self.record_os_error();
                    self.handles.insert(guest, HandleState::Uncertain);
                    0
                } else {
                    1
                }
            }
            Some(HandleState::Uncertain) => {
                self.handles.insert(guest, HandleState::Uncertain);
                self.record_error(ERROR_INVALID_HANDLE);
                0
            }
            None => {
                self.record_error(ERROR_INVALID_HANDLE);
                0
            }
        }
    }

    pub fn duplicate_handle(
        &mut self,
        source_process: i64,
        source_handle: i64,
        target_process: i64,
        desired_access: u32,
        inherit: i32,
        options: u32,
    ) -> Option<i64> {
        if source_process != -1
            || target_process != -1
            || desired_access != 0
            || inherit != 0
            || options != DUPLICATE_SAME_ACCESS
        {
            self.record_error(ERROR_INVALID_PARAMETER);
            return None;
        }
        let (native, access, guest_path, root) = match self.lookup(source_handle) {
            Ok(issued) => (
                issued.handle.as_raw_handle() as HANDLE,
                issued.access,
                issued.guest_path.clone(),
                issued.root,
            ),
            Err(code) => {
                self.record_error(code);
                return None;
            }
        };
        let mut duplicated: HANDLE = std::ptr::null_mut();
        // SAFETY: `native` is a live owned handle and `duplicated` is valid output storage.
        let ok = unsafe {
            let process = GetCurrentProcess();
            DuplicateHandle(
                process,
                native,
                process,
                &mut duplicated,
                0,
                0,
                DUPLICATE_SAME_ACCESS,
            )
        };
        if ok == 0 || duplicated.is_null() || duplicated == INVALID_HANDLE_VALUE {
            self.record_os_error();
            return None;
        }
        // SAFETY: `duplicated` was just issued by `DuplicateHandle`.
        let owned = unsafe { OwnedHandle::from_raw_handle(duplicated as _) };
        match self.issue(IssuedHandle {
            handle: owned,
            access,
            guest_path,
            root,
        }) {
            Ok(guest) => Some(guest),
            Err(code) => {
                self.record_error(code);
                None
            }
        }
    }

    pub fn reopen_file(
        &mut self,
        guest: i64,
        desired_access: u32,
        share_mode: u32,
        flags: u32,
    ) -> i64 {
        let (native, access, guest_path, root) = match self.lookup(guest) {
            Ok(issued) => (
                issued.handle.as_raw_handle() as HANDLE,
                issued.access,
                issued.guest_path.clone(),
                issued.root,
            ),
            Err(code) => {
                self.record_error(code);
                return -1;
            }
        };
        if desired_access & WRITE_ACCESS_MASK != 0 && access == DirectoryAccess::ReadOnly {
            self.record_error(ERROR_ACCESS_DENIED);
            return -1;
        }
        // SAFETY: `native` is a live owned handle.
        let reopened = unsafe { ReOpenFile(native, desired_access, share_mode, flags) };
        if reopened.is_null() || reopened == INVALID_HANDLE_VALUE {
            self.record_os_error();
            return -1;
        }
        // SAFETY: `reopened` was just returned by `ReOpenFile`.
        let owned = unsafe { OwnedHandle::from_raw_handle(reopened as _) };
        match self.issue(IssuedHandle {
            handle: owned,
            access,
            guest_path,
            root,
        }) {
            Ok(new_guest) => new_guest,
            Err(code) => {
                self.record_error(code);
                -1
            }
        }
    }

    pub fn read_file(&mut self, guest: i64, output: &mut [u8]) -> (i32, u32) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return (0, 0);
            }
        };
        let Ok(count) = u32::try_from(output.len()) else {
            self.record_error(ERROR_INVALID_PARAMETER);
            return (0, 0);
        };
        let mut transferred = 0u32;
        // SAFETY: `native` is a live synchronous handle and `output` is writable for `count` bytes.
        let ok = unsafe {
            ReadFile(
                native,
                output.as_mut_ptr(),
                count,
                &mut transferred,
                std::ptr::null_mut(),
            )
        };
        if ok == 0 {
            self.record_os_error();
            (0, transferred)
        } else {
            (1, transferred)
        }
    }

    pub fn write_file(&mut self, guest: i64, input: &[u8]) -> (i32, u32) {
        let native = match self.lookup(guest) {
            Ok(issued) if issued.access == DirectoryAccess::ReadWrite => {
                issued.handle.as_raw_handle() as HANDLE
            }
            Ok(_) => {
                self.record_error(ERROR_ACCESS_DENIED);
                return (0, 0);
            }
            Err(code) => {
                self.record_error(code);
                return (0, 0);
            }
        };
        let Ok(count) = u32::try_from(input.len()) else {
            self.record_error(ERROR_INVALID_PARAMETER);
            return (0, 0);
        };
        let mut transferred = 0u32;
        // SAFETY: `native` is a live synchronous handle and `input` is readable for `count` bytes.
        let ok = unsafe {
            WriteFile(
                native,
                input.as_ptr(),
                count,
                &mut transferred,
                std::ptr::null_mut(),
            )
        };
        if ok == 0 {
            self.record_os_error();
            (0, transferred)
        } else {
            (1, transferred)
        }
    }

    pub fn flush_file_buffers(&mut self, guest: i64) -> i32 {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        // SAFETY: `native` is a live owned handle.
        let ok = unsafe { FlushFileBuffers(native) };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }

    pub fn set_file_pointer_ex(&mut self, guest: i64, distance: i64, method: u32) -> (i32, i64) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return (0, 0);
            }
        };
        let mut new_position = 0i64;
        // SAFETY: `native` is a live owned handle.
        let ok = unsafe { SetFilePointerEx(native, distance, &mut new_position, method) };
        if ok == 0 {
            self.record_os_error();
            (0, 0)
        } else {
            (1, new_position)
        }
    }

    pub fn get_file_type(&mut self, guest: i64) -> u32 {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        // SAFETY: `native` is a live owned handle.
        let kind = unsafe { GetFileType(native) };
        if kind == 0 {
            // SAFETY: check whether `GetFileType` failed or returned FILE_TYPE_UNKNOWN.
            let code = unsafe { GetLastError() };
            if code != 0 {
                self.record_error(code);
            }
        }
        kind
    }

    pub fn get_file_time(&mut self, guest: i64) -> (i32, u64, u64) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return (0, 0, 0);
            }
        };
        let mut access = FILETIME {
            dwLowDateTime: 0,
            dwHighDateTime: 0,
        };
        let mut write = FILETIME {
            dwLowDateTime: 0,
            dwHighDateTime: 0,
        };
        // SAFETY: `native` is a live owned handle and output pointers are valid.
        let ok = unsafe { GetFileTime(native, std::ptr::null_mut(), &mut access, &mut write) };
        if ok == 0 {
            self.record_os_error();
            (0, 0, 0)
        } else {
            let pack =
                |t: FILETIME| u64::from(t.dwLowDateTime) | (u64::from(t.dwHighDateTime) << 32);
            (1, pack(access), pack(write))
        }
    }

    pub fn set_file_time(&mut self, guest: i64, access: [u32; 2], write: [u32; 2]) -> i32 {
        let native = match self.lookup(guest) {
            Ok(issued) if issued.access == DirectoryAccess::ReadWrite => {
                issued.handle.as_raw_handle() as HANDLE
            }
            Ok(_) => {
                self.record_error(ERROR_ACCESS_DENIED);
                return 0;
            }
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        let access_ft = FILETIME {
            dwLowDateTime: access[0],
            dwHighDateTime: access[1],
        };
        let write_ft = FILETIME {
            dwLowDateTime: write[0],
            dwHighDateTime: write[1],
        };
        // SAFETY: `native` is a live owned handle and input FILETIME pointers are valid.
        let ok = unsafe { SetFileTime(native, std::ptr::null(), &access_ft, &write_ft) };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }

    pub fn get_file_information_by_handle_ex(
        &mut self,
        guest: i64,
        class: u32,
        output: &mut [u8],
    ) -> i32 {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        let Ok(bytes) = u32::try_from(output.len()) else {
            self.record_error(ERROR_INVALID_PARAMETER);
            return 0;
        };
        // SAFETY: `native` is a live owned handle and `output` holds `bytes` writable bytes.
        let ok = unsafe {
            GetFileInformationByHandleEx(native, class as i32, output.as_mut_ptr().cast(), bytes)
        };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }

    pub fn set_file_information_by_handle(&mut self, guest: i64, class: u32, input: &[u8]) -> i32 {
        let (native, root) = match self.lookup(guest) {
            Ok(issued) if issued.access == DirectoryAccess::ReadWrite => {
                (issued.handle.as_raw_handle() as HANDLE, issued.root)
            }
            Ok(_) => {
                self.record_error(ERROR_ACCESS_DENIED);
                return 0;
            }
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        if class == FILE_DISPOSITION_INFO_CLASS as u32 && root {
            self.record_error(ERROR_ACCESS_DENIED);
            return 0;
        }
        let Ok(bytes) = u32::try_from(input.len()) else {
            self.record_error(ERROR_INVALID_PARAMETER);
            return 0;
        };
        // SAFETY: `native` is a live owned handle and `input` holds `bytes` readable bytes.
        let ok = unsafe {
            SetFileInformationByHandle(native, class as i32, input.as_ptr().cast(), bytes)
        };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }

    pub fn nt_query_information_file_mode(&mut self, guest: i64) -> (i32, i64, u64, u32) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(_) => {
                return (
                    STATUS_INVALID_HANDLE,
                    i64::from(STATUS_INVALID_HANDLE),
                    0,
                    0,
                );
            }
        };
        let mut iosb = IoStatusBlock::default();
        let mut mode = 0u32;
        // SAFETY: `native` is a live owned handle and `mode` is 4 writable bytes for class 16.
        let status = unsafe {
            NtQueryInformationFile(native, &mut iosb, (&mut mode as *mut u32).cast(), 4, 16)
        };
        let iosb_status = unsafe { iosb.u.status };
        (
            status,
            i64::from(iosb_status),
            iosb.information as u64,
            mode,
        )
    }

    pub fn nt_query_object_basic(&mut self, guest: i64, output: &mut [u8]) -> (i32, u32) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(_) => return (STATUS_INVALID_HANDLE, 0),
        };
        let Ok(len) = u32::try_from(output.len()) else {
            return (STATUS_INVALID_PARAMETER, 0);
        };
        let mut returned = 0u32;
        // SAFETY: `native` is a live owned handle and `output` is `len` writable bytes.
        let status =
            unsafe { NtQueryObject(native, 0, output.as_mut_ptr().cast(), len, &mut returned) };
        (status, returned)
    }

    pub fn nt_query_directory_file(
        &mut self,
        guest: i64,
        class: u32,
        output: &mut [u8],
        single_entry: u8,
        restart: u8,
    ) -> (i32, i64, u64) {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(_) => return (STATUS_INVALID_HANDLE, i64::from(STATUS_INVALID_HANDLE), 0),
        };
        let Ok(len) = u32::try_from(output.len()) else {
            return (
                STATUS_INVALID_PARAMETER,
                i64::from(STATUS_INVALID_PARAMETER),
                0,
            );
        };
        let mut iosb = IoStatusBlock::default();
        // SAFETY: `native` is a live synchronous directory handle; `output` is writable for `len` bytes.
        let status = unsafe {
            NtQueryDirectoryFile(
                native,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                &mut iosb,
                output.as_mut_ptr().cast(),
                len,
                class,
                single_entry,
                std::ptr::null(),
                restart,
            )
        };
        let iosb_status = unsafe { iosb.u.status };
        (status, i64::from(iosb_status), iosb.information as u64)
    }

    /// Confined relative `NtOpenFile` beneath an issued directory handle.
    /// Re-resolves the single child component through the guest mount table and
    /// checks that the resolved parent still has the same `(volume, file_index)`
    /// identity as `root_guest`, refusing child mount roots or replaced parents.
    pub fn nt_open_file_relative(
        &mut self,
        root_guest: i64,
        child_utf16: &[u16],
        access: u32,
        share: u32,
        options: u32,
    ) -> (i32, i64, i64, u64) {
        let (root_native, root_path, root_id) = match self.lookup(root_guest) {
            Ok(issued) => {
                let raw = issued.handle.as_raw_handle() as HANDLE;
                let id = handle_identity(raw);
                (raw, issued.guest_path.clone(), id)
            }
            Err(_) => {
                return (
                    STATUS_INVALID_HANDLE,
                    0,
                    i64::from(STATUS_INVALID_HANDLE),
                    0,
                );
            }
        };
        let Ok(root_id) = root_id else {
            return (
                STATUS_INVALID_HANDLE,
                0,
                i64::from(STATUS_INVALID_HANDLE),
                0,
            );
        };
        let Ok(child_name) = String::from_utf16(child_utf16) else {
            return (
                STATUS_INVALID_PARAMETER,
                0,
                i64::from(STATUS_INVALID_PARAMETER),
                0,
            );
        };
        if child_name.is_empty()
            || child_name == "."
            || child_name == ".."
            || child_name.contains(['/', '\\', ':', '\0'])
        {
            return (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0);
        }
        let base = root_path.strip_suffix(b"/").unwrap_or(&root_path);
        let child_guest = [base, b"/", child_name.as_bytes()].concat();
        let entry = match self.resolve_guest_path(&child_guest) {
            Ok(entry) => entry,
            Err(code) => {
                let status = win32_to_nt_status(code);
                return (status, 0, i64::from(status), 0);
            }
        };
        if entry.root {
            return (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0);
        }
        if access & WRITE_ACCESS_MASK != 0 && entry.mapping.access() == DirectoryAccess::ReadOnly {
            return (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0);
        }
        let Ok(resolved_parent_id) = platform_custody::filesystem_handle_identity(&entry.parent)
        else {
            return (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0);
        };
        if resolved_parent_id != root_id {
            return (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0);
        }
        let mut wide: Vec<u16> = child_utf16.to_vec();
        let Ok(byte_len) = u16::try_from(wide.len().saturating_mul(2)) else {
            return (
                STATUS_INVALID_PARAMETER,
                0,
                i64::from(STATUS_INVALID_PARAMETER),
                0,
            );
        };
        let unicode = UnicodeString {
            length: byte_len,
            maximum_length: byte_len,
            buffer: wide.as_mut_ptr(),
        };
        let attrs = ObjectAttributes {
            length: size_of::<ObjectAttributes>() as u32,
            root_directory: root_native,
            object_name: &unicode,
            attributes: OBJ_DONT_REPARSE,
            security_descriptor: std::ptr::null_mut(),
            security_quality_of_service: std::ptr::null_mut(),
        };
        let mut iosb = IoStatusBlock::default();
        let mut out_handle: HANDLE = std::ptr::null_mut();
        // SAFETY: `root_native` is a live directory handle and `attrs`/`unicode`/`wide` live through the call.
        let status = unsafe {
            NtOpenFile(
                &mut out_handle,
                access,
                &attrs,
                &mut iosb,
                share,
                options | FILE_OPEN_REPARSE_POINT,
            )
        };
        let iosb_status = unsafe { iosb.u.status };
        if status != 0 {
            return (status, 0, i64::from(iosb_status), iosb.information as u64);
        }
        // SAFETY: `out_handle` was just returned by `NtOpenFile` on status 0.
        let owned = unsafe { OwnedHandle::from_raw_handle(out_handle as _) };
        match self.issue(IssuedHandle {
            handle: owned,
            access: entry.mapping.access(),
            guest_path: child_guest,
            root: false,
        }) {
            Ok(guest) => (0, guest, i64::from(iosb_status), iosb.information as u64),
            Err(_) => (STATUS_ACCESS_DENIED, 0, i64::from(STATUS_ACCESS_DENIED), 0),
        }
    }

    pub fn create_directory(&mut self, path: &[u16]) -> i32 {
        match self.create_directory_inner(path) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    fn create_directory_inner(&self, path: &[u16]) -> Result<(), u32> {
        let entry = self.resolve_utf16_path(path)?;
        entry.require_writable()?;
        if entry.root {
            return Err(ERROR_ALREADY_EXISTS);
        }
        let _created = nt_create_relative(
            entry.parent_handle(),
            &entry.leaf,
            OBJ_CASE_INSENSITIVE,
            FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            FILE_ATTRIBUTE_DIRECTORY,
            7,
            FILE_CREATE,
            FILE_DIRECTORY_FILE | FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT,
        )?;
        Ok(())
    }

    pub fn delete_file(&mut self, path: &[u16]) -> i32 {
        match self.delete_entry_inner(path, false) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    pub fn remove_directory(&mut self, path: &[u16]) -> i32 {
        match self.delete_entry_inner(path, true) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    fn delete_entry_inner(&self, path: &[u16], directory: bool) -> Result<(), u32> {
        let entry = self.resolve_utf16_path(path)?;
        entry.require_mutable_name()?;
        let kind_flag = if directory {
            FILE_DIRECTORY_FILE
        } else {
            FILE_NON_DIRECTORY_FILE
        };
        let handle = nt_create_relative(
            entry.parent_handle(),
            &entry.leaf,
            OBJ_CASE_INSENSITIVE,
            DELETE_ACCESS | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            7,
            FILE_OPEN,
            kind_flag | FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT,
        )?;
        let mut iosb = IoStatusBlock::default();
        let disposition = 1u8;
        // SAFETY: `handle` is a live handle opened with DELETE access.
        let status = unsafe {
            NtSetInformationFile(
                handle.as_raw_handle() as HANDLE,
                &mut iosb,
                (&disposition as *const u8).cast(),
                1,
                FILE_DISPOSITION_INFORMATION,
            )
        };
        if status != 0 {
            return Err(nt_error_to_win32(status));
        }
        Ok(())
    }

    pub fn set_file_attributes(&mut self, path: &[u16], attributes: u32) -> i32 {
        match self.set_file_attributes_inner(path, attributes) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    fn set_file_attributes_inner(&self, path: &[u16], attributes: u32) -> Result<(), u32> {
        let entry = self.resolve_utf16_path(path)?;
        entry.require_writable()?;
        let handle = nt_create_relative(
            entry.parent_handle(),
            &entry.leaf,
            OBJ_CASE_INSENSITIVE,
            FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
            0,
            7,
            FILE_OPEN,
            FILE_OPEN_FOR_BACKUP_INTENT | FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT,
        )?;
        verify_opened_object(&handle, false)?;
        // FILE_BASIC_INFO: 4 i64 timestamps (0 = unchanged) + u32 FileAttributes + u32 pad.
        let mut info = [0u8; 40];
        let effective = if attributes == 0 {
            FILE_ATTRIBUTE_NORMAL
        } else {
            attributes
        };
        info[32..36].copy_from_slice(&effective.to_le_bytes());
        // SAFETY: `handle` is live and `info` is a 40-byte FILE_BASIC_INFO record.
        let ok = unsafe {
            SetFileInformationByHandle(
                handle.as_raw_handle() as HANDLE,
                FILE_BASIC_INFO_CLASS,
                info.as_ptr().cast(),
                40,
            )
        };
        if ok == 0 {
            // SAFETY: reads error of the failed Win32 call immediately.
            return Err(unsafe { GetLastError() });
        }
        Ok(())
    }

    pub fn move_file_ex(&mut self, from: &[u16], to: &[u16], flags: u32) -> i32 {
        match self.move_or_link_inner(from, to, flags, false) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    pub fn create_hard_link(&mut self, link: &[u16], original: &[u16]) -> i32 {
        match self.move_or_link_inner(original, link, 0, true) {
            Ok(()) => 1,
            Err(code) => {
                self.record_error(code);
                0
            }
        }
    }

    fn move_or_link_inner(
        &self,
        source_path: &[u16],
        target_path: &[u16],
        flags: u32,
        hard_link: bool,
    ) -> Result<(), u32> {
        if !hard_link && flags & !ALLOWED_MOVE_FLAGS != 0 {
            return Err(ERROR_ACCESS_DENIED);
        }
        let from = self.resolve_utf16_path(source_path)?;
        let to = self.resolve_utf16_path(target_path)?;
        from.require_mutable_name()?;
        to.require_mutable_name()?;
        if from.mapping != to.mapping {
            return Err(ERROR_NOT_SAME_DEVICE);
        }
        let (access, options, info_class, replace) = if hard_link {
            (
                FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
                FILE_NON_DIRECTORY_FILE | FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT,
                FILE_LINK_INFORMATION,
                0u8,
            )
        } else {
            (
                DELETE_ACCESS | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                FILE_OPEN_FOR_BACKUP_INTENT
                    | FILE_SYNCHRONOUS_IO_NONALERT
                    | FILE_OPEN_REPARSE_POINT,
                FILE_RENAME_INFORMATION,
                u8::from(flags & MOVEFILE_REPLACE_EXISTING != 0),
            )
        };
        let handle = nt_create_relative(
            from.parent_handle(),
            &from.leaf,
            OBJ_CASE_INSENSITIVE,
            access,
            0,
            7,
            FILE_OPEN,
            options,
        )?;
        if hard_link {
            verify_opened_object(&handle, false)?;
        }
        // Build FILE_RENAME_INFORMATION / FILE_LINK_INFORMATION on 64-bit Windows:
        //   offset 0: ReplaceIfExists (u8) + 7 bytes padding
        //   offset 8: RootDirectory (HANDLE = usize)
        //   offset 16: FileNameLength (u32, bytes)
        //   offset 20: FileName ([u16])
        let header_len = size_of::<usize>() + size_of::<usize>() + size_of::<u32>();
        let name_bytes = to.leaf.len().checked_mul(2).ok_or(ERROR_INVALID_NAME)?;
        let name_bytes_u32 = u32::try_from(name_bytes).map_err(|_| ERROR_INVALID_NAME)?;
        let total = header_len
            .checked_add(name_bytes)
            .ok_or(ERROR_INVALID_NAME)?;
        let total_u32 = u32::try_from(total).map_err(|_| ERROR_INVALID_NAME)?;
        // Align to usize by using Vec<usize>.
        let words = total.div_ceil(size_of::<usize>());
        let mut storage = vec![0usize; words];
        let bytes = unsafe {
            std::slice::from_raw_parts_mut(
                storage.as_mut_ptr().cast::<u8>(),
                words * size_of::<usize>(),
            )
        };
        bytes[0] = replace;
        let root_raw = to.parent_handle() as usize;
        let ptr_size = size_of::<usize>();
        bytes[ptr_size..2 * ptr_size].copy_from_slice(&root_raw.to_ne_bytes());
        bytes[2 * ptr_size..2 * ptr_size + 4].copy_from_slice(&name_bytes_u32.to_ne_bytes());
        for (index, unit) in to.leaf.iter().enumerate() {
            let offset = header_len + index * 2;
            bytes[offset..offset + 2].copy_from_slice(&unit.to_le_bytes());
        }
        let mut iosb = IoStatusBlock::default();
        // SAFETY: `handle` and `to.parent` are live throughout the call; `storage` is properly aligned.
        let status = unsafe {
            NtSetInformationFile(
                handle.as_raw_handle() as HANDLE,
                &mut iosb,
                storage.as_ptr().cast(),
                total_u32,
                info_class,
            )
        };
        if status != 0 {
            return Err(nt_error_to_win32(status));
        }
        Ok(())
    }

    /// Return the handle's canonical guest path without revealing the host path.
    pub fn get_final_path_name_by_handle(&mut self, guest: i64, output: &mut [u16]) -> u32 {
        let guest_path = match self.lookup(guest) {
            Ok(issued) => issued.guest_path.clone(),
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        let Ok(text) = std::str::from_utf8(&guest_path) else {
            self.record_error(ERROR_INVALID_NAME);
            return 0;
        };
        let wide: Vec<u16> = text.encode_utf16().collect();
        let required = match u32::try_from(wide.len().saturating_add(1)) {
            Ok(value) => value,
            Err(_) => {
                self.record_error(ERROR_INSUFFICIENT_BUFFER);
                return 0;
            }
        };
        if output.len() < required as usize {
            return required;
        }
        output[..wide.len()].copy_from_slice(&wide);
        output[wide.len()] = 0;
        wide.len() as u32
    }

    pub fn wide_char_to_utf8(&mut self, source: &[u16], output: &mut [u8]) -> i32 {
        let Ok(text) = String::from_utf16(source) else {
            self.record_error(ERROR_NO_UNICODE_TRANSLATION);
            return 0;
        };
        let bytes = text.as_bytes();
        if bytes.len() > output.len() {
            self.record_error(ERROR_INSUFFICIENT_BUFFER);
            return 0;
        }
        let Ok(written) = i32::try_from(bytes.len()) else {
            self.record_error(ERROR_INSUFFICIENT_BUFFER);
            return 0;
        };
        output[..bytes.len()].copy_from_slice(bytes);
        written
    }

    pub fn lock_file_ex(
        &mut self,
        guest: i64,
        flags: u32,
        length_low: u32,
        length_high: u32,
    ) -> i32 {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        let mut overlapped: OVERLAPPED = unsafe { std::mem::zeroed() };
        // SAFETY: `native` is a live synchronous handle and `overlapped` is zero-initialized.
        let ok = unsafe { LockFileEx(native, flags, 0, length_low, length_high, &mut overlapped) };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }

    pub fn unlock_file(&mut self, guest: i64, length_low: u32, length_high: u32) -> i32 {
        let native = match self.lookup(guest) {
            Ok(issued) => issued.handle.as_raw_handle() as HANDLE,
            Err(code) => {
                self.record_error(code);
                return 0;
            }
        };
        // SAFETY: `native` is a live synchronous handle.
        let ok = unsafe { UnlockFile(native, 0, 0, length_low, length_high) };
        if ok == 0 {
            self.record_os_error();
            0
        } else {
            1
        }
    }
}

/// Normalize a guest Windows UTF-16 path into a canonical `/`-rooted UTF-8 guest
/// path. Rejects drive letters, UNC/extended prefixes, alternate data streams,
/// empty components, and any `..` traversal component.
pub(crate) fn normalize_guest_path(wide: &[u16]) -> Result<Vec<u8>, u32> {
    let end = wide
        .iter()
        .position(|&unit| unit == 0)
        .unwrap_or(wide.len());
    let text = String::from_utf16(&wide[..end]).map_err(|_| ERROR_INVALID_NAME)?;
    if text.is_empty() {
        return Err(ERROR_PATH_NOT_FOUND);
    }
    if text.starts_with("\\\\") || text.starts_with("//") || text.contains(':') {
        return Err(ERROR_ACCESS_DENIED);
    }
    let trimmed = text.strip_prefix(['/', '\\']).unwrap_or(&text);
    let trimmed = trimmed.strip_suffix(['/', '\\']).unwrap_or(trimmed);
    if trimmed.is_empty() {
        return Ok(b"/".to_vec());
    }
    let mut components = Vec::new();
    for part in trimmed.split(['/', '\\']) {
        if part.is_empty() {
            return Err(ERROR_INVALID_NAME);
        }
        if part == ".." {
            return Err(ERROR_ACCESS_DENIED);
        }
        if part == "." {
            continue;
        }
        components.push(part);
    }
    if components.is_empty() {
        return Ok(b"/".to_vec());
    }
    let mut canonical = String::with_capacity(trimmed.len() + 1);
    for component in components {
        canonical.push('/');
        canonical.push_str(component);
    }
    Ok(canonical.into_bytes())
}

fn translate_access(desired_access: u32) -> u32 {
    let mut access =
        desired_access & !(GENERIC_READ | GENERIC_WRITE | GENERIC_EXECUTE | GENERIC_ALL);
    if desired_access & GENERIC_READ != 0 {
        access |= FILE_GENERIC_READ;
    }
    if desired_access & GENERIC_WRITE != 0 {
        access |= FILE_GENERIC_WRITE;
    }
    if desired_access & GENERIC_EXECUTE != 0 {
        access |= FILE_GENERIC_EXECUTE;
    }
    if desired_access & GENERIC_ALL != 0 {
        access |= FILE_ALL_ACCESS;
    }
    access
}

#[allow(clippy::too_many_arguments)]
fn nt_create_relative(
    parent: HANDLE,
    leaf: &[u16],
    obj_attributes: u32,
    desired_access: u32,
    file_attributes: u32,
    share_access: u32,
    create_disposition: u32,
    create_options: u32,
) -> Result<OwnedHandle, u32> {
    let mut wide = leaf.to_vec();
    let byte_len = u16::try_from(wide.len().saturating_mul(2)).map_err(|_| ERROR_INVALID_NAME)?;
    let unicode = UnicodeString {
        length: byte_len,
        maximum_length: byte_len,
        buffer: if wide.is_empty() {
            std::ptr::null_mut()
        } else {
            wide.as_mut_ptr()
        },
    };
    let attributes = ObjectAttributes {
        length: size_of::<ObjectAttributes>() as u32,
        root_directory: parent,
        object_name: &unicode,
        attributes: obj_attributes,
        security_descriptor: std::ptr::null_mut(),
        security_quality_of_service: std::ptr::null_mut(),
    };
    let mut iosb = IoStatusBlock::default();
    let mut handle: HANDLE = std::ptr::null_mut();
    // SAFETY: `parent` is a live directory handle and `attributes`/`unicode`/`wide` live through the call.
    let status = unsafe {
        NtCreateFile(
            &mut handle,
            desired_access,
            &attributes,
            &mut iosb,
            std::ptr::null(),
            file_attributes,
            share_access,
            create_disposition,
            create_options,
            std::ptr::null_mut(),
            0,
        )
    };
    if status != 0 {
        return Err(nt_error_to_win32(status));
    }
    // SAFETY: `handle` was just returned by `NtCreateFile` on status 0.
    Ok(unsafe { OwnedHandle::from_raw_handle(handle as _) })
}

fn verify_opened_object(handle: &OwnedHandle, allow_reparse_metadata: bool) -> Result<(), u32> {
    let raw = handle.as_raw_handle() as HANDLE;
    // SAFETY: `raw` is a live handle owned by `handle`.
    if unsafe { GetFileType(raw) } != FILE_TYPE_DISK {
        return Err(ERROR_ACCESS_DENIED);
    }
    let mut tag = FileAttributeTagInfo {
        file_attributes: 0,
        reparse_tag: 0,
    };
    // SAFETY: `raw` is a live handle and `tag` is an 8-byte FILE_ATTRIBUTE_TAG_INFO record.
    let ok = unsafe {
        GetFileInformationByHandleEx(
            raw,
            FILE_ATTRIBUTE_TAG_INFO_CLASS,
            (&mut tag as *mut FileAttributeTagInfo).cast(),
            size_of::<FileAttributeTagInfo>() as u32,
        )
    };
    if ok == 0 {
        return Err(ERROR_ACCESS_DENIED);
    }
    if tag.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 && !allow_reparse_metadata {
        return Err(ERROR_ACCESS_DENIED);
    }
    Ok(())
}

fn truncate_to_zero(handle: &OwnedHandle) -> Result<(), u32> {
    let length = 0i64;
    // SAFETY: `handle` is live and `length` is an 8-byte FILE_END_OF_FILE_INFO record.
    let ok = unsafe {
        SetFileInformationByHandle(
            handle.as_raw_handle() as HANDLE,
            FILE_END_OF_FILE_INFO_CLASS,
            (&length as *const i64).cast(),
            size_of::<i64>() as u32,
        )
    };
    if ok == 0 {
        // SAFETY: reads error of the failed Win32 call immediately.
        return Err(unsafe { GetLastError() });
    }
    Ok(())
}

fn handle_identity(raw: HANDLE) -> io::Result<(u64, u64)> {
    // SAFETY: borrow the handle temporarily without closing it by duplicating or calling `GetFileInformationByHandle`.
    let mut duplicated: HANDLE = std::ptr::null_mut();
    let ok = unsafe {
        let process = GetCurrentProcess();
        DuplicateHandle(
            process,
            raw,
            process,
            &mut duplicated,
            0,
            0,
            DUPLICATE_SAME_ACCESS,
        )
    };
    if ok == 0 || duplicated.is_null() || duplicated == INVALID_HANDLE_VALUE {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `duplicated` is owned by this temporary `File`.
    let file = unsafe { File::from_raw_handle(duplicated as _) };
    platform_custody::filesystem_handle_identity(&file)
}

fn nt_error_to_win32(status: i32) -> u32 {
    // SAFETY: pure status conversion.
    let code = unsafe { RtlNtStatusToDosError(status) };
    if code == 0 { ERROR_GEN_FAILURE } else { code }
}

fn win32_to_nt_status(code: u32) -> i32 {
    match code {
        ERROR_FILE_NOT_FOUND => STATUS_OBJECT_NAME_NOT_FOUND,
        ERROR_PATH_NOT_FOUND => STATUS_OBJECT_PATH_NOT_FOUND,
        ERROR_FILE_EXISTS | ERROR_ALREADY_EXISTS => STATUS_OBJECT_NAME_COLLISION,
        ERROR_ACCESS_DENIED => STATUS_ACCESS_DENIED,
        ERROR_INVALID_HANDLE => STATUS_INVALID_HANDLE,
        ERROR_NOT_SAME_DEVICE => STATUS_NOT_SAME_DEVICE,
        _ => STATUS_INVALID_PARAMETER,
    }
}

const ERROR_STOPPED_ON_SYMLINK: u32 = 681;

fn io_error_to_win32(error: io::Error) -> u32 {
    if let Some(raw) = error.raw_os_error()
        && let Ok(code) = u32::try_from(raw)
        && code != 0
    {
        if code == ERROR_STOPPED_ON_SYMLINK {
            return ERROR_ACCESS_DENIED;
        }
        return code;
    }
    match error.kind() {
        io::ErrorKind::NotFound => ERROR_FILE_NOT_FOUND,
        io::ErrorKind::PermissionDenied => ERROR_ACCESS_DENIED,
        io::ErrorKind::AlreadyExists => ERROR_ALREADY_EXISTS,
        io::ErrorKind::InvalidInput => ERROR_INVALID_NAME,
        _ => ERROR_GEN_FAILURE,
    }
}

fn parent_io_to_win32(error: io::Error) -> u32 {
    if error.kind() == io::ErrorKind::NotFound {
        return ERROR_PATH_NOT_FOUND;
    }
    io_error_to_win32(error)
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn wide(text: &str) -> Vec<u16> {
        text.encode_utf16().chain(std::iter::once(0)).collect()
    }

    #[test]
    fn guest_path_normalization_confines_separators_and_rejects_escapes() {
        assert_eq!(
            normalize_guest_path(&wide("file.txt")),
            Ok(b"/file.txt".to_vec())
        );
        assert_eq!(
            normalize_guest_path(&wide("a\\b/c")),
            Ok(b"/a/b/c".to_vec())
        );
        assert_eq!(
            normalize_guest_path(&wide("/input/query.txt")),
            Ok(b"/input/query.txt".to_vec())
        );
        assert_eq!(normalize_guest_path(&wide("\\out\\")), Ok(b"/out".to_vec()));
        assert_eq!(normalize_guest_path(&wide(".")), Ok(b"/".to_vec()));
        assert_eq!(normalize_guest_path(&wide("/")), Ok(b"/".to_vec()));
        for escaped in [
            "../outside",
            "a/../../outside",
            "/input/../out/x",
            "C:\\Windows\\win.ini",
            "c:/temp/file",
            "\\\\?\\C:\\Windows",
            "\\\\server\\share\\file",
            "//server/share/file",
            "file.txt:ads",
        ] {
            assert_eq!(
                normalize_guest_path(&wide(escaped)),
                Err(ERROR_ACCESS_DENIED),
                "{escaped}"
            );
        }
    }

    #[test]
    fn mixed_readonly_and_readwrite_mappings_enforce_confinement_and_live_reads() {
        let temp = TemporaryDirectory::create("windows-mapped-fs", false).unwrap();
        let readonly_dir = temp.path().join("readonly");
        let readwrite_dir = temp.path().join("readwrite");
        let outside_file = temp.path().join("outside.txt");
        std::fs::create_dir(&readonly_dir).unwrap();
        std::fs::create_dir(&readwrite_dir).unwrap();
        std::fs::write(readonly_dir.join("data.txt"), b"first").unwrap();
        std::fs::write(&outside_file, b"secret").unwrap();

        let mut grants = DirectoryMappings::default();
        grants
            .grant(&readonly_dir, "/in", DirectoryAccess::ReadOnly)
            .unwrap();
        grants
            .grant(&readwrite_dir, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = WindowsFilesystem::mapped(grants);

        // Fresh read observes initial bytes.
        let handle = fs.create_file(&wide("/in/data.txt"), GENERIC_READ, 7, OPEN_EXISTING, 0);
        assert!(handle >= 3, "last_error={}", fs.last_error());
        let mut buf = [0u8; 16];
        let (ok, read) = fs.read_file(handle, &mut buf);
        assert_eq!(ok, 1);
        assert_eq!(&buf[..read as usize], b"first");
        assert_eq!(fs.close_handle(handle), 1);

        // Host-side update is observed on the next open (no preload).
        std::fs::write(readonly_dir.join("data.txt"), b"updated").unwrap();
        let handle = fs.create_file(&wide("/in/data.txt"), GENERIC_READ, 7, OPEN_EXISTING, 0);
        assert!(handle >= 3);
        let (ok, read) = fs.read_file(handle, &mut buf);
        assert_eq!(ok, 1);
        assert_eq!(&buf[..read as usize], b"updated");

        // Handle-level write on a read-only mapping is refused, including after DuplicateHandle.
        let (ok, _) = fs.write_file(handle, b"nope");
        assert_eq!(ok, 0);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        let dup = fs
            .duplicate_handle(-1, handle, -1, 0, 0, DUPLICATE_SAME_ACCESS)
            .unwrap();
        let (ok, _) = fs.write_file(dup, b"nope");
        assert_eq!(ok, 0);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(fs.reopen_file(dup, SYNCHRONIZE | FILE_WRITE_DATA, 7, 0), -1);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(fs.close_handle(dup), 1);
        assert_eq!(fs.close_handle(handle), 1);

        // Path-level writes to the read-only mapping are refused.
        assert_eq!(
            fs.create_file(&wide("/in/new.txt"), GENERIC_WRITE, 7, CREATE_NEW, 0),
            -1
        );
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(fs.delete_file(&wide("/in/data.txt")), 0);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(fs.create_directory(&wide("/in/sub")), 0);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(
            std::fs::read(readonly_dir.join("data.txt")).unwrap(),
            b"updated"
        );

        // Permitted writes inside `/out` update the mapped host directory.
        let out_handle = fs.create_file(&wide("/out/result.txt"), GENERIC_WRITE, 7, CREATE_NEW, 0);
        assert!(out_handle >= 3, "last_error={}", fs.last_error());
        let (ok, written) = fs.write_file(out_handle, b"hello");
        assert_eq!((ok, written), (1, 5));
        assert_eq!(fs.close_handle(out_handle), 1);
        assert_eq!(
            std::fs::read(readwrite_dir.join("result.txt")).unwrap(),
            b"hello"
        );

        // Host paths and parent escapes cannot reach `outside.txt`.
        let host_abs = outside_file.to_str().unwrap();
        for escaped in [
            host_abs,
            "/out/../outside.txt",
            "/outside.txt",
            "../outside.txt",
        ] {
            assert_eq!(
                fs.create_file(&wide(escaped), GENERIC_READ, 7, OPEN_EXISTING, 0),
                -1,
                "{escaped}"
            );
            assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED, "{escaped}");
        }

        // Cross-mapping rename is refused with ERROR_NOT_SAME_DEVICE.
        assert_eq!(
            fs.move_file_ex(&wide("/out/result.txt"), &wide("/in/moved.txt"), 1),
            0
        );
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);

        // Forged handle returns ERROR_INVALID_HANDLE.
        let (ok, _) = fs.read_file(999, &mut buf);
        assert_eq!(ok, 0);
        assert_eq!(fs.last_error(), ERROR_INVALID_HANDLE);
    }

    #[test]
    fn mount_root_cannot_be_deleted_and_final_path_never_leaks_host_path() {
        let temp = TemporaryDirectory::create("windows-mapped-root", false).unwrap();
        let root = temp.path().join("workspace");
        std::fs::create_dir(&root).unwrap();
        std::fs::write(root.join("note.txt"), b"hi").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&root, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = WindowsFilesystem::mapped(grants);

        assert_eq!(fs.remove_directory(&wide("/")), 0);
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);

        let handle = fs.create_file(&wide("note.txt"), GENERIC_READ, 7, OPEN_EXISTING, 0);
        assert!(handle >= 3);
        let mut path_buf = [0u16; 64];
        let count = fs.get_final_path_name_by_handle(handle, &mut path_buf);
        let returned = String::from_utf16(&path_buf[..count as usize]).unwrap();
        assert_eq!(returned, "/note.txt");
        assert_eq!(fs.close_handle(handle), 1);
    }

    #[test]
    fn cross_mapping_rename_between_writable_roots_is_refused() {
        let temp = TemporaryDirectory::create("windows-mapped-xdev", false).unwrap();
        let left = temp.path().join("left");
        let right = temp.path().join("right");
        std::fs::create_dir(&left).unwrap();
        std::fs::create_dir(&right).unwrap();
        std::fs::write(left.join("a.txt"), b"x").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&left, "/a", DirectoryAccess::ReadWrite)
            .unwrap();
        grants
            .grant(&right, "/b", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = WindowsFilesystem::mapped(grants);

        assert_eq!(fs.move_file_ex(&wide("/a/a.txt"), &wide("/b/a.txt"), 1), 0);
        assert_eq!(fs.last_error(), ERROR_NOT_SAME_DEVICE);
        assert!(left.join("a.txt").exists());
        assert!(!right.join("a.txt").exists());
    }

    #[test]
    fn ntfs_junction_inside_mapped_directory_cannot_escape_the_grant() {
        let temp = TemporaryDirectory::create("windows-mapped-junction", false).unwrap();
        let granted = temp.path().join("granted");
        let outside = temp.path().join("outside");
        std::fs::create_dir(&granted).unwrap();
        std::fs::create_dir(&outside).unwrap();
        std::fs::write(outside.join("secret.txt"), b"outside").unwrap();
        let junction = granted.join("escape");
        let mklink = std::process::Command::new("cmd")
            .args(["/C", "mklink", "/J"])
            .arg(&junction)
            .arg(&outside)
            .output()
            .unwrap();
        assert!(
            mklink.status.success(),
            "mklink /J failed: {}",
            String::from_utf8_lossy(&mklink.stderr)
        );

        let mut grants = DirectoryMappings::default();
        grants
            .grant(&granted, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = WindowsFilesystem::mapped(grants);

        // Traversing through the junction to an outside file is refused.
        assert_eq!(
            fs.create_file(
                &wide("/escape/secret.txt"),
                GENERIC_READ,
                7,
                OPEN_EXISTING,
                0
            ),
            -1
        );
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        // Creating a file through the junction is refused and never touches `outside`.
        assert_eq!(
            fs.create_file(
                &wide("/escape/injected.txt"),
                GENERIC_WRITE,
                7,
                CREATE_NEW,
                0
            ),
            -1
        );
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert!(!outside.join("injected.txt").exists());
        // Opening the junction itself without metadata-only reparse inspection is refused.
        assert_eq!(
            fs.create_file(
                &wide("/escape"),
                GENERIC_READ,
                7,
                OPEN_EXISTING,
                FILE_FLAG_BACKUP_SEMANTICS
            ),
            -1
        );
        assert_eq!(fs.last_error(), ERROR_ACCESS_DENIED);
        assert_eq!(
            std::fs::read(outside.join("secret.txt")).unwrap(),
            b"outside"
        );
    }
}

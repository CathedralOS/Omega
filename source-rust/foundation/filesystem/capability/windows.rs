// Windows handle-relative backend for `capability::fs`, walking components via
// `NtCreateFile(RootDirectory = parent)` and running leaf NT/Win32 handle calls.

use super::fs::{
    DirBuilder, FollowSymlinks, MAX_SYMLINK_HOPS, OpenOptions, ScannedEntryKind, ValidatedPath,
    push_confined_symlink_target, validate_relative_path,
};
use std::collections::VecDeque;
use std::ffi::{OsStr, OsString, c_void};
use std::io;
use std::os::windows::ffi::{OsStrExt, OsStringExt};
use std::os::windows::io::{
    AsHandle, AsRawHandle, BorrowedHandle, FromRawHandle, OwnedHandle, RawHandle,
};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

// @Volatile: NT/Win32 status codes, access masks, info classes, and `#[repr(C)]`
// layouts below must stay in sync with `winternl.h`, `ntifs.h`, and `fileapi.h`.
type NtStatus = i32;

const INVALID_HANDLE_VALUE: RawHandle = -1isize as RawHandle;

const OBJ_CASE_INSENSITIVE: u32 = 0x0000_0040;

const DELETE: u32 = 0x0001_0000;
const SYNCHRONIZE: u32 = 0x0010_0000;
const FILE_LIST_DIRECTORY: u32 = 0x0000_0001;
const FILE_READ_DATA: u32 = 0x0000_0001;
const FILE_WRITE_DATA: u32 = 0x0000_0002;
const FILE_APPEND_DATA: u32 = 0x0000_0004;
const FILE_READ_EA: u32 = 0x0000_0008;
const FILE_WRITE_EA: u32 = 0x0000_0010;
const FILE_TRAVERSE: u32 = 0x0000_0020;
const FILE_READ_ATTRIBUTES: u32 = 0x0000_0080;
const FILE_WRITE_ATTRIBUTES: u32 = 0x0000_0100;
const READ_CONTROL: u32 = 0x0002_0000;

const FILE_GENERIC_READ: u32 =
    READ_CONTROL | FILE_READ_DATA | FILE_READ_ATTRIBUTES | FILE_READ_EA | SYNCHRONIZE;
const FILE_GENERIC_WRITE: u32 = READ_CONTROL
    | FILE_WRITE_DATA
    | FILE_WRITE_ATTRIBUTES
    | FILE_WRITE_EA
    | FILE_APPEND_DATA
    | SYNCHRONIZE;

const FILE_SHARE_ALL: u32 = 0x0000_0007; // READ | WRITE | DELETE

const FILE_ATTRIBUTE_READONLY: u32 = 0x0000_0001;
const FILE_ATTRIBUTE_DIRECTORY: u32 = 0x0000_0010;
const FILE_ATTRIBUTE_NORMAL: u32 = 0x0000_0080;
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;

const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const OPEN_EXISTING: u32 = 3;

const FILE_OPEN: u32 = 0x0000_0001;
const FILE_CREATE: u32 = 0x0000_0002;
const FILE_OPEN_IF: u32 = 0x0000_0003;

const FILE_DIRECTORY_FILE: u32 = 0x0000_0001;
const FILE_WRITE_THROUGH: u32 = 0x0000_0002;
const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x0000_0020;
const FILE_NON_DIRECTORY_FILE: u32 = 0x0000_0040;
const FILE_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

const DUPLICATE_SAME_ACCESS: u32 = 0x0000_0002;

const FILE_BASIC_INFO: i32 = 0;
const FILE_DISPOSITION_INFO: i32 = 4;
const FILE_DISPOSITION_INFO_EX: i32 = 21;

const NT_FILE_RENAME_INFORMATION: i32 = 10;
const NT_FILE_LINK_INFORMATION: i32 = 11;
const NT_FILE_RENAME_INFORMATION_EX: i32 = 65;

const FILE_RENAME_REPLACE_IF_EXISTS: u32 = 0x0000_0001;
const FILE_RENAME_POSIX_SEMANTICS: u32 = 0x0000_0002;
const FILE_RENAME_IGNORE_READONLY_ATTRIBUTE: u32 = 0x0000_0040;

const FILE_DISPOSITION_DELETE: u32 = 0x0000_0001;
const FILE_DISPOSITION_POSIX_SEMANTICS: u32 = 0x0000_0002;
const FILE_DISPOSITION_IGNORE_READONLY_ATTRIBUTE: u32 = 0x0000_0010;

const FILE_ID_FULL_DIRECTORY_INFORMATION_CLASS: i32 = 38;
const STATUS_NO_MORE_FILES: NtStatus = 0x8000_0006u32 as NtStatus;

const FSCTL_GET_REPARSE_POINT: u32 = 0x0009_00A8;
const IO_REPARSE_TAG_MOUNT_POINT: u32 = 0xA000_0003;
const IO_REPARSE_TAG_SYMLINK: u32 = 0xA000_000C;
const SYMLINK_FLAG_RELATIVE: u32 = 0x0000_0001;

const WINDOWS_EPOCH_TO_UNIX_SECS: u64 = 11_644_473_600;

#[repr(C)]
struct UnicodeString {
    length: u16,
    maximum_length: u16,
    buffer: *mut u16,
}

#[repr(C)]
struct ObjectAttributes {
    length: u32,
    root_directory: RawHandle,
    object_name: *mut UnicodeString,
    attributes: u32,
    security_descriptor: *mut c_void,
    security_quality_of_service: *mut c_void,
}

#[repr(C)]
struct IoStatusBlock {
    status_or_pointer: usize,
    information: usize,
}

#[repr(C)]
struct ByHandleFileInformation {
    file_attributes: u32,
    creation_time: [u32; 2],
    last_access_time: [u32; 2],
    last_write_time: [u32; 2],
    volume_serial_number: u32,
    file_size_high: u32,
    file_size_low: u32,
    number_of_links: u32,
    file_index_high: u32,
    file_index_low: u32,
}

#[repr(C)]
struct FileBasicInfo {
    creation_time: i64,
    last_access_time: i64,
    last_write_time: i64,
    change_time: i64,
    file_attributes: u32,
}

#[repr(C)]
struct FileDispositionInfo {
    delete_file: u8,
}

#[repr(C)]
struct FileDispositionInfoEx {
    flags: u32,
}

#[repr(C)]
struct FileRenameOrLinkInfo {
    flags_or_replace: u32,
    root_directory: RawHandle,
    file_name_length: u32,
    file_name: [u16; 1],
}

#[repr(C)]
struct FileIdFullDirectoryInformation {
    next_entry_offset: u32,
    file_index: u32,
    creation_time: i64,
    last_access_time: i64,
    last_write_time: i64,
    change_time: i64,
    end_of_file: i64,
    allocation_size: i64,
    file_attributes: u32,
    file_name_length: u32,
    ea_size: u32,
    _padding: u32,
    file_id: i64,
    file_name: [u16; 1],
}

const _: () = {
    assert!(std::mem::align_of::<FileIdFullDirectoryInformation>() == 8);
    assert!(std::mem::offset_of!(FileIdFullDirectoryInformation, file_id) == 72);
    assert!(std::mem::offset_of!(FileIdFullDirectoryInformation, file_name) == 80);
};

#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtCreateFile(
        file_handle: *mut RawHandle,
        desired_access: u32,
        object_attributes: *mut ObjectAttributes,
        io_status_block: *mut IoStatusBlock,
        allocation_size: *mut i64,
        file_attributes: u32,
        share_access: u32,
        create_disposition: u32,
        create_options: u32,
        ea_buffer: *mut c_void,
        ea_length: u32,
    ) -> NtStatus;

    fn NtQueryDirectoryFile(
        file_handle: RawHandle,
        event: RawHandle,
        apc_routine: *mut c_void,
        apc_context: *mut c_void,
        io_status_block: *mut IoStatusBlock,
        file_information: *mut c_void,
        length: u32,
        file_information_class: i32,
        return_single_entry: u8,
        file_name: *mut UnicodeString,
        restart_scan: u8,
    ) -> NtStatus;

    fn NtSetInformationFile(
        file_handle: RawHandle,
        io_status_block: *mut IoStatusBlock,
        file_information: *const c_void,
        length: u32,
        file_information_class: i32,
    ) -> NtStatus;

    fn RtlNtStatusToDosError(status: NtStatus) -> u32;
}

unsafe extern "system" {
    fn CreateFileW(
        file_name: *const u16,
        desired_access: u32,
        share_mode: u32,
        security_attributes: *mut c_void,
        creation_disposition: u32,
        flags_and_attributes: u32,
        template_file: RawHandle,
    ) -> RawHandle;

    fn GetFileInformationByHandle(
        file: RawHandle,
        information: *mut ByHandleFileInformation,
    ) -> i32;

    fn SetFileInformationByHandle(
        file: RawHandle,
        file_information_class: i32,
        file_information: *const c_void,
        buffer_size: u32,
    ) -> i32;

    fn DeviceIoControl(
        device: RawHandle,
        io_control_code: u32,
        in_buffer: *const c_void,
        in_buffer_size: u32,
        out_buffer: *mut c_void,
        out_buffer_size: u32,
        bytes_returned: *mut u32,
        overlapped: *mut c_void,
    ) -> i32;

    fn DuplicateHandle(
        source_process_handle: RawHandle,
        source_handle: RawHandle,
        target_process_handle: RawHandle,
        target_handle: *mut RawHandle,
        desired_access: u32,
        inherit_handle: i32,
        options: u32,
    ) -> i32;

    fn GetCurrentProcess() -> RawHandle;

    fn GetFinalPathNameByHandleW(
        file: RawHandle,
        file_path: *mut u16,
        file_path_len: u32,
        flags: u32,
    ) -> u32;
}

fn ntstatus_to_io_error(status: NtStatus) -> io::Error {
    // SAFETY: Pure status-code conversion table lookup in ntdll.
    let dos = unsafe { RtlNtStatusToDosError(status) };
    io::Error::from_raw_os_error(dos as i32)
}

fn encode_wide_component(name: &OsStr) -> io::Result<Vec<u16>> {
    let wide: Vec<u16> = name.encode_wide().collect();
    if wide.is_empty()
        || wide.iter().any(|&unit| {
            unit == 0 || unit == b'/' as u16 || unit == b'\\' as u16 || unit == b':' as u16
        })
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid Windows path component",
        ));
    }
    Ok(wide)
}

fn nt_create_relative(
    root: RawHandle,
    wide_name: &[u16],
    desired_access: u32,
    file_attributes: u32,
    create_disposition: u32,
    create_options: u32,
) -> io::Result<OwnedHandle> {
    let byte_length = u16::try_from(wide_name.len().saturating_mul(2)).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "path component exceeds UNICODE_STRING",
        )
    })?;
    let mut unicode = UnicodeString {
        length: byte_length,
        maximum_length: byte_length,
        buffer: if wide_name.is_empty() {
            std::ptr::null_mut()
        } else {
            wide_name.as_ptr().cast_mut()
        },
    };
    let mut attrs = ObjectAttributes {
        length: std::mem::size_of::<ObjectAttributes>() as u32,
        root_directory: root,
        object_name: &raw mut unicode,
        attributes: OBJ_CASE_INSENSITIVE,
        security_descriptor: std::ptr::null_mut(),
        security_quality_of_service: std::ptr::null_mut(),
    };
    let mut io_status_block = IoStatusBlock {
        status_or_pointer: 0,
        information: 0,
    };
    let mut handle: RawHandle = std::ptr::null_mut();
    // SAFETY: All pointers reference live stack variables for the duration of `NtCreateFile`.
    let status = unsafe {
        NtCreateFile(
            &raw mut handle,
            desired_access,
            &raw mut attrs,
            &raw mut io_status_block,
            std::ptr::null_mut(),
            file_attributes,
            FILE_SHARE_ALL,
            create_disposition,
            create_options,
            std::ptr::null_mut(),
            0,
        )
    };
    if status < 0 {
        return Err(ntstatus_to_io_error(status));
    }
    // SAFETY: `NtCreateFile` succeeded and returned a fresh owned handle.
    Ok(unsafe { OwnedHandle::from_raw_handle(handle) })
}

fn info_by_handle(handle: RawHandle) -> io::Result<ByHandleFileInformation> {
    let mut info = ByHandleFileInformation {
        file_attributes: 0,
        creation_time: [0; 2],
        last_access_time: [0; 2],
        last_write_time: [0; 2],
        volume_serial_number: 0,
        file_size_high: 0,
        file_size_low: 0,
        number_of_links: 0,
        file_index_high: 0,
        file_index_low: 0,
    };
    // SAFETY: `handle` is live and `info` is writable storage.
    if unsafe { GetFileInformationByHandle(handle, &raw mut info) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(info)
}

fn dup_handle(handle: RawHandle) -> io::Result<OwnedHandle> {
    let mut duplicate_handle: RawHandle = std::ptr::null_mut();
    // SAFETY: Duplicates `handle` within the current process.
    let proc = unsafe { GetCurrentProcess() };
    let duplicate_succeeded = unsafe {
        DuplicateHandle(
            proc,
            handle,
            proc,
            &raw mut duplicate_handle,
            0,
            0,
            DUPLICATE_SAME_ACCESS,
        )
    };
    if duplicate_succeeded == 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `duplicate_handle` is a freshly duplicated handle owned by this call.
    Ok(unsafe { OwnedHandle::from_raw_handle(duplicate_handle) })
}

fn filetime_to_system_time(ft: [u32; 2]) -> io::Result<SystemTime> {
    let ticks = (u64::from(ft[1]) << 32) | u64::from(ft[0]);
    let secs = ticks / 10_000_000;
    let nanos = ((ticks % 10_000_000) * 100) as u32;
    if secs >= WINDOWS_EPOCH_TO_UNIX_SECS {
        UNIX_EPOCH
            .checked_add(Duration::new(secs - WINDOWS_EPOCH_TO_UNIX_SECS, nanos))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "mtime overflow"))
    } else {
        let diff_secs = WINDOWS_EPOCH_TO_UNIX_SECS - secs;
        let sub = if nanos == 0 {
            Duration::new(diff_secs, 0)
        } else {
            Duration::new(diff_secs - 1, 1_000_000_000 - nanos)
        };
        UNIX_EPOCH
            .checked_sub(sub)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "mtime underflow"))
    }
}

fn set_readonly_on_handle(handle: RawHandle, readonly: bool) -> io::Result<()> {
    let info = info_by_handle(handle)?;
    let mut attrs = info.file_attributes;
    if readonly {
        attrs |= FILE_ATTRIBUTE_READONLY;
    } else {
        attrs &= !FILE_ATTRIBUTE_READONLY;
        if attrs == 0 {
            attrs = FILE_ATTRIBUTE_NORMAL;
        }
    }
    let basic = FileBasicInfo {
        creation_time: 0,
        last_access_time: 0,
        last_write_time: 0,
        change_time: 0,
        file_attributes: attrs,
    };
    // SAFETY: `handle` is live and `basic` is initialized `FileBasicInfo`.
    if unsafe {
        SetFileInformationByHandle(
            handle,
            FILE_BASIC_INFO,
            (&raw const basic).cast::<c_void>(),
            std::mem::size_of::<FileBasicInfo>() as u32,
        )
    } == 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

// Prefer `FILE_DISPOSITION_INFO_EX` with POSIX semantics so unlinked names
// disappear immediately even while handles remain open; fall back to legacy
// `FILE_DISPOSITION_INFO` on filesystems that do not support the Ex class.
fn delete_handle(handle: RawHandle) -> io::Result<()> {
    let disposition = FileDispositionInfoEx {
        flags: FILE_DISPOSITION_DELETE
            | FILE_DISPOSITION_POSIX_SEMANTICS
            | FILE_DISPOSITION_IGNORE_READONLY_ATTRIBUTE,
    };
    // SAFETY: `handle` is live and `disposition` is initialized `FileDispositionInfoEx`.
    if unsafe {
        SetFileInformationByHandle(
            handle,
            FILE_DISPOSITION_INFO_EX,
            (&raw const disposition).cast::<c_void>(),
            std::mem::size_of::<FileDispositionInfoEx>() as u32,
        )
    } != 0
    {
        return Ok(());
    }
    let basic = FileDispositionInfo { delete_file: 1 };
    // SAFETY: `handle` is live and `basic` is initialized `FileDispositionInfo`.
    if unsafe {
        SetFileInformationByHandle(
            handle,
            FILE_DISPOSITION_INFO,
            (&raw const basic).cast::<c_void>(),
            std::mem::size_of::<FileDispositionInfo>() as u32,
        )
    } == 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn rename_or_link_handle(
    handle: RawHandle,
    class: i32,
    flags_or_replace: u32,
    destination_parent: RawHandle,
    destination_leaf: &[u16],
) -> io::Result<()> {
    let name_offset = std::mem::offset_of!(FileRenameOrLinkInfo, file_name);
    let name_bytes = destination_leaf
        .len()
        .checked_mul(2)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "path name length overflow"))?;
    let name_bytes_u32 = u32::try_from(name_bytes)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "path name exceeds u32"))?;
    let total_size = name_offset
        .checked_add(name_bytes)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "rename buffer size overflow"))?
        .max(std::mem::size_of::<FileRenameOrLinkInfo>());
    let total_size_u32 = u32::try_from(total_size)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "rename buffer exceeds u32"))?;
    let mut information_buffer = vec![0u64; total_size.div_ceil(8)];
    let information_bytes = information_buffer.as_mut_ptr().cast::<u8>();
    // SAFETY: `information_buffer` is 8-byte aligned and at least `size_of::<FileRenameOrLinkInfo>()` bytes.
    unsafe {
        let info = &mut *information_bytes.cast::<FileRenameOrLinkInfo>();
        info.flags_or_replace = flags_or_replace;
        info.root_directory = destination_parent;
        info.file_name_length = name_bytes_u32;
        std::ptr::copy_nonoverlapping(
            destination_leaf.as_ptr().cast::<u8>(),
            information_bytes.add(name_offset),
            name_bytes,
        );
    }
    let mut io_status_block = IoStatusBlock {
        status_or_pointer: 0,
        information: 0,
    };
    // SAFETY: `handle` is live and `information_buffer` holds a valid `FILE_RENAME_INFORMATION(_EX)` or `FILE_LINK_INFORMATION`.
    let status = unsafe {
        NtSetInformationFile(
            handle,
            &raw mut io_status_block,
            information_bytes.cast::<c_void>(),
            total_size_u32,
            class,
        )
    };
    if status < 0 {
        return Err(ntstatus_to_io_error(status));
    }
    Ok(())
}

fn symlink_refused() -> io::Error {
    io::Error::new(
        io::ErrorKind::PermissionDenied,
        "symbolic link or reparse point rejected",
    )
}

fn read_reparse_target_from_handle(
    handle: RawHandle,
    require_relative_symlink: bool,
) -> io::Result<PathBuf> {
    let mut reparse_buffer = vec![0u8; 16 * 1024];
    let mut returned_byte_count = 0u32;
    // SAFETY: `handle` is live and `reparse_buffer` is a 16 KiB output buffer (max reparse data size).
    if unsafe {
        DeviceIoControl(
            handle,
            FSCTL_GET_REPARSE_POINT,
            std::ptr::null(),
            0,
            reparse_buffer.as_mut_ptr().cast::<c_void>(),
            reparse_buffer.len() as u32,
            &raw mut returned_byte_count,
            std::ptr::null_mut(),
        )
    } == 0
    {
        return Err(io::Error::last_os_error());
    }
    let reparse_byte_count = returned_byte_count as usize;
    if reparse_byte_count < 16 || reparse_byte_count > reparse_buffer.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid reparse point buffer length",
        ));
    }
    let tag = u32::from_le_bytes(reparse_buffer[0..4].try_into().unwrap());
    let (substitute_name_offset, substitute_name_byte_count, path_bytes_offset) = match tag {
        IO_REPARSE_TAG_SYMLINK if reparse_byte_count >= 20 => {
            if require_relative_symlink {
                let flags = u32::from_le_bytes(reparse_buffer[16..20].try_into().unwrap());
                if flags & SYMLINK_FLAG_RELATIVE == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        "symbolic link escapes capability directory",
                    ));
                }
            }
            let name_offset =
                u16::from_le_bytes(reparse_buffer[8..10].try_into().unwrap()) as usize;
            let name_byte_count =
                u16::from_le_bytes(reparse_buffer[10..12].try_into().unwrap()) as usize;
            (name_offset, name_byte_count, 20usize)
        }
        IO_REPARSE_TAG_MOUNT_POINT => {
            if require_relative_symlink {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "symbolic link escapes capability directory",
                ));
            }
            let name_offset =
                u16::from_le_bytes(reparse_buffer[8..10].try_into().unwrap()) as usize;
            let name_byte_count =
                u16::from_le_bytes(reparse_buffer[10..12].try_into().unwrap()) as usize;
            (name_offset, name_byte_count, 16usize)
        }
        _ => {
            if require_relative_symlink {
                return Err(symlink_refused());
            }
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "reparse point is not a symbolic link or mount point",
            ));
        }
    };
    let start = path_bytes_offset
        .checked_add(substitute_name_offset)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "reparse offset overflow"))?;
    let end = start
        .checked_add(substitute_name_byte_count)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "reparse bounds overflow"))?;
    if end > reparse_byte_count || !substitute_name_byte_count.is_multiple_of(2) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "reparse target bounds exceed buffer",
        ));
    }
    let words: Vec<u16> = reparse_buffer[start..end]
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u16::from_le_bytes(*pair))
        .collect();
    if require_relative_symlink {
        return Ok(PathBuf::from(OsString::from_wide(&words)));
    }
    // Strip the NT object-manager `\??\` prefix when present so callers see
    // a normal Win32/relative link target.
    let trimmed = words
        .strip_prefix(&[b'\\' as u16, b'?' as u16, b'?' as u16, b'\\' as u16])
        .unwrap_or(&words);
    Ok(PathBuf::from(OsString::from_wide(trimmed)))
}

enum LeafOutcome<T> {
    Done(T),
    Symlink(PathBuf),
}

fn resolve_confined_from<T>(
    root_handle: RawHandle,
    path: &Path,
    mut on_dot: impl FnMut(RawHandle) -> io::Result<T>,
    mut on_leaf: impl FnMut(RawHandle, &[u16]) -> io::Result<LeafOutcome<T>>,
) -> io::Result<T> {
    let mut queue = match validate_relative_path(path)? {
        ValidatedPath::Dot => return on_dot(root_handle),
        ValidatedPath::Relative {
            parents,
            leaf,
            trailing_directory,
        } => {
            let mut queue =
                VecDeque::with_capacity(parents.len() + 1 + usize::from(trailing_directory));
            for part in parents {
                queue.push_back(part.to_os_string());
            }
            queue.push_back(leaf.to_os_string());
            if trailing_directory {
                queue.push_back(OsString::from("."));
            }
            queue
        }
    };

    let mut directory_stack: Vec<OwnedHandle> = Vec::new();
    let mut symlinks_followed = 0usize;
    loop {
        let current_handle = directory_stack
            .last()
            .map_or(root_handle, |handle| handle.as_raw_handle());
        let Some(part) = queue.pop_front() else {
            return on_dot(current_handle);
        };
        if part == "." {
            continue;
        }
        if part == ".." {
            if directory_stack.pop().is_none() {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "symbolic link escapes capability directory",
                ));
            }
            continue;
        }
        let wide = encode_wide_component(&part)?;
        if !queue.is_empty() {
            let child = nt_create_relative(
                current_handle,
                &wide,
                FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                0,
                FILE_OPEN,
                FILE_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
            )?;
            let info = info_by_handle(child.as_raw_handle())?;
            if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                symlinks_followed += 1;
                if symlinks_followed > MAX_SYMLINK_HOPS {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "too many levels of symbolic links",
                    ));
                }
                let target = read_reparse_target_from_handle(child.as_raw_handle(), true)?;
                push_confined_symlink_target(&target, &mut queue)?;
                continue;
            }
            if info.file_attributes & FILE_ATTRIBUTE_DIRECTORY == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "path component is not a directory",
                ));
            }
            directory_stack.push(child);
        } else {
            match on_leaf(current_handle, &wide)? {
                LeafOutcome::Done(value) => return Ok(value),
                LeafOutcome::Symlink(target) => {
                    symlinks_followed += 1;
                    if symlinks_followed > MAX_SYMLINK_HOPS {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "too many levels of symbolic links",
                        ));
                    }
                    push_confined_symlink_target(&target, &mut queue)?;
                }
            }
        }
    }
}

fn open_confined_directory(root_handle: RawHandle, path: &Path) -> io::Result<OwnedHandle> {
    resolve_confined_from(root_handle, path, dup_handle, |parent, wide| {
        let handle = nt_create_relative(
            parent,
            wide,
            FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let info = info_by_handle(handle.as_raw_handle())?;
        if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            let target = read_reparse_target_from_handle(handle.as_raw_handle(), true)?;
            return Ok(LeafOutcome::Symlink(target));
        }
        if info.file_attributes & FILE_ATTRIBUTE_DIRECTORY == 0 {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "path component is not a directory",
            ));
        }
        Ok(LeafOutcome::Done(handle))
    })
}

fn build_open_parameters(options: &OpenOptions) -> io::Result<(u32, u32, u32, bool)> {
    let mut access = SYNCHRONIZE | FILE_READ_ATTRIBUTES;
    if options.read {
        access |= FILE_GENERIC_READ;
    }
    if options.write {
        access |= FILE_GENERIC_WRITE;
    } else if options.append {
        access |= READ_CONTROL | FILE_APPEND_DATA | FILE_WRITE_ATTRIBUTES | FILE_WRITE_EA;
    }
    if !options.read && !options.write && !options.append {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "open options must specify read or write",
        ));
    }

    // Always open with `FILE_OPEN_REPARSE_POINT` and defer truncation until we
    // verify the opened handle is not a reparse point.
    let defer_truncate = options.truncate;
    let disposition = if options.create_new {
        FILE_CREATE
    } else if options.create {
        FILE_OPEN_IF
    } else {
        FILE_OPEN
    };

    let mut create_options =
        FILE_SYNCHRONOUS_IO_NONALERT | FILE_NON_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT;
    if options.sync {
        create_options |= FILE_WRITE_THROUGH;
    }
    Ok((access, disposition, create_options, defer_truncate))
}

fn open_with_confined(
    root_handle: RawHandle,
    path: &Path,
    options: &OpenOptions,
) -> io::Result<std::fs::File> {
    let (access, disposition, create_options, defer_truncate) = build_open_parameters(options)?;
    resolve_confined_from(
        root_handle,
        path,
        |_directory_handle| {
            Err(io::Error::new(
                io::ErrorKind::IsADirectory,
                "cannot open directory as a file",
            ))
        },
        |parent, wide| {
            let handle = nt_create_relative(
                parent,
                wide,
                access,
                FILE_ATTRIBUTE_NORMAL,
                disposition,
                create_options,
            )?;
            let info = info_by_handle(handle.as_raw_handle())?;
            if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                let target = read_reparse_target_from_handle(handle.as_raw_handle(), true)?;
                return Ok(LeafOutcome::Symlink(target));
            }
            let file = std::fs::File::from(handle);
            if defer_truncate {
                file.set_len(0)?;
            }
            Ok(LeafOutcome::Done(file))
        },
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct FileTypeInner {
    is_dir: bool,
    is_symlink: bool,
}

impl FileTypeInner {
    fn from_attributes(attrs: u32) -> Self {
        // Treat every reparse point as a symlink (not a directory) even when
        // `FILE_ATTRIBUTE_DIRECTORY` is also set (directory symlinks / junctions).
        let is_symlink = attrs & FILE_ATTRIBUTE_REPARSE_POINT != 0;
        let is_directory = !is_symlink && (attrs & FILE_ATTRIBUTE_DIRECTORY != 0);
        Self {
            is_dir: is_directory,
            is_symlink,
        }
    }

    pub(super) fn is_dir(&self) -> bool {
        self.is_dir
    }

    pub(super) fn is_file(&self) -> bool {
        !self.is_dir && !self.is_symlink
    }

    pub(super) fn is_symlink(&self) -> bool {
        self.is_symlink
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PermissionsInner {
    readonly: bool,
}

impl PermissionsInner {
    pub(super) fn readonly(&self) -> bool {
        self.readonly
    }

    pub(super) fn set_readonly(&mut self, readonly: bool) {
        self.readonly = readonly;
    }
}

#[derive(Clone, Debug)]
pub(super) struct MetadataInner {
    file_type: FileTypeInner,
    len: u64,
    attributes: u32,
    modified: Option<SystemTime>,
    volume_serial_number: Option<u32>, // `None` only when constructed via `from_just_metadata` (causes `same_identity` to fail closed).
    file_index: Option<u64>,           // `None` only when constructed via `from_just_metadata`.
    number_of_links: Option<u32>,
}

impl MetadataInner {
    fn from_handle_info(info: ByHandleFileInformation) -> Self {
        let file_length = (u64::from(info.file_size_high) << 32) | u64::from(info.file_size_low);
        let file_index = (u64::from(info.file_index_high) << 32) | u64::from(info.file_index_low);
        Self {
            file_type: FileTypeInner::from_attributes(info.file_attributes),
            len: file_length,
            attributes: info.file_attributes,
            modified: filetime_to_system_time(info.last_write_time).ok(),
            volume_serial_number: Some(info.volume_serial_number),
            file_index: Some(file_index),
            number_of_links: Some(info.number_of_links),
        }
    }

    pub(super) fn from_file(file: &std::fs::File) -> io::Result<Self> {
        Ok(Self::from_handle_info(info_by_handle(
            file.as_raw_handle(),
        )?))
    }

    pub(super) fn from_just_metadata(metadata: std::fs::Metadata) -> Self {
        let file_type = metadata.file_type();
        Self {
            file_type: FileTypeInner {
                is_dir: file_type.is_dir(),
                is_symlink: file_type.is_symlink(),
            },
            len: metadata.len(),
            attributes: std::os::windows::fs::MetadataExt::file_attributes(&metadata),
            modified: metadata.modified().ok(),
            volume_serial_number: None,
            file_index: None,
            number_of_links: None,
        }
    }

    pub(super) fn file_type(&self) -> FileTypeInner {
        self.file_type
    }

    pub(super) fn len(&self) -> u64 {
        self.len
    }

    pub(super) fn permissions(&self) -> PermissionsInner {
        PermissionsInner {
            readonly: self.attributes & FILE_ATTRIBUTE_READONLY != 0,
        }
    }

    pub(super) fn modified(&self) -> io::Result<SystemTime> {
        self.modified
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing modification time"))
    }

    pub(super) fn file_attributes(&self) -> u32 {
        self.attributes
    }

    pub(super) fn volume_serial_number(&self) -> Option<u32> {
        self.volume_serial_number
    }

    pub(super) fn file_index(&self) -> Option<u64> {
        self.file_index
    }

    pub(super) fn number_of_links(&self) -> Option<u32> {
        self.number_of_links
    }
}

pub(super) fn set_file_permissions(
    file: &std::fs::File,
    permissions: PermissionsInner,
) -> io::Result<()> {
    set_readonly_on_handle(file.as_raw_handle(), permissions.readonly())
}

pub(super) struct DirEntryInner {
    parent: Arc<OwnedHandle>,
    name: OsString,
    attributes: u32,
    listing_metadata: Option<MetadataInner>,
}

impl DirEntryInner {
    pub(super) fn file_name(&self) -> OsString {
        self.name.clone()
    }

    pub(super) fn file_type(&self) -> io::Result<FileTypeInner> {
        Ok(FileTypeInner::from_attributes(self.attributes))
    }

    pub(super) fn listing_metadata(&self) -> Option<&MetadataInner> {
        self.listing_metadata.as_ref()
    }

    pub(super) fn metadata(&self) -> io::Result<MetadataInner> {
        if let Some(metadata) = &self.listing_metadata {
            return Ok(metadata.clone());
        }
        let wide = encode_wide_component(&self.name)?;
        let handle = nt_create_relative(
            self.parent.as_raw_handle(),
            &wide,
            FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        Ok(MetadataInner::from_handle_info(info_by_handle(
            handle.as_raw_handle(),
        )?))
    }

    pub(super) fn open(&self) -> io::Result<std::fs::File> {
        let mut options = OpenOptions::new();
        options.read(true);
        open_with_confined(self.parent.as_raw_handle(), Path::new(&self.name), &options)
    }

    pub(super) fn open_dir(&self) -> io::Result<DirInner> {
        let handle = open_confined_directory(self.parent.as_raw_handle(), Path::new(&self.name))?;
        Ok(DirInner { handle })
    }
}

pub(super) struct ReadDirInner {
    entries: std::vec::IntoIter<DirEntryInner>,
}

impl Iterator for ReadDirInner {
    type Item = io::Result<DirEntryInner>;

    fn next(&mut self) -> Option<Self::Item> {
        self.entries.next().map(Ok)
    }
}

enum DirectoryHandle<'a> {
    Borrowed(BorrowedHandle<'a>),
    Owned(OwnedHandle),
}

impl DirectoryHandle<'_> {
    #[inline]
    fn as_raw_handle(&self) -> RawHandle {
        match self {
            Self::Borrowed(handle) => handle.as_raw_handle(),
            Self::Owned(handle) => handle.as_raw_handle(),
        }
    }
}

pub(super) fn recommended_retained_directory_handles() -> usize {
    4096
}

#[derive(Debug)]
pub(super) struct DirInner {
    handle: OwnedHandle,
}

impl DirInner {
    pub(super) fn open_ambient_dir(path: &Path) -> io::Result<Self> {
        let mut wide: Vec<u16> = path.as_os_str().encode_wide().collect();
        if wide.contains(&0) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "path contains an interior NUL unit",
            ));
        }
        wide.push(0);
        // SAFETY: `wide` is NUL-terminated UTF-16.
        let raw = unsafe {
            CreateFileW(
                wide.as_ptr(),
                FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                FILE_SHARE_ALL,
                std::ptr::null_mut(),
                OPEN_EXISTING,
                FILE_FLAG_BACKUP_SEMANTICS,
                std::ptr::null_mut(),
            )
        };
        if raw == INVALID_HANDLE_VALUE || raw.is_null() {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `raw` is a valid freshly opened handle.
        let handle = unsafe { OwnedHandle::from_raw_handle(raw) };
        let info = info_by_handle(handle.as_raw_handle())?;
        if info.file_attributes & FILE_ATTRIBUTE_DIRECTORY == 0 {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "path is not a directory",
            ));
        }
        Ok(Self { handle })
    }

    pub(super) fn try_clone(&self) -> io::Result<Self> {
        Ok(Self {
            handle: dup_handle(self.handle.as_raw_handle())?,
        })
    }

    pub(super) fn sync_all(&self) -> io::Result<()> {
        Ok(())
    }

    fn open_child_directory_without_following_links(
        parent: RawHandle,
        name: &OsStr,
    ) -> io::Result<OwnedHandle> {
        let wide = encode_wide_component(name)?;
        let open_options =
            FILE_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT;
        let handle = nt_create_relative(
            parent,
            &wide,
            FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            open_options,
        )?;
        let info = info_by_handle(handle.as_raw_handle())?;
        if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return Err(symlink_refused());
        }
        if info.file_attributes & FILE_ATTRIBUTE_DIRECTORY == 0 {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "path component is not a directory",
            ));
        }
        Ok(handle)
    }

    fn walk_parents(&self, parents: &[&OsStr]) -> io::Result<DirectoryHandle<'_>> {
        let mut current = DirectoryHandle::Borrowed(self.handle.as_handle());
        for part in parents {
            current = DirectoryHandle::Owned(Self::open_child_directory_without_following_links(
                current.as_raw_handle(),
                part,
            )?);
        }
        Ok(current)
    }

    pub(super) fn open_dir(&self, path: &Path, follow: FollowSymlinks) -> io::Result<Self> {
        if follow == FollowSymlinks::Yes {
            let handle = open_confined_directory(self.handle.as_raw_handle(), path)?;
            return Ok(Self { handle });
        }
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.try_clone(),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => {
                let parent = self.walk_parents(&parents)?;
                let handle = Self::open_child_directory_without_following_links(
                    parent.as_raw_handle(),
                    leaf,
                )?;
                Ok(Self { handle })
            }
        }
    }

    pub(super) fn open_with(
        &self,
        path: &Path,
        options: &OpenOptions,
    ) -> io::Result<std::fs::File> {
        if options.follow == FollowSymlinks::Yes {
            return open_with_confined(self.handle.as_raw_handle(), path, options);
        }
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => {
                return Err(io::Error::new(
                    io::ErrorKind::IsADirectory,
                    "cannot open directory as a file",
                ));
            }
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        if trailing_directory {
            let _directory_handle =
                Self::open_child_directory_without_following_links(parent.as_raw_handle(), leaf)?;
            return Err(io::Error::new(
                io::ErrorKind::IsADirectory,
                "cannot open directory as a file",
            ));
        }
        let wide = encode_wide_component(leaf)?;
        let (access, disposition, create_options, defer_truncate) = build_open_parameters(options)?;
        let handle = nt_create_relative(
            parent.as_raw_handle(),
            &wide,
            access,
            FILE_ATTRIBUTE_NORMAL,
            disposition,
            create_options,
        )?;
        let info = info_by_handle(handle.as_raw_handle())?;
        if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return Err(symlink_refused());
        }
        let file = std::fs::File::from(handle);
        if defer_truncate {
            file.set_len(0)?;
        }
        Ok(file)
    }

    pub(super) fn create_dir(&self, path: &Path, builder: &DirBuilder) -> io::Result<()> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => {
                if builder.recursive {
                    Ok(())
                } else {
                    Err(io::Error::from(io::ErrorKind::AlreadyExists))
                }
            }
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => {
                if !builder.recursive {
                    let parent = self.walk_parents(&parents)?;
                    let wide = encode_wide_component(leaf)?;
                    let _ = nt_create_relative(
                        parent.as_raw_handle(),
                        &wide,
                        FILE_LIST_DIRECTORY | SYNCHRONIZE,
                        FILE_ATTRIBUTE_DIRECTORY,
                        FILE_CREATE,
                        FILE_DIRECTORY_FILE
                            | FILE_OPEN_REPARSE_POINT
                            | FILE_SYNCHRONOUS_IO_NONALERT,
                    )?;
                    return Ok(());
                }
                let mut current = DirectoryHandle::Borrowed(self.handle.as_handle());
                for part in parents.into_iter().chain(std::iter::once(leaf)) {
                    let wide = encode_wide_component(part)?;
                    match nt_create_relative(
                        current.as_raw_handle(),
                        &wide,
                        FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                        FILE_ATTRIBUTE_DIRECTORY,
                        FILE_CREATE,
                        FILE_DIRECTORY_FILE
                            | FILE_OPEN_REPARSE_POINT
                            | FILE_SYNCHRONOUS_IO_NONALERT,
                    ) {
                        Ok(created) => current = DirectoryHandle::Owned(created),
                        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                            current = DirectoryHandle::Owned(
                                Self::open_child_directory_without_following_links(
                                    current.as_raw_handle(),
                                    part,
                                )?,
                            );
                        }
                        Err(error) => return Err(error),
                    }
                }
                Ok(())
            }
        }
    }

    pub(super) fn entries(&self) -> io::Result<ReadDirInner> {
        self.entries_with_volume(None)
    }

    pub(super) fn entries_with_volume(
        &self,
        volume_serial_number: Option<u32>,
    ) -> io::Result<ReadDirInner> {
        // Reopen this directory handle with a fresh enumeration cursor via empty relative name.
        let scan_handle = nt_create_relative(
            self.handle.as_raw_handle(),
            &[],
            FILE_LIST_DIRECTORY | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_DIRECTORY_FILE | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let parent = Arc::new(dup_handle(self.handle.as_raw_handle())?);
        let mut results = Vec::new();
        let mut directory_entry_buffer = vec![0u64; 2048]; // 16 KiB aligned buffer
        let mut restart = 1u8;
        loop {
            let mut io_status_block = IoStatusBlock {
                status_or_pointer: 0,
                information: 0,
            };
            // SAFETY: `scan_handle` is live and `directory_entry_buffer` is 8-byte aligned writable storage.
            let status = unsafe {
                NtQueryDirectoryFile(
                    scan_handle.as_raw_handle(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    &raw mut io_status_block,
                    directory_entry_buffer.as_mut_ptr().cast::<c_void>(),
                    (directory_entry_buffer.len() * 8) as u32,
                    FILE_ID_FULL_DIRECTORY_INFORMATION_CLASS,
                    0,
                    std::ptr::null_mut(),
                    restart,
                )
            };
            restart = 0;
            if status == STATUS_NO_MORE_FILES {
                break;
            }
            if status < 0 {
                return Err(ntstatus_to_io_error(status));
            }
            let valid_bytes = io_status_block
                .information
                .min(directory_entry_buffer.len() * 8);
            if valid_bytes == 0 {
                break;
            }
            let base = directory_entry_buffer.as_ptr().cast::<u8>();
            let name_field_offset = std::mem::offset_of!(FileIdFullDirectoryInformation, file_name);
            let entry_align = std::mem::align_of::<FileIdFullDirectoryInformation>();
            let mut entry_byte_offset = 0usize;
            loop {
                if !entry_byte_offset.is_multiple_of(entry_align)
                    || entry_byte_offset
                        .checked_add(name_field_offset)
                        .is_none_or(|end| end > valid_bytes)
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory query entry exceeds buffer bounds",
                    ));
                }
                // SAFETY: Alignment and header bounds within `directory_entry_buffer[..valid_bytes]` are verified above.
                let entry = unsafe {
                    &*base
                        .add(entry_byte_offset)
                        .cast::<FileIdFullDirectoryInformation>()
                };
                let name_byte_length = entry.file_name_length as usize;
                if !name_byte_length.is_multiple_of(2)
                    || entry_byte_offset
                        .checked_add(name_field_offset)
                        .and_then(|start| start.checked_add(name_byte_length))
                        .is_none_or(|end| end > valid_bytes)
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory entry file name exceeds buffer bounds",
                    ));
                }
                let name_code_units = name_byte_length / 2;
                // SAFETY: `file_name` lies inside `directory_entry_buffer[..valid_bytes]` and is 2-byte aligned.
                let name_slice = unsafe {
                    std::slice::from_raw_parts(entry.file_name.as_ptr(), name_code_units)
                };
                let is_dot =
                    name_slice == [b'.' as u16] || name_slice == [b'.' as u16, b'.' as u16];
                if !is_dot {
                    // Omit cached `$I30` directory-entry metadata for subdirectories:
                    // NTFS updates a subdirectory's MFT `$STANDARD_INFORMATION`
                    // `LastWriteTime` when children are created inside it without
                    // synchronously updating the parent's `$I30` `$FILE_NAME` record,
                    // so comparing listing metadata against `GetFileInformationByHandle`
                    // triggers false `LocalSourceChanged` errors on materialized trees.
                    let listing_metadata = match volume_serial_number {
                        Some(volume)
                            if entry.file_id != 0
                                && entry.end_of_file >= 0
                                && entry.last_write_time >= 0
                                && (entry.file_attributes & FILE_ATTRIBUTE_DIRECTORY) == 0
                                && (entry.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT) == 0 =>
                        {
                            filetime_to_system_time([
                                entry.last_write_time as u32,
                                (entry.last_write_time as u64 >> 32) as u32,
                            ])
                            .ok()
                            .map(|modified| MetadataInner {
                                file_type: FileTypeInner::from_attributes(entry.file_attributes),
                                len: entry.end_of_file as u64,
                                attributes: entry.file_attributes,
                                modified: Some(modified),
                                volume_serial_number: Some(volume),
                                file_index: Some(entry.file_id as u64),
                                number_of_links: None,
                            })
                        }
                        Some(_) | None => None,
                    };
                    results.push(DirEntryInner {
                        parent: Arc::clone(&parent),
                        name: OsString::from_wide(name_slice),
                        attributes: entry.file_attributes,
                        listing_metadata,
                    });
                }
                if entry.next_entry_offset == 0 {
                    break;
                }
                entry_byte_offset = entry_byte_offset
                    .checked_add(entry.next_entry_offset as usize)
                    .ok_or_else(|| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            "directory entry offset overflow",
                        )
                    })?;
                if entry_byte_offset >= valid_bytes {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory next entry offset exceeds buffer bounds",
                    ));
                }
            }
        }
        Ok(ReadDirInner {
            entries: results.into_iter(),
        })
    }

    pub(super) fn scan_entries_with_volume<Error>(
        &mut self,
        volume_serial_number: Option<u32>,
        _rewind: bool,
        scratch_words: &mut Vec<u64>,
        mut visit: impl FnMut(&OsStr, ScannedEntryKind, Option<MetadataInner>) -> Result<(), Error>,
    ) -> Result<Result<(), Error>, io::Error> {
        const SCAN_BUFFER_WORDS: usize = (64 * 1024) / 8;
        if scratch_words.len() < SCAN_BUFFER_WORDS {
            scratch_words.resize(SCAN_BUFFER_WORDS, 0);
        }
        // `self.handle` is opened with `FILE_LIST_DIRECTORY | SYNCHRONIZE` and
        // exclusively borrowed via `&mut self`, so `restart = 1` scans directly
        // without reopening or duplicating the directory handle.
        let mut restart = 1u8;
        let buffer_bytes = scratch_words.len() * 8;
        loop {
            let mut iosb = IoStatusBlock {
                status_or_pointer: 0,
                information: 0,
            };
            // SAFETY: `self.handle` is live and exclusively borrowed, and
            // `scratch_words` is 8-byte aligned writable storage.
            let status = unsafe {
                NtQueryDirectoryFile(
                    self.handle.as_raw_handle(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    &raw mut iosb,
                    scratch_words.as_mut_ptr().cast::<c_void>(),
                    buffer_bytes as u32,
                    FILE_ID_FULL_DIRECTORY_INFORMATION_CLASS,
                    0,
                    std::ptr::null_mut(),
                    restart,
                )
            };
            restart = 0;
            if status == STATUS_NO_MORE_FILES {
                return Ok(Ok(()));
            }
            if status < 0 {
                return Err(ntstatus_to_io_error(status));
            }
            let valid_bytes = iosb.information.min(buffer_bytes);
            if valid_bytes == 0 {
                return Ok(Ok(()));
            }
            let base = scratch_words.as_ptr().cast::<u8>();
            let name_field_offset = std::mem::offset_of!(FileIdFullDirectoryInformation, file_name);
            let entry_align = std::mem::align_of::<FileIdFullDirectoryInformation>();
            let mut entry_byte_offset = 0usize;
            loop {
                if !entry_byte_offset.is_multiple_of(entry_align)
                    || entry_byte_offset
                        .checked_add(name_field_offset)
                        .is_none_or(|end| end > valid_bytes)
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory query entry exceeds buffer bounds",
                    ));
                }
                // SAFETY: Alignment and header bounds within `scratch_words[..valid_bytes]` are verified above.
                let entry = unsafe {
                    &*base
                        .add(entry_byte_offset)
                        .cast::<FileIdFullDirectoryInformation>()
                };
                let name_byte_len = entry.file_name_length as usize;
                if !name_byte_len.is_multiple_of(2)
                    || entry_byte_offset
                        .checked_add(name_field_offset)
                        .and_then(|start| start.checked_add(name_byte_len))
                        .is_none_or(|end| end > valid_bytes)
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory entry file name exceeds buffer bounds",
                    ));
                }
                let name_u16_len = name_byte_len / 2;
                // SAFETY: `file_name` lies inside `scratch_words[..valid_bytes]` and is 2-byte aligned.
                let name_slice =
                    unsafe { std::slice::from_raw_parts(entry.file_name.as_ptr(), name_u16_len) };
                let is_dot =
                    name_slice == [b'.' as u16] || name_slice == [b'.' as u16, b'.' as u16];
                if !is_dot {
                    let is_reparse = (entry.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0;
                    let is_dir = (entry.file_attributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
                    let kind = if is_reparse {
                        ScannedEntryKind::Other
                    } else if is_dir {
                        ScannedEntryKind::Directory
                    } else {
                        ScannedEntryKind::File
                    };
                    // Omit cached `$I30` directory-entry metadata for subdirectories;
                    // see `entries_with_volume` above for NTFS `$I30` vs MFT timestamp skew.
                    let listing_metadata = match volume_serial_number {
                        Some(volume)
                            if entry.file_id != 0
                                && entry.end_of_file >= 0
                                && entry.last_write_time >= 0
                                && !is_dir
                                && !is_reparse =>
                        {
                            filetime_to_system_time([
                                entry.last_write_time as u32,
                                (entry.last_write_time as u64 >> 32) as u32,
                            ])
                            .ok()
                            .map(|modified| MetadataInner {
                                file_type: FileTypeInner::from_attributes(entry.file_attributes),
                                len: entry.end_of_file as u64,
                                attributes: entry.file_attributes,
                                modified: Some(modified),
                                volume_serial_number: Some(volume),
                                file_index: Some(entry.file_id as u64),
                                number_of_links: None,
                            })
                        }
                        Some(_) | None => None,
                    };
                    let name = OsString::from_wide(name_slice);
                    if let Err(callback_error) = visit(name.as_os_str(), kind, listing_metadata) {
                        return Ok(Err(callback_error));
                    }
                }
                if entry.next_entry_offset == 0 {
                    break;
                }
                entry_byte_offset = entry_byte_offset
                    .checked_add(entry.next_entry_offset as usize)
                    .ok_or_else(|| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            "directory entry offset overflow",
                        )
                    })?;
                if entry_byte_offset >= valid_bytes {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "directory next entry offset exceeds buffer bounds",
                    ));
                }
            }
        }
    }

    pub(super) fn dir_metadata(&self) -> io::Result<MetadataInner> {
        Ok(MetadataInner::from_handle_info(info_by_handle(
            self.handle.as_raw_handle(),
        )?))
    }

    pub(super) fn symlink_metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.dir_metadata(),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => {
                let parent = self.walk_parents(&parents)?;
                if trailing_directory {
                    let directory_handle = Self::open_child_directory_without_following_links(
                        parent.as_raw_handle(),
                        leaf,
                    )?;
                    return Ok(MetadataInner::from_handle_info(info_by_handle(
                        directory_handle.as_raw_handle(),
                    )?));
                }
                let wide = encode_wide_component(leaf)?;
                let handle = nt_create_relative(
                    parent.as_raw_handle(),
                    &wide,
                    FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                    0,
                    FILE_OPEN,
                    FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
                )?;
                Ok(MetadataInner::from_handle_info(info_by_handle(
                    handle.as_raw_handle(),
                )?))
            }
        }
    }

    pub(super) fn metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        resolve_confined_from(
            self.handle.as_raw_handle(),
            path,
            |directory_handle| {
                Ok(MetadataInner::from_handle_info(info_by_handle(
                    directory_handle,
                )?))
            },
            |parent, wide| {
                let handle = nt_create_relative(
                    parent,
                    wide,
                    FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                    0,
                    FILE_OPEN,
                    FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
                )?;
                let info = info_by_handle(handle.as_raw_handle())?;
                if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                    let target = read_reparse_target_from_handle(handle.as_raw_handle(), true)?;
                    return Ok(LeafOutcome::Symlink(target));
                }
                Ok(LeafOutcome::Done(MetadataInner::from_handle_info(info)))
            },
        )
    }

    pub(super) fn set_permissions(
        &self,
        path: &Path,
        permissions: PermissionsInner,
    ) -> io::Result<()> {
        let readonly = permissions.readonly();
        resolve_confined_from(
            self.handle.as_raw_handle(),
            path,
            |directory_handle| {
                let handle = nt_create_relative(
                    directory_handle,
                    &[],
                    FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
                    0,
                    FILE_OPEN,
                    FILE_DIRECTORY_FILE | FILE_SYNCHRONOUS_IO_NONALERT,
                )?;
                set_readonly_on_handle(handle.as_raw_handle(), readonly)
            },
            |parent, wide| {
                let handle = nt_create_relative(
                    parent,
                    wide,
                    FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
                    0,
                    FILE_OPEN,
                    FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
                )?;
                let info = info_by_handle(handle.as_raw_handle())?;
                if info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                    let target = read_reparse_target_from_handle(handle.as_raw_handle(), true)?;
                    return Ok(LeafOutcome::Symlink(target));
                }
                set_readonly_on_handle(handle.as_raw_handle(), readonly)?;
                Ok(LeafOutcome::Done(()))
            },
        )
    }

    pub(super) fn remove_file(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let wide = encode_wide_component(leaf)?;
        if trailing_directory {
            let probe = nt_create_relative(
                parent.as_raw_handle(),
                &wide,
                FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                0,
                FILE_OPEN,
                FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
            )?;
            let info = info_by_handle(probe.as_raw_handle())?;
            let is_directory = (info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT == 0)
                && (info.file_attributes & FILE_ATTRIBUTE_DIRECTORY != 0);
            return Err(if is_directory {
                io::Error::new(
                    io::ErrorKind::IsADirectory,
                    "cannot remove directory with remove_file",
                )
            } else {
                io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "path component is not a directory",
                )
            });
        }
        let handle = nt_create_relative(
            parent.as_raw_handle(),
            &wide,
            DELETE | FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let info = info_by_handle(handle.as_raw_handle())?;
        if (info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT == 0)
            && (info.file_attributes & FILE_ATTRIBUTE_DIRECTORY != 0)
        {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "cannot remove directory with remove_file",
            ));
        }
        if info.file_attributes & FILE_ATTRIBUTE_READONLY != 0 {
            let _ = set_readonly_on_handle(handle.as_raw_handle(), false);
        }
        delete_handle(handle.as_raw_handle())
    }

    pub(super) fn remove_dir(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => (self.walk_parents(&parents)?, leaf),
        };
        let wide = encode_wide_component(leaf)?;
        let handle = nt_create_relative(
            parent.as_raw_handle(),
            &wide,
            DELETE | FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let info = info_by_handle(handle.as_raw_handle())?;
        if info.file_attributes & FILE_ATTRIBUTE_READONLY != 0 {
            let _ = set_readonly_on_handle(handle.as_raw_handle(), false);
        }
        delete_handle(handle.as_raw_handle())
    }

    pub(super) fn remove_dir_all(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let wide = encode_wide_component(leaf)?;
        let probe = nt_create_relative(
            parent.as_raw_handle(),
            &wide,
            FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let info = info_by_handle(probe.as_raw_handle())?;
        drop(probe);
        if (info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT == 0)
            && (info.file_attributes & FILE_ATTRIBUTE_DIRECTORY != 0)
        {
            let sub = DirInner {
                handle: Self::open_child_directory_without_following_links(
                    parent.as_raw_handle(),
                    leaf,
                )?,
            };
            sub.remove_open_dir_all()
        } else if trailing_directory {
            Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "path component is not a directory",
            ))
        } else {
            let deletion_handle = nt_create_relative(
                parent.as_raw_handle(),
                &wide,
                DELETE | FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
                0,
                FILE_OPEN,
                FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
            )?;
            let _ = set_readonly_on_handle(deletion_handle.as_raw_handle(), false);
            delete_handle(deletion_handle.as_raw_handle())
        }
    }

    fn drain_non_dirs_and_collect_subdirs(&self) -> io::Result<Vec<OsString>> {
        let mut subdirs = Vec::new();
        for entry in self.entries()? {
            let entry = entry?;
            let name = entry.file_name();
            let ftype = entry.file_type()?;
            if ftype.is_dir() {
                subdirs.push(name);
            } else {
                self.remove_file(Path::new(&name))?;
            }
        }
        Ok(subdirs)
    }

    fn delete_open_directory(directory: Self) -> io::Result<()> {
        // Reopen this directory handle with an empty relative name and `DELETE`
        // access so we can unlink the directory itself without scanning its parent.
        let deletion_handle = nt_create_relative(
            directory.handle.as_raw_handle(),
            &[],
            DELETE | FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_DIRECTORY_FILE | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        let _ = set_readonly_on_handle(deletion_handle.as_raw_handle(), false);
        delete_handle(deletion_handle.as_raw_handle())?;
        drop(deletion_handle);
        drop(directory.handle);
        Ok(())
    }

    pub(super) fn remove_open_dir_all(self) -> io::Result<()> {
        struct PendingDir {
            dir: DirInner,
            subdirs: Vec<OsString>,
        }

        let root_subdirs = self.drain_non_dirs_and_collect_subdirs()?;
        let mut stack = vec![PendingDir {
            dir: self,
            subdirs: root_subdirs,
        }];
        while let Some(top) = stack.last_mut() {
            if let Some(child_name) = top.subdirs.pop() {
                let child_directory = DirInner {
                    handle: Self::open_child_directory_without_following_links(
                        top.dir.handle.as_raw_handle(),
                        &child_name,
                    )?,
                };
                let child_subdirs = child_directory.drain_non_dirs_and_collect_subdirs()?;
                stack.push(PendingDir {
                    dir: child_directory,
                    subdirs: child_subdirs,
                });
            } else {
                let finished = stack.pop().expect("non-empty removal stack");
                Self::delete_open_directory(finished.dir)?;
            }
        }
        Ok(())
    }

    pub(super) fn rename(&self, from: &Path, to_directory: &Self, to: &Path) -> io::Result<()> {
        let (from_parent, from_leaf, from_trailing_directory) = match validate_relative_path(from)?
        {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let (to_parent, to_leaf, to_trailing_directory) = match validate_relative_path(to)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (
                to_directory.walk_parents(&parents)?,
                leaf,
                trailing_directory,
            ),
        };
        let from_wide = encode_wide_component(from_leaf)?;
        let to_wide = encode_wide_component(to_leaf)?;
        let source_handle = nt_create_relative(
            from_parent.as_raw_handle(),
            &from_wide,
            DELETE | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        if from_trailing_directory || to_trailing_directory {
            let info = info_by_handle(source_handle.as_raw_handle())?;
            let is_directory = (info.file_attributes & FILE_ATTRIBUTE_REPARSE_POINT == 0)
                && (info.file_attributes & FILE_ATTRIBUTE_DIRECTORY != 0);
            if !is_directory {
                return Err(io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "path component is not a directory",
                ));
            }
        }
        // Prefer POSIX rename semantics (atomic replace even over open or
        // read-only targets); fall back to `NT_FILE_RENAME_INFORMATION` if unsupported.
        let posix_flags = FILE_RENAME_REPLACE_IF_EXISTS
            | FILE_RENAME_POSIX_SEMANTICS
            | FILE_RENAME_IGNORE_READONLY_ATTRIBUTE;
        if rename_or_link_handle(
            source_handle.as_raw_handle(),
            NT_FILE_RENAME_INFORMATION_EX,
            posix_flags,
            to_parent.as_raw_handle(),
            &to_wide,
        )
        .is_ok()
        {
            return Ok(());
        }
        rename_or_link_handle(
            source_handle.as_raw_handle(),
            NT_FILE_RENAME_INFORMATION,
            1,
            to_parent.as_raw_handle(),
            &to_wide,
        )
    }

    pub(super) fn hard_link(
        &self,
        source_path: &Path,
        destination_directory: &Self,
        destination_path: &Path,
    ) -> io::Result<()> {
        let (source_parent, source_leaf, source_trailing_directory) =
            match validate_relative_path(source_path)? {
                ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
                ValidatedPath::Relative {
                    parents,
                    leaf,
                    trailing_directory,
                } => (self.walk_parents(&parents)?, leaf, trailing_directory),
            };
        let (destination_parent, destination_leaf, destination_trailing_directory) =
            match validate_relative_path(destination_path)? {
                ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
                ValidatedPath::Relative {
                    parents,
                    leaf,
                    trailing_directory,
                } => (
                    destination_directory.walk_parents(&parents)?,
                    leaf,
                    trailing_directory,
                ),
            };
        if source_trailing_directory || destination_trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot hard-link path with trailing directory separator",
            ));
        }
        let source_wide = encode_wide_component(source_leaf)?;
        let destination_wide = encode_wide_component(destination_leaf)?;
        let source_handle = nt_create_relative(
            source_parent.as_raw_handle(),
            &source_wide,
            FILE_WRITE_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        rename_or_link_handle(
            source_handle.as_raw_handle(),
            NT_FILE_LINK_INFORMATION,
            0,
            destination_parent.as_raw_handle(),
            &destination_wide,
        )
    }

    pub(super) fn read_link_contents(&self, path: &Path) -> io::Result<PathBuf> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        if trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot read symbolic link with trailing directory separator",
            ));
        }
        let wide = encode_wide_component(leaf)?;
        let handle = nt_create_relative(
            parent.as_raw_handle(),
            &wide,
            FILE_READ_ATTRIBUTES | SYNCHRONIZE,
            0,
            FILE_OPEN,
            FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
        )?;
        read_reparse_target_from_handle(handle.as_raw_handle(), false)
    }

    // Win32 has no handle-relative symlink creation API, so we resolve the
    // already-walked parent handle via `GetFinalPathNameByHandleW` right before
    // creating the link.
    pub(super) fn symlink_file(&self, original: &Path, link: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(link)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        if trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot create symbolic link with trailing directory separator",
            ));
        }
        let _ = encode_wide_component(leaf)?;
        let mut parent_path_units = vec![0u16; 260];
        let parent_path = loop {
            // SAFETY: `parent` is a live directory handle and `parent_path_units` is writable UTF-16 storage.
            let reported_unit_count = unsafe {
                GetFinalPathNameByHandleW(
                    parent.as_raw_handle(),
                    parent_path_units.as_mut_ptr(),
                    parent_path_units.len() as u32,
                    0,
                )
            };
            if reported_unit_count == 0 {
                return Err(io::Error::last_os_error());
            }
            if (reported_unit_count as usize) < parent_path_units.len() {
                break PathBuf::from(OsString::from_wide(
                    &parent_path_units[..reported_unit_count as usize],
                ));
            }
            parent_path_units.resize(reported_unit_count as usize + 1, 0);
        };
        std::os::windows::fs::symlink_file(original, parent_path.join(leaf))
    }

    pub(super) fn into_std_file(self) -> std::fs::File {
        std::fs::File::from(self.handle)
    }

    pub(super) fn into_owned_handle(self) -> OwnedHandle {
        self.handle
    }

    pub(super) fn as_raw_handle(&self) -> RawHandle {
        self.handle.as_raw_handle()
    }

    pub(super) fn as_handle(&self) -> BorrowedHandle<'_> {
        self.handle.as_handle()
    }
}

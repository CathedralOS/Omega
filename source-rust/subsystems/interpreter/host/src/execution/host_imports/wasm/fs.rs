// We implement the filesystem operations shared by WASI Preview 1 and
// Preview 2 over private Linux-emulated, host-directory, and mapped roots.

use std::fs::OpenOptions;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::PathBuf;

use native_provider_runtime::{KernelOperand, LINUX_AT_FDCWD};
use target::LinuxFilesystemOperation;

use super::wasi_p1::{
    WASI_EACCES, WASI_EBADF, WASI_EINVAL, WASI_ELOOP, WASI_ENOENT, WASI_ENOTDIR, WASI_ENOTSUP,
    WASI_FILETYPE_DIRECTORY, WASI_FILETYPE_REGULAR_FILE, WASI_FILETYPE_SYMBOLIC_LINK,
};
use super::{
    OpenEntry, ResolvedFsTarget, WasmHostState, host_resolve_path, io_error_to_wasi,
    linux_errno_to_wasi,
};

const DOT_PATH: &std::ffi::CStr = c".";

#[derive(Clone, Copy, Debug)]
pub(super) struct WasiStat {
    pub dev: u64,
    pub ino: u64,
    pub filetype: u8, // WASI Preview 1 filetype tag; `wasi_p2` remaps this to Preview 2 values.
    pub nlink: u64,
    pub size: u64,
    pub atime_ns: u64, // Nanoseconds since Unix epoch.
    pub mtime_ns: u64, // Nanoseconds since Unix epoch.
    pub ctime_ns: u64, // Nanoseconds since Unix epoch.
}

// @Volatile: byte offsets match Linux x86_64 `struct stat` produced by
// `native_provider_runtime`'s private filesystem backend.
fn linux_stat_to_wasi(buffer: &[u8]) -> WasiStat {
    let ino = u64::from_le_bytes(buffer[8..16].try_into().unwrap());
    let links = u64::from_le_bytes(buffer[16..24].try_into().unwrap());
    let mode = u32::from_le_bytes(buffer[24..28].try_into().unwrap());
    let size = i64::from_le_bytes(buffer[48..56].try_into().unwrap()).max(0) as u64;
    let atime_s = i64::from_le_bytes(buffer[72..80].try_into().unwrap()).max(0) as u64;
    let atime_ns_part = i64::from_le_bytes(buffer[80..88].try_into().unwrap()).max(0) as u64;
    let mtime_s = i64::from_le_bytes(buffer[88..96].try_into().unwrap()).max(0) as u64;
    let mtime_ns_part = i64::from_le_bytes(buffer[96..104].try_into().unwrap()).max(0) as u64;
    let ctime_s = i64::from_le_bytes(buffer[104..112].try_into().unwrap()).max(0) as u64;
    let ctime_ns_part = i64::from_le_bytes(buffer[112..120].try_into().unwrap()).max(0) as u64;
    let filetype = match mode & 0o170000 {
        0o040000 => WASI_FILETYPE_DIRECTORY,
        0o100000 => WASI_FILETYPE_REGULAR_FILE,
        0o120000 => WASI_FILETYPE_SYMBOLIC_LINK,
        _ => 0,
    };
    WasiStat {
        dev: 1,
        ino,
        filetype,
        nlink: links.max(1),
        size,
        atime_ns: atime_s
            .saturating_mul(1_000_000_000)
            .saturating_add(atime_ns_part),
        mtime_ns: mtime_s
            .saturating_mul(1_000_000_000)
            .saturating_add(mtime_ns_part),
        ctime_ns: ctime_s
            .saturating_mul(1_000_000_000)
            .saturating_add(ctime_ns_part),
    }
}

fn host_meta_to_wasi(meta: &std::fs::Metadata) -> WasiStat {
    let filetype = if meta.is_dir() {
        WASI_FILETYPE_DIRECTORY
    } else if meta.file_type().is_symlink() {
        WASI_FILETYPE_SYMBOLIC_LINK
    } else {
        WASI_FILETYPE_REGULAR_FILE
    };
    let to_ns = |timestamp: std::io::Result<std::time::SystemTime>| -> u64 {
        timestamp
            .ok()
            .and_then(|st| st.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|duration| u64::try_from(duration.as_nanos()).unwrap_or(u64::MAX))
            .unwrap_or(0)
    };
    let mtime = to_ns(meta.modified());
    let atime = to_ns(meta.accessed());
    let ctime = to_ns(meta.created()).max(mtime);
    WasiStat {
        dev: 1,
        ino: 1,
        filetype,
        nlink: 1,
        size: if meta.is_dir() { 0 } else { meta.len() },
        atime_ns: atime,
        mtime_ns: mtime,
        ctime_ns: ctime,
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PathOpenOptions {
    pub(super) oflags: u16,
    pub(super) read: bool,
    pub(super) write: bool,
    pub(super) append: bool,
    pub(super) follow_symlinks: bool,
}

pub(super) fn path_open(
    state: &mut WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
    options: PathOpenOptions,
) -> Result<u32, i32> {
    let PathOpenOptions {
        oflags,
        read,
        write,
        append,
        follow_symlinks,
    } = options;
    let wants_create = (oflags & 1) != 0;
    let wants_dir = (oflags & 2) != 0;
    let wants_excl = (oflags & 4) != 0;
    let wants_trunc = (oflags & 8) != 0;
    let needs_write = write || append || wants_create || wants_trunc;

    match host_resolve_path(state, dir_fd, path, needs_write)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let mut flags = match (read, needs_write) {
                (true, true) => 2i64,
                (false, true) => 1i64,
                _ => 0i64,
            };
            if wants_create {
                flags |= 0o100;
            }
            if wants_excl {
                flags |= 0o200;
            }
            if wants_trunc {
                flags |= 0o1000;
            }
            if append {
                flags |= 0o2000;
            }
            if wants_dir {
                flags |= 0o200000;
            }
            if !follow_symlinks {
                flags |= 0o400000;
            }
            let mode = if wants_dir { 0o755 } else { 0o644 };
            let open_result = {
                let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
                let mut guard = fs.borrow_mut();
                guard.call(
                    LinuxFilesystemOperation::Openat,
                    &mut [
                        KernelOperand::Directory(at_fd),
                        KernelOperand::Path(&c_path),
                        KernelOperand::Value(flags),
                        KernelOperand::Value(mode),
                    ],
                )
            };
            if open_result < 0 {
                return Err(linux_errno_to_wasi(open_result));
            }
            let pfd = open_result as i32;
            match state.alloc_fd(OpenEntry::PrivateFd(pfd)) {
                Ok(fd) => Ok(fd),
                Err(error) => {
                    if let Some(fs) = state.filesystem.private() {
                        let _ = fs.borrow_mut().close(pfd);
                    }
                    Err(error)
                }
            }
        }
        ResolvedFsTarget::Host {
            host_path,
            rel_path,
        } => {
            if !follow_symlinks
                && let Ok(meta) = std::fs::symlink_metadata(&host_path)
                && meta.file_type().is_symlink()
            {
                return Err(WASI_ELOOP);
            }
            if wants_dir || (host_path.is_dir() && !needs_write) {
                if !host_path.exists() {
                    return Err(WASI_ENOENT);
                }
                if !host_path.is_dir() {
                    return Err(WASI_ENOTDIR);
                }
                return state.alloc_fd(OpenEntry::HostDir { rel_path });
            }
            let mut opts = OpenOptions::new();
            opts.read(read);
            opts.write(needs_write);
            opts.create(wants_create);
            opts.create_new(wants_excl && wants_create);
            opts.truncate(wants_trunc && !append);
            opts.append(append);
            let file = opts
                .open(&host_path)
                .map_err(|error| io_error_to_wasi(&error))?;
            state.alloc_fd(OpenEntry::HostFile {
                file,
                readable: read,
                writable: needs_write,
                append,
                offset: 0,
            })
        }
        ResolvedFsTarget::Mapped {
            guest_path,
            rel_path,
        } => {
            let mappings = state.mapped_directories.as_ref().ok_or(WASI_EACCES)?;
            let (mapping, rel) = mappings
                .resolve_entry(guest_path.as_bytes())
                .map_err(|error| io_error_to_wasi(&error))?;
            if wants_dir || (mapping.is_directory(rel).unwrap_or(false) && !needs_write) {
                if !mapping.is_directory(rel).unwrap_or(false) {
                    return Err(WASI_ENOTDIR);
                }
                return state.alloc_fd(OpenEntry::HostDir { rel_path });
            }
            let file = if needs_write {
                if wants_create && wants_excl {
                    mapping
                        .backing()
                        .create_new(rel)
                        .map_err(|error| io_error_to_wasi(&error))?
                } else {
                    mapping
                        .open_write(rel)
                        .map_err(|error| io_error_to_wasi(&error))?
                }
            } else {
                mapping
                    .open_read(rel)
                    .map_err(|error| io_error_to_wasi(&error))?
            };
            state.alloc_fd(OpenEntry::HostFile {
                file,
                readable: read,
                writable: needs_write,
                append,
                offset: 0,
            })
        }
    }
}

pub(super) fn fd_close(state: &mut WasmHostState<'_>, fd: u32) -> Result<(), i32> {
    // Keep the preopened root descriptor (fd 3) live for the rest of the run.
    if fd == 3 {
        return Ok(());
    }
    let entry = state.take_fd(fd).ok_or(WASI_EBADF)?;
    if let OpenEntry::PrivateFd(pfd) = entry
        && let Some(fs) = state.filesystem.private()
    {
        let rc = fs.borrow_mut().close(pfd);
        if rc < 0 {
            return Err(linux_errno_to_wasi(rc));
        }
    }
    Ok(())
}

pub(super) fn fd_read(
    state: &mut WasmHostState<'_>,
    fd: u32,
    buffer: &mut [u8],
    offset: Option<u64>,
) -> Result<usize, i32> {
    match state.fd_entry_mut(fd) {
        Some(OpenEntry::PrivateFd(pfd)) => {
            let pfd = *pfd;
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = {
                let mut guard = fs.borrow_mut();
                match offset {
                    Some(byte_offset) => {
                        let signed_offset = i64::try_from(byte_offset).map_err(|_| WASI_EINVAL)?;
                        guard.call(
                            LinuxFilesystemOperation::Pread64,
                            &mut [
                                KernelOperand::Descriptor(pfd),
                                KernelOperand::OutputView(buffer),
                                KernelOperand::Value(signed_offset),
                            ],
                        )
                    }
                    None => guard.read(pfd, buffer),
                }
            };
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(rc as usize)
            }
        }
        Some(OpenEntry::HostFile {
            file,
            readable,
            offset: cur_off,
            ..
        }) => {
            if !*readable {
                return Err(WASI_EBADF);
            }
            if let Some(byte_offset) = offset {
                let saved = *cur_off;
                file.seek(SeekFrom::Start(byte_offset))
                    .map_err(|error| io_error_to_wasi(&error))?;
                let read_result = file.read(buffer).map_err(|error| io_error_to_wasi(&error));
                let _ = file.seek(SeekFrom::Start(saved));
                read_result
            } else {
                let bytes_read = file
                    .read(buffer)
                    .map_err(|error| io_error_to_wasi(&error))?;
                *cur_off = cur_off.saturating_add(bytes_read as u64);
                Ok(bytes_read)
            }
        }
        _ => Err(WASI_EBADF),
    }
}

pub(super) fn fd_write(
    state: &mut WasmHostState<'_>,
    fd: u32,
    data: &[u8],
    offset: Option<u64>,
) -> Result<usize, i32> {
    match state.fd_entry_mut(fd) {
        Some(OpenEntry::PrivateFd(pfd)) => {
            let pfd = *pfd;
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = {
                let mut guard = fs.borrow_mut();
                match offset {
                    Some(byte_offset) => {
                        let signed_offset = i64::try_from(byte_offset).map_err(|_| WASI_EINVAL)?;
                        guard.call(
                            LinuxFilesystemOperation::Pwrite64,
                            &mut [
                                KernelOperand::Descriptor(pfd),
                                KernelOperand::InputView(data),
                                KernelOperand::Value(signed_offset),
                            ],
                        )
                    }
                    None => guard.write(pfd, data),
                }
            };
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(rc as usize)
            }
        }
        Some(OpenEntry::HostFile {
            file,
            writable,
            append,
            offset: cur_off,
            ..
        }) => {
            if !*writable {
                return Err(WASI_EBADF);
            }
            if *append {
                let saved = *cur_off;
                let end = file
                    .seek(SeekFrom::End(0))
                    .map_err(|error| io_error_to_wasi(&error))?;
                let write_result = file.write(data).map_err(|error| io_error_to_wasi(&error));
                if offset.is_some() {
                    let _ = file.seek(SeekFrom::Start(saved));
                } else if let Ok(bytes_written) = write_result {
                    *cur_off = end.saturating_add(bytes_written as u64);
                }
                write_result
            } else if let Some(byte_offset) = offset {
                let saved = *cur_off;
                file.seek(SeekFrom::Start(byte_offset))
                    .map_err(|error| io_error_to_wasi(&error))?;
                let write_result = file.write(data).map_err(|error| io_error_to_wasi(&error));
                let _ = file.seek(SeekFrom::Start(saved));
                write_result
            } else {
                let bytes_written = file.write(data).map_err(|error| io_error_to_wasi(&error))?;
                *cur_off = cur_off.saturating_add(bytes_written as u64);
                Ok(bytes_written)
            }
        }
        _ => Err(WASI_EBADF),
    }
}

pub(super) fn fd_sync(state: &mut WasmHostState<'_>, fd: u32, data_only: bool) -> Result<(), i32> {
    match state.fd_entry(fd) {
        Some(OpenEntry::PreopenRoot | OpenEntry::HostDir { .. }) => Ok(()),
        Some(OpenEntry::PrivateFd(pfd)) => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let operation = if data_only {
                LinuxFilesystemOperation::Fdatasync
            } else {
                LinuxFilesystemOperation::Fsync
            };
            let rc = fs
                .borrow_mut()
                .call(operation, &mut [KernelOperand::Descriptor(*pfd)]);
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        Some(OpenEntry::HostFile { file, .. }) => {
            let sync_result = if data_only {
                file.sync_data()
            } else {
                file.sync_all()
            };
            sync_result.map_err(|error| io_error_to_wasi(&error))
        }
        None => Err(WASI_EBADF),
    }
}

pub(super) fn fd_stat(state: &WasmHostState<'_>, fd: u32) -> Result<WasiStat, i32> {
    match state.fd_entry(fd) {
        Some(OpenEntry::PreopenRoot) => {
            if let Some(fs) = state.filesystem.private() {
                let mut buffer = [0u8; 144];
                let rc = fs.borrow_mut().call(
                    LinuxFilesystemOperation::Newfstatat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(DOT_PATH),
                        KernelOperand::Output(&mut buffer),
                        KernelOperand::Value(0),
                    ],
                );
                if rc < 0 {
                    return Err(linux_errno_to_wasi(rc));
                }
                return Ok(linux_stat_to_wasi(&buffer));
            }
            if let Some(root) = state.host_directory.as_ref() {
                let meta = std::fs::metadata(root).map_err(|error| io_error_to_wasi(&error))?;
                return Ok(host_meta_to_wasi(&meta));
            }
            Ok(WasiStat {
                dev: 1,
                ino: 1,
                filetype: WASI_FILETYPE_DIRECTORY,
                nlink: 1,
                size: 0,
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: 0,
            })
        }
        Some(OpenEntry::PrivateFd(pfd)) => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let mut buffer = [0u8; 144];
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Fstat,
                &mut [
                    KernelOperand::Descriptor(*pfd),
                    KernelOperand::Output(&mut buffer),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(linux_stat_to_wasi(&buffer))
            }
        }
        Some(OpenEntry::HostFile { file, .. }) => {
            let meta = file.metadata().map_err(|error| io_error_to_wasi(&error))?;
            Ok(host_meta_to_wasi(&meta))
        }
        Some(OpenEntry::HostDir { rel_path }) => {
            if let Some(root) = state.host_directory.as_ref() {
                let meta = std::fs::metadata(root.join(rel_path))
                    .map_err(|error| io_error_to_wasi(&error))?;
                return Ok(host_meta_to_wasi(&meta));
            }
            if let Some(mappings) = state.mapped_directories.as_ref() {
                let mut guest_path = String::with_capacity(rel_path.as_os_str().len() + 1);
                guest_path.push('/');
                for (component_index, component) in rel_path
                    .iter()
                    .filter_map(|component| component.to_str())
                    .enumerate()
                {
                    if component_index > 0 {
                        guest_path.push('/');
                    }
                    guest_path.push_str(component);
                }
                let (mapping, tail) = mappings
                    .resolve_entry(guest_path.as_bytes())
                    .map_err(|error| io_error_to_wasi(&error))?;
                if !mapping.is_directory(tail).unwrap_or(false) {
                    return Err(WASI_ENOTDIR);
                }
                return Ok(WasiStat {
                    dev: 1,
                    ino: 1,
                    filetype: WASI_FILETYPE_DIRECTORY,
                    nlink: 1,
                    size: 0,
                    atime_ns: 0,
                    mtime_ns: 0,
                    ctime_ns: 0,
                });
            }
            Err(WASI_EBADF)
        }
        None => Err(WASI_EBADF),
    }
}

pub(super) fn fd_set_size(state: &mut WasmHostState<'_>, fd: u32, size: u64) -> Result<(), i32> {
    match state.fd_entry(fd) {
        Some(OpenEntry::PrivateFd(pfd)) => {
            let size = i64::try_from(size).map_err(|_| WASI_EINVAL)?;
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Ftruncate,
                &mut [KernelOperand::Descriptor(*pfd), KernelOperand::Value(size)],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        Some(OpenEntry::HostFile { file, writable, .. }) => {
            if !*writable {
                return Err(WASI_EBADF);
            }
            file.set_len(size).map_err(|error| io_error_to_wasi(&error))
        }
        _ => Err(WASI_EBADF),
    }
}

pub(super) fn fd_set_times(
    state: &mut WasmHostState<'_>,
    fd: u32,
    atime: u64,
    mtime: u64,
    fst_flags: u16,
) -> Result<(), i32> {
    match state.fd_entry(fd) {
        Some(OpenEntry::PrivateFd(pfd)) => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            // @Volatile: Linux `UTIME_NOW` and `UTIME_OMIT` sentinels for `utimensat`.
            let utime_now: i64 = (1 << 30) - 1;
            let utime_omit: i64 = (1 << 30) - 2;
            let (asec, ansec) = if fst_flags & 2 != 0 {
                (0i64, utime_now)
            } else if fst_flags & 1 != 0 {
                (
                    (atime / 1_000_000_000) as i64,
                    (atime % 1_000_000_000) as i64,
                )
            } else {
                (0i64, utime_omit)
            };
            let (msec, mnsec) = if fst_flags & 8 != 0 {
                (0i64, utime_now)
            } else if fst_flags & 4 != 0 {
                (
                    (mtime / 1_000_000_000) as i64,
                    (mtime % 1_000_000_000) as i64,
                )
            } else {
                (0i64, utime_omit)
            };
            let mut times = [0u8; 32];
            times[0..8].copy_from_slice(&asec.to_le_bytes());
            times[8..16].copy_from_slice(&ansec.to_le_bytes());
            times[16..24].copy_from_slice(&msec.to_le_bytes());
            times[24..32].copy_from_slice(&mnsec.to_le_bytes());
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Utimensat,
                &mut [
                    KernelOperand::Descriptor(*pfd),
                    KernelOperand::Value(0),
                    KernelOperand::Input(&times),
                    KernelOperand::Value(0),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        Some(OpenEntry::HostFile { writable, .. }) => {
            if !*writable {
                return Err(WASI_EBADF);
            }
            Ok(())
        }
        _ => Err(WASI_EBADF),
    }
}

pub(super) fn path_stat(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
    follow_symlinks: bool,
) -> Result<WasiStat, i32> {
    match host_resolve_path(state, dir_fd, path, false)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let mut buffer = [0u8; 144];
            let at_flags = if follow_symlinks { 0 } else { 0x100 };
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Newfstatat,
                &mut [
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                    KernelOperand::Output(&mut buffer),
                    KernelOperand::Value(at_flags),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(linux_stat_to_wasi(&buffer))
            }
        }
        ResolvedFsTarget::Host { host_path, .. } => {
            let meta = if follow_symlinks {
                std::fs::metadata(&host_path)
            } else {
                std::fs::symlink_metadata(&host_path)
            }
            .map_err(|error| io_error_to_wasi(&error))?;
            Ok(host_meta_to_wasi(&meta))
        }
        ResolvedFsTarget::Mapped { guest_path, .. } => {
            let mappings = state.mapped_directories.as_ref().ok_or(WASI_EACCES)?;
            let (mapping, rel) = mappings
                .resolve_entry(guest_path.as_bytes())
                .map_err(|error| io_error_to_wasi(&error))?;
            if mapping.is_directory(rel).unwrap_or(false) {
                Ok(WasiStat {
                    dev: 1,
                    ino: 1,
                    filetype: WASI_FILETYPE_DIRECTORY,
                    nlink: 1,
                    size: 0,
                    atime_ns: 0,
                    mtime_ns: 0,
                    ctime_ns: 0,
                })
            } else {
                let file = mapping
                    .open_read(rel)
                    .map_err(|error| io_error_to_wasi(&error))?;
                let meta = file.metadata().map_err(|error| io_error_to_wasi(&error))?;
                Ok(host_meta_to_wasi(&meta))
            }
        }
    }
}

pub(super) fn path_create_directory(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
) -> Result<(), i32> {
    match host_resolve_path(state, dir_fd, path, true)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Mkdirat,
                &mut [
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                    KernelOperand::Value(0o755),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        ResolvedFsTarget::Host { host_path, .. } => {
            std::fs::create_dir(&host_path).map_err(|error| io_error_to_wasi(&error))
        }
        ResolvedFsTarget::Mapped { guest_path, .. } => {
            let mappings = state.mapped_directories.as_ref().ok_or(WASI_EACCES)?;
            let (mapping, rel) = mappings
                .resolve_entry(guest_path.as_bytes())
                .map_err(|error| io_error_to_wasi(&error))?;
            mapping
                .create_dir(rel)
                .map_err(|error| io_error_to_wasi(&error))
        }
    }
}

pub(super) fn path_unlink_file(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
) -> Result<(), i32> {
    match host_resolve_path(state, dir_fd, path, true)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Unlinkat,
                &mut [
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                    KernelOperand::Value(0),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        ResolvedFsTarget::Host { host_path, .. } => {
            std::fs::remove_file(&host_path).map_err(|error| io_error_to_wasi(&error))
        }
        ResolvedFsTarget::Mapped { .. } => Err(WASI_ENOTSUP),
    }
}

pub(super) fn path_remove_directory(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
) -> Result<(), i32> {
    match host_resolve_path(state, dir_fd, path, true)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Unlinkat,
                &mut [
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                    KernelOperand::Value(0x200),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        ResolvedFsTarget::Host { host_path, .. } => {
            std::fs::remove_dir(&host_path).map_err(|error| io_error_to_wasi(&error))
        }
        ResolvedFsTarget::Mapped { .. } => Err(WASI_ENOTSUP),
    }
}

pub(super) fn path_rename(
    state: &WasmHostState<'_>,
    old_fd: u32,
    old_path: &str,
    new_fd: u32,
    new_path: &str,
) -> Result<(), i32> {
    let source = host_resolve_path(state, old_fd, old_path, true)?;
    let destination = host_resolve_path(state, new_fd, new_path, true)?;
    match (source, destination) {
        (
            ResolvedFsTarget::Private {
                at_fd: old_at,
                c_path: old_c,
            },
            ResolvedFsTarget::Private {
                at_fd: new_at,
                c_path: new_c,
            },
        ) => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Renameat,
                &mut [
                    KernelOperand::Directory(old_at),
                    KernelOperand::Path(&old_c),
                    KernelOperand::Directory(new_at),
                    KernelOperand::Path(&new_c),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        (
            ResolvedFsTarget::Host {
                host_path: src_p, ..
            },
            ResolvedFsTarget::Host {
                host_path: dst_p, ..
            },
        ) => std::fs::rename(&src_p, &dst_p).map_err(|error| io_error_to_wasi(&error)),
        _ => Err(WASI_EINVAL),
    }
}

pub(super) fn path_symlink(
    state: &WasmHostState<'_>,
    old_path: &str,
    dir_fd: u32,
    new_path: &str,
) -> Result<(), i32> {
    match host_resolve_path(state, dir_fd, new_path, true)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let target_c = std::ffi::CString::new(old_path).map_err(|_| WASI_EINVAL)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Symlinkat,
                &mut [
                    KernelOperand::Path(&target_c),
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        ResolvedFsTarget::Host { .. } | ResolvedFsTarget::Mapped { .. } => Err(WASI_ENOTSUP),
    }
}

pub(super) fn path_readlink(
    state: &WasmHostState<'_>,
    dir_fd: u32,
    path: &str,
    buffer: &mut [u8],
) -> Result<usize, i32> {
    match host_resolve_path(state, dir_fd, path, false)? {
        ResolvedFsTarget::Private { at_fd, c_path } => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Readlinkat,
                &mut [
                    KernelOperand::Directory(at_fd),
                    KernelOperand::Path(&c_path),
                    KernelOperand::OutputView(buffer),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(rc as usize)
            }
        }
        ResolvedFsTarget::Host { host_path, .. } => {
            let target =
                std::fs::read_link(&host_path).map_err(|error| io_error_to_wasi(&error))?;
            let bytes = target.to_string_lossy();
            let source = bytes.as_bytes();
            let count = source.len().min(buffer.len());
            buffer[..count].copy_from_slice(&source[..count]);
            Ok(count)
        }
        ResolvedFsTarget::Mapped { .. } => Err(WASI_ENOTSUP),
    }
}

pub(super) fn path_link(
    state: &WasmHostState<'_>,
    old_fd: u32,
    old_path: &str,
    new_fd: u32,
    new_path: &str,
    follow_symlinks: bool,
) -> Result<(), i32> {
    let source = host_resolve_path(state, old_fd, old_path, false)?;
    let destination = host_resolve_path(state, new_fd, new_path, true)?;
    match (source, destination) {
        (
            ResolvedFsTarget::Private {
                at_fd: old_at,
                c_path: old_c,
            },
            ResolvedFsTarget::Private {
                at_fd: new_at,
                c_path: new_c,
            },
        ) => {
            let fs = state.filesystem.private().ok_or(WASI_EBADF)?;
            let link_flags = if follow_symlinks { 0x400 } else { 0 };
            let rc = fs.borrow_mut().call(
                LinuxFilesystemOperation::Linkat,
                &mut [
                    KernelOperand::Directory(old_at),
                    KernelOperand::Path(&old_c),
                    KernelOperand::Directory(new_at),
                    KernelOperand::Path(&new_c),
                    KernelOperand::Value(link_flags),
                ],
            );
            if rc < 0 {
                Err(linux_errno_to_wasi(rc))
            } else {
                Ok(())
            }
        }
        (
            ResolvedFsTarget::Host {
                host_path: src_p, ..
            },
            ResolvedFsTarget::Host {
                host_path: dst_p, ..
            },
        ) => std::fs::hard_link(&src_p, &dst_p).map_err(|error| io_error_to_wasi(&error)),
        _ => Err(WASI_EINVAL),
    }
}

pub(super) fn list_directory(
    state: &mut WasmHostState<'_>,
    dir_fd: u32,
) -> Result<Vec<(String, u8)>, i32> {
    if let Some(fs) = state.filesystem.private() {
        let pfd = match state.fd_entry(dir_fd) {
            Some(OpenEntry::PreopenRoot) => {
                let opened = fs.borrow_mut().call(
                    LinuxFilesystemOperation::Openat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(DOT_PATH),
                        KernelOperand::Value(0o200000),
                        KernelOperand::Value(0),
                    ],
                );
                if opened < 0 {
                    return Err(linux_errno_to_wasi(opened));
                }
                opened as i32
            }
            Some(OpenEntry::PrivateFd(existing)) => {
                let existing = *existing;
                let seek_rc = fs.borrow_mut().call(
                    LinuxFilesystemOperation::Lseek,
                    &mut [
                        KernelOperand::Descriptor(existing),
                        KernelOperand::Value(0),
                        KernelOperand::Value(0),
                    ],
                );
                if seek_rc < 0 {
                    return Err(linux_errno_to_wasi(seek_rc));
                }
                existing
            }
            _ => return Err(WASI_EBADF),
        };
        let mut out = Vec::new();
        let mut buffer = vec![0u8; 8192];
        loop {
            let bytes_read = fs.borrow_mut().call(
                LinuxFilesystemOperation::Getdents64,
                &mut [
                    KernelOperand::Descriptor(pfd),
                    KernelOperand::OutputView(&mut buffer),
                ],
            );
            if bytes_read < 0 {
                if dir_fd == 3 {
                    let _ = fs.borrow_mut().close(pfd);
                }
                return Err(linux_errno_to_wasi(bytes_read));
            }
            if bytes_read == 0 {
                break;
            }
            let mut offset = 0usize;
            let limit = bytes_read as usize;
            // @Volatile: Linux `linux_dirent64` header is 19 bytes (d_ino: 8, d_off: 8, d_reclen: 2, d_type: 1).
            while offset + 19 <= limit {
                let reclen =
                    u16::from_le_bytes(buffer[offset + 16..offset + 18].try_into().unwrap())
                        as usize;
                let dtype = buffer[offset + 18];
                if reclen == 0 || offset + reclen > limit {
                    break;
                }
                let name_slice = &buffer[offset + 19..offset + reclen];
                let end = name_slice
                    .iter()
                    .position(|&byte| byte == 0)
                    .unwrap_or(name_slice.len());
                let raw_name = &name_slice[..end];
                if raw_name != b"." && raw_name != b".." {
                    let name = String::from_utf8_lossy(raw_name).into_owned();
                    let wtype = match dtype {
                        4 => WASI_FILETYPE_DIRECTORY,
                        8 => WASI_FILETYPE_REGULAR_FILE,
                        10 => WASI_FILETYPE_SYMBOLIC_LINK,
                        _ => 0,
                    };
                    out.push((name, wtype));
                }
                offset += reclen;
            }
        }
        if dir_fd == 3 {
            let _ = fs.borrow_mut().close(pfd);
        }
        return Ok(out);
    }

    if let Some(root) = state.host_directory.as_ref() {
        let path = match state.fd_entry(dir_fd) {
            Some(OpenEntry::PreopenRoot) => std::sync::Arc::clone(root),
            Some(OpenEntry::HostDir { rel_path }) => std::sync::Arc::from(root.join(rel_path)),
            _ => return Err(WASI_EBADF),
        };
        let mut out = Vec::new();
        for entry in std::fs::read_dir(&path).map_err(|error| io_error_to_wasi(&error))? {
            let entry = entry.map_err(|error| io_error_to_wasi(&error))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let ft = entry
                .file_type()
                .map_err(|error| io_error_to_wasi(&error))?;
            let wtype = if ft.is_dir() {
                WASI_FILETYPE_DIRECTORY
            } else if ft.is_symlink() {
                WASI_FILETYPE_SYMBOLIC_LINK
            } else {
                WASI_FILETYPE_REGULAR_FILE
            };
            out.push((name, wtype));
        }
        // Sort host directory entries so WASI `fd_readdir` / `read-directory`
        // order is deterministic across filesystems and OSes.
        if out.len() > 1 && !out.is_sorted_by(|left, right| left.0 <= right.0) {
            out.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        return Ok(out);
    }

    if let Some(mappings) = state.mapped_directories.as_ref() {
        let rel = match state.fd_entry(dir_fd) {
            Some(OpenEntry::PreopenRoot) => PathBuf::new(),
            Some(OpenEntry::HostDir { rel_path }) => rel_path.to_path_buf(),
            _ => return Err(WASI_EBADF),
        };
        let mut guest_path = String::with_capacity(rel.as_os_str().len() + 1);
        guest_path.push('/');
        for (component_index, component) in rel
            .iter()
            .filter_map(|component| component.to_str())
            .enumerate()
        {
            if component_index > 0 {
                guest_path.push('/');
            }
            guest_path.push_str(component);
        }
        let (mapping, tail) = mappings
            .resolve_entry(guest_path.as_bytes())
            .map_err(|error| io_error_to_wasi(&error))?;
        let dir = mapping
            .subtree(tail)
            .map_err(|error| io_error_to_wasi(&error))?;
        let entries = dir
            .list_entries()
            .map_err(|error| io_error_to_wasi(&error))?;
        let mut out: Vec<(String, u8)> = entries
            .into_iter()
            .map(|(name, is_dir)| {
                (
                    name,
                    if is_dir {
                        WASI_FILETYPE_DIRECTORY
                    } else {
                        WASI_FILETYPE_REGULAR_FILE
                    },
                )
            })
            .collect();
        // Sort host directory entries so WASI `fd_readdir` / `read-directory`
        // order is deterministic across filesystems and OSes.
        if out.len() > 1 && !out.is_sorted_by(|left, right| left.0 <= right.0) {
            out.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        return Ok(out);
    }

    Err(WASI_EBADF)
}

pub(super) fn open_dir_stream(state: &mut WasmHostState<'_>, dir_fd: u32) -> Result<u32, i32> {
    let entries = list_directory(state, dir_fd)?
        .into_iter()
        .map(|(name, kind)| (std::sync::Arc::from(name), kind))
        .collect();
    state.alloc_dir_stream(entries)
}

pub(super) fn read_dir_stream(
    state: &mut WasmHostState<'_>,
    stream: u32,
) -> Result<Option<(String, u8)>, i32> {
    let st = state.dir_stream_mut(stream).ok_or(WASI_EBADF)?;
    if st.cursor >= st.entries.len() {
        return Ok(None);
    }
    let (name, kind) = &st.entries[st.cursor];
    let item = (name.as_ref().to_owned(), *kind);
    st.cursor += 1;
    Ok(Some(item))
}

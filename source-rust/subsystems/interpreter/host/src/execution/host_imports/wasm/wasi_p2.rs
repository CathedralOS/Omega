use terminal_interpreter::{
    TerminalEffectRejection, TerminalEffectResult, TerminalGuestMemory, TerminalScalarValue,
};

use super::fs;
use super::wasi_p1::{
    WASI_EACCES, WASI_EAGAIN, WASI_EBADF, WASI_EEXIST, WASI_EINVAL, WASI_EISDIR, WASI_ENOENT,
    WASI_ENOTCAPABLE, WASI_ENOTSUP, WASI_EPERM, WASI_FILETYPE_DIRECTORY,
    WASI_FILETYPE_REGULAR_FILE, WASI_FILETYPE_SYMBOLIC_LINK,
};
use super::{
    WasmHostState, read_guest_utf8, scalar_i32, scalar_u32, scalar_u64, u32_result, u64_result,
    wasi_clock_now, wasi_sleep_ns,
};

#[derive(Clone, Copy, Debug)]
pub(super) enum WasiP2Op {
    CabiReadU32,
    CabiCopyBytes,
    CliGetStdout,
    CliGetStderr,
    CliGetStdin,
    CliGetArguments,
    StreamBlockingWriteAndFlush,
    StreamBlockingRead,
    StreamDropOutput,
    StreamDropInput,
    ErrorDrop,
    MonotonicNow,
    MonotonicSubscribeDuration,
    WallNow,
    PollableBlock,
    PollableDrop,
    FsGetDirectories,
    FsDropDescriptor,
    FsDropDirStream,
    FsOpenAt,
    FsRead,
    FsWrite,
    FsSync,
    FsSyncData,
    FsSetSize,
    FsStat,
    FsStatAt,
    FsCreateDirectoryAt,
    FsUnlinkFileAt,
    FsRemoveDirectoryAt,
    FsRenameAt,
    FsSymlinkAt,
    FsLinkAt,
    FsReadlinkAt,
    FsSetTimes,
    FsReadDirectory,
    FsReadDirectoryEntry,
}

impl WasiP2Op {
    pub(super) fn from_module_name(module: &str, name: &str) -> Option<Self> {
        match (module, name) {
            ("__omega_cabi_mem", "read_u32") => Some(Self::CabiReadU32),
            ("__omega_cabi_mem", "copy_bytes") => Some(Self::CabiCopyBytes),
            ("wasi:cli/stdout@0.2.0", "get-stdout") => Some(Self::CliGetStdout),
            ("wasi:cli/stderr@0.2.0", "get-stderr") => Some(Self::CliGetStderr),
            ("wasi:cli/stdin@0.2.0", "get-stdin") => Some(Self::CliGetStdin),
            ("wasi:cli/environment@0.2.0", "get-arguments") => Some(Self::CliGetArguments),
            ("wasi:io/streams@0.2.0", "[method]output-stream.blocking-write-and-flush") => {
                Some(Self::StreamBlockingWriteAndFlush)
            }
            ("wasi:io/streams@0.2.0", "[method]input-stream.blocking-read") => {
                Some(Self::StreamBlockingRead)
            }
            ("wasi:io/streams@0.2.0", "[resource-drop]output-stream") => {
                Some(Self::StreamDropOutput)
            }
            ("wasi:io/streams@0.2.0", "[resource-drop]input-stream") => Some(Self::StreamDropInput),
            ("wasi:io/error@0.2.0", "[resource-drop]error") => Some(Self::ErrorDrop),
            ("wasi:clocks/monotonic-clock@0.2.0", "now") => Some(Self::MonotonicNow),
            ("wasi:clocks/monotonic-clock@0.2.0", "subscribe-duration") => {
                Some(Self::MonotonicSubscribeDuration)
            }
            ("wasi:clocks/wall-clock@0.2.0", "now") => Some(Self::WallNow),
            ("wasi:io/poll@0.2.0", "[method]pollable.block") => Some(Self::PollableBlock),
            ("wasi:io/poll@0.2.0", "[resource-drop]pollable") => Some(Self::PollableDrop),
            ("wasi:filesystem/preopens@0.2.0", "get-directories") => Some(Self::FsGetDirectories),
            ("wasi:filesystem/types@0.2.0", "[resource-drop]descriptor") => {
                Some(Self::FsDropDescriptor)
            }
            ("wasi:filesystem/types@0.2.0", "[resource-drop]directory-entry-stream") => {
                Some(Self::FsDropDirStream)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.open-at") => Some(Self::FsOpenAt),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.read") => Some(Self::FsRead),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.write") => Some(Self::FsWrite),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.sync") => Some(Self::FsSync),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.sync-data") => {
                Some(Self::FsSyncData)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.set-size") => Some(Self::FsSetSize),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.stat") => Some(Self::FsStat),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.stat-at") => Some(Self::FsStatAt),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.create-directory-at") => {
                Some(Self::FsCreateDirectoryAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.unlink-file-at") => {
                Some(Self::FsUnlinkFileAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.remove-directory-at") => {
                Some(Self::FsRemoveDirectoryAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.rename-at") => {
                Some(Self::FsRenameAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.symlink-at") => {
                Some(Self::FsSymlinkAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.link-at") => Some(Self::FsLinkAt),
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.readlink-at") => {
                Some(Self::FsReadlinkAt)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.set-times") => {
                Some(Self::FsSetTimes)
            }
            ("wasi:filesystem/types@0.2.0", "[method]descriptor.read-directory") => {
                Some(Self::FsReadDirectory)
            }
            (
                "wasi:filesystem/types@0.2.0",
                "[method]directory-entry-stream.read-directory-entry",
            ) => Some(Self::FsReadDirectoryEntry),
            _ => None,
        }
    }

    pub(super) fn execute(
        self,
        state: &mut WasmHostState<'_>,
        guest_memory: &mut dyn TerminalGuestMemory,
        args: &[TerminalScalarValue],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        match self {
            Self::CabiReadU32 => {
                let addr = scalar_u32(args, 0)?;
                let val = state.read_u32(guest_memory, u64::from(addr))?;
                u32_result(val)
            }
            Self::CabiCopyBytes => {
                let dst = scalar_u32(args, 0)?;
                let src = scalar_u32(args, 1)?;
                let len = scalar_u32(args, 2)? as usize;
                if len > 0 {
                    let bytes = state.read_guest(guest_memory, u64::from(src), len)?;
                    state.write_guest(guest_memory, u64::from(dst), &bytes)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::CliGetStdout => u32_result(1),
            Self::CliGetStderr => u32_result(2),
            Self::CliGetStdin => u32_result(0),
            Self::CliGetArguments => {
                let retptr = scalar_u32(args, 0)?;
                let mut argv = Vec::with_capacity(1 + state.guest_arguments.len());
                argv.push("omega-program".to_owned());
                argv.extend(state.guest_arguments.iter().cloned());
                let mut pairs = Vec::with_capacity(argv.len() * 8);
                for arg in &argv {
                    let sptr = state.cabi_alloc(arg.as_bytes().to_vec(), 1)?;
                    pairs.extend_from_slice(&sptr.to_le_bytes());
                    pairs.extend_from_slice(&(arg.len() as u32).to_le_bytes());
                }
                let list_ptr = state.cabi_alloc(pairs, 4)?;
                state.write_u32(guest_memory, u64::from(retptr), list_ptr)?;
                state.write_u32(guest_memory, u64::from(retptr) + 4, argv.len() as u32)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::StreamBlockingWriteAndFlush => {
                let stream = scalar_u32(args, 0)?;
                let ptr = scalar_u32(args, 1)?;
                let len = scalar_u32(args, 2)? as usize;
                let retptr = scalar_u32(args, 3)?;
                let bytes = if len > 0 {
                    state.read_guest(guest_memory, u64::from(ptr), len)?
                } else {
                    Vec::new()
                };
                if stream == 1 || stream == 2 {
                    state.output.append(i128::from(stream), &[&bytes])?;
                    state.write_u32(guest_memory, u64::from(retptr), 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 8, 0)?;
                } else {
                    let err_h = state.alloc_error_handle();
                    state.write_u32(guest_memory, u64::from(retptr), 1)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 8, err_h)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::StreamBlockingRead => {
                let stream = scalar_u32(args, 0)?;
                let len = scalar_u64(args, 1)? as usize;
                let retptr = scalar_u32(args, 2)?;
                if stream == 0 {
                    let bytes = state.read_stdin_bytes(len)?;
                    if bytes.is_empty() {
                        // `stream-error::closed` -> ret = [1, 1, 0]
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, 0)?;
                    } else {
                        let got = bytes.len() as u32;
                        let ptr = state.cabi_alloc(bytes, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, ptr)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, got)?;
                    }
                } else {
                    let err_h = state.alloc_error_handle();
                    state.write_u32(guest_memory, u64::from(retptr), 1)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 8, err_h)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::StreamDropOutput | Self::StreamDropInput | Self::ErrorDrop => {
                Ok(TerminalEffectResult::Unit)
            }
            Self::MonotonicNow => {
                let (mono, _) = wasi_clock_now(state.clock.as_ref(), 1)?;
                u64_result(mono)
            }
            Self::MonotonicSubscribeDuration => {
                let duration = scalar_u64(args, 0)?;
                let id = state.next_pollable;
                state.next_pollable = state.next_pollable.saturating_add(1);
                state.pollables.insert(id, duration);
                u32_result(id)
            }
            Self::WallNow => {
                let retptr = scalar_u32(args, 0)?;
                let (_, wall) = wasi_clock_now(state.clock.as_ref(), 0)?;
                state.write_u64(guest_memory, u64::from(retptr), wall / 1_000_000_000)?;
                state.write_u64(guest_memory, u64::from(retptr) + 8, wall % 1_000_000_000)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::PollableBlock => {
                let id = scalar_u32(args, 0)?;
                if let Some(ns) = state.pollables.get(&id).copied() {
                    wasi_sleep_ns(state.clock.as_ref(), ns)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::PollableDrop => {
                let id = scalar_u32(args, 0)?;
                state.pollables.remove(&id);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsGetDirectories => {
                let retptr = scalar_u32(args, 0)?;
                if state.fds.contains_key(&3) {
                    let dot_ptr = state.cabi_alloc(b".".to_vec(), 1)?;
                    let mut entry = Vec::with_capacity(12);
                    entry.extend_from_slice(&3u32.to_le_bytes());
                    entry.extend_from_slice(&dot_ptr.to_le_bytes());
                    entry.extend_from_slice(&1u32.to_le_bytes());
                    let list_ptr = state.cabi_alloc(entry, 4)?;
                    state.write_u32(guest_memory, u64::from(retptr), list_ptr)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 1)?;
                } else {
                    state.write_u32(guest_memory, u64::from(retptr), 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsDropDescriptor => {
                let fd = scalar_u32(args, 0)?;
                let _ = fs::fd_close(state, fd);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsDropDirStream => {
                let stream = scalar_u32(args, 0)?;
                state.dir_streams.remove(&stream);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsOpenAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let _path_flags = scalar_i32(args, 1)?;
                let path_ptr = scalar_u32(args, 2)?;
                let path_len = scalar_u32(args, 3)?;
                let open_flags = scalar_i32(args, 4)? as u16;
                let desc_flags = scalar_i32(args, 5)?;
                let retptr = scalar_u32(args, 6)?;
                let read = (desc_flags & 1) != 0;
                let write = (desc_flags & 2) != 0;
                // P2 open-flags: 1=create, 2=directory, 4=exclusive, 8=truncate
                match read_guest_utf8(state, guest_memory, path_ptr, path_len).and_then(|p| {
                    fs::path_open(state, dir_desc, &p, open_flags, read, write, false)
                }) {
                    Ok(fd) => {
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, fd)?;
                    }
                    Err(e) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRead => {
                let desc = scalar_u32(args, 0)?;
                let len = scalar_u64(args, 1)? as usize;
                let offset = scalar_u64(args, 2)?;
                let retptr = scalar_u32(args, 3)?;
                let mut buf = vec![0u8; len];
                match fs::fd_read(state, desc, &mut buf, Some(offset)) {
                    Ok(n) => {
                        buf.truncate(n);
                        let src_ptr = state.cabi_alloc(buf, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, src_ptr)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, n as u32)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 12,
                            u32::from(n == 0 && len > 0),
                        )?;
                    }
                    Err(e) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsWrite => {
                let desc = scalar_u32(args, 0)?;
                let buf_ptr = scalar_u32(args, 1)?;
                let buf_len = scalar_u32(args, 2)? as usize;
                let offset = scalar_u64(args, 3)?;
                let retptr = scalar_u32(args, 4)?;
                let data = state.read_guest(guest_memory, u64::from(buf_ptr), buf_len)?;
                match fs::fd_write(state, desc, &data, Some(offset)) {
                    Ok(n) => {
                        state.write_u64(guest_memory, u64::from(retptr), 0)?;
                        state.write_u64(guest_memory, u64::from(retptr) + 8, n as u64)?;
                    }
                    Err(e) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_err(e)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSync | Self::FsSyncData => {
                let desc = scalar_u32(args, 0)?;
                let retptr = scalar_u32(args, 1)?;
                let res = fs::fd_sync(state, desc, matches!(self, Self::FsSyncData));
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSetSize => {
                let desc = scalar_u32(args, 0)?;
                let size = scalar_u64(args, 1)?;
                let retptr = scalar_u32(args, 2)?;
                let res = fs::fd_set_size(state, desc, size);
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsStat => {
                let desc = scalar_u32(args, 0)?;
                let retptr = scalar_u32(args, 1)?;
                match fs::fd_stat(state, desc) {
                    Ok(st) => write_p2_stat(state, guest_memory, retptr, st)?,
                    Err(e) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_err(e)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsStatAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let path_flags = scalar_i32(args, 1)?;
                let path_ptr = scalar_u32(args, 2)?;
                let path_len = scalar_u32(args, 3)?;
                let retptr = scalar_u32(args, 4)?;
                match read_guest_utf8(state, guest_memory, path_ptr, path_len)
                    .and_then(|p| fs::path_stat(state, dir_desc, &p, (path_flags & 1) != 0))
                {
                    Ok(st) => write_p2_stat(state, guest_memory, retptr, st)?,
                    Err(e) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_err(e)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsCreateDirectoryAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let path_ptr = scalar_u32(args, 1)?;
                let path_len = scalar_u32(args, 2)?;
                let retptr = scalar_u32(args, 3)?;
                let res = read_guest_utf8(state, guest_memory, path_ptr, path_len)
                    .and_then(|p| fs::path_create_directory(state, dir_desc, &p));
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsUnlinkFileAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let path_ptr = scalar_u32(args, 1)?;
                let path_len = scalar_u32(args, 2)?;
                let retptr = scalar_u32(args, 3)?;
                let res = read_guest_utf8(state, guest_memory, path_ptr, path_len)
                    .and_then(|p| fs::path_unlink_file(state, dir_desc, &p));
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRemoveDirectoryAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let path_ptr = scalar_u32(args, 1)?;
                let path_len = scalar_u32(args, 2)?;
                let retptr = scalar_u32(args, 3)?;
                let res = read_guest_utf8(state, guest_memory, path_ptr, path_len)
                    .and_then(|p| fs::path_remove_directory(state, dir_desc, &p));
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRenameAt => {
                let old_dir = scalar_u32(args, 0)?;
                let old_ptr = scalar_u32(args, 1)?;
                let old_len = scalar_u32(args, 2)?;
                let new_dir = scalar_u32(args, 3)?;
                let new_ptr = scalar_u32(args, 4)?;
                let new_len = scalar_u32(args, 5)?;
                let retptr = scalar_u32(args, 6)?;
                let res = read_guest_utf8(state, guest_memory, old_ptr, old_len).and_then(|op| {
                    read_guest_utf8(state, guest_memory, new_ptr, new_len)
                        .and_then(|np| fs::path_rename(state, old_dir, &op, new_dir, &np))
                });
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSymlinkAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let old_ptr = scalar_u32(args, 1)?;
                let old_len = scalar_u32(args, 2)?;
                let new_ptr = scalar_u32(args, 3)?;
                let new_len = scalar_u32(args, 4)?;
                let retptr = scalar_u32(args, 5)?;
                let res = read_guest_utf8(state, guest_memory, old_ptr, old_len).and_then(|op| {
                    read_guest_utf8(state, guest_memory, new_ptr, new_len)
                        .and_then(|np| fs::path_symlink(state, &op, dir_desc, &np))
                });
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsLinkAt => {
                let old_dir = scalar_u32(args, 0)?;
                let _old_flags = scalar_i32(args, 1)?;
                let old_ptr = scalar_u32(args, 2)?;
                let old_len = scalar_u32(args, 3)?;
                let new_dir = scalar_u32(args, 4)?;
                let new_ptr = scalar_u32(args, 5)?;
                let new_len = scalar_u32(args, 6)?;
                let retptr = scalar_u32(args, 7)?;
                let res = read_guest_utf8(state, guest_memory, old_ptr, old_len).and_then(|op| {
                    read_guest_utf8(state, guest_memory, new_ptr, new_len)
                        .and_then(|np| fs::path_link(state, old_dir, &op, new_dir, &np))
                });
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadlinkAt => {
                let dir_desc = scalar_u32(args, 0)?;
                let path_ptr = scalar_u32(args, 1)?;
                let path_len = scalar_u32(args, 2)?;
                let retptr = scalar_u32(args, 3)?;
                let mut tmp = vec![0u8; 4096];
                match read_guest_utf8(state, guest_memory, path_ptr, path_len)
                    .and_then(|p| fs::path_readlink(state, dir_desc, &p, &mut tmp))
                {
                    Ok(n) => {
                        tmp.truncate(n);
                        let ptr = state.cabi_alloc(tmp, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, ptr)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, n as u32)?;
                    }
                    Err(e) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSetTimes => {
                let desc = scalar_u32(args, 0)?;
                let acc_tag = scalar_i32(args, 1)?;
                let acc_sec = scalar_u64(args, 2)?;
                let acc_nsec = scalar_i32(args, 3)?;
                let mod_tag = scalar_i32(args, 4)?;
                let mod_sec = scalar_u64(args, 5)?;
                let mod_nsec = scalar_i32(args, 6)?;
                let retptr = scalar_u32(args, 7)?;
                let mut fst_flags = 0u16;
                if acc_tag == 1 {
                    fst_flags |= 2;
                } else if acc_tag == 2 {
                    fst_flags |= 1;
                }
                if mod_tag == 1 {
                    fst_flags |= 8;
                } else if mod_tag == 2 {
                    fst_flags |= 4;
                }
                let atime = acc_sec
                    .saturating_mul(1_000_000_000)
                    .saturating_add(acc_nsec.max(0) as u64);
                let mtime = mod_sec
                    .saturating_mul(1_000_000_000)
                    .saturating_add(mod_nsec.max(0) as u64);
                let res = fs::fd_set_times(state, desc, atime, mtime, fst_flags);
                write_p2_unit_result(state, guest_memory, retptr, res)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadDirectory => {
                let desc = scalar_u32(args, 0)?;
                let retptr = scalar_u32(args, 1)?;
                match fs::open_dir_stream(state, desc) {
                    Ok(stream_id) => {
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, stream_id)?;
                    }
                    Err(e) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadDirectoryEntry => {
                let stream = scalar_u32(args, 0)?;
                let retptr = scalar_u32(args, 1)?;
                match fs::read_dir_stream(state, stream) {
                    Ok(None) => {
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                    }
                    Ok(Some((name, wtype))) => {
                        let p2_dtype = match wtype {
                            WASI_FILETYPE_DIRECTORY => 3u32,
                            WASI_FILETYPE_SYMBOLIC_LINK => 5u32,
                            WASI_FILETYPE_REGULAR_FILE => 6u32,
                            _ => 0u32,
                        };
                        let name_len = name.len() as u32;
                        let name_ptr = state.cabi_alloc(name.into_bytes(), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, p2_dtype)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 12, name_ptr)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 16, name_len)?;
                    }
                    Err(e) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
        }
    }
}

fn wasi_to_p2_err(errno: i32) -> u32 {
    match errno {
        WASI_EACCES | WASI_EPERM | WASI_ENOTCAPABLE => 0,
        WASI_EAGAIN => 1,
        WASI_EEXIST => 2,
        WASI_EBADF => 3,
        WASI_EINVAL => 12,
        WASI_EISDIR => 14,
        WASI_ENOENT => 20,
        WASI_ENOTSUP => 27,
        _ => 22,
    }
}

fn write_p2_unit_result(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut dyn TerminalGuestMemory,
    retptr: u32,
    res: Result<(), i32>,
) -> Result<(), TerminalEffectRejection> {
    match res {
        Ok(()) => {
            state.write_u32(guest_memory, u64::from(retptr), 0)?;
            state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
        }
        Err(e) => {
            state.write_u32(guest_memory, u64::from(retptr), 1)?;
            state.write_u32(guest_memory, u64::from(retptr) + 4, wasi_to_p2_err(e))?;
        }
    }
    Ok(())
}

fn write_p2_stat(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut dyn TerminalGuestMemory,
    retptr: u32,
    st: fs::WasiStat,
) -> Result<(), TerminalEffectRejection> {
    let p2_ft = match st.filetype {
        WASI_FILETYPE_DIRECTORY => 3u64,
        WASI_FILETYPE_SYMBOLIC_LINK => 5u64,
        WASI_FILETYPE_REGULAR_FILE => 6u64,
        _ => 0u64,
    };
    let mut words = [0u64; 14];
    words[0] = 0;
    words[1] = p2_ft;
    words[2] = st.nlink;
    words[3] = st.size;
    words[4] = 1;
    words[5] = st.atime_ns / 1_000_000_000;
    words[6] = st.atime_ns % 1_000_000_000;
    words[7] = 1;
    words[8] = st.mtime_ns / 1_000_000_000;
    words[9] = st.mtime_ns % 1_000_000_000;
    words[10] = 1;
    words[11] = st.ctime_ns / 1_000_000_000;
    words[12] = st.ctime_ns % 1_000_000_000;
    let mut bytes = Vec::with_capacity(14 * 8);
    for w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    state.write_guest(guest_memory, u64::from(retptr), &bytes)
}

// We dispatch WASI Preview 2 (`@0.2.0`) and Component Model CABI memory
// helper imports against `WasmHostState` and guest linear memory.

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
    MAXIMUM_WASI_TRANSFER_BYTES, WasmHostState, read_guest_utf8, scalar_i32, scalar_u32,
    scalar_u64, u32_result, u64_result, wasi_clock_now, wasi_sleep_ns,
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
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        arguments: &[TerminalScalarValue],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        match self {
            Self::CabiReadU32 => {
                let address = scalar_u32(arguments, 0)?;
                let value = state.read_u32(guest_memory, u64::from(address))?;
                u32_result(value)
            }
            Self::CabiCopyBytes => {
                let destination = scalar_u32(arguments, 0)?;
                let source = scalar_u32(arguments, 1)?;
                let len = scalar_u32(arguments, 2)? as usize;
                if len > MAXIMUM_WASI_TRANSFER_BYTES {
                    return Err(TerminalEffectRejection::new(
                        "wasm cabi copy exceeds transfer limit",
                    ));
                }
                if len > 0 {
                    let bytes = state.read_guest(guest_memory, u64::from(source), len)?;
                    state.write_guest(guest_memory, u64::from(destination), &bytes)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::CliGetStdout => u32_result(1),
            Self::CliGetStderr => u32_result(2),
            Self::CliGetStdin => u32_result(0),
            Self::CliGetArguments => {
                let retptr = scalar_u32(arguments, 0)?;
                let guest_arguments = std::mem::take(&mut state.guest_arguments);
                let result: Result<(), TerminalEffectRejection> = (|| {
                    let argument_count = guest_arguments.len().checked_add(1).ok_or_else(|| {
                        TerminalEffectRejection::new("WASI Preview 2 argument count overflow")
                    })?;
                    let argument_count_u32 = u32::try_from(argument_count).map_err(|_| {
                        TerminalEffectRejection::new("WASI Preview 2 argument count exceeds u32")
                    })?;
                    let pairs_bytes = argument_count.checked_mul(8).ok_or_else(|| {
                        TerminalEffectRejection::new("WASI Preview 2 argument list size overflow")
                    })?;
                    let mut pairs = Vec::with_capacity(pairs_bytes);
                    for argument in std::iter::once("omega-program")
                        .chain(guest_arguments.iter().map(AsRef::<str>::as_ref))
                    {
                        let arg_len = u32::try_from(argument.len()).map_err(|_| {
                            TerminalEffectRejection::new(
                                "WASI Preview 2 argument length exceeds u32",
                            )
                        })?;
                        let sptr = state.cabi_alloc(argument.as_bytes().to_vec(), 1)?;
                        pairs.extend_from_slice(&sptr.to_le_bytes());
                        pairs.extend_from_slice(&arg_len.to_le_bytes());
                    }
                    let list_pointer = state.cabi_alloc(pairs, 4)?;
                    let mut return_bytes = [0u8; 8];
                    return_bytes[0..4].copy_from_slice(&list_pointer.to_le_bytes());
                    return_bytes[4..8].copy_from_slice(&argument_count_u32.to_le_bytes());
                    state.write_guest(guest_memory, u64::from(retptr), &return_bytes)
                })();
                state.guest_arguments = guest_arguments;
                result?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::StreamBlockingWriteAndFlush => {
                let stream = scalar_u32(arguments, 0)?;
                let buffer_ptr = scalar_u32(arguments, 1)?;
                let len = scalar_u32(arguments, 2)? as usize;
                let retptr = scalar_u32(arguments, 3)?;
                if len > MAXIMUM_WASI_TRANSFER_BYTES {
                    return Err(TerminalEffectRejection::new(
                        "wasm stream write exceeds transfer limit",
                    ));
                }
                let bytes = if len > 0 {
                    state.read_guest(guest_memory, u64::from(buffer_ptr), len)?
                } else {
                    Vec::new()
                };
                let mut return_bytes = [0u8; 12];
                if stream == 1 || stream == 2 {
                    state.output.append(i128::from(stream), &[&bytes])?;
                } else {
                    let err_h = state.alloc_error_handle();
                    return_bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
                    return_bytes[8..12].copy_from_slice(&err_h.to_le_bytes());
                }
                state.write_guest(guest_memory, u64::from(retptr), &return_bytes)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::StreamBlockingRead => {
                let stream = scalar_u32(arguments, 0)?;
                let len = usize::try_from(scalar_u64(arguments, 1)?)
                    .unwrap_or(usize::MAX)
                    .min(MAXIMUM_WASI_TRANSFER_BYTES);
                let retptr = scalar_u32(arguments, 2)?;
                let mut return_bytes = [0u8; 12];
                if stream == 0 {
                    let bytes = state.read_stdin_bytes(len)?;
                    if bytes.is_empty() {
                        // `stream-error::closed` -> ret = [1, 1, 0]
                        return_bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
                        return_bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
                    } else {
                        let got = bytes.len() as u32;
                        let buffer_ptr = state.cabi_alloc(bytes, 1)?;
                        return_bytes[4..8].copy_from_slice(&buffer_ptr.to_le_bytes());
                        return_bytes[8..12].copy_from_slice(&got.to_le_bytes());
                    }
                } else {
                    let err_h = state.alloc_error_handle();
                    return_bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
                    return_bytes[8..12].copy_from_slice(&err_h.to_le_bytes());
                }
                state.write_guest(guest_memory, u64::from(retptr), &return_bytes)?;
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
                let duration = scalar_u64(arguments, 0)?;
                let id = state.alloc_pollable(duration)?;
                u32_result(id)
            }
            Self::WallNow => {
                let retptr = scalar_u32(arguments, 0)?;
                let (_, wall) = wasi_clock_now(state.clock.as_ref(), 0)?;
                let mut datetime_bytes = [0u8; 16];
                datetime_bytes[0..8].copy_from_slice(&(wall / 1_000_000_000).to_le_bytes());
                datetime_bytes[8..16].copy_from_slice(&(wall % 1_000_000_000).to_le_bytes());
                state.write_guest(guest_memory, u64::from(retptr), &datetime_bytes)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::PollableBlock => {
                let id = scalar_u32(arguments, 0)?;
                if let Some(ns) = state.pollable(id) {
                    wasi_sleep_ns(state.clock.as_ref(), ns)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::PollableDrop => {
                let id = scalar_u32(arguments, 0)?;
                state.drop_pollable(id);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsGetDirectories => {
                let retptr = scalar_u32(arguments, 0)?;
                if state.has_fd(3) {
                    let dot_pointer = state.cabi_alloc(b".".to_vec(), 1)?;
                    let mut entry = Vec::with_capacity(12);
                    entry.extend_from_slice(&3u32.to_le_bytes());
                    entry.extend_from_slice(&dot_pointer.to_le_bytes());
                    entry.extend_from_slice(&1u32.to_le_bytes());
                    let list_pointer = state.cabi_alloc(entry, 4)?;
                    state.write_u32(guest_memory, u64::from(retptr), list_pointer)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 1)?;
                } else {
                    state.write_u32(guest_memory, u64::from(retptr), 0)?;
                    state.write_u32(guest_memory, u64::from(retptr) + 4, 0)?;
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsDropDescriptor => {
                let fd = scalar_u32(arguments, 0)?;
                let _ = fs::fd_close(state, fd);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsDropDirStream => {
                let stream = scalar_u32(arguments, 0)?;
                state.drop_dir_stream(stream);
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsOpenAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_flags = scalar_i32(arguments, 1)?;
                let path_pointer = scalar_u32(arguments, 2)?;
                let path_len = scalar_u32(arguments, 3)?;
                let raw_open_flags = scalar_i32(arguments, 4)?;
                let desc_flags = scalar_i32(arguments, 5)?;
                let retptr = scalar_u32(arguments, 6)?;
                let open_flags = match u16::try_from(raw_open_flags) {
                    Ok(flags) if flags & !0x0F == 0 => flags,
                    _ => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 4,
                            wasi_to_p2_error(WASI_EINVAL),
                        )?;
                        return Ok(TerminalEffectResult::Unit);
                    }
                };
                let read = (desc_flags & 1) != 0;
                let write = (desc_flags & 2) != 0;
                let follow_symlinks = (path_flags & 1) != 0;
                // P2 open-flags: 1=create, 2=directory, 4=exclusive, 8=truncate
                match read_guest_utf8(state, guest_memory, path_pointer, path_len).and_then(
                    |path| {
                        fs::path_open(
                            state,
                            dir_desc,
                            &path,
                            fs::PathOpenOptions {
                                oflags: open_flags,
                                read,
                                write,
                                append: false,
                                follow_symlinks,
                            },
                        )
                    },
                ) {
                    Ok(fd) => {
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, fd)?;
                    }
                    Err(errno) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 4,
                            wasi_to_p2_error(errno),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRead => {
                let desc = scalar_u32(arguments, 0)?;
                let len = usize::try_from(scalar_u64(arguments, 1)?)
                    .unwrap_or(usize::MAX)
                    .min(MAXIMUM_WASI_TRANSFER_BYTES);
                let offset = scalar_u64(arguments, 2)?;
                let retptr = scalar_u32(arguments, 3)?;
                let mut buffer = vec![0u8; len];
                match fs::fd_read(state, desc, &mut buffer, Some(offset)) {
                    Ok(bytes_read) => {
                        buffer.truncate(bytes_read);
                        let source_pointer = state.cabi_alloc(buffer, 1)?;
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, source_pointer)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 8, bytes_read as u32)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 12,
                            u32::from(bytes_read == 0 && len > 0),
                        )?;
                    }
                    Err(errno) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 4,
                            wasi_to_p2_error(errno),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsWrite => {
                let desc = scalar_u32(arguments, 0)?;
                let buf_ptr = scalar_u32(arguments, 1)?;
                let buffer_length =
                    (scalar_u32(arguments, 2)? as usize).min(MAXIMUM_WASI_TRANSFER_BYTES);
                let offset = scalar_u64(arguments, 3)?;
                let retptr = scalar_u32(arguments, 4)?;
                let data = state.read_guest(guest_memory, u64::from(buf_ptr), buffer_length)?;
                match fs::fd_write(state, desc, &data, Some(offset)) {
                    Ok(bytes_read) => {
                        state.write_u64(guest_memory, u64::from(retptr), 0)?;
                        state.write_u64(guest_memory, u64::from(retptr) + 8, bytes_read as u64)?;
                    }
                    Err(errno) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_error(errno)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSync | Self::FsSyncData => {
                let desc = scalar_u32(arguments, 0)?;
                let retptr = scalar_u32(arguments, 1)?;
                let operation_result = fs::fd_sync(state, desc, matches!(self, Self::FsSyncData));
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSetSize => {
                let desc = scalar_u32(arguments, 0)?;
                let size = scalar_u64(arguments, 1)?;
                let retptr = scalar_u32(arguments, 2)?;
                let operation_result = fs::fd_set_size(state, desc, size);
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsStat => {
                let desc = scalar_u32(arguments, 0)?;
                let retptr = scalar_u32(arguments, 1)?;
                match fs::fd_stat(state, desc) {
                    Ok(st) => write_p2_stat(state, guest_memory, retptr, st)?,
                    Err(errno) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_error(errno)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsStatAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_flags = scalar_i32(arguments, 1)?;
                let path_pointer = scalar_u32(arguments, 2)?;
                let path_len = scalar_u32(arguments, 3)?;
                let retptr = scalar_u32(arguments, 4)?;
                match read_guest_utf8(state, guest_memory, path_pointer, path_len)
                    .and_then(|path| fs::path_stat(state, dir_desc, &path, (path_flags & 1) != 0))
                {
                    Ok(st) => write_p2_stat(state, guest_memory, retptr, st)?,
                    Err(errno) => {
                        state.write_u64(guest_memory, u64::from(retptr), 1)?;
                        state.write_u64(
                            guest_memory,
                            u64::from(retptr) + 8,
                            u64::from(wasi_to_p2_error(errno)),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsCreateDirectoryAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                let retptr = scalar_u32(arguments, 3)?;
                let operation_result = read_guest_utf8(state, guest_memory, path_pointer, path_len)
                    .and_then(|path| fs::path_create_directory(state, dir_desc, &path));
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsUnlinkFileAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                let retptr = scalar_u32(arguments, 3)?;
                let operation_result = read_guest_utf8(state, guest_memory, path_pointer, path_len)
                    .and_then(|path| fs::path_unlink_file(state, dir_desc, &path));
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRemoveDirectoryAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                let retptr = scalar_u32(arguments, 3)?;
                let operation_result = read_guest_utf8(state, guest_memory, path_pointer, path_len)
                    .and_then(|path| fs::path_remove_directory(state, dir_desc, &path));
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsRenameAt => {
                let old_dir = scalar_u32(arguments, 0)?;
                let old_pointer = scalar_u32(arguments, 1)?;
                let old_len = scalar_u32(arguments, 2)?;
                let new_dir = scalar_u32(arguments, 3)?;
                let new_pointer = scalar_u32(arguments, 4)?;
                let new_len = scalar_u32(arguments, 5)?;
                let retptr = scalar_u32(arguments, 6)?;
                let operation_result = read_guest_utf8(state, guest_memory, old_pointer, old_len)
                    .and_then(|old_path| {
                        read_guest_utf8(state, guest_memory, new_pointer, new_len).and_then(
                            |new_path| {
                                fs::path_rename(state, old_dir, &old_path, new_dir, &new_path)
                            },
                        )
                    });
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSymlinkAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let old_pointer = scalar_u32(arguments, 1)?;
                let old_len = scalar_u32(arguments, 2)?;
                let new_pointer = scalar_u32(arguments, 3)?;
                let new_len = scalar_u32(arguments, 4)?;
                let retptr = scalar_u32(arguments, 5)?;
                let operation_result = read_guest_utf8(state, guest_memory, old_pointer, old_len)
                    .and_then(|old_path| {
                        read_guest_utf8(state, guest_memory, new_pointer, new_len).and_then(
                            |new_path| fs::path_symlink(state, &old_path, dir_desc, &new_path),
                        )
                    });
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsLinkAt => {
                let old_dir = scalar_u32(arguments, 0)?;
                let old_flags = scalar_i32(arguments, 1)?;
                let old_pointer = scalar_u32(arguments, 2)?;
                let old_len = scalar_u32(arguments, 3)?;
                let new_dir = scalar_u32(arguments, 4)?;
                let new_pointer = scalar_u32(arguments, 5)?;
                let new_len = scalar_u32(arguments, 6)?;
                let retptr = scalar_u32(arguments, 7)?;
                let follow_symlinks = (old_flags & 1) != 0;
                let operation_result = read_guest_utf8(state, guest_memory, old_pointer, old_len)
                    .and_then(|old_path| {
                        read_guest_utf8(state, guest_memory, new_pointer, new_len).and_then(
                            |new_path| {
                                fs::path_link(
                                    state,
                                    old_dir,
                                    &old_path,
                                    new_dir,
                                    &new_path,
                                    follow_symlinks,
                                )
                            },
                        )
                    });
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadlinkAt => {
                let dir_desc = scalar_u32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                let retptr = scalar_u32(arguments, 3)?;
                let mut readlink_buffer = [0u8; 4096];
                match read_guest_utf8(state, guest_memory, path_pointer, path_len).and_then(
                    |path| fs::path_readlink(state, dir_desc, &path, &mut readlink_buffer),
                ) {
                    Ok(bytes_read) => {
                        let buffer_ptr =
                            state.cabi_alloc(readlink_buffer[..bytes_read].to_vec(), 1)?;
                        let mut return_bytes = [0u8; 12];
                        return_bytes[4..8].copy_from_slice(&buffer_ptr.to_le_bytes());
                        return_bytes[8..12].copy_from_slice(&(bytes_read as u32).to_le_bytes());
                        state.write_guest(guest_memory, u64::from(retptr), &return_bytes)?;
                    }
                    Err(errno) => {
                        let mut return_bytes = [0u8; 8];
                        return_bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
                        return_bytes[4..8].copy_from_slice(&wasi_to_p2_error(errno).to_le_bytes());
                        state.write_guest(guest_memory, u64::from(retptr), &return_bytes)?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsSetTimes => {
                let desc = scalar_u32(arguments, 0)?;
                let acc_tag = scalar_i32(arguments, 1)?;
                let acc_sec = scalar_u64(arguments, 2)?;
                let acc_nsec = scalar_i32(arguments, 3)?;
                let mod_tag = scalar_i32(arguments, 4)?;
                let mod_sec = scalar_u64(arguments, 5)?;
                let mod_nsec = scalar_i32(arguments, 6)?;
                let retptr = scalar_u32(arguments, 7)?;
                let mut fst_flags = 0u16;
                let mut valid = true;
                match acc_tag {
                    0 => {}
                    1 => fst_flags |= 2,
                    2 if (0..1_000_000_000).contains(&acc_nsec) => fst_flags |= 1,
                    _ => valid = false,
                }
                match mod_tag {
                    0 => {}
                    1 => fst_flags |= 8,
                    2 if (0..1_000_000_000).contains(&mod_nsec) => fst_flags |= 4,
                    _ => valid = false,
                }
                let operation_result = if !valid {
                    Err(WASI_EINVAL)
                } else {
                    let atime = acc_sec
                        .saturating_mul(1_000_000_000)
                        .saturating_add(acc_nsec.max(0) as u64);
                    let mtime = mod_sec
                        .saturating_mul(1_000_000_000)
                        .saturating_add(mod_nsec.max(0) as u64);
                    fs::fd_set_times(state, desc, atime, mtime, fst_flags)
                };
                write_p2_unit_result(state, guest_memory, retptr, operation_result)?;
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadDirectory => {
                let desc = scalar_u32(arguments, 0)?;
                let retptr = scalar_u32(arguments, 1)?;
                match fs::open_dir_stream(state, desc) {
                    Ok(stream_id) => {
                        state.write_u32(guest_memory, u64::from(retptr), 0)?;
                        state.write_u32(guest_memory, u64::from(retptr) + 4, stream_id)?;
                    }
                    Err(errno) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 4,
                            wasi_to_p2_error(errno),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
            Self::FsReadDirectoryEntry => {
                let stream = scalar_u32(arguments, 0)?;
                let retptr = scalar_u32(arguments, 1)?;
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
                        let name_len = u32::try_from(name.len()).map_err(|_| {
                            TerminalEffectRejection::new(
                                "WASI Preview 2 directory entry name exceeds u32",
                            )
                        })?;
                        let name_pointer = state.cabi_alloc(name.into_bytes(), 1)?;
                        let mut return_bytes = [0u8; 20];
                        return_bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
                        return_bytes[8..12].copy_from_slice(&p2_dtype.to_le_bytes());
                        return_bytes[12..16].copy_from_slice(&name_pointer.to_le_bytes());
                        return_bytes[16..20].copy_from_slice(&name_len.to_le_bytes());
                        state.write_guest(guest_memory, u64::from(retptr), &return_bytes)?;
                    }
                    Err(errno) => {
                        state.write_u32(guest_memory, u64::from(retptr), 1)?;
                        state.write_u32(
                            guest_memory,
                            u64::from(retptr) + 4,
                            wasi_to_p2_error(errno),
                        )?;
                    }
                }
                Ok(TerminalEffectResult::Unit)
            }
        }
    }
}

// @Volatile: discriminants match `wasi:filesystem/types@0.2.0` `error-code`.
fn wasi_to_p2_error(errno: i32) -> u32 {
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
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    retptr: u32,
    operation_result: Result<(), i32>,
) -> Result<(), TerminalEffectRejection> {
    let mut return_bytes = [0u8; 8];
    if let Err(errno) = operation_result {
        return_bytes[0..4].copy_from_slice(&1u32.to_le_bytes());
        return_bytes[4..8].copy_from_slice(&wasi_to_p2_error(errno).to_le_bytes());
    }
    state.write_guest(guest_memory, u64::from(retptr), &return_bytes)
}

// @Volatile: 14-word (112-byte) Canonical ABI layout for
// `result<descriptor-stat, error-code>` with `option<datetime>` tags.
fn write_p2_stat(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    retptr: u32,
    st: fs::WasiStat,
) -> Result<(), TerminalEffectRejection> {
    let p2_ft = match st.filetype {
        WASI_FILETYPE_DIRECTORY => 3u64,
        WASI_FILETYPE_SYMBOLIC_LINK => 5u64,
        WASI_FILETYPE_REGULAR_FILE => 6u64,
        _ => 0u64,
    };
    let words = [
        0,
        p2_ft,
        st.nlink,
        st.size,
        1,
        st.atime_ns / 1_000_000_000,
        st.atime_ns % 1_000_000_000,
        1,
        st.mtime_ns / 1_000_000_000,
        st.mtime_ns % 1_000_000_000,
        1,
        st.ctime_ns / 1_000_000_000,
        st.ctime_ns % 1_000_000_000,
        0,
    ];
    let mut bytes = [0u8; 14 * 8];
    for (word_index, word) in words.into_iter().enumerate() {
        let byte_offset = word_index * 8;
        bytes[byte_offset..byte_offset + 8].copy_from_slice(&word.to_le_bytes());
    }
    state.write_guest(guest_memory, u64::from(retptr), &bytes)
}

// We dispatch `wasi_snapshot_preview1` imports against `WasmHostState` and
// guest linear memory.

use terminal_interpreter::{
    TerminalEffectRejection, TerminalEffectResult, TerminalGuestMemory, TerminalScalarValue,
};

use super::fs::{self, WasiStat};
use super::{
    MAXIMUM_WASI_IOVECS, MAXIMUM_WASI_POLL_SUBSCRIPTIONS, MAXIMUM_WASI_READLINK_BYTES,
    MAXIMUM_WASI_TRANSFER_BYTES, WasmHostState, i32_result, read_guest_utf8, scalar_i32,
    scalar_u32, scalar_u64, wasi_clock_now, wasi_sleep_ns,
};

pub(super) const WASI_ESUCCESS: i32 = 0;
pub(super) const WASI_EACCES: i32 = 2;
pub(super) const WASI_EAGAIN: i32 = 6;
pub(super) const WASI_EBADF: i32 = 8;
pub(super) const WASI_EEXIST: i32 = 20;
pub(super) const WASI_EFAULT: i32 = 21;
pub(super) const WASI_EFBIG: i32 = 22;
pub(super) const WASI_EINVAL: i32 = 28;
pub(super) const WASI_EIO: i32 = 29;
pub(super) const WASI_EISDIR: i32 = 31;
pub(super) const WASI_ELOOP: i32 = 32;
pub(super) const WASI_EMFILE: i32 = 34;
pub(super) const WASI_ENAMETOOLONG: i32 = 37;
pub(super) const WASI_ENOENT: i32 = 44;
pub(super) const WASI_ENOSPC: i32 = 51;
pub(super) const WASI_ENOTDIR: i32 = 54;
pub(super) const WASI_ENOTEMPTY: i32 = 55;
pub(super) const WASI_ENOTSUP: i32 = 58;
pub(super) const WASI_EPERM: i32 = 63;
pub(super) const WASI_ENOTCAPABLE: i32 = 76;

const WASI_PROGRAM_NAME: &str = "omega-program";

pub(super) const WASI_FILETYPE_DIRECTORY: u8 = 3;
pub(super) const WASI_FILETYPE_REGULAR_FILE: u8 = 4;
pub(super) const WASI_FILETYPE_SYMBOLIC_LINK: u8 = 7;

#[derive(Clone, Copy, Debug)]
pub(super) enum WasiP1Op {
    FdWrite,
    FdRead,
    FdPread,
    FdPwrite,
    FdClose,
    FdSync,
    FdDatasync,
    FdFilestatGet,
    FdFilestatSetSize,
    FdFilestatSetTimes,
    FdReaddir,
    PathOpen,
    PathFilestatGet,
    PathCreateDirectory,
    PathUnlinkFile,
    PathRemoveDirectory,
    PathRename,
    PathSymlink,
    PathReadlink,
    PathLink,
    ArgsSizesGet,
    ArgsGet,
    ClockTimeGet,
    PollOneoff,
}

impl WasiP1Op {
    pub(super) fn from_name(name: &str) -> Option<Self> {
        match name {
            "fd_write" => Some(Self::FdWrite),
            "fd_read" => Some(Self::FdRead),
            "fd_pread" => Some(Self::FdPread),
            "fd_pwrite" => Some(Self::FdPwrite),
            "fd_close" => Some(Self::FdClose),
            "fd_sync" => Some(Self::FdSync),
            "fd_datasync" => Some(Self::FdDatasync),
            "fd_filestat_get" => Some(Self::FdFilestatGet),
            "fd_filestat_set_size" => Some(Self::FdFilestatSetSize),
            "fd_filestat_set_times" => Some(Self::FdFilestatSetTimes),
            "fd_readdir" => Some(Self::FdReaddir),
            "path_open" => Some(Self::PathOpen),
            "path_filestat_get" => Some(Self::PathFilestatGet),
            "path_create_directory" => Some(Self::PathCreateDirectory),
            "path_unlink_file" => Some(Self::PathUnlinkFile),
            "path_remove_directory" => Some(Self::PathRemoveDirectory),
            "path_rename" => Some(Self::PathRename),
            "path_symlink" => Some(Self::PathSymlink),
            "path_readlink" => Some(Self::PathReadlink),
            "path_link" => Some(Self::PathLink),
            "args_sizes_get" => Some(Self::ArgsSizesGet),
            "args_get" => Some(Self::ArgsGet),
            "clock_time_get" => Some(Self::ClockTimeGet),
            "poll_oneoff" => Some(Self::PollOneoff),
            _ => None,
        }
    }

    pub(super) fn execute(
        self,
        state: &mut WasmHostState<'_>,
        guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
        arguments: &[TerminalScalarValue],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let errno = match self {
            Self::FdWrite => exec_fd_write(state, guest_memory, arguments, false)?,
            Self::FdPwrite => exec_fd_write(state, guest_memory, arguments, true)?,
            Self::FdRead => exec_fd_read(state, guest_memory, arguments, false)?,
            Self::FdPread => exec_fd_read(state, guest_memory, arguments, true)?,
            Self::FdClose => {
                let fd = scalar_i32(arguments, 0)?;
                match u32::try_from(fd) {
                    Ok(descriptor) => fs::fd_close(state, descriptor)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    Err(_) => WASI_EBADF,
                }
            }
            Self::FdSync | Self::FdDatasync => {
                let fd = scalar_i32(arguments, 0)?;
                let data_only = matches!(self, Self::FdDatasync);
                match u32::try_from(fd) {
                    Ok(descriptor) => fs::fd_sync(state, descriptor, data_only)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    Err(_) => WASI_EBADF,
                }
            }
            Self::FdFilestatGet => {
                let fd = scalar_i32(arguments, 0)?;
                let buffer_pointer = scalar_u32(arguments, 1)?;
                match u32::try_from(fd) {
                    Ok(descriptor) => match fs::fd_stat(state, descriptor) {
                        Ok(st) => write_filestat(state, guest_memory, buffer_pointer, st)?,
                        Err(errno) => errno,
                    },
                    Err(_) => WASI_EBADF,
                }
            }
            Self::FdFilestatSetSize => {
                let fd = scalar_i32(arguments, 0)?;
                let size = scalar_u64(arguments, 1)?;
                match u32::try_from(fd) {
                    Ok(descriptor) => fs::fd_set_size(state, descriptor, size)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    Err(_) => WASI_EBADF,
                }
            }
            Self::FdFilestatSetTimes => {
                let fd = scalar_i32(arguments, 0)?;
                let atim = scalar_u64(arguments, 1)?;
                let mtim = scalar_u64(arguments, 2)?;
                let raw_flags = scalar_i32(arguments, 3)?;
                let Ok(fst_flags) = u16::try_from(raw_flags) else {
                    return i32_result(WASI_EINVAL);
                };
                if fst_flags & !0x0F != 0 || (fst_flags & 3) == 3 || (fst_flags & 12) == 12 {
                    return i32_result(WASI_EINVAL);
                }
                match u32::try_from(fd) {
                    Ok(descriptor) => fs::fd_set_times(state, descriptor, atim, mtim, fst_flags)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    Err(_) => WASI_EBADF,
                }
            }
            Self::FdReaddir => exec_fd_readdir(state, guest_memory, arguments)?,
            Self::PathOpen => exec_path_open(state, guest_memory, arguments)?,
            Self::PathFilestatGet => {
                let dir_fd = scalar_i32(arguments, 0)?;
                let flags = scalar_i32(arguments, 1)?;
                let path_pointer = scalar_u32(arguments, 2)?;
                let path_len = scalar_u32(arguments, 3)?;
                let buffer_pointer = scalar_u32(arguments, 4)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, path_pointer, path_len),
                ) {
                    (Ok(dfd), Ok(path)) => match fs::path_stat(state, dfd, &path, (flags & 1) != 0)
                    {
                        Ok(st) => write_filestat(state, guest_memory, buffer_pointer, st)?,
                        Err(errno) => errno,
                    },
                    (Err(_), _) => WASI_EBADF,
                    (_, Err(errno)) => errno,
                }
            }
            Self::PathCreateDirectory => {
                let dir_fd = scalar_i32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, path_pointer, path_len),
                ) {
                    (Ok(dfd), Ok(path)) => fs::path_create_directory(state, dfd, &path)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    (Err(_), _) => WASI_EBADF,
                    (_, Err(errno)) => errno,
                }
            }
            Self::PathUnlinkFile => {
                let dir_fd = scalar_i32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, path_pointer, path_len),
                ) {
                    (Ok(dfd), Ok(path)) => fs::path_unlink_file(state, dfd, &path)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    (Err(_), _) => WASI_EBADF,
                    (_, Err(errno)) => errno,
                }
            }
            Self::PathRemoveDirectory => {
                let dir_fd = scalar_i32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, path_pointer, path_len),
                ) {
                    (Ok(dfd), Ok(path)) => fs::path_remove_directory(state, dfd, &path)
                        .err()
                        .unwrap_or(WASI_ESUCCESS),
                    (Err(_), _) => WASI_EBADF,
                    (_, Err(errno)) => errno,
                }
            }
            Self::PathRename => {
                let old_fd = scalar_i32(arguments, 0)?;
                let old_pointer = scalar_u32(arguments, 1)?;
                let old_len = scalar_u32(arguments, 2)?;
                let new_fd = scalar_i32(arguments, 3)?;
                let new_pointer = scalar_u32(arguments, 4)?;
                let new_len = scalar_u32(arguments, 5)?;
                match (
                    u32::try_from(old_fd),
                    u32::try_from(new_fd),
                    read_guest_utf8(state, guest_memory, old_pointer, old_len),
                    read_guest_utf8(state, guest_memory, new_pointer, new_len),
                ) {
                    (Ok(ofd), Ok(nfd), Ok(old_path), Ok(new_path)) => {
                        fs::path_rename(state, ofd, &old_path, nfd, &new_path)
                            .err()
                            .unwrap_or(WASI_ESUCCESS)
                    }
                    (Err(_), _, _, _) | (_, Err(_), _, _) => WASI_EBADF,
                    (_, _, Err(errno), _) | (_, _, _, Err(errno)) => errno,
                }
            }
            Self::PathSymlink => {
                let old_pointer = scalar_u32(arguments, 0)?;
                let old_len = scalar_u32(arguments, 1)?;
                let dir_fd = scalar_i32(arguments, 2)?;
                let new_pointer = scalar_u32(arguments, 3)?;
                let new_len = scalar_u32(arguments, 4)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, old_pointer, old_len),
                    read_guest_utf8(state, guest_memory, new_pointer, new_len),
                ) {
                    (Ok(dfd), Ok(old_path), Ok(new_path)) => {
                        fs::path_symlink(state, &old_path, dfd, &new_path)
                            .err()
                            .unwrap_or(WASI_ESUCCESS)
                    }
                    (Err(_), _, _) => WASI_EBADF,
                    (_, Err(errno), _) | (_, _, Err(errno)) => errno,
                }
            }
            Self::PathReadlink => {
                let dir_fd = scalar_i32(arguments, 0)?;
                let path_pointer = scalar_u32(arguments, 1)?;
                let path_len = scalar_u32(arguments, 2)?;
                let buffer_pointer = scalar_u32(arguments, 3)?;
                let buffer_length = scalar_u32(arguments, 4)?;
                let bufused = scalar_u32(arguments, 5)?;
                match (
                    u32::try_from(dir_fd),
                    read_guest_utf8(state, guest_memory, path_pointer, path_len),
                ) {
                    (Ok(dfd), Ok(path)) => {
                        let bounded_len = (buffer_length as usize).min(MAXIMUM_WASI_READLINK_BYTES);
                        let mut readlink_buffer = vec![0u8; bounded_len];
                        match fs::path_readlink(state, dfd, &path, &mut readlink_buffer) {
                            Ok(bytes_read) => {
                                state.write_guest(
                                    guest_memory,
                                    u64::from(buffer_pointer),
                                    &readlink_buffer[..bytes_read],
                                )?;
                                state.write_u32(
                                    guest_memory,
                                    u64::from(bufused),
                                    bytes_read as u32,
                                )?;
                                WASI_ESUCCESS
                            }
                            Err(errno) => errno,
                        }
                    }
                    (Err(_), _) => WASI_EBADF,
                    (_, Err(errno)) => errno,
                }
            }
            Self::PathLink => {
                let old_fd = scalar_i32(arguments, 0)?;
                let old_flags = scalar_i32(arguments, 1)?;
                let old_pointer = scalar_u32(arguments, 2)?;
                let old_len = scalar_u32(arguments, 3)?;
                let new_fd = scalar_i32(arguments, 4)?;
                let new_pointer = scalar_u32(arguments, 5)?;
                let new_len = scalar_u32(arguments, 6)?;
                match (
                    u32::try_from(old_fd),
                    u32::try_from(new_fd),
                    read_guest_utf8(state, guest_memory, old_pointer, old_len),
                    read_guest_utf8(state, guest_memory, new_pointer, new_len),
                ) {
                    (Ok(ofd), Ok(nfd), Ok(old_path), Ok(new_path)) => {
                        fs::path_link(state, ofd, &old_path, nfd, &new_path, (old_flags & 1) != 0)
                            .err()
                            .unwrap_or(WASI_ESUCCESS)
                    }
                    (Err(_), _, _, _) | (_, Err(_), _, _) => WASI_EBADF,
                    (_, _, Err(errno), _) | (_, _, _, Err(errno)) => errno,
                }
            }
            Self::ArgsSizesGet => {
                let argc_pointer = scalar_u32(arguments, 0)?;
                let buffer_size_pointer = scalar_u32(arguments, 1)?;
                let argc = state
                    .guest_arguments
                    .len()
                    .checked_add(1)
                    .and_then(|count| u32::try_from(count).ok())
                    .ok_or_else(|| {
                        TerminalEffectRejection::new("WASI argument count overflows u32")
                    })?;
                let mut total_bytes: u32 = u32::try_from(WASI_PROGRAM_NAME.len() + 1)
                    .map_err(|_| TerminalEffectRejection::new("WASI argument buffer overflow"))?;
                for argument in &state.guest_arguments {
                    let arg_len = argument
                        .len()
                        .checked_add(1)
                        .and_then(|len| u32::try_from(len).ok())
                        .ok_or_else(|| {
                            TerminalEffectRejection::new("WASI argument buffer length overflow")
                        })?;
                    total_bytes = total_bytes.checked_add(arg_len).ok_or_else(|| {
                        TerminalEffectRejection::new("WASI argument buffer size overflows u32")
                    })?;
                }
                state.write_u32(guest_memory, u64::from(argc_pointer), argc)?;
                state.write_u32(guest_memory, u64::from(buffer_size_pointer), total_bytes)?;
                WASI_ESUCCESS
            }
            Self::ArgsGet => {
                let argv_pointer = scalar_u32(arguments, 0)?;
                let mut buffer_cursor = scalar_u32(arguments, 1)?;
                // Temporarily move `guest_arguments` out of `state` so we can
                // mutably borrow `state` for `write_u32`/`write_guest` while
                // iterating, then restore it even on error.
                let guest_arguments = std::mem::take(&mut state.guest_arguments);
                let write_result: Result<(), TerminalEffectRejection> = (|| {
                    for (argument_index, argument) in std::iter::once(WASI_PROGRAM_NAME)
                        .chain(guest_arguments.iter().map(AsRef::<str>::as_ref))
                        .enumerate()
                    {
                        let slot = u64::from(argv_pointer) + (argument_index as u64) * 4;
                        state.write_u32(guest_memory, slot, buffer_cursor)?;
                        let argument_bytes = argument.as_bytes();
                        if !argument_bytes.is_empty() {
                            state.write_guest(
                                guest_memory,
                                u64::from(buffer_cursor),
                                argument_bytes,
                            )?;
                        }
                        state.write_guest(
                            guest_memory,
                            u64::from(buffer_cursor) + (argument_bytes.len() as u64),
                            &[0u8],
                        )?;
                        let advance = u32::try_from(argument_bytes.len().saturating_add(1))
                            .map_err(|_| {
                                TerminalEffectRejection::new("WASI argument buffer length overflow")
                            })?;
                        buffer_cursor = buffer_cursor.checked_add(advance).ok_or_else(|| {
                            TerminalEffectRejection::new("WASI argument buffer cursor overflow")
                        })?;
                    }
                    Ok(())
                })();
                state.guest_arguments = guest_arguments;
                write_result?;
                WASI_ESUCCESS
            }
            Self::ClockTimeGet => {
                let clock_id = scalar_u32(arguments, 0)?;
                let _precision = scalar_u64(arguments, 1)?;
                let time_pointer = scalar_u32(arguments, 2)?;
                let (mono, wall) = wasi_clock_now(state.clock.as_ref(), clock_id)?;
                let timestamp = if clock_id == 0 { wall } else { mono };
                state.write_u64(guest_memory, u64::from(time_pointer), timestamp)?;
                WASI_ESUCCESS
            }
            Self::PollOneoff => {
                let in_subs = scalar_u32(arguments, 0)?;
                let out_events = scalar_u32(arguments, 1)?;
                let nsubs = scalar_u32(arguments, 2)?;
                let nevents_pointer = scalar_u32(arguments, 3)?;
                if nsubs == 0 {
                    state.write_u32(guest_memory, u64::from(nevents_pointer), 0)?;
                    WASI_ESUCCESS
                } else if nsubs > MAXIMUM_WASI_POLL_SUBSCRIPTIONS {
                    WASI_EINVAL
                } else {
                    // @Volatile: WASI Preview 1 `subscription` is 48 bytes and `event` is 32 bytes.
                    for subscription_index in 0..nsubs {
                        let sub_offset = u64::from(in_subs)
                            .checked_add(u64::from(subscription_index) * 48)
                            .ok_or_else(|| {
                                TerminalEffectRejection::new(
                                    "WASI poll subscription address overflow",
                                )
                            })?;
                        let sub = state.read_guest(guest_memory, sub_offset, 48)?;
                        let userdata = &sub[0..8];
                        let tag = sub[8];
                        if tag == 0 {
                            let clock_id = u32::from_le_bytes(sub[16..20].try_into().unwrap());
                            let timeout = u64::from_le_bytes(sub[24..32].try_into().unwrap());
                            let flags = u16::from_le_bytes(sub[40..42].try_into().unwrap());
                            let wait_ns = if (flags & 1) != 0 {
                                let (mono, wall) = wasi_clock_now(state.clock.as_ref(), clock_id)?;
                                let now = if clock_id == 0 { wall } else { mono };
                                timeout.saturating_sub(now)
                            } else {
                                timeout
                            };
                            wasi_sleep_ns(state.clock.as_ref(), wait_ns)?;
                        }
                        let mut event = [0u8; 32];
                        event[0..8].copy_from_slice(userdata);
                        event[10] = tag;
                        let event_offset = u64::from(out_events)
                            .checked_add(u64::from(subscription_index) * 32)
                            .ok_or_else(|| {
                                TerminalEffectRejection::new("WASI poll event address overflow")
                            })?;
                        state.write_guest(guest_memory, event_offset, &event)?;
                    }
                    state.write_u32(guest_memory, u64::from(nevents_pointer), nsubs)?;
                    WASI_ESUCCESS
                }
            }
        };
        i32_result(errno)
    }
}

fn exec_fd_write(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    arguments: &[TerminalScalarValue],
    positional: bool,
) -> Result<i32, TerminalEffectRejection> {
    let fd = scalar_i32(arguments, 0)?;
    let iovs = scalar_u32(arguments, 1)?;
    let iovs_len = scalar_u32(arguments, 2)?;
    let offset = if positional {
        Some(scalar_u64(arguments, 3)?)
    } else {
        None
    };
    let nwritten_pointer = scalar_u32(arguments, if positional { 4 } else { 3 })?;
    if iovs_len > MAXIMUM_WASI_IOVECS {
        return Ok(WASI_EINVAL);
    }

    let mut chunks = Vec::with_capacity((iovs_len as usize).min(64));
    let mut collected_bytes = 0usize;
    for vector_index in 0..iovs_len {
        let remaining = MAXIMUM_WASI_TRANSFER_BYTES.saturating_sub(collected_bytes);
        if remaining == 0 {
            break;
        }
        let entry = state.read_guest(
            guest_memory,
            u64::from(iovs) + u64::from(vector_index) * 8,
            8,
        )?;
        let buffer_pointer = u32::from_le_bytes(entry[0..4].try_into().unwrap());
        let len = (u32::from_le_bytes(entry[4..8].try_into().unwrap()) as usize).min(remaining);
        if len > 0 {
            chunks.push(state.read_guest(guest_memory, u64::from(buffer_pointer), len)?);
            collected_bytes += len;
        }
    }

    if !positional && (fd == 1 || fd == 2) {
        let total: usize = chunks.iter().map(Vec::len).sum();
        let slices: Vec<&[u8]> = chunks.iter().map(Vec::as_slice).collect();
        state.output.append(i128::from(fd), &slices)?;
        state.write_u32(guest_memory, u64::from(nwritten_pointer), total as u32)?;
        return Ok(WASI_ESUCCESS);
    }

    let Ok(ufd) = u32::try_from(fd) else {
        return Ok(WASI_EBADF);
    };
    let mut total = 0usize;
    let mut cur_off = offset;
    for chunk in chunks {
        match fs::fd_write(state, ufd, &chunk, cur_off) {
            Ok(bytes_written) => {
                total += bytes_written;
                if let Some(current_offset) = cur_off.as_mut() {
                    *current_offset = current_offset.saturating_add(bytes_written as u64);
                }
                if bytes_written < chunk.len() {
                    break;
                }
            }
            Err(errno) if total == 0 => return Ok(errno),
            Err(_) => break,
        }
    }
    state.write_u32(guest_memory, u64::from(nwritten_pointer), total as u32)?;
    Ok(WASI_ESUCCESS)
}

fn exec_fd_read(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    arguments: &[TerminalScalarValue],
    positional: bool,
) -> Result<i32, TerminalEffectRejection> {
    let fd = scalar_i32(arguments, 0)?;
    let iovs = scalar_u32(arguments, 1)?;
    let iovs_len = scalar_u32(arguments, 2)?;
    let offset = if positional {
        Some(scalar_u64(arguments, 3)?)
    } else {
        None
    };
    let nread_pointer = scalar_u32(arguments, if positional { 4 } else { 3 })?;
    if iovs_len > MAXIMUM_WASI_IOVECS {
        return Ok(WASI_EINVAL);
    }

    let mut total = 0usize;
    let mut cur_off = offset;
    let mut read_scratch = Vec::new();
    for vector_index in 0..iovs_len {
        let remaining = MAXIMUM_WASI_TRANSFER_BYTES.saturating_sub(total);
        if remaining == 0 {
            break;
        }
        let entry = state.read_guest(
            guest_memory,
            u64::from(iovs) + u64::from(vector_index) * 8,
            8,
        )?;
        let buffer_pointer = u32::from_le_bytes(entry[0..4].try_into().unwrap());
        let len = (u32::from_le_bytes(entry[4..8].try_into().unwrap()) as usize).min(remaining);
        if len == 0 {
            continue;
        }
        if !positional && fd == 0 {
            let got = state.read_stdin_bytes(len)?;
            let bytes_read = got.len();
            if bytes_read > 0 {
                state.write_guest(guest_memory, u64::from(buffer_pointer), &got)?;
                total += bytes_read;
            }
            if bytes_read < len {
                break;
            }
        } else {
            let Ok(ufd) = u32::try_from(fd) else {
                return Ok(WASI_EBADF);
            };
            if read_scratch.len() < len {
                read_scratch.resize(len, 0u8);
            }
            match fs::fd_read(state, ufd, &mut read_scratch[..len], cur_off) {
                Ok(bytes_read) => {
                    if bytes_read > 0 {
                        state.write_guest(
                            guest_memory,
                            u64::from(buffer_pointer),
                            &read_scratch[..bytes_read],
                        )?;
                        total += bytes_read;
                        if let Some(current_offset) = cur_off.as_mut() {
                            *current_offset = current_offset.saturating_add(bytes_read as u64);
                        }
                    }
                    if bytes_read < len {
                        break;
                    }
                }
                Err(errno) if total == 0 => return Ok(errno),
                Err(_) => break,
            }
        }
    }
    state.write_u32(guest_memory, u64::from(nread_pointer), total as u32)?;
    Ok(WASI_ESUCCESS)
}

fn exec_path_open(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    arguments: &[TerminalScalarValue],
) -> Result<i32, TerminalEffectRejection> {
    let dir_fd = scalar_i32(arguments, 0)?;
    let dirflags = scalar_i32(arguments, 1)?;
    let path_pointer = scalar_u32(arguments, 2)?;
    let path_len = scalar_u32(arguments, 3)?;
    let Ok(oflags) = u16::try_from(scalar_i32(arguments, 4)?) else {
        return Ok(WASI_EINVAL);
    };
    if oflags & !0x0F != 0 {
        return Ok(WASI_EINVAL);
    }
    let rights_base = scalar_u64(arguments, 5)?;
    let _rights_inheriting = scalar_u64(arguments, 6)?;
    let Ok(fdflags) = u16::try_from(scalar_i32(arguments, 7)?) else {
        return Ok(WASI_EINVAL);
    };
    let opened_fd_pointer = scalar_u32(arguments, 8)?;

    let Ok(dfd) = u32::try_from(dir_fd) else {
        return Ok(WASI_EBADF);
    };
    let path = match read_guest_utf8(state, guest_memory, path_pointer, path_len) {
        Ok(path) => path,
        Err(errno) => return Ok(errno),
    };
    let read = (rights_base & (1 << 1)) != 0; // RIGHT_FD_READ
    let write = (rights_base & (1 << 6)) != 0; // RIGHT_FD_WRITE
    let append = (fdflags & 1) != 0;
    let follow_symlinks = (dirflags & 1) != 0;
    match fs::path_open(
        state,
        dfd,
        &path,
        fs::PathOpenOptions {
            oflags,
            read,
            write,
            append,
            follow_symlinks,
        },
    ) {
        Ok(fd) => {
            state.write_u32(guest_memory, u64::from(opened_fd_pointer), fd)?;
            Ok(WASI_ESUCCESS)
        }
        Err(errno) => Ok(errno),
    }
}

fn exec_fd_readdir(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    arguments: &[TerminalScalarValue],
) -> Result<i32, TerminalEffectRejection> {
    let fd = scalar_i32(arguments, 0)?;
    let buffer_pointer = scalar_u32(arguments, 1)?;
    let buffer_length = scalar_u32(arguments, 2)?;
    let cookie = scalar_u64(arguments, 3)?;
    let bufused_pointer = scalar_u32(arguments, 4)?;
    let Ok(ufd) = u32::try_from(fd) else {
        return Ok(WASI_EBADF);
    };
    let entries = match fs::list_directory(state, ufd) {
        Ok(entries) => entries,
        Err(errno) => return Ok(errno),
    };
    let effective_buf_len = (buffer_length as usize).min(MAXIMUM_WASI_TRANSFER_BYTES);
    let mut directory_entry_bytes = Vec::with_capacity(effective_buf_len.min(4096));
    let skip_count = usize::try_from(cookie).unwrap_or(usize::MAX);
    for (entry_index, (name, wtype)) in entries.into_iter().enumerate().skip(skip_count) {
        let next_cookie = (entry_index as u64) + 1;
        let name_bytes = name.as_bytes();
        let Ok(name_len_u32) = u32::try_from(name_bytes.len()) else {
            return Ok(WASI_ENAMETOOLONG);
        };
        let mut header = [0u8; 24];
        header[0..8].copy_from_slice(&next_cookie.to_le_bytes());
        header[8..16].copy_from_slice(&next_cookie.to_le_bytes());
        header[16..20].copy_from_slice(&name_len_u32.to_le_bytes());
        header[20] = wtype;
        let needed = directory_entry_bytes
            .len()
            .checked_add(24)
            .and_then(|size| size.checked_add(name_bytes.len()));
        if needed.is_some_and(|total| total <= effective_buf_len) {
            directory_entry_bytes.extend_from_slice(&header);
            directory_entry_bytes.extend_from_slice(name_bytes);
        } else {
            let space = effective_buf_len.saturating_sub(directory_entry_bytes.len());
            if space >= 24 {
                directory_entry_bytes.extend_from_slice(&header);
                let remaining_space = space - 24;
                directory_entry_bytes
                    .extend_from_slice(&name_bytes[..remaining_space.min(name_bytes.len())]);
            }
            break;
        }
    }
    if !directory_entry_bytes.is_empty() {
        state.write_guest(
            guest_memory,
            u64::from(buffer_pointer),
            &directory_entry_bytes,
        )?;
    }
    state.write_u32(
        guest_memory,
        u64::from(bufused_pointer),
        directory_entry_bytes.len() as u32,
    )?;
    Ok(WASI_ESUCCESS)
}

// @Volatile: WASI Preview 1 `filestat` is 64 bytes with 8-byte alignment
// padding after the 1-byte `filetype` field at offset 16.
fn write_filestat(
    state: &mut WasmHostState<'_>,
    guest_memory: &mut (impl TerminalGuestMemory + ?Sized),
    buffer_pointer: u32,
    stat: WasiStat,
) -> Result<i32, TerminalEffectRejection> {
    let mut buffer = [0u8; 64];
    buffer[0..8].copy_from_slice(&stat.dev.to_le_bytes());
    buffer[8..16].copy_from_slice(&stat.ino.to_le_bytes());
    buffer[16] = stat.filetype;
    buffer[24..32].copy_from_slice(&stat.nlink.to_le_bytes());
    buffer[32..40].copy_from_slice(&stat.size.to_le_bytes());
    buffer[40..48].copy_from_slice(&stat.atime_ns.to_le_bytes());
    buffer[48..56].copy_from_slice(&stat.mtime_ns.to_le_bytes());
    buffer[56..64].copy_from_slice(&stat.ctime_ns.to_le_bytes());
    state.write_guest(guest_memory, u64::from(buffer_pointer), &buffer)?;
    Ok(WASI_ESUCCESS)
}

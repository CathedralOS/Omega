// Flat-packed output path validation, root-descriptor handoff, and bounded
// regular-file collection for `private_root`.
use super::PrivateFilesystemPurpose;
use std::{io, sync::Arc};

/// Byte paths are relative to the root of the new filesystem. Initial files are
/// ordinary data. An output name asks only for presence and regular-file bytes.
#[derive(Debug, Default)]
pub struct PrivateFilesystemFiles {
    pub initial: Vec<(Vec<u8>, Arc<[u8]>)>,
    pub outputs: Vec<Vec<u8>>,
}

#[derive(Debug, Default)]
struct FlatOutputPaths {
    bytes: Vec<u8>,
    /// Cumulative byte end offsets for each stored relative path.
    ends: Vec<usize>,
}

impl FlatOutputPaths {
    fn try_from_slices<Item: AsRef<[u8]>>(
        paths: impl IntoIterator<Item = Item>,
    ) -> io::Result<Self> {
        let iterator = paths.into_iter();
        let (lower_bound, _) = iterator.size_hint();
        let mut pool = Self {
            bytes: Vec::new(),
            ends: Vec::with_capacity(lower_bound),
        };
        for path in iterator {
            let bytes = path.as_ref();
            if !is_valid_private_relative_path(bytes) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "private file needs a canonical relative byte path",
                ));
            }
            pool.bytes.extend_from_slice(bytes);
            pool.ends.push(pool.bytes.len());
        }
        Ok(pool)
    }

    #[cfg(target_os = "linux")]
    fn len(&self) -> usize {
        self.ends.len()
    }

    fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    #[cfg(target_os = "linux")]
    fn iter(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        (0..self.ends.len()).map(|index| {
            let end = self.ends[index];
            let start = index
                .checked_sub(1)
                .map_or(0, |previous_index| self.ends[previous_index]);
            &self.bytes[start..end]
        })
    }
}

pub struct PrivateFilesystemOutputs {
    paths: FlatOutputPaths,
    #[cfg(target_os = "linux")]
    receiver: Option<std::os::unix::net::UnixDatagram>,
}

impl PrivateFilesystemOutputs {
    /// Create the outer sponsor's observation channel. A trusted namespace
    /// supervisor forwards its captured root before exiting. The sponsor
    /// can then wait for the complete namespace to disappear before reading.
    #[cfg(target_os = "linux")]
    pub fn channel<Item: AsRef<[u8]>>(
        paths: impl IntoIterator<Item = Item>,
    ) -> io::Result<(Self, std::os::fd::OwnedFd)> {
        let paths = FlatOutputPaths::try_from_slices(paths)?;
        let (sender, receiver) = std::os::unix::net::UnixDatagram::pair()?;
        Ok((
            Self {
                paths,
                receiver: Some(receiver),
            },
            sender.into(),
        ))
    }

    #[cfg(target_os = "linux")]
    pub fn forward_root(self, destination: &impl std::os::fd::AsFd) -> io::Result<()> {
        if !self.paths.is_empty() {
            let root = linux::receive_root(self.receiver.ok_or(io::ErrorKind::NotConnected)?)?;
            linux::send_root(destination, &root)?;
        }
        Ok(())
    }

    /// Call after the bounded child and its descendants have been reaped.
    pub fn collect(self, byte_limit: usize) -> io::Result<Vec<Option<Vec<u8>>>> {
        if self.paths.is_empty() {
            return Ok(Vec::new());
        }
        #[cfg(target_os = "linux")]
        {
            use rustix::fs::{Mode, OFlags, ResolveFlags, openat2};
            use std::io::Read;
            let socket = self.receiver.ok_or(io::ErrorKind::NotConnected)?;
            let root = linux::receive_root(socket)?;
            let mut remaining = byte_limit;
            let mut files = Vec::with_capacity(self.paths.len());
            for path in self.paths.iter() {
                // `IN_ROOT | NO_MAGICLINKS` confines symlink resolution to the
                // guest tmpfs and blocks `/proc`-style magic links from
                // escaping back into the host filesystem.
                let file = match openat2(
                    &root,
                    path,
                    OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NONBLOCK,
                    Mode::empty(),
                    ResolveFlags::IN_ROOT | ResolveFlags::NO_MAGICLINKS,
                ) {
                    Ok(file_descriptor) => std::fs::File::from(file_descriptor),
                    Err(rustix::io::Errno::NOENT | rustix::io::Errno::NOTDIR) => {
                        files.push(None);
                        continue;
                    }
                    Err(error) => return Err(error.into()),
                };
                let metadata = file.metadata()?;
                if !metadata.is_file() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "declared output is not a regular file",
                    ));
                }
                if metadata.len() > remaining as u64 {
                    return Err(io::Error::other(
                        "declared files exceed their capture allowance",
                    ));
                }
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(metadata.len() as usize)
                    .map_err(io::Error::other)?;
                file.take((remaining as u64).saturating_add(1))
                    .read_to_end(&mut bytes)?;
                remaining = remaining.checked_sub(bytes.len()).ok_or_else(|| {
                    io::Error::other("declared files exceed their capture allowance")
                })?;
                files.push(Some(bytes));
            }
            Ok(files)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = byte_limit;
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "this host cannot observe a private test filesystem",
            ))
        }
    }
}

#[derive(Debug)]
pub(crate) struct Setup {
    #[cfg(target_os = "linux")]
    pub(super) purpose: PrivateFilesystemPurpose,
    #[cfg(target_os = "linux")]
    pub(super) scratch: std::path::PathBuf,
    #[cfg(target_os = "linux")]
    pub(super) contents: linux::Contents,
}

pub(crate) fn is_valid_private_relative_path(path: &[u8]) -> bool {
    if path.is_empty() || path.len() >= 4096 {
        return false;
    }
    let mut segment_start = 0usize;
    for (byte_index, &byte) in path.iter().enumerate() {
        if byte == 0 {
            return false;
        }
        if byte == b'/' {
            let segment = &path[segment_start..byte_index];
            if segment.is_empty() || segment.len() > 255 || segment == b"." || segment == b".." {
                return false;
            }
            segment_start = byte_index + 1;
        }
    }
    let tail = &path[segment_start..];
    !tail.is_empty() && tail.len() <= 255 && tail != b"." && tail != b".."
}

impl Setup {
    pub(crate) fn new(
        _scratch: &std::path::Path,
        files: PrivateFilesystemFiles,
        purpose: PrivateFilesystemPurpose,
    ) -> io::Result<(Self, PrivateFilesystemOutputs)> {
        for (path, _) in &files.initial {
            if !is_valid_private_relative_path(path) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "private file needs a canonical relative byte path",
                ));
            }
        }
        let output_paths = FlatOutputPaths::try_from_slices(&files.outputs)?;
        #[cfg(target_os = "linux")]
        let (contents, receiver) = linux::Contents::new(
            files.initial,
            &files.outputs,
            purpose != PrivateFilesystemPurpose::NativeTest,
        )?;
        #[cfg(not(target_os = "linux"))]
        let _ = purpose;
        Ok((
            Self {
                #[cfg(target_os = "linux")]
                scratch: _scratch.to_owned(),
                #[cfg(target_os = "linux")]
                purpose,
                #[cfg(target_os = "linux")]
                contents,
            },
            PrivateFilesystemOutputs {
                paths: output_paths,
                #[cfg(target_os = "linux")]
                receiver,
            },
        ))
    }
}

#[cfg(target_os = "linux")]
pub(super) mod linux {
    use super::*;
    use rustix::net::{
        RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, SendAncillaryBuffer,
        SendAncillaryMessage, SendFlags, recvmsg, sendmsg,
    };
    use std::{
        ffi::CString,
        io::{IoSlice, IoSliceMut},
        mem::MaybeUninit,
        os::{
            fd::{AsFd, OwnedFd},
            unix::net::UnixDatagram,
        },
    };

    #[derive(Debug)]
    pub(in super::super) struct Contents {
        pub(in super::super) directories: Vec<CString>,
        pub(in super::super) files: Vec<(CString, Arc<[u8]>, bool)>,
        pub(in super::super) sender: Option<UnixDatagram>,
    }

    impl Contents {
        pub(super) fn new(
            mut files: Vec<(Vec<u8>, Arc<[u8]>)>,
            outputs: &[Vec<u8>],
            protect_inputs: bool,
        ) -> io::Result<(Self, Option<UnixDatagram>)> {
            if files.len() > 1 {
                if !files.is_sorted_by(|(left, _), (right, _)| left <= right) {
                    files.sort_by(|(left, _), (right, _)| left.cmp(right));
                }
                let mut write_index = 0usize;
                for read_index in 0..files.len() {
                    if read_index + 1 < files.len()
                        && files[read_index].0 == files[read_index + 1].0
                    {
                        continue;
                    }
                    if write_index != read_index {
                        files.swap(write_index, read_index);
                    }
                    write_index += 1;
                }
                files.truncate(write_index);
            }
            let mut parents: Vec<&[u8]> = Vec::new();
            let mut total = 0usize;
            for (file_index, (path, bytes)) in files.iter().enumerate() {
                total = total
                    .checked_add(bytes.len())
                    .ok_or(io::ErrorKind::InvalidInput)?;
                if total > 64 << 20 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "initial files exceed the private filesystem's capacity",
                    ));
                }
                let earlier_files = &files[..file_index];
                for (byte_index, &byte) in path.iter().enumerate() {
                    if byte == b'/' {
                        let parent = &path[..byte_index];
                        if lookup_initial_file(earlier_files, parent).is_some() {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidInput,
                                "an initial file is also a parent directory",
                            ));
                        }
                        parents.push(parent);
                    }
                }
            }
            if protect_inputs {
                for path in outputs {
                    for (byte_index, &byte) in path.iter().enumerate() {
                        if byte == b'/' {
                            let parent = &path[..byte_index];
                            if lookup_initial_file(&files, parent).is_some() {
                                return Err(io::Error::new(
                                    io::ErrorKind::InvalidInput,
                                    "an initial file is also a parent directory",
                                ));
                            }
                            parents.push(parent);
                        }
                    }
                }
            }
            if parents.len() > 1 {
                if !parents.is_sorted() {
                    parents.sort_unstable();
                }
                parents.dedup();
            }
            let directories = parents
                .into_iter()
                .map(CString::new)
                .collect::<Result<_, _>>()?;
            let sorted_outputs: Vec<&[u8]> = if protect_inputs && !outputs.is_empty() {
                let mut sorted: Vec<&[u8]> = outputs.iter().map(Vec::as_slice).collect();
                if sorted.len() > 1 && !sorted.is_sorted() {
                    sorted.sort_unstable();
                }
                sorted
            } else {
                Vec::new()
            };
            let mut output_cursor = 0usize;
            let files = files
                .into_iter()
                .map(|(path, bytes)| {
                    let read_only = if protect_inputs {
                        while output_cursor < sorted_outputs.len()
                            && sorted_outputs[output_cursor] < path.as_slice()
                        {
                            output_cursor += 1;
                        }
                        sorted_outputs
                            .get(output_cursor)
                            .is_none_or(|&out| out != path.as_slice())
                    } else {
                        false
                    };
                    Ok((CString::new(path)?, bytes, read_only))
                })
                .collect::<io::Result<_>>()?;
            let (sender, receiver) = if !outputs.is_empty() {
                let (sender, receiver) = UnixDatagram::pair()?;
                (Some(sender), Some(receiver))
            } else {
                (None, None)
            };
            Ok((
                Self {
                    directories,
                    files,
                    sender,
                },
                receiver,
            ))
        }
    }

    pub(super) fn send_root(sender: &impl AsFd, root: &impl AsFd) -> io::Result<()> {
        let file_descriptors = [root.as_fd()];
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
        let mut control = SendAncillaryBuffer::new(&mut space);
        if !control.push(SendAncillaryMessage::ScmRights(&file_descriptors)) {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let sent = sendmsg(
            sender,
            &[IoSlice::new(b"R")],
            &mut control,
            SendFlags::NOSIGNAL,
        )?;
        if sent != 1 {
            return Err(io::ErrorKind::WriteZero.into());
        }
        Ok(())
    }

    pub(super) fn receive_root(socket: UnixDatagram) -> io::Result<OwnedFd> {
        let mut byte = [0];
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
        let mut control = RecvAncillaryBuffer::new(&mut space);
        let message = recvmsg(
            socket,
            &mut [IoSliceMut::new(&mut byte)],
            &mut control,
            RecvFlags::CMSG_CLOEXEC | RecvFlags::DONTWAIT,
        )?;
        if message.bytes != 1
            || byte != *b"R"
            || message
                .flags
                .intersects(ReturnFlags::CTRUNC | ReturnFlags::TRUNC)
        {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let mut root = None;
        for message in control.drain() {
            let RecvAncillaryMessage::ScmRights(fds) = message else {
                return Err(io::ErrorKind::InvalidData.into());
            };
            for file_descriptor in fds {
                if root.replace(file_descriptor).is_some() {
                    return Err(io::ErrorKind::InvalidData.into());
                }
            }
        }
        root.ok_or_else(|| io::ErrorKind::InvalidData.into())
    }

    // Check first and last elements before binary-searching the interior;
    // `files` is already sorted, so parent prefixes frequently hit the bounds
    // or fall outside the range without touching the middle.
    fn lookup_initial_file<V>(slice: &[(Vec<u8>, V)], target: &[u8]) -> Option<usize> {
        let first = slice.first()?;
        match first.0.as_slice().cmp(target) {
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = slice.len() - 1;
        if last_index == 0 {
            return None;
        }
        match slice[last_index].0.as_slice().cmp(target) {
            std::cmp::Ordering::Equal => Some(last_index),
            std::cmp::Ordering::Less => None,
            std::cmp::Ordering::Greater => (last_index > 1)
                .then(|| {
                    slice[1..last_index]
                        .binary_search_by(|(existing, _)| existing.as_slice().cmp(target))
                        .ok()
                        .map(|offset| 1 + offset)
                })
                .flatten(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{PrivateFilesystemFiles, PrivateFilesystemPurpose, Setup};
    use std::{io, path::Path};

    #[test]
    fn observations_require_a_name_relative_to_the_invocation() {
        for path in [b"/result".as_slice(), b"../result", b"a//b", b".", b""] {
            let fixture = PrivateFilesystemFiles {
                outputs: vec![path.to_vec()],
                ..Default::default()
            };
            assert!(
                matches!(Setup::new(Path::new("."), fixture, PrivateFilesystemPurpose::NativeTest), Err(setup_error) if setup_error.kind() == io::ErrorKind::InvalidInput)
            );
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_seed_file_cannot_also_be_a_parent_directory() {
        let fixture = PrivateFilesystemFiles {
            initial: [b"a".to_vec(), b"a/b".to_vec()]
                .into_iter()
                .map(|name| (name, std::sync::Arc::from([])))
                .collect(),
            ..Default::default()
        };
        assert!(
            matches!(Setup::new(Path::new("."), fixture, PrivateFilesystemPurpose::NativeTest), Err(setup_error) if setup_error.kind() == io::ErrorKind::InvalidInput)
        );
    }

    #[test]
    fn single_pass_path_validator_checks_nul_and_length_boundaries() {
        use super::is_valid_private_relative_path;

        assert!(is_valid_private_relative_path(b"a/b/c"));
        assert!(is_valid_private_relative_path(b"..."));
        assert!(!is_valid_private_relative_path(b"a\0b"));
        assert!(!is_valid_private_relative_path(b"a/"));
        assert!(is_valid_private_relative_path(&vec![b'a'; 255]));
        assert!(!is_valid_private_relative_path(&vec![b'a'; 256]));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn protected_inputs_marks_non_outputs_read_only_and_deduplicates_parents() {
        let fixture = PrivateFilesystemFiles {
            initial: [
                (b"dir/in.txt".to_vec(), std::sync::Arc::from(&b"in"[..])),
                (b"dir/out.txt".to_vec(), std::sync::Arc::from(&b"seed"[..])),
            ]
            .into_iter()
            .collect(),
            outputs: vec![b"dir/out.txt".to_vec(), b"dir/sub/extra.txt".to_vec()],
        };
        let (setup, outputs) = Setup::new(
            Path::new("."),
            fixture,
            PrivateFilesystemPurpose::ReviewedProgram,
        )
        .expect("valid protected fixture");
        assert_eq!(
            outputs.paths.iter().collect::<Vec<_>>(),
            vec![b"dir/out.txt".as_slice(), b"dir/sub/extra.txt".as_slice()]
        );
        let directory_paths: Vec<&[u8]> = setup
            .contents
            .directories
            .iter()
            .map(|component| component.as_bytes())
            .collect();
        assert_eq!(
            directory_paths,
            vec![b"dir".as_slice(), b"dir/sub".as_slice()]
        );
        let flags: Vec<(&[u8], bool)> = setup
            .contents
            .files
            .iter()
            .map(|(name, _, read_only)| (name.as_bytes(), *read_only))
            .collect();
        assert_eq!(
            flags,
            vec![
                (b"dir/in.txt".as_slice(), true),
                (b"dir/out.txt".as_slice(), false),
            ]
        );
    }

    #[test]
    fn flat_output_paths_rejects_non_canonical_paths_and_accepts_valid_ones() {
        use super::FlatOutputPaths;

        let valid = FlatOutputPaths::try_from_slices([b"out/result.txt".as_slice(), b"summary"])
            .expect("canonical relative output paths should succeed");
        assert!(!valid.is_empty());

        for invalid in [
            b"/etc/passwd".as_slice(),
            b"../escape",
            b"a//b",
            b"a/",
            b".",
            b"a\0b",
            b"",
        ] {
            assert!(matches!(
                FlatOutputPaths::try_from_slices([invalid]),
                Err(error) if error.kind() == io::ErrorKind::InvalidInput
            ));
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn observation_channel_rejects_non_canonical_output_paths() {
        use super::PrivateFilesystemOutputs;

        assert!(PrivateFilesystemOutputs::channel([b"dir/out.txt".as_slice()]).is_ok());
        for invalid in [b"/absolute".as_slice(), b"../escape", b"a//b", b"a\0b", b""] {
            assert!(matches!(
                PrivateFilesystemOutputs::channel([invalid]),
                Err(error) if error.kind() == io::ErrorKind::InvalidInput
            ));
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn protected_output_parent_cannot_collide_with_an_initial_file() {
        let fixture = PrivateFilesystemFiles {
            initial: vec![(b"a".to_vec(), std::sync::Arc::from(&b"seed"[..]))],
            outputs: vec![b"a/out.txt".to_vec()],
        };
        assert!(matches!(
            Setup::new(
                Path::new("."),
                fixture,
                PrivateFilesystemPurpose::ReviewedProgram
            ),
            Err(error) if error.kind() == io::ErrorKind::InvalidInput
        ));
    }
}

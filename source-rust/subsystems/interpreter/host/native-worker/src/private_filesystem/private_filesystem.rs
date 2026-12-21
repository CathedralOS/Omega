// We provide a test invocation's private in-memory filesystem, presented to
// the guest as Linux (and optionally Darwin LP64) kernel filesystem calls
// (`wiki/spec/build/testing.md#group-configuration-and-authority`).
//
// A runner delegates a fresh namespace to the selected provider for one
// invocation. Absolute paths start at the private root (`ROOT = 0`) and callees
// see the same files as their caller. Storage is dense: nodes and open file
// descriptions live in slab vectors with free-lists (`nodes`/`free_nodes`,
// `descriptions`/`free_descriptions`), and each directory keeps its entries
// sorted by name.
//
// Semantics follow the native private-root tmpfs adapter (umask `022`, 64 MiB
// capacity): owner permission bits are enforced, directory sizes and block
// counts match tmpfs, `dup` shares one open file description, and an unlinked
// file survives until its last description closes. Results use negated Linux
// `errno` values so the interpreter adapter passes them through identically to
// host syscall results.
//
// This module models only a single-threaded, host-independent in-memory
// namespace; it never touches host paths, and blocking `flock` conflicts fail
// with `EDEADLK` instead of hanging the single-threaded guest.

mod fixture;
mod metadata;
mod operations;
mod paths;
#[cfg(test)]
mod tests;

use crate::host_filesystem::{KernelOperand, LINUX_AT_FDCWD};

use target::LinuxFilesystemOperation;

const EPERM: i64 = 1;
const ENOENT: i64 = 2;
const EBADF: i64 = 9;
const EAGAIN: i64 = 11;
const EACCES: i64 = 13;
const EBUSY: i64 = 16;
const EEXIST: i64 = 17;
const ENOTDIR: i64 = 20;
const EISDIR: i64 = 21;
const EINVAL: i64 = 22;
const EMFILE: i64 = 24;
const EFBIG: i64 = 27;
const ENOSPC: i64 = 28;
const EMLINK: i64 = 31;
const EDEADLK: i64 = 35;
const ENAMETOOLONG: i64 = 36;
const ENOTEMPTY: i64 = 39;
const ELOOP: i64 = 40;

const O_ACCMODE: i64 = 3;
const O_WRONLY: i64 = 1;
const O_RDWR: i64 = 2;
const O_CREAT: i64 = 0o100;
const O_EXCL: i64 = 0o200;
const O_TRUNC: i64 = 0o1000;
const O_APPEND: i64 = 0o2000;
const AT_SYMLINK_NOFOLLOW: i64 = 0x100;
const AT_REMOVEDIR: i64 = 0x200;
const AT_SYMLINK_FOLLOW: i64 = 0x400;
const AT_EMPTY_PATH: i64 = 0x1000;
const UTIME_NOW: i64 = (1 << 30) - 1;
const UTIME_OMIT: i64 = (1 << 30) - 2;
const LOCK_SH: i64 = 1;
const LOCK_EX: i64 = 2;
const LOCK_NB: i64 = 4;
const LOCK_UN: i64 = 8;

const S_IFREG: u32 = 0o100000;
const S_IFDIR: u32 = 0o040000;
const S_IFLNK: u32 = 0o120000;
const UMASK: u32 = 0o022;
const NAME_MAX: usize = 255;
const PATH_MAX: usize = 4096;
const SYMLINK_DEPTH: usize = 40;
const DESCRIPTOR_LIMIT: usize = 1024;
/// Bound live inodes and directory entries so guests cannot exhaust host
/// memory via empty files, directories, symlinks, or hard links, and so Darwin
/// LP64 16-bit link counts (`st_nlink`) never truncate.
const NODE_LIMIT: usize = 65_536;
const DIRECTORY_ENTRY_LIMIT: usize = 65_533;
const LINK_LIMIT: u64 = 65_535;
/// tmpfs's `size=64m` mount: file and symlink payload bytes count against it.
const CAPACITY: usize = 64 << 20;
const PAGE: u64 = 4096;
/// tmpfs reports a directory's size as 20 bytes per entry, `.` and `..` included.
const DIRECTORY_ENTRY_SIZE: i64 = 20;

type NodeId = usize;
const ROOT: NodeId = 0;

#[derive(Clone, Copy, Default)]
struct Time {
    seconds: i64,
    nanoseconds: i64,
}

enum Contents {
    File(Vec<u8>),
    Directory {
        parent: NodeId,
        entries: Vec<(Vec<u8>, NodeId)>, // Sorted by name.
    },
    Symlink(Vec<u8>),
}

struct Node {
    contents: Contents,
    permissions: u32, // Permission bits only (`0o7777`).
    uid: u32,
    gid: u32,
    links: u64,        // Directory entries naming a file; unused for directories.
    descriptions: u64, // Open file descriptions holding the node.
    accessed: Time,
    modified: Time,
    changed: Time,
    flock: Option<(LockKind, Vec<usize>)>, // Holders by open file description.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LockKind {
    Shared,
    Exclusive,
}

struct Description {
    node: NodeId,
    readable: bool,
    writable: bool,
    append: bool,
    offset: u64,
    references: usize, // Guest descriptors sharing this description.
}

enum Guest {
    ModeledStandard, // 0, 1 and 2 until closed; the runtime serves them.
    Open(usize),     // Open file description.
    Free,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrivatePosixAbi {
    LinuxX64,
    LinuxArm64,
    DarwinArm64,
}

pub struct PrivateLinuxFilesystem {
    abi: PrivatePosixAbi, // Selects `struct stat`, `dirent`, and open-flag layouts without changing namespace semantics.
    nodes: Vec<Option<Node>>, // Dense node table; index `ROOT` (0) is always the root directory.
    free_nodes: Vec<NodeId>, // Recycled node indices; inode numbers are `node_id + 1`.
    descriptions: Vec<Option<Description>>, // Open file descriptions shared across `dup`'d guest fds.
    free_descriptions: Vec<usize>,
    guests: Vec<Guest>, // Guest descriptor table; 0..=2 start as `Guest::ModeledStandard`.
    stored: usize, // Total regular-file and symlink payload bytes stored; capped at `CAPACITY`.
}

/// What path resolution found.
struct Lookup {
    parent: NodeId,
    name: Vec<u8>, // Empty for the root or a path ending in `.`/`..`.
    node: Option<NodeId>,
    trailing_slash: bool,
}

impl Default for PrivateLinuxFilesystem {
    fn default() -> Self {
        Self::new()
    }
}

impl PrivateLinuxFilesystem {
    /// An empty namespace: one root directory, mode `0755`, owned by root.
    pub fn new() -> Self {
        let now = now();
        Self {
            abi: PrivatePosixAbi::LinuxX64,
            nodes: vec![Some(Node {
                contents: Contents::Directory {
                    parent: ROOT,
                    entries: Vec::new(),
                },
                permissions: 0o755,
                uid: 0,
                gid: 0,
                links: 1,
                descriptions: 0,
                accessed: now,
                modified: now,
                changed: now,
                flock: None,
            })],
            free_nodes: Vec::new(),
            descriptions: Vec::new(),
            free_descriptions: Vec::new(),
            guests: (0..3).map(|_| Guest::ModeledStandard).collect(),
            stored: 0,
        }
    }

    /// Present records in `linux_arm64`'s layouts (open flags, `struct stat`)
    /// rather than `linux_x86_64`'s. The namespace itself is host-independent.
    pub fn select_target(&mut self, arm64: bool) {
        self.abi = if arm64 {
            PrivatePosixAbi::LinuxArm64
        } else {
            PrivatePosixAbi::LinuxX64
        };
    }

    /// Present `struct stat` and directory entries in Darwin LP64 layouts while
    /// keeping the same host-independent private namespace.
    pub fn select_darwin(&mut self) {
        self.abi = PrivatePosixAbi::DarwinArm64;
    }

    // @Volatile: Darwin errno, `AT_*`, and `O_*` constants below must stay in
    // sync with Darwin LP64 headers (`sys/errno.h`, `sys/fcntl.h`).
    /// Translate a positive Linux `errno` produced by this filesystem into its
    /// Darwin `errno` value.
    pub const fn darwin_errno(errno: i64) -> i32 {
        match errno {
            EAGAIN => 35,
            EDEADLK => 11,
            ENAMETOOLONG => 63,
            ENOTEMPTY => 66,
            ELOOP => 62,
            other => other as i32,
        }
    }

    /// Translate Darwin `AT_FDCWD` (-2) to `LINUX_AT_FDCWD` (-100).
    pub const fn darwin_at_fd(fd: i32) -> i32 {
        if fd == -2 { LINUX_AT_FDCWD } else { fd }
    }

    /// Translate Darwin `open`/`openat` flags into the Linux x86-64 flag bits
    /// expected by `openat`.
    pub const fn darwin_open_flags(flags: i32) -> i64 {
        let mut out = (flags as i64) & O_ACCMODE;
        if flags & 0x0008 != 0 {
            out |= O_APPEND;
        }
        if flags & 0x0200 != 0 {
            out |= O_CREAT;
        }
        if flags & 0x0400 != 0 {
            out |= O_TRUNC;
        }
        if flags & 0x0800 != 0 {
            out |= O_EXCL;
        }
        if flags & 0x0100 != 0 {
            // Linux x86-64 O_NOFOLLOW
            out |= 0o400000;
        }
        if flags & 0x0010_0000 != 0 {
            // Linux x86-64 O_DIRECTORY
            out |= 0o200000;
        }
        out
    }

    /// Translate Darwin `fstatat`/`unlinkat` flags into Linux `AT_*` bits.
    /// Unknown Darwin `AT_*` bits are preserved outside every recognized Linux
    /// `AT_*` flag so callers reject unsupported flags with `EINVAL`.
    pub const fn darwin_at_flags(flags: i32) -> i64 {
        let mut out = 0i64;
        if flags & 0x0020 != 0 {
            out |= AT_SYMLINK_NOFOLLOW;
        }
        if flags & 0x0080 != 0 {
            out |= AT_REMOVEDIR;
        }
        if flags & !(0x0020 | 0x0080) != 0 {
            out |= 1i64 << 31;
        }
        out
    }

    pub fn models_standard(&self, guest: i32) -> bool {
        usize::try_from(guest)
            .ok()
            .and_then(|index| self.guests.get(index))
            .is_some_and(|guest| matches!(guest, Guest::ModeledStandard))
    }

    /// The layout of one `struct stat` on this target.
    pub fn metadata_extent(&self) -> usize {
        match self.abi {
            PrivatePosixAbi::LinuxArm64 => 128,
            PrivatePosixAbi::LinuxX64 | PrivatePosixAbi::DarwinArm64 => 144,
        }
    }

    pub fn call(
        &mut self,
        operation: LinuxFilesystemOperation,
        operands: &mut [KernelOperand<'_>],
    ) -> i64 {
        self.dispatch(operation, operands)
            .unwrap_or_else(|errno| -errno)
    }

    pub fn read(&mut self, guest: i32, bytes: &mut [u8]) -> i64 {
        self.transfer_in(guest, bytes, None)
            .unwrap_or_else(|errno| -errno)
    }

    pub fn write(&mut self, guest: i32, bytes: &[u8]) -> i64 {
        self.transfer_out(guest, bytes, None)
            .unwrap_or_else(|errno| -errno)
    }

    pub fn close(&mut self, guest: i32) -> i64 {
        self.close_guest(guest).map_or_else(|errno| -errno, |()| 0)
    }

    fn dispatch(
        &mut self,
        operation: LinuxFilesystemOperation,
        operands: &mut [KernelOperand<'_>],
    ) -> Result<i64, i64> {
        use KernelOperand as K;
        use LinuxFilesystemOperation as Op;
        match (operation, operands) {
            (
                Op::Openat,
                [
                    K::Directory(at),
                    K::Path(path),
                    K::Value(flags),
                    K::Value(mode),
                ],
            ) => self.openat(*at, path.to_bytes(), *flags, *mode),
            (Op::Close, [K::Descriptor(fd)]) => self.close_guest(*fd).map(|()| 0),
            (Op::Dup, [K::Descriptor(fd)]) => {
                let description = self.description_of(*fd)?;
                self.description_mut(description)?.references += 1;
                self.allocate_guest(description)
            }
            (Op::Lseek, [K::Descriptor(fd), K::Value(offset), K::Value(whence)]) => {
                self.lseek(*fd, *offset, *whence)
            }
            (Op::Mkdirat, [K::Directory(at), K::Path(path), K::Value(mode)]) => {
                self.mkdirat(*at, path.to_bytes(), *mode).map(|()| 0)
            }
            (Op::Unlinkat, [K::Directory(at), K::Path(path), K::Value(flags)]) => {
                self.unlinkat(*at, path.to_bytes(), *flags).map(|()| 0)
            }
            (
                Op::Newfstatat,
                [
                    K::Directory(at),
                    K::Path(path),
                    K::Output(buffer),
                    K::Value(flags),
                ],
            ) => {
                if *flags & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH) != 0 {
                    return Err(EINVAL);
                }
                let node = if path.to_bytes().is_empty() && *flags & AT_EMPTY_PATH != 0 {
                    self.directory_operand_node(*at)?
                } else {
                    let follow = *flags & AT_SYMLINK_NOFOLLOW == 0;
                    self.existing(*at, path.to_bytes(), follow)?
                };
                self.stat(node, buffer)?;
                Ok(0)
            }
            (Op::Fstat, [K::Descriptor(fd), K::Output(buffer)]) => {
                let node = self.node_of(*fd)?;
                self.stat(node, buffer)?;
                Ok(0)
            }
            (Op::Getdents64, [K::Descriptor(fd), K::OutputView(buffer)]) => {
                self.getdents64(*fd, buffer)
            }
            (Op::Pread64, [K::Descriptor(fd), K::OutputView(buffer), K::Value(offset)]) => {
                let offset = u64::try_from(*offset).map_err(|_| EINVAL)?;
                self.transfer_in(*fd, buffer, Some(offset))
            }
            (Op::Pwrite64, [K::Descriptor(fd), K::InputView(bytes), K::Value(offset)]) => {
                let offset = u64::try_from(*offset).map_err(|_| EINVAL)?;
                self.transfer_out(*fd, bytes, Some(offset))
            }
            (Op::Readlinkat, [K::Directory(at), K::Path(path), K::OutputView(buffer)]) => {
                let node = self.existing(*at, path.to_bytes(), false)?;
                let Contents::Symlink(target) = &self.node(node)?.contents else {
                    return Err(EINVAL);
                };
                if buffer.is_empty() {
                    return Err(EINVAL);
                }
                let count = target.len().min(buffer.len());
                buffer[..count].copy_from_slice(&target[..count]);
                Ok(count as i64)
            }
            (Op::Fchmodat, [K::Directory(at), K::Path(path), K::Value(mode)]) => {
                let node = self.existing(*at, path.to_bytes(), true)?;
                self.chmod(node, *mode).map(|()| 0)
            }
            (Op::Fchmod, [K::Descriptor(fd), K::Value(mode)]) => {
                let node = self.node_of(*fd)?;
                self.chmod(node, *mode).map(|()| 0)
            }
            (
                Op::Renameat,
                [
                    K::Directory(from_at),
                    K::Path(from),
                    K::Directory(to_at),
                    K::Path(to),
                ],
            ) => self
                .renameat(*from_at, from.to_bytes(), *to_at, to.to_bytes())
                .map(|()| 0),
            (
                Op::Linkat,
                [
                    K::Directory(from_at),
                    K::Path(from),
                    K::Directory(to_at),
                    K::Path(to),
                    K::Value(flags),
                ],
            ) => self
                .linkat(*from_at, from.to_bytes(), *to_at, to.to_bytes(), *flags)
                .map(|()| 0),
            (Op::Symlinkat, [K::Path(target), K::Directory(at), K::Path(link)]) => self
                .symlinkat(target.to_bytes(), *at, link.to_bytes())
                .map(|()| 0),
            (Op::Ftruncate, [K::Descriptor(fd), K::Value(length)]) => {
                self.ftruncate(*fd, *length).map(|()| 0)
            }
            (Op::Utimensat, [K::Descriptor(fd), K::Value(0), K::Input(times), K::Value(0)]) => {
                self.utimens(*fd, times).map(|()| 0)
            }
            (Op::Fsync | Op::Fdatasync, [K::Descriptor(fd)]) => {
                self.description_of(*fd)?;
                Ok(0)
            }
            (Op::Flock, [K::Descriptor(fd), K::Value(operation)]) => {
                self.flock(*fd, *operation).map(|()| 0)
            }
            (
                Op::Fchownat,
                [
                    K::Directory(at),
                    K::Path(path),
                    K::Value(uid),
                    K::Value(gid),
                    K::Value(flags),
                ],
            ) => {
                if *flags & !AT_SYMLINK_NOFOLLOW != 0 {
                    return Err(EINVAL);
                }
                let follow = *flags & AT_SYMLINK_NOFOLLOW == 0;
                let node = self.existing(*at, path.to_bytes(), follow)?;
                self.chown(node, *uid, *gid).map(|()| 0)
            }
            (Op::Fchown, [K::Descriptor(fd), K::Value(uid), K::Value(gid)]) => {
                let node = self.node_of(*fd)?;
                self.chown(node, *uid, *gid).map(|()| 0)
            }
            // The admitted call table and this dispatch name the same operand
            // shapes; any other combination is not a call this kernel answers.
            _ => Err(EINVAL),
        }
    }
}

fn now() -> Time {
    let elapsed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default();
    Time {
        seconds: elapsed.as_secs() as i64,
        nanoseconds: i64::from(elapsed.subsec_nanos()),
    }
}

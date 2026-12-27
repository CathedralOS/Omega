// We execute host filesystem operations over instance-private guest descriptor
// tables (`LinuxFilesystem`, `DarwinFilesystem`, `WindowsFilesystem`).
//
// On Linux, the receiving runtime admits target, exact ABI, and delegation,
// then hands us one syscall number with operands already classified: directory
// and descriptor operands translate through the guest table, and buffers pass
// their own addresses (and lengths, for byte views). Our `libc::syscall`
// trampoline enters the selected kernel operation and translates its immediate
// thread-local `errno` back into Linux's negative-status convention.
//
// With host namespace delegation, an optional working directory supplies
// `AT_FDCWD` and absolute paths resolve from the host root. With directory
// mappings, `mapped` resolves each path under its most specific guest mount
// and enforces that mount's access mode. Both modes share the same guest
// descriptor table: descriptors 0, 1, and 2 start as modeled standard streams
// served by the runtime; closing one frees that slot for POSIX lowest-fd reuse.
//
// When `close` fails after retiring the OS descriptor, we leave a
// `DescriptorSlot::Uncertain` tombstone so neither retries nor `OwnedFd`
// destructors can close a subsequently reused OS descriptor number.
//
// No Rust I/O error, retry loop, private worker descriptor, or modeled standard
// stream supplies a kernel result.

use platform_custody::directory_mappings::DirectoryMappings;
use std::{ffi::CStr, io};
#[cfg(target_os = "macos")]
mod darwin_mapped;
#[cfg(target_os = "macos")]
pub use darwin_mapped::DarwinFilesystem;
#[cfg(target_os = "linux")]
mod mapped;
#[cfg(windows)]
mod windows_mapped;
#[cfg(windows)]
pub use windows_mapped::WindowsFilesystem;

/// The kernel's "relative to the working directory" directory operand.
pub const LINUX_AT_FDCWD: i32 = -100;

/// One classified system call operand, in kernel argument order.
pub enum KernelOperand<'a> {
    /// A directory operand: `AT_FDCWD` names the namespace root, any other
    /// value a guest descriptor.
    Directory(i32),
    /// A guest descriptor.
    Descriptor(i32),
    /// A plain integer passed through unchanged (flags, modes, offsets, ids).
    Value(i64),
    /// A NUL-terminated path, passed by address.
    Path(&'a CStr),
    /// Caller bytes the kernel only reads, passed by address.
    Input(&'a [u8]),
    /// Caller bytes the kernel may write, passed by address.
    Output(&'a mut [u8]),
    /// A read-only byte view, passed as address and length.
    InputView(&'a [u8]),
    /// A writable byte view, passed as address and length.
    OutputView(&'a mut [u8]),
}

/// What a successful nonnegative kernel status means.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KernelResult {
    /// The status is returned unchanged.
    Status,
    /// The status is a new OS descriptor, registered under a fresh guest number.
    Descriptor,
}

#[cfg(target_os = "linux")]
const DESCRIPTOR_LIMIT: usize = 1024;

#[cfg(target_os = "linux")]
enum DescriptorSlot {
    Free,
    Open(std::os::fd::OwnedFd),
    Uncertain, // Tombstone left after a failed `close` so OS fd reuse cannot collide with this guest slot.
}

pub struct LinuxFilesystem {
    /// Which of descriptors 0, 1 and 2 still name the modeled standard streams.
    modeled_standard: [bool; 3],
    #[cfg(target_os = "linux")]
    root: Option<std::os::fd::OwnedFd>, // Optional `AT_FDCWD` anchor for rooted host delegation.
    #[cfg(target_os = "linux")]
    mapped: Option<mapped::Filesystem>, // Present only when confined to `DirectoryMappings`.
    #[cfg(target_os = "linux")]
    descriptors: Vec<DescriptorSlot>, // Indexed by guest fd number.
    #[cfg(target_os = "linux")]
    first_free_slot: usize, // Lower bound on the next lowest free guest fd.
}

impl Default for LinuxFilesystem {
    fn default() -> Self {
        Self {
            modeled_standard: [true; 3],
            #[cfg(target_os = "linux")]
            root: None,
            #[cfg(target_os = "linux")]
            mapped: None,
            #[cfg(target_os = "linux")]
            descriptors: Vec::new(),
            #[cfg(target_os = "linux")]
            first_free_slot: 0,
        }
    }
}

impl LinuxFilesystem {
    /// Whether `guest` still names its modeled standard stream rather than a
    /// host descriptor (or nothing, once closed).
    pub fn models_standard(&self, guest: i32) -> bool {
        usize::try_from(guest)
            .ok()
            .and_then(|index| self.modeled_standard.get(index))
            .copied()
            .unwrap_or(false)
    }

    pub fn mapped(mappings: DirectoryMappings) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            Ok(Self {
                mapped: Some(mapped::Filesystem::new(mappings)?),
                ..Self::default()
            })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = mappings;
            Err(unsupported())
        }
    }

    /// A namespace whose `AT_FDCWD` is `root` instead of the process directory.
    pub fn rooted(root: &std::path::Path) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        {
            let directory = std::fs::File::open(root)?;
            if !directory.metadata()?.is_dir() {
                return Err(io::Error::other(
                    "filesystem namespace root is not a directory",
                ));
            }
            Ok(Self {
                root: Some(directory.into()),
                ..Self::default()
            })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = root;
            Err(unsupported())
        }
    }

    /// Read up to `max_bytes` from a regular file resolved beneath this mapped
    /// filesystem's directory grants without allocating a guest descriptor.
    pub fn read_mapped_readonly_file(&self, path: &[u8], max_bytes: usize) -> Option<Vec<u8>> {
        #[cfg(target_os = "linux")]
        {
            self.mapped.as_ref()?.read_readonly_file(path, max_bytes)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (path, max_bytes);
            None
        }
    }

    /// Enter system call `number` with `operands` in kernel argument order.
    pub fn call(
        &mut self,
        number: i64,
        operands: &mut [KernelOperand<'_>],
        result: KernelResult,
    ) -> io::Result<i64> {
        #[cfg(target_os = "linux")]
        {
            if let Some(mut mapped) = self.mapped.take() {
                let status = mapped.call(self, number, operands);
                self.mapped = Some(mapped);
                return status;
            }
            self.raw_call(number, operands, result)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (number, operands, result);
            Err(unsupported())
        }
    }

    #[cfg(target_os = "linux")]
    fn raw_call(
        &mut self,
        number: i64,
        operands: &mut [KernelOperand<'_>],
        result: KernelResult,
    ) -> io::Result<i64> {
        use std::os::fd::FromRawFd;
        let mut arguments: [libc::c_long; 6] = [0; 6];
        let mut argument_count = 0usize;
        let mut push_arg = |value: libc::c_long| -> io::Result<()> {
            if argument_count >= arguments.len() {
                return Err(io::Error::other(
                    "Linux system calls take at most six arguments",
                ));
            }
            arguments[argument_count] = value;
            argument_count += 1;
            Ok(())
        };
        for operand in operands.iter_mut() {
            match operand {
                KernelOperand::Directory(directory) => {
                    push_arg(libc::c_long::from(self.directory(*directory)?))?;
                }
                KernelOperand::Descriptor(descriptor) => {
                    push_arg(libc::c_long::from(self.descriptor(*descriptor)?))?;
                }
                KernelOperand::Value(value) => push_arg(*value as libc::c_long)?,
                KernelOperand::Path(path) => push_arg(path.as_ptr() as libc::c_long)?,
                KernelOperand::Input(bytes) => push_arg(bytes.as_ptr() as libc::c_long)?,
                KernelOperand::Output(bytes) => {
                    push_arg(bytes.as_mut_ptr() as libc::c_long)?;
                }
                KernelOperand::InputView(bytes) => {
                    push_arg(bytes.as_ptr() as libc::c_long)?;
                    push_arg(bytes.len() as libc::c_long)?;
                }
                KernelOperand::OutputView(bytes) => {
                    push_arg(bytes.as_mut_ptr() as libc::c_long)?;
                    push_arg(bytes.len() as libc::c_long)?;
                }
            }
        }
        let number = libc::c_long::try_from(number)
            .map_err(|_| io::Error::other("system call number exceeds its carrier"))?;
        if result == KernelResult::Descriptor && !self.has_free_slot() {
            return Ok(-i64::from(libc::EMFILE));
        }
        let status = kernel_status(unsafe {
            libc::syscall(
                number,
                arguments[0],
                arguments[1],
                arguments[2],
                arguments[3],
                arguments[4],
                arguments[5],
            )
        })?;
        if status < 0 || result == KernelResult::Status {
            return Ok(status);
        }
        let native = i32::try_from(status)
            .map_err(|_| io::Error::other("kernel descriptor exceeds its native carrier"))?;
        let native = unsafe { std::os::fd::OwnedFd::from_raw_fd(native) };
        self.issue(native)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn has_free_slot(&self) -> bool {
        (self.first_free_slot..DESCRIPTOR_LIMIT).any(|guest_index| {
            !self.models_standard(guest_index as i32)
                && matches!(
                    self.descriptors.get(guest_index),
                    None | Some(DescriptorSlot::Free)
                )
        })
    }

    #[cfg(target_os = "linux")]
    fn issue(&mut self, native: std::os::fd::OwnedFd) -> io::Result<i64> {
        let mut guest_index = self.first_free_slot;
        while guest_index < DESCRIPTOR_LIMIT {
            if !self.models_standard(guest_index as i32)
                && matches!(
                    self.descriptors.get(guest_index),
                    None | Some(DescriptorSlot::Free)
                )
            {
                if guest_index >= self.descriptors.len() {
                    self.descriptors
                        .resize_with(guest_index + 1, || DescriptorSlot::Free);
                }
                self.descriptors[guest_index] = DescriptorSlot::Open(native);
                self.first_free_slot = guest_index + 1;
                return Ok(guest_index as i64);
            }
            guest_index += 1;
        }
        Err(io::Error::from_raw_os_error(libc::EMFILE))
    }

    pub fn read(&self, descriptor: i32, bytes: &mut [u8]) -> io::Result<i64> {
        #[cfg(target_os = "linux")]
        {
            let descriptor = self.descriptor(descriptor)?;
            kernel_status(unsafe {
                libc::syscall(libc::SYS_read, descriptor, bytes.as_mut_ptr(), bytes.len())
            })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (descriptor, bytes);
            Err(unsupported())
        }
    }

    pub fn write(&self, descriptor: i32, bytes: &[u8]) -> io::Result<i64> {
        #[cfg(target_os = "linux")]
        {
            let native = self.descriptor(descriptor)?;
            if let Some(mapped) = &self.mapped
                && let Err(error) = mapped.write_allowed(descriptor)
            {
                return Ok(-mapped::errno(error));
            }
            kernel_status(unsafe {
                libc::syscall(libc::SYS_write, native, bytes.as_ptr(), bytes.len())
            })
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (descriptor, bytes);
            Err(unsupported())
        }
    }

    pub fn close(&mut self, descriptor: i32) -> io::Result<i64> {
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::IntoRawFd;
            if self.models_standard(descriptor) {
                // Closing a modeled stream retires it; the host never owned it.
                let standard_index = descriptor as usize;
                self.modeled_standard[standard_index] = false;
                self.first_free_slot = self.first_free_slot.min(standard_index);
                return Ok(0);
            }
            if let Some(mapped) = &mut self.mapped {
                mapped.forget(descriptor);
            }
            self.descriptor(descriptor)?;
            let Ok(index) = usize::try_from(descriptor) else {
                return kernel_status(unsafe { libc::syscall(libc::SYS_close, -1) });
            };
            let Some(slot) = self.descriptors.get_mut(index) else {
                return kernel_status(unsafe { libc::syscall(libc::SYS_close, -1) });
            };
            let native = match std::mem::replace(slot, DescriptorSlot::Free) {
                DescriptorSlot::Open(native) => native.into_raw_fd(),
                // An unknown guest closes nothing: the kernel reports EBADF
                // and no OS descriptor can have been retired.
                DescriptorSlot::Free => {
                    return kernel_status(unsafe { libc::syscall(libc::SYS_close, -1) });
                }
                DescriptorSlot::Uncertain => unreachable!("descriptor rejected its tombstone"),
            };
            let status = kernel_status(unsafe { libc::syscall(libc::SYS_close, native) });
            if !matches!(&status, Ok(0)) {
                self.descriptors[index] = DescriptorSlot::Uncertain;
            } else {
                self.first_free_slot = self.first_free_slot.min(index);
            }
            status
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = descriptor;
            Err(unsupported())
        }
    }

    #[cfg(target_os = "linux")]
    fn directory(&self, guest: i32) -> io::Result<i32> {
        use std::os::fd::AsRawFd;
        if guest != LINUX_AT_FDCWD {
            return self.descriptor(guest);
        }
        Ok(self
            .root
            .as_ref()
            .map_or(libc::AT_FDCWD, |root| root.as_raw_fd()))
    }

    #[cfg(target_os = "linux")]
    fn descriptor(&self, guest: i32) -> io::Result<i32> {
        use std::os::fd::AsRawFd;
        if self.models_standard(guest) {
            return Err(io::Error::other(
                "filesystem delegation does not supply host standard streams",
            ));
        }
        let Some(slot) = usize::try_from(guest)
            .ok()
            .and_then(|index| self.descriptors.get(index))
        else {
            return Ok(-1);
        };
        match slot {
            DescriptorSlot::Open(native) => Ok(native.as_raw_fd()),
            DescriptorSlot::Uncertain => Err(io::Error::other(
                "filesystem descriptor is uncertain after close",
            )),
            DescriptorSlot::Free => Ok(-1),
        }
    }
}

#[cfg(target_os = "linux")]
fn kernel_status(status: libc::c_long) -> io::Result<i64> {
    if status != -1 {
        return Ok(status);
    }
    match io::Error::last_os_error().raw_os_error() {
        Some(errno @ 1..=4095) => Ok(-i64::from(errno)),
        Some(_) | None => Err(io::Error::other(
            "kernel trampoline returned no Linux errno",
        )),
    }
}

#[cfg(not(target_os = "linux"))]
fn unsupported() -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        "Linux filesystem supply requires a Linux host",
    )
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::{KernelOperand as Operand, KernelResult, LINUX_AT_FDCWD, LinuxFilesystem};
    use std::ffi::CString;

    fn scratch(label: &str) -> std::io::Result<std::path::PathBuf> {
        let directory = std::env::temp_dir().join(format!(
            "omega-{label}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_err(std::io::Error::other)?
                .as_nanos()
        ));
        Ok(directory)
    }

    #[test]
    fn directory_lifecycle_uses_private_descriptors() -> std::io::Result<()> {
        let directory = scratch("directory")?;
        let path = CString::new(directory.as_os_str().as_encoded_bytes())?;
        let mut filesystem = LinuxFilesystem::default();
        let mkdir = |filesystem: &mut LinuxFilesystem| {
            filesystem.call(
                libc::SYS_mkdirat,
                &mut [
                    Operand::Directory(LINUX_AT_FDCWD),
                    Operand::Path(&path),
                    Operand::Value(0o700),
                ],
                KernelResult::Status,
            )
        };
        assert_eq!(mkdir(&mut filesystem)?, 0);
        assert_eq!(mkdir(&mut filesystem)?, -i64::from(libc::EEXIST));
        let descriptor = i32::try_from(filesystem.call(
            libc::SYS_openat,
            &mut [
                Operand::Directory(LINUX_AT_FDCWD),
                Operand::Path(&path),
                Operand::Value(i64::from(libc::O_DIRECTORY)),
                Operand::Value(0),
            ],
            KernelResult::Descriptor,
        )?)
        .map_err(std::io::Error::other)?;
        let mut entries = [0u8; 512];
        let moved = filesystem.call(
            libc::SYS_getdents64,
            &mut [
                Operand::Descriptor(descriptor),
                Operand::OutputView(&mut entries),
            ],
            KernelResult::Status,
        )?;
        assert!(moved > 0 && moved <= 512);
        assert_eq!(filesystem.close(descriptor)?, 0);
        assert_eq!(
            filesystem.call(
                libc::SYS_getdents64,
                &mut [
                    Operand::Descriptor(descriptor),
                    Operand::OutputView(&mut entries),
                ],
                KernelResult::Status,
            )?,
            -i64::from(libc::EBADF)
        );
        assert_eq!(
            filesystem.call(
                libc::SYS_unlinkat,
                &mut [
                    Operand::Directory(LINUX_AT_FDCWD),
                    Operand::Path(&path),
                    Operand::Value(i64::from(libc::AT_REMOVEDIR)),
                ],
                KernelResult::Status,
            )?,
            0
        );
        assert!(!directory.exists());
        Ok(())
    }

    #[test]
    fn closed_standard_input_frees_descriptor_zero_for_the_next_file() -> std::io::Result<()> {
        let root = scratch("standard")?;
        std::fs::create_dir(&root)?;
        let mut filesystem = LinuxFilesystem::rooted(&root)?;
        let name = CString::new("zero")?;
        let open = |filesystem: &mut LinuxFilesystem| {
            filesystem.call(
                libc::SYS_openat,
                &mut [
                    Operand::Directory(LINUX_AT_FDCWD),
                    Operand::Path(&name),
                    Operand::Value(i64::from(libc::O_CREAT | libc::O_RDWR)),
                    Operand::Value(0o600),
                ],
                KernelResult::Descriptor,
            )
        };
        assert_eq!(open(&mut filesystem)?, 3);
        assert!(filesystem.models_standard(0));
        assert_eq!(filesystem.close(0)?, 0);
        assert!(!filesystem.models_standard(0));
        assert_eq!(filesystem.close(0)?, -i64::from(libc::EBADF));
        assert_eq!(open(&mut filesystem)?, 0);
        assert_eq!(filesystem.write(0, b"zero")?, 4);
        assert!(filesystem.models_standard(1));
        std::fs::remove_dir_all(&root)?;
        Ok(())
    }

    #[test]
    fn rooted_namespace_resolves_relative_paths_beneath_its_root() -> std::io::Result<()> {
        let root = scratch("root")?;
        std::fs::create_dir(&root)?;
        let mut filesystem = LinuxFilesystem::rooted(&root)?;
        let link = CString::new("link")?;
        let target = CString::new("target-text")?;
        assert_eq!(
            filesystem.call(
                libc::SYS_symlinkat,
                &mut [
                    Operand::Path(&target),
                    Operand::Directory(LINUX_AT_FDCWD),
                    Operand::Path(&link),
                ],
                KernelResult::Status,
            )?,
            0
        );
        let mut read = [0u8; 4];
        assert_eq!(
            filesystem.call(
                libc::SYS_readlinkat,
                &mut [
                    Operand::Directory(LINUX_AT_FDCWD),
                    Operand::Path(&link),
                    Operand::OutputView(&mut read),
                ],
                KernelResult::Status,
            )?,
            4
        );
        assert_eq!(&read, b"targ");
        assert_eq!(
            std::fs::read_link(root.join("link"))?,
            std::path::Path::new("target-text")
        );
        std::fs::remove_dir_all(&root)?;
        Ok(())
    }
}

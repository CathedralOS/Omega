use super::{
    CapturedStorage, ConfinedPosixLibcImport, Invocation, StorageTransfer,
    contracts::{FileOperation, OpenCall},
    i64_type, invalid, result_scalar,
};
use native_provider_runtime::{
    KernelOperand, LINUX_AT_FDCWD, LinuxFilesystemOperation as Op, PrivateLinuxFilesystem,
};
use semantic_vocabulary::IntegerValue;
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffectRejection, TerminalEffectResult,
    TerminalScalarValue,
};
use terminal_psi::StructuralAccess;
impl ConfinedPosixLibcImport {
    fn set_darwin_result(
        &self,
        status: i64,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if status < 0 {
            if let Some(errno) = self.context.posix_errno() {
                errno.set(PrivateLinuxFilesystem::darwin_errno(-status));
            }
            result_scalar(&self.signature, -1, false)
        } else {
            result_scalar(&self.signature, i128::from(status), false)
        }
    }
    pub(super) fn execute_private(
        &self,
        operation: FileOperation,
        invocation: Invocation<'_, '_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Invocation {
            call,
            bytes,
            buffers,
        } = invocation;
        let errno_cell = self.context.posix_errno().ok_or_else(invalid)?;
        let scalar = |index| self.scalar(&call, index);
        let path_at = |slot| self.path(buffers, slot);
        let private = self.context.private().ok_or_else(invalid)?;
        match operation {
            FileOperation::Open(open) => {
                let path = path_at(0)?;
                let (flags, mode) = match open {
                    OpenCall::Create => {
                        // creat(path, mode) == open(path, O_WRONLY | O_CREAT | O_TRUNC, mode)
                        (
                            PrivateLinuxFilesystem::darwin_open_flags(1 | 0x0200 | 0x0400),
                            scalar(0)?,
                        )
                    }
                    OpenCall::OpenWithMode => (
                        PrivateLinuxFilesystem::darwin_open_flags(scalar(0)? as i32),
                        scalar(1)?,
                    ),
                    OpenCall::Open => (
                        PrivateLinuxFilesystem::darwin_open_flags(scalar(0)? as i32),
                        0,
                    ),
                };
                let status = private.borrow_mut().call(
                    Op::Openat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(flags),
                        KernelOperand::Value(mode),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::OpenAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(scalar(0)? as i32);
                let path = path_at(0)?;
                let flags = PrivateLinuxFilesystem::darwin_open_flags(scalar(1)? as i32);
                let status = private.borrow_mut().call(
                    Op::Openat,
                    &mut [
                        KernelOperand::Directory(at),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(flags),
                        KernelOperand::Value(0),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Close => {
                let status = private.borrow_mut().close(scalar(0)? as i32);
                self.set_darwin_result(status)
            }
            FileOperation::Dup => {
                let status = private
                    .borrow_mut()
                    .call(Op::Dup, &mut [KernelOperand::Descriptor(scalar(0)? as i32)]);
                self.set_darwin_result(status)
            }
            FileOperation::Lseek => {
                let status = private.borrow_mut().call(
                    Op::Lseek,
                    &mut [
                        KernelOperand::Descriptor(scalar(0)? as i32),
                        KernelOperand::Value(scalar(1)?),
                        KernelOperand::Value(scalar(2)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Pread => {
                let fd = scalar(0)? as i32;
                let offset = scalar(1)?;
                let [buf] = bytes else {
                    return Err(invalid());
                };
                if buf.argument_index() != 0 {
                    return Err(invalid());
                }
                let status = private.borrow_mut().call(
                    Op::Pread64,
                    &mut [
                        KernelOperand::Descriptor(fd),
                        KernelOperand::OutputView(buf.bytes_mut()),
                        KernelOperand::Value(offset),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Pwrite => {
                let fd = scalar(0)? as i32;
                let offset = scalar(1)?;
                let [Some(input)] = call.byte_sequence_arguments else {
                    return Err(invalid());
                };
                let status = private.borrow_mut().call(
                    Op::Pwrite64,
                    &mut [
                        KernelOperand::Descriptor(fd),
                        KernelOperand::InputView(input.as_slice()),
                        KernelOperand::Value(offset),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Unlink => {
                let path = path_at(0)?;
                let status = private.borrow_mut().call(
                    Op::Unlinkat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(0),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Rmdir => {
                let path = path_at(0)?;
                let status = private.borrow_mut().call(
                    Op::Unlinkat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(0x200), // Linux AT_REMOVEDIR
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::UnlinkAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(scalar(0)? as i32);
                let path = path_at(0)?;
                let flags = PrivateLinuxFilesystem::darwin_at_flags(scalar(1)? as i32);
                let status = private.borrow_mut().call(
                    Op::Unlinkat,
                    &mut [
                        KernelOperand::Directory(at),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(flags),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Mkdir => {
                let path = path_at(0)?;
                let mode = scalar(0)?;
                let status = private.borrow_mut().call(
                    Op::Mkdirat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(mode),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Rename => {
                let from = path_at(0)?;
                let to = path_at(1)?;
                let status = private.borrow_mut().call(
                    Op::Renameat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&from),
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&to),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Link => {
                let from = path_at(0)?;
                let to = path_at(1)?;
                let status = private.borrow_mut().call(
                    Op::Linkat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&from),
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&to),
                        KernelOperand::Value(0),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Symlink => {
                let target = path_at(0)?;
                let link = path_at(1)?;
                let status = private.borrow_mut().call(
                    Op::Symlinkat,
                    &mut [
                        KernelOperand::Path(&target),
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&link),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Readlink => {
                let path = path_at(0)?;
                let [buf] = bytes else {
                    return Err(invalid());
                };
                if buf.argument_index() != 1 {
                    return Err(invalid());
                }
                let status = private.borrow_mut().call(
                    Op::Readlinkat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::OutputView(buf.bytes_mut()),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Fstat => {
                let fd = scalar(0)? as i32;
                let (out_arg, ref out_layout) = self.captured[0];
                let out_layout = out_layout.as_ref().ok_or_else(invalid)?;
                let mut storage = CapturedStorage::capture(
                    out_arg,
                    &buffers[0..=0],
                    StructuralAccess::MutableBorrow,
                    Some(out_layout),
                    144,
                    StorageTransfer::ReplacePrefix,
                )?;
                let mut stat = vec![0u8; 144];
                let status = private.borrow_mut().call(
                    Op::Fstat,
                    &mut [
                        KernelOperand::Descriptor(fd),
                        KernelOperand::Output(&mut stat),
                    ],
                );
                if status == 0 {
                    storage.bytes[..144].copy_from_slice(&stat);
                    storage.stage(&mut buffers[0..=0], 144)?;
                }
                self.set_darwin_result(status)
            }
            FileOperation::FstatAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(scalar(0)? as i32);
                let flags = PrivateLinuxFilesystem::darwin_at_flags(scalar(1)? as i32);
                let path = path_at(0)?;
                let (out_arg, ref out_layout) = self.captured[1];
                let out_layout = out_layout.as_ref().ok_or_else(invalid)?;
                let mut storage = CapturedStorage::capture(
                    out_arg,
                    &buffers[1..=1],
                    StructuralAccess::MutableBorrow,
                    Some(out_layout),
                    144,
                    StorageTransfer::ReplacePrefix,
                )?;
                let mut stat = vec![0u8; 144];
                let status = private.borrow_mut().call(
                    Op::Newfstatat,
                    &mut [
                        KernelOperand::Directory(at),
                        KernelOperand::Path(&path),
                        KernelOperand::Output(&mut stat),
                        KernelOperand::Value(flags),
                    ],
                );
                if status == 0 {
                    storage.bytes[..144].copy_from_slice(&stat);
                    storage.stage(&mut buffers[1..=1], 144)?;
                }
                self.set_darwin_result(status)
            }
            FileOperation::Chmod => {
                let path = path_at(0)?;
                let mode = scalar(0)?;
                let status = private.borrow_mut().call(
                    Op::Fchmodat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(mode),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Fchmod => {
                let status = private.borrow_mut().call(
                    Op::Fchmod,
                    &mut [
                        KernelOperand::Descriptor(scalar(0)? as i32),
                        KernelOperand::Value(scalar(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Chown { follow } => {
                let path = path_at(0)?;
                let uid = scalar(0)?;
                let gid = scalar(1)?;
                let flags = if follow { 0 } else { 0x100 }; // Linux AT_SYMLINK_NOFOLLOW
                let status = private.borrow_mut().call(
                    Op::Fchownat,
                    &mut [
                        KernelOperand::Directory(LINUX_AT_FDCWD),
                        KernelOperand::Path(&path),
                        KernelOperand::Value(uid),
                        KernelOperand::Value(gid),
                        KernelOperand::Value(flags),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Fchown => {
                let status = private.borrow_mut().call(
                    Op::Fchown,
                    &mut [
                        KernelOperand::Descriptor(scalar(0)? as i32),
                        KernelOperand::Value(scalar(1)?),
                        KernelOperand::Value(scalar(2)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Ftruncate => {
                let status = private.borrow_mut().call(
                    Op::Ftruncate,
                    &mut [
                        KernelOperand::Descriptor(scalar(0)? as i32),
                        KernelOperand::Value(scalar(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Futimens => {
                let fd = scalar(0)? as i32;
                let (arg, ref layout) = self.captured[0];
                let layout = layout.as_ref().ok_or_else(invalid)?;
                let storage = CapturedStorage::capture(
                    arg,
                    &buffers[0..=0],
                    StructuralAccess::SharedBorrow,
                    Some(layout),
                    32,
                    StorageTransfer::Observe,
                )?;
                let status = private.borrow_mut().call(
                    Op::Utimensat,
                    &mut [
                        KernelOperand::Descriptor(fd),
                        KernelOperand::Value(0),
                        KernelOperand::Input(&storage.bytes[..32]),
                        KernelOperand::Value(0),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Fsync => {
                let status = private.borrow_mut().call(
                    Op::Fsync,
                    &mut [KernelOperand::Descriptor(scalar(0)? as i32)],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Fdatasync => {
                let status = private.borrow_mut().call(
                    Op::Fdatasync,
                    &mut [KernelOperand::Descriptor(scalar(0)? as i32)],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Flock => {
                let status = private.borrow_mut().call(
                    Op::Flock,
                    &mut [
                        KernelOperand::Descriptor(scalar(0)? as i32),
                        KernelOperand::Value(scalar(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            FileOperation::Getdirentries64 => {
                let fd = scalar(0)? as i32;
                let [buf] = bytes else {
                    return Err(invalid());
                };
                if buf.argument_index() != 0 {
                    return Err(invalid());
                }
                let [TerminalBoundaryStorageBuffer::Scalar(pos_buf)] = buffers else {
                    return Err(invalid());
                };
                let i64_carrier = i64_type();
                if pos_buf.argument_index() != 1
                    || pos_buf.access() != StructuralAccess::MutableBorrow
                    || !matches!(
                        pos_buf.value(),
                        TerminalScalarValue::Integer {
                            scalar_type,
                            value: int_value @ IntegerValue::Signed(_),
                        } if scalar_type == i64_carrier && scalar_type.admits(int_value)
                    )
                {
                    return Err(invalid());
                }
                match private.borrow_mut().getdirentries64(fd, buf.bytes_mut()) {
                    Ok((written, next_pos)) => {
                        pos_buf.replace(TerminalScalarValue::Integer {
                            scalar_type: i64_carrier,
                            value: IntegerValue::Signed(i128::from(next_pos)),
                        })?;
                        result_scalar(&self.signature, i128::from(written), false)
                    }
                    Err(errno) => {
                        errno_cell.set(PrivateLinuxFilesystem::darwin_errno(errno));
                        result_scalar(&self.signature, -1, false)
                    }
                }
            }
        }
    }
}

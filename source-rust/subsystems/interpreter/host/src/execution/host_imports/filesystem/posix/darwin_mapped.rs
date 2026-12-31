use super::{
    CapturedStorage, ConfinedPosixLibcImport, Invocation, StorageTransfer,
    contracts::{FileOperation, OpenCall},
    i64_type, invalid, result_scalar,
};
use native_provider_runtime::DarwinFilesystem;
use semantic_vocabulary::IntegerValue;
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffectRejection, TerminalEffectResult,
    TerminalScalarValue,
};
use terminal_psi::StructuralAccess;
impl ConfinedPosixLibcImport {
    fn finish_result(
        &self,
        outcome: std::io::Result<i128>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        match outcome {
            Ok(value) => result_scalar(&self.signature, value, false),
            Err(error) => {
                if let Some(errno) = self.context.posix_errno() {
                    errno.set(DarwinFilesystem::errno_code(&error));
                }
                result_scalar(&self.signature, -1, false)
            }
        }
    }
    pub(super) fn execute_mapped(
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
        let darwin = self.context.darwin_mapped().ok_or_else(invalid)?;
        match operation {
            FileOperation::Open(open) => {
                let path = path_at(0)?;
                let outcome = match open {
                    OpenCall::Create => darwin.borrow_mut().create(&path, scalar(0)? as u16),
                    OpenCall::OpenWithMode => {
                        darwin
                            .borrow_mut()
                            .open_cwd(&path, scalar(0)? as i32, scalar(1)? as u16)
                    }
                    OpenCall::Open => darwin.borrow_mut().open_cwd(&path, scalar(0)? as i32, 0),
                };
                self.finish_result(outcome.map(i128::from))
            }
            FileOperation::OpenAt => {
                let dir = scalar(0)? as i32;
                let path = path_at(0)?;
                let flags = scalar(1)? as i32;
                let outcome = darwin.borrow_mut().open(dir, &path, flags, 0);
                self.finish_result(outcome.map(i128::from))
            }
            FileOperation::Close => {
                let outcome = darwin.borrow_mut().close(scalar(0)? as i32);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Dup => {
                let outcome = darwin.borrow_mut().dup(scalar(0)? as i32);
                self.finish_result(outcome.map(i128::from))
            }
            FileOperation::Lseek => {
                let outcome =
                    darwin
                        .borrow()
                        .lseek(scalar(0)? as i32, scalar(1)?, scalar(2)? as i32);
                self.finish_result(outcome.map(i128::from))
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
                let outcome = darwin.borrow().pread(fd, buf.bytes_mut(), offset);
                self.finish_result(outcome.map(|byte_count| byte_count as i128))
            }
            FileOperation::Pwrite => {
                let fd = scalar(0)? as i32;
                let offset = scalar(1)?;
                let [Some(input)] = call.byte_sequence_arguments else {
                    return Err(invalid());
                };
                let outcome = darwin.borrow().pwrite(fd, input.as_slice(), offset);
                self.finish_result(outcome.map(|byte_count| byte_count as i128))
            }
            FileOperation::Unlink => {
                let path = path_at(0)?;
                let outcome = darwin.borrow().unlink(&path);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Rmdir => {
                let path = path_at(0)?;
                let outcome = darwin.borrow().rmdir(&path);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::UnlinkAt => {
                let dir = scalar(0)? as i32;
                let path = path_at(0)?;
                let flags = scalar(1)? as i32;
                let outcome = darwin.borrow().unlinkat(dir, &path, flags);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Mkdir => {
                let path = path_at(0)?;
                let mode = scalar(0)? as u16;
                let outcome = darwin.borrow().mkdir(&path, mode);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Rename => {
                let from = path_at(0)?;
                let to = path_at(1)?;
                let outcome = darwin.borrow().rename(&from, &to);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Link => {
                let from = path_at(0)?;
                let to = path_at(1)?;
                let outcome = darwin.borrow().link(&from, &to);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Symlink => {
                let target = path_at(0)?;
                let link = path_at(1)?;
                let outcome = darwin.borrow().symlink(&target, &link);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Readlink => {
                let path = path_at(0)?;
                let [buf] = bytes else {
                    return Err(invalid());
                };
                if buf.argument_index() != 1 {
                    return Err(invalid());
                }
                let outcome = darwin.borrow().readlink(&path, buf.bytes_mut());
                self.finish_result(outcome.map(|byte_count| byte_count as i128))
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
                let outcome = darwin.borrow().fstat(fd, &mut stat);
                if outcome.is_ok() {
                    storage.bytes[..144].copy_from_slice(&stat);
                    storage.stage(&mut buffers[0..=0], 144)?;
                }
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::FstatAt => {
                let dir = scalar(0)? as i32;
                let flags = scalar(1)? as i32;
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
                let outcome = darwin.borrow().fstatat(dir, &path, &mut stat, flags);
                if outcome.is_ok() {
                    storage.bytes[..144].copy_from_slice(&stat);
                    storage.stage(&mut buffers[1..=1], 144)?;
                }
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Chmod => {
                let path = path_at(0)?;
                let mode = scalar(0)? as u16;
                let outcome = darwin.borrow().chmod(&path, mode);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Fchmod => {
                let outcome = darwin.borrow().fchmod(scalar(0)? as i32, scalar(1)? as u16);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Chown { follow } => {
                let path = path_at(0)?;
                let uid = scalar(0)? as u32;
                let gid = scalar(1)? as u32;
                let outcome = darwin.borrow().chown(&path, uid, gid, follow);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Fchown => {
                let outcome =
                    darwin
                        .borrow()
                        .fchown(scalar(0)? as i32, scalar(1)? as u32, scalar(2)? as u32);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Ftruncate => {
                let outcome = darwin.borrow().ftruncate(scalar(0)? as i32, scalar(1)?);
                self.finish_result(outcome.map(|()| 0))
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
                let outcome = darwin.borrow().futimens(fd, &storage.bytes[..32]);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Fsync => {
                let outcome = darwin.borrow().fsync(scalar(0)? as i32);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Fdatasync => {
                let outcome = darwin.borrow().fdatasync(scalar(0)? as i32);
                self.finish_result(outcome.map(|()| 0))
            }
            FileOperation::Flock => {
                let outcome = darwin.borrow().flock(scalar(0)? as i32, scalar(1)? as i32);
                self.finish_result(outcome.map(|()| 0))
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
                {
                    return Err(invalid());
                }
                let mut position = match pos_buf.value() {
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: int_value @ IntegerValue::Signed(v),
                    } if scalar_type == i64_carrier && scalar_type.admits(int_value) => {
                        i64::try_from(v).map_err(|_| invalid())?
                    }
                    TerminalScalarValue::UnsizedBoolean(_)
                    | TerminalScalarValue::BooleanBits(_, _)
                    | TerminalScalarValue::Integer { .. }
                    | TerminalScalarValue::WideInteger { .. }
                    | TerminalScalarValue::IeeeFloat(_)
                    | TerminalScalarValue::Callable { .. }
                    | TerminalScalarValue::HostAddress { .. }
                    | TerminalScalarValue::UndeterminedNaN(_) => return Err(invalid()),
                };
                let outcome = darwin
                    .borrow()
                    .getdirentries64(fd, buf.bytes_mut(), &mut position);
                match outcome {
                    Ok(written) => {
                        pos_buf.replace(TerminalScalarValue::Integer {
                            scalar_type: i64_carrier,
                            value: IntegerValue::Signed(i128::from(position)),
                        })?;
                        result_scalar(&self.signature, written as i128, false)
                    }
                    Err(error) => {
                        errno_cell.set(DarwinFilesystem::errno_code(&error));
                        result_scalar(&self.signature, -1, false)
                    }
                }
            }
        }
    }
}

// Confined macOS in-host filesystem adapter executing admitted `libSystem`
// filesystem calls and `___error` directly against `DarwinFilesystem` mappings.

#[cfg(target_os = "macos")]
use std::{cell::Cell, ffi::CString, rc::Rc};

#[cfg(target_os = "macos")]
use native_provider_runtime::DarwinFilesystem;
use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(target_os = "macos")]
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
#[cfg(target_os = "macos")]
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
#[cfg(target_os = "macos")]
use terminal_interpreter::{
    TerminalAggregateValue, TerminalReferencePayload, TerminalReferenceResult,
    TerminalReferenceScalarBacking, TerminalScalarBacking, TerminalScalarValue,
};
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram,
};
use terminal_psi::BoundaryMachineDeclaration;
#[cfg(target_os = "macos")]
use terminal_psi::{BoundaryMachineResult, StructuralAccess};

#[cfg(target_os = "macos")]
use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::{FilesystemContext, TerminalRuntimeError};
#[cfg(target_os = "macos")]
use super::{Formal, matches_parameters, matches_platform_c_symbol, rejection};

#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
enum DarwinOp {
    Errno,
    Realpath,
    Open { has_mode: bool, create_only: bool },
    OpenAt,
    Close,
    Dup,
    Lseek,
    Pread,
    Pwrite,
    Unlink,
    Rmdir,
    UnlinkAt,
    Mkdir,
    Rename,
    Link,
    Symlink,
    Readlink,
    Fstat,
    FstatAt,
    Chmod,
    Fchmod,
    Chown { follow: bool },
    Fchown,
    Ftruncate,
    Futimens,
    Fsync,
    Fdatasync,
    Flock,
    Getdirentries64,
}

#[cfg(target_os = "macos")]
impl DarwinOp {
    const fn expected_byte_buffers(self) -> usize {
        match self {
            Self::Pread | Self::Readlink | Self::Getdirentries64 => 1,
            Self::Errno
            | Self::Realpath
            | Self::Open { .. }
            | Self::OpenAt
            | Self::Close
            | Self::Dup
            | Self::Lseek
            | Self::Pwrite
            | Self::Unlink
            | Self::Rmdir
            | Self::UnlinkAt
            | Self::Mkdir
            | Self::Rename
            | Self::Link
            | Self::Symlink
            | Self::Fstat
            | Self::FstatAt
            | Self::Chmod
            | Self::Fchmod
            | Self::Chown { .. }
            | Self::Fchown
            | Self::Ftruncate
            | Self::Futimens
            | Self::Fsync
            | Self::Fdatasync
            | Self::Flock => 0,
        }
    }
}

#[cfg(target_os = "macos")]
#[derive(Debug)]
struct DarwinErrnoBacking {
    errno: Rc<Cell<i32>>,
    scalar_type: IntegerType,
}

#[cfg(target_os = "macos")]
impl TerminalScalarBacking for DarwinErrnoBacking {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        Ok(TerminalScalarValue::Integer {
            scalar_type: self.scalar_type,
            value: IntegerValue::Signed(i128::from(self.errno.get())),
        })
    }

    fn write(&self, _value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        Err(rejection(
            "shared errno reference backing cannot be written",
        ))
    }
}

#[cfg(target_os = "macos")]
pub(in super::super) struct DarwinFilesystemImport {
    signature: TerminalImportSignature,
    boundary: semantic_vocabulary::BoundaryMachineId,
    op: DarwinOp,
    errno_referent: Option<semantic_vocabulary::StructuralTypeId>, // Present only for `DarwinOp::Errno` (`___error`).
    captured: Vec<(usize, Option<NativeBorrowedStorageLayout>)>, // `(structural_index, layout)` for captured arrays/scalars (`None` for scalar refs).
    captured_arguments: Vec<usize>, // Structural argument indices requested from the interpreter.
    context: FilesystemContext,
    authority: Result<(), &'static str>,
}

#[cfg(not(target_os = "macos"))]
pub(in super::super) struct DarwinFilesystemImport {
    signature: TerminalImportSignature,
}

#[cfg(target_os = "macos")]
fn i32_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 32).expect("i32 integer type")
}

#[cfg(target_os = "macos")]
fn i64_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 64).expect("i64 integer type")
}

#[cfg(target_os = "macos")]
fn read_path(
    buffer: &[TerminalBoundaryStorageBuffer],
    argument: usize,
    layout: &NativeBorrowedStorageLayout,
    invalid: impl Fn() -> TerminalEffectRejection,
) -> Result<CString, TerminalEffectRejection> {
    let captured = CapturedStorage::capture(
        argument,
        buffer,
        StructuralAccess::SharedBorrow,
        Some(layout),
        usize::try_from(layout.byte_size).map_err(|_| invalid())?,
        StorageTransfer::Observe,
    )?;
    CString::from_vec_with_nul(captured.terminated_prefix()?.to_vec()).map_err(|_| invalid())
}

#[cfg(target_os = "macos")]
fn scalar_i64(
    value: &TerminalScalarValue,
    expected: ScalarType,
    invalid: impl Fn() -> TerminalEffectRejection,
) -> Result<i64, TerminalEffectRejection> {
    match value {
        TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Signed(v),
        } if ScalarType::Integer(*scalar_type) == expected && scalar_type.admits(*int_value) => {
            i64::try_from(*v).map_err(|_| invalid())
        }
        TerminalScalarValue::Integer {
            scalar_type,
            value: int_value @ IntegerValue::Unsigned(v),
        } if ScalarType::Integer(*scalar_type) == expected && scalar_type.admits(*int_value) => {
            i64::try_from(*v).map_err(|_| invalid())
        }
        TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(invalid()),
    }
}

#[cfg(target_os = "macos")]
fn result_scalar(
    signature: &TerminalImportSignature,
    value: i128,
    unsigned: bool,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    if signature.result.is_unit() {
        return Ok(TerminalEffectResult::Unit);
    }
    let Some(ScalarType::Integer(carrier)) = signature.result.scalar() else {
        return Err(rejection(
            "Darwin mapped filesystem result lost its integer carrier",
        ));
    };
    let integer = if unsigned {
        IntegerValue::Unsigned(
            u128::try_from(value)
                .map_err(|_| rejection("Darwin mapped filesystem unsigned result overflowed"))?,
        )
    } else {
        IntegerValue::Signed(value)
    };
    if !carrier.admits(integer) {
        return Err(rejection(
            "Darwin mapped filesystem status exceeds its result carrier",
        ));
    }
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type: carrier,
        value: integer,
    }))
}

impl DarwinFilesystemImport {
    #[cfg(not(target_os = "macos"))]
    pub(in super::super) fn admit(
        _context: &FilesystemContext,
        _program: &TerminalProgram,
        _declaration: &BoundaryMachineDeclaration,
        _binding: &NormalizedForeignCallBinding,
        _layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        Ok(None)
    }

    #[cfg(target_os = "macos")]
    pub(in super::super) fn admit(
        context: &FilesystemContext,
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        if context.darwin_mapped().is_none() {
            return Ok(None);
        }
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let target = locator.target();
        if Some(target) != TargetProfile::host_if_supported()
            || !matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64)
        {
            return Ok(None);
        }

        use Formal::{ByteView, IntegerReference, Signed, Unsigned, UnsignedArray};
        use StructuralAccess::{MutableBorrow, SharedBorrow};
        const PATH: Formal = UnsignedArray(4096, 8, SharedBorrow);
        const OUT_PATH: Formal = UnsignedArray(4096, 8, MutableBorrow);
        const STAT_BUF: Formal = UnsignedArray(144, 8, MutableBorrow);
        const TIMES: Formal = Formal::SignedRecordArray {
            records: 2,
            words: 2,
            bits: 64,
            alignment: 8,
            access: SharedBorrow,
        };

        let matched: Option<(DarwinOp, Option<(&'static [Formal], Formal)>)> =
            if matches_platform_c_symbol(
                binding,
                b"__error",
                &[b"/usr/lib/libSystem.B.dylib"],
                None,
            )? {
                Some((DarwinOp::Errno, None))
            } else {
                let candidates: &[(&[u8], DarwinOp, &'static [Formal], Formal)] = &[
                    (
                        b"realpath",
                        DarwinOp::Realpath,
                        &[PATH, OUT_PATH],
                        Unsigned(64),
                    ),
                    (
                        b"open",
                        DarwinOp::Open {
                            has_mode: false,
                            create_only: false,
                        },
                        &[PATH, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"__open",
                        DarwinOp::Open {
                            has_mode: true,
                            create_only: false,
                        },
                        &[PATH, Signed(32), Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"creat",
                        DarwinOp::Open {
                            has_mode: true,
                            create_only: true,
                        },
                        &[PATH, Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"openat",
                        DarwinOp::OpenAt,
                        &[Signed(32), PATH, Signed(32)],
                        Signed(32),
                    ),
                    (b"close", DarwinOp::Close, &[Signed(32)], Signed(32)),
                    (b"dup", DarwinOp::Dup, &[Signed(32)], Signed(32)),
                    (
                        b"lseek",
                        DarwinOp::Lseek,
                        &[Signed(32), Signed(64), Signed(32)],
                        Signed(64),
                    ),
                    (
                        b"pread",
                        DarwinOp::Pread,
                        &[Signed(32), ByteView(MutableBorrow), Signed(64)],
                        Signed(64),
                    ),
                    (
                        b"pwrite",
                        DarwinOp::Pwrite,
                        &[Signed(32), ByteView(SharedBorrow), Signed(64)],
                        Signed(64),
                    ),
                    (b"unlink", DarwinOp::Unlink, &[PATH], Signed(32)),
                    (b"rmdir", DarwinOp::Rmdir, &[PATH], Signed(32)),
                    (
                        b"unlinkat",
                        DarwinOp::UnlinkAt,
                        &[Signed(32), PATH, Signed(32)],
                        Signed(32),
                    ),
                    (b"mkdir", DarwinOp::Mkdir, &[PATH, Unsigned(16)], Signed(32)),
                    (b"rename", DarwinOp::Rename, &[PATH, PATH], Signed(32)),
                    (b"link", DarwinOp::Link, &[PATH, PATH], Signed(32)),
                    (b"symlink", DarwinOp::Symlink, &[PATH, PATH], Signed(32)),
                    (
                        b"readlink",
                        DarwinOp::Readlink,
                        &[PATH, ByteView(MutableBorrow)],
                        Signed(64),
                    ),
                    (
                        b"fstat",
                        DarwinOp::Fstat,
                        &[Signed(32), STAT_BUF],
                        Signed(32),
                    ),
                    (
                        b"fstat$INODE64",
                        DarwinOp::Fstat,
                        &[Signed(32), STAT_BUF],
                        Signed(32),
                    ),
                    (
                        b"fstatat",
                        DarwinOp::FstatAt,
                        &[Signed(32), PATH, STAT_BUF, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"fstatat$INODE64",
                        DarwinOp::FstatAt,
                        &[Signed(32), PATH, STAT_BUF, Signed(32)],
                        Signed(32),
                    ),
                    (b"chmod", DarwinOp::Chmod, &[PATH, Unsigned(16)], Signed(32)),
                    (
                        b"fchmod",
                        DarwinOp::Fchmod,
                        &[Signed(32), Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"chown",
                        DarwinOp::Chown { follow: true },
                        &[PATH, Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"lchown",
                        DarwinOp::Chown { follow: false },
                        &[PATH, Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"fchown",
                        DarwinOp::Fchown,
                        &[Signed(32), Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"ftruncate",
                        DarwinOp::Ftruncate,
                        &[Signed(32), Signed(64)],
                        Signed(32),
                    ),
                    (
                        b"futimens",
                        DarwinOp::Futimens,
                        &[Signed(32), TIMES],
                        Signed(32),
                    ),
                    (b"fsync", DarwinOp::Fsync, &[Signed(32)], Signed(32)),
                    (b"fdatasync", DarwinOp::Fdatasync, &[Signed(32)], Signed(32)),
                    (
                        b"flock",
                        DarwinOp::Flock,
                        &[Signed(32), Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"__getdirentries64",
                        DarwinOp::Getdirentries64,
                        &[
                            Signed(32),
                            ByteView(MutableBorrow),
                            IntegerReference(IntegerSign::Signed, 64, MutableBorrow),
                        ],
                        Signed(64),
                    ),
                ];
                let mut found = None;
                for &(symbol, op, params, res) in candidates {
                    if matches_platform_c_symbol(
                        binding,
                        symbol,
                        &[b"/usr/lib/libSystem.B.dylib"],
                        None,
                    )? {
                        found = Some((op, Some((params, res))));
                        break;
                    }
                }
                found
            };

        let Some((op, expected_sig)) = matched else {
            return Ok(None);
        };

        let signature = TerminalImportSignature::from(declaration);
        let mut captured = Vec::new();
        let mut errno_referent = None;

        match expected_sig {
            None => {
                // `PosixErrno::slot() -> @i32`
                let referent = match &declaration.result {
                    BoundaryMachineResult::Structural(result) => match program
                        .structural_type(result.structural_type)
                        .map(|row| &row.shape)
                    {
                        Some(terminal_psi::StructuralTypeShape::Reference {
                            referent,
                            access: StructuralAccess::SharedBorrow,
                        }) if matches!(
                            program.structural_type(*referent).map(|row| &row.shape),
                            Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
                                ScalarType::Integer(scalar)
                            )) if *scalar == i32_type()
                        ) =>
                        {
                            Some(*referent)
                        }
                        _ => None,
                    },
                    BoundaryMachineResult::Unit | BoundaryMachineResult::Scalar(_) => None,
                };
                if !declaration.scalar_parameters.is_empty()
                    || !declaration.structural_parameters.is_empty()
                    || referent.is_none()
                {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "Darwin mapped errno import differs from its complete OS contract",
                    ));
                }
                errno_referent = referent;
            }
            Some((parameters, result)) => {
                let shape_matches = matches_parameters(program, declaration, parameters, layouts)
                    && match declaration.result {
                        BoundaryMachineResult::Scalar(res) => {
                            super::scalar_matches(res.scalar_type, result)
                        }
                        BoundaryMachineResult::Unit | BoundaryMachineResult::Structural(_) => false,
                    };
                if !shape_matches {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "Darwin mapped filesystem import differs from its complete OS contract",
                    ));
                }
                let mut structural_index = 0usize;
                for formal in parameters {
                    match formal {
                        UnsignedArray(_, _, _) | Formal::SignedRecordArray { .. } => {
                            let param = &signature.structural_parameters[structural_index];
                            let layout = layouts
                                .iter()
                                .find(|layout| layout.structural_type == param.structural_type)
                                .ok_or_else(|| {
                                    TerminalRuntimeError::missing(
                                        "runtime-filesystem",
                                        "Darwin mapped filesystem buffer lost its produced layout",
                                    )
                                })?
                                .clone();
                            captured.push((structural_index, Some(layout)));
                            structural_index += 1;
                        }
                        IntegerReference(_, _, _) => {
                            captured.push((structural_index, None));
                            structural_index += 1;
                        }
                        ByteView(_) => {
                            structural_index += 1;
                        }
                        crate::execution::host_imports::filesystem::Formal::Signed(_)
                        | crate::execution::host_imports::filesystem::Formal::Unsigned(_)
                        | crate::execution::host_imports::filesystem::Formal::UnsignedWindow {
                            ..
                        }
                        | crate::execution::host_imports::filesystem::Formal::IntegerRecord {
                            ..
                        } => {}
                    }
                }
            }
        }

        let authority = context.admit_services(program, declaration);
        let captured_arguments = captured.iter().map(|(index, _)| *index).collect();
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            op,
            errno_referent,
            captured,
            captured_arguments,
            context: context.clone(),
            authority,
        }))
    }

    #[cfg(target_os = "macos")]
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
}

import_signature_via_clone!(DarwinFilesystemImport, contained: |_adapter| true);

impl TerminalEffectHandler for DarwinFilesystemImport {
    #[cfg(target_os = "macos")]
    fn accepts_reference_results(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        boundary == self.boundary && matches!(self.op, DarwinOp::Errno)
    }

    #[cfg(target_os = "macos")]
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary {
                &self.captured_arguments
            } else {
                &[]
            },
        }
    }

    handle_effect_requires_dispatch!(
        "Darwin mapped filesystem entry requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        bytes: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        #[cfg(not(target_os = "macos"))]
        {
            let _ = (effect, bytes, buffers);
            Err(TerminalEffectRejection::new(
                "Darwin mapped filesystem adapter is only available on macOS hosts",
            ))
        }
        #[cfg(target_os = "macos")]
        {
            let invalid = || {
                rejection("Darwin mapped filesystem invocation differs from its admitted signature")
            };
            self.authority.map_err(rejection)?;
            let call = super::super::call_operands(effect, invalid)?;
            if *call.boundary != self.boundary
                || *call.result != self.signature.result
                || call.arguments.len() != self.signature.scalar_parameters.len()
                || call.structural_arguments.len() != self.signature.structural_parameters.len()
                || call.byte_sequence_arguments.len() != call.structural_arguments.len()
                || call
                    .structural_arguments
                    .iter()
                    .zip(&self.signature.structural_parameters)
                    .any(|(actual, formal)| actual.structural_type != formal.structural_type)
                || bytes.len() != self.op.expected_byte_buffers()
                || buffers.len() != self.captured.len()
            {
                return Err(invalid());
            }
            let darwin = self
                .context
                .darwin_mapped()
                .ok_or_else(|| rejection("Darwin mapped adapter lost its directory mappings"))?;
            let errno_cell = self
                .context
                .posix_errno()
                .ok_or_else(|| rejection("Darwin mapped adapter lost its errno slot"))?;

            let s = |index: usize| -> Result<i64, TerminalEffectRejection> {
                scalar_i64(
                    &call.arguments[index],
                    self.signature.scalar_parameters[index],
                    invalid,
                )
            };
            let path_at = |cap_slot: usize| -> Result<CString, TerminalEffectRejection> {
                let (arg, ref layout) = self.captured[cap_slot];
                let layout = layout.as_ref().ok_or_else(invalid)?;
                read_path(&buffers[cap_slot..=cap_slot], arg, layout, invalid)
            };

            match self.op {
                DarwinOp::Errno => {
                    let referent = self.errno_referent.ok_or_else(invalid)?;
                    let scalar_type = i32_type();
                    let current = TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Signed(i128::from(errno_cell.get())),
                    };
                    Ok(TerminalEffectResult::Reference(TerminalReferenceResult {
                        referent: TerminalReferencePayload::Resident {
                            aggregate: TerminalAggregateValue::from_scalars(
                                referent,
                                None,
                                vec![(Vec::new(), current)],
                            ),
                            scalars: vec![TerminalReferenceScalarBacking {
                                path: Vec::new(),
                                backing: Rc::new(DarwinErrnoBacking {
                                    errno: Rc::clone(errno_cell),
                                    scalar_type,
                                }),
                            }],
                        },
                        references: Vec::new(),
                    }))
                }
                DarwinOp::Realpath => {
                    let input = path_at(0)?;
                    let (out_arg, ref out_layout) = self.captured[1];
                    let out_layout = out_layout.as_ref().ok_or_else(invalid)?;
                    let mut out_storage = CapturedStorage::capture(
                        out_arg,
                        &buffers[1..=1],
                        StructuralAccess::MutableBorrow,
                        Some(out_layout),
                        usize::try_from(out_layout.byte_size).map_err(|_| invalid())?,
                        StorageTransfer::ReplacePrefix,
                    )?;
                    match darwin.borrow().realpath(&input) {
                        Ok(resolved) => {
                            if resolved.len() + 1 > out_storage.bytes.len() {
                                errno_cell.set(DarwinFilesystem::ENAMETOOLONG);
                                return result_scalar(&self.signature, 0, true);
                            }
                            out_storage.bytes[..resolved.len()].copy_from_slice(&resolved);
                            out_storage.bytes[resolved.len()] = 0;
                            out_storage.stage(&mut buffers[1..=1], resolved.len() + 1)?;
                            result_scalar(&self.signature, 1, true)
                        }
                        Err(error) => {
                            errno_cell.set(DarwinFilesystem::errno_code(&error));
                            result_scalar(&self.signature, 0, true)
                        }
                    }
                }
                DarwinOp::Open {
                    has_mode,
                    create_only,
                } => {
                    let path = path_at(0)?;
                    let outcome = if create_only {
                        darwin.borrow_mut().create(&path, s(0)? as u16)
                    } else if has_mode {
                        darwin
                            .borrow_mut()
                            .open_cwd(&path, s(0)? as i32, s(1)? as u16)
                    } else {
                        darwin.borrow_mut().open_cwd(&path, s(0)? as i32, 0)
                    };
                    self.finish_result(outcome.map(i128::from))
                }
                DarwinOp::OpenAt => {
                    let dir = s(0)? as i32;
                    let path = path_at(0)?;
                    let flags = s(1)? as i32;
                    let outcome = darwin.borrow_mut().open(dir, &path, flags, 0);
                    self.finish_result(outcome.map(i128::from))
                }
                DarwinOp::Close => {
                    let outcome = darwin.borrow_mut().close(s(0)? as i32);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Dup => {
                    let outcome = darwin.borrow_mut().dup(s(0)? as i32);
                    self.finish_result(outcome.map(i128::from))
                }
                DarwinOp::Lseek => {
                    let outcome = darwin.borrow().lseek(s(0)? as i32, s(1)?, s(2)? as i32);
                    self.finish_result(outcome.map(i128::from))
                }
                DarwinOp::Pread => {
                    let fd = s(0)? as i32;
                    let offset = s(1)?;
                    let [buf] = bytes else {
                        return Err(invalid());
                    };
                    if buf.argument_index() != 0 {
                        return Err(invalid());
                    }
                    let outcome = darwin.borrow().pread(fd, buf.bytes_mut(), offset);
                    self.finish_result(outcome.map(|n| n as i128))
                }
                DarwinOp::Pwrite => {
                    let fd = s(0)? as i32;
                    let offset = s(1)?;
                    let [Some(input)] = call.byte_sequence_arguments else {
                        return Err(invalid());
                    };
                    let outcome = darwin.borrow().pwrite(fd, input.as_slice(), offset);
                    self.finish_result(outcome.map(|n| n as i128))
                }
                DarwinOp::Unlink => {
                    let path = path_at(0)?;
                    let outcome = darwin.borrow().unlink(&path);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Rmdir => {
                    let path = path_at(0)?;
                    let outcome = darwin.borrow().rmdir(&path);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::UnlinkAt => {
                    let dir = s(0)? as i32;
                    let path = path_at(0)?;
                    let flags = s(1)? as i32;
                    let outcome = darwin.borrow().unlinkat(dir, &path, flags);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Mkdir => {
                    let path = path_at(0)?;
                    let mode = s(0)? as u16;
                    let outcome = darwin.borrow().mkdir(&path, mode);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Rename => {
                    let from = path_at(0)?;
                    let to = path_at(1)?;
                    let outcome = darwin.borrow().rename(&from, &to);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Link => {
                    let from = path_at(0)?;
                    let to = path_at(1)?;
                    let outcome = darwin.borrow().link(&from, &to);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Symlink => {
                    let target = path_at(0)?;
                    let link = path_at(1)?;
                    let outcome = darwin.borrow().symlink(&target, &link);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Readlink => {
                    let path = path_at(0)?;
                    let [buf] = bytes else {
                        return Err(invalid());
                    };
                    if buf.argument_index() != 1 {
                        return Err(invalid());
                    }
                    let outcome = darwin.borrow().readlink(&path, buf.bytes_mut());
                    self.finish_result(outcome.map(|n| n as i128))
                }
                DarwinOp::Fstat => {
                    let fd = s(0)? as i32;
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
                DarwinOp::FstatAt => {
                    let dir = s(0)? as i32;
                    let flags = s(1)? as i32;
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
                DarwinOp::Chmod => {
                    let path = path_at(0)?;
                    let mode = s(0)? as u16;
                    let outcome = darwin.borrow().chmod(&path, mode);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Fchmod => {
                    let outcome = darwin.borrow().fchmod(s(0)? as i32, s(1)? as u16);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Chown { follow } => {
                    let path = path_at(0)?;
                    let uid = s(0)? as u32;
                    let gid = s(1)? as u32;
                    let outcome = darwin.borrow().chown(&path, uid, gid, follow);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Fchown => {
                    let outcome = darwin
                        .borrow()
                        .fchown(s(0)? as i32, s(1)? as u32, s(2)? as u32);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Ftruncate => {
                    let outcome = darwin.borrow().ftruncate(s(0)? as i32, s(1)?);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Futimens => {
                    let fd = s(0)? as i32;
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
                DarwinOp::Fsync => {
                    let outcome = darwin.borrow().fsync(s(0)? as i32);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Fdatasync => {
                    let outcome = darwin.borrow().fdatasync(s(0)? as i32);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Flock => {
                    let outcome = darwin.borrow().flock(s(0)? as i32, s(1)? as i32);
                    self.finish_result(outcome.map(|()| 0))
                }
                DarwinOp::Getdirentries64 => {
                    let fd = s(0)? as i32;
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
                        TerminalScalarValue::BooleanBits(_, _)
                        | TerminalScalarValue::Integer { .. }
                        | TerminalScalarValue::WideInteger { .. }
                        | TerminalScalarValue::IeeeFloat(_)
                        | TerminalScalarValue::Callable { .. }
                        | TerminalScalarValue::HostAddress { .. }
                        | TerminalScalarValue::UndeterminedNaN(_) => return Err(invalid()),
                    };
                    let outcome =
                        darwin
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
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::*;

    #[test]
    fn darwin_scalar_i64_rejects_out_of_range_values_for_narrow_carriers() {
        let invalid = || rejection("invalid scalar");
        let i32_carrier = i32_type();
        let u32_carrier = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();

        let overflowing_i32 = TerminalScalarValue::Integer {
            scalar_type: i32_carrier,
            value: IntegerValue::Signed(i128::from(i32::MIN) - 1),
        };
        assert!(scalar_i64(&overflowing_i32, ScalarType::Integer(i32_carrier), invalid).is_err());

        let overflowing_u32 = TerminalScalarValue::Integer {
            scalar_type: u32_carrier,
            value: IntegerValue::Unsigned(u128::from(u32::MAX) + 1),
        };
        assert!(scalar_i64(&overflowing_u32, ScalarType::Integer(u32_carrier), invalid).is_err());

        assert_eq!(DarwinOp::Pread.expected_byte_buffers(), 1);
        assert_eq!(DarwinOp::Readlink.expected_byte_buffers(), 1);
        assert_eq!(DarwinOp::Getdirentries64.expected_byte_buffers(), 1);
        assert_eq!(DarwinOp::Pwrite.expected_byte_buffers(), 0);
        assert_eq!(DarwinOp::Errno.expected_byte_buffers(), 0);
    }
}

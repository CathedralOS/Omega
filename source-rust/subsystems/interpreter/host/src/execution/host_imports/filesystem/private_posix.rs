// Confined POSIX libc adapter answering mapped Linux `realpath`/`__errno_location`
// and private-filesystem Linux/Darwin libc filesystem calls without touching host libc.

use std::cell::Cell;
use std::ffi::CString;
use std::rc::Rc;

use native_provider_runtime::{
    KernelOperand, LINUX_AT_FDCWD, LinuxFilesystemOperation as Op, PrivateLinuxFilesystem,
};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer,
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalProgram, TerminalReferencePayload,
    TerminalReferenceResult, TerminalReferenceScalarBacking, TerminalScalarBacking,
    TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess};

use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::super::matches_c_library_symbol;
use super::{
    FilesystemContext, Formal, TerminalRuntimeError, glibc_realpath, matches_parameters, rejection,
};

#[derive(Clone, Copy)]
enum PrivatePosixOp {
    Errno,
    Realpath { darwin: bool },
    DarwinOpen { has_mode: bool, create_only: bool },
    DarwinOpenAt,
    DarwinClose,
    DarwinDup,
    DarwinLseek,
    DarwinPread,
    DarwinPwrite,
    DarwinUnlink,
    DarwinRmdir,
    DarwinUnlinkAt,
    DarwinMkdir,
    DarwinRename,
    DarwinLink,
    DarwinSymlink,
    DarwinReadlink,
    DarwinFstat,
    DarwinFstatAt,
    DarwinChmod,
    DarwinFchmod,
    DarwinChown { follow: bool },
    DarwinFchown,
    DarwinFtruncate,
    DarwinFutimens,
    DarwinFsync,
    DarwinFdatasync,
    DarwinFlock,
    DarwinGetdirentries64,
}

impl PrivatePosixOp {
    const fn expected_byte_buffers(self) -> usize {
        match self {
            Self::DarwinPread | Self::DarwinReadlink | Self::DarwinGetdirentries64 => 1,
            Self::Errno
            | Self::Realpath { .. }
            | Self::DarwinOpen { .. }
            | Self::DarwinOpenAt
            | Self::DarwinClose
            | Self::DarwinDup
            | Self::DarwinLseek
            | Self::DarwinPwrite
            | Self::DarwinUnlink
            | Self::DarwinRmdir
            | Self::DarwinUnlinkAt
            | Self::DarwinMkdir
            | Self::DarwinRename
            | Self::DarwinLink
            | Self::DarwinSymlink
            | Self::DarwinFstat
            | Self::DarwinFstatAt
            | Self::DarwinChmod
            | Self::DarwinFchmod
            | Self::DarwinChown { .. }
            | Self::DarwinFchown
            | Self::DarwinFtruncate
            | Self::DarwinFutimens
            | Self::DarwinFsync
            | Self::DarwinFdatasync
            | Self::DarwinFlock => 0,
        }
    }
}

#[derive(Debug)]
struct ErrnoBacking {
    errno: Rc<Cell<i32>>,
    scalar_type: IntegerType,
}

impl TerminalScalarBacking for ErrnoBacking {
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

pub(in super::super) struct ConfinedPosixLibcImport {
    signature: TerminalImportSignature,
    boundary: semantic_vocabulary::BoundaryMachineId,
    op: PrivatePosixOp,
    errno_referent: Option<semantic_vocabulary::StructuralTypeId>, // Present only for `PrivatePosixOp::Errno`.
    captured: Vec<(usize, Option<NativeBorrowedStorageLayout>)>, // `(structural_index, layout)` for captured arrays/records (`None` for scalar refs).
    captured_arguments: Vec<usize>,
    context: FilesystemContext,
    authority: Result<(), &'static str>,
}

fn glibc_errno_location(
    locator: &target::NormalizedForeignLocator,
) -> Result<bool, TerminalRuntimeError> {
    let expected_version: &[u8] = match locator.target() {
        TargetProfile::LinuxX64 => b"GLIBC_2.2.5",
        TargetProfile::LinuxArm64 => b"GLIBC_2.17",
        TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => return Ok(false),
    };
    Ok(matches!(
        locator.locator(),
        target::ForeignLocatorCandidate::ElfVersioned {
            object,
            symbol,
            version,
        } if object.as_slice() == b"libc.so.6"
            && symbol.as_slice() == b"__errno_location"
            && version.as_slice() == expected_version
    ))
}

fn i32_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 32).expect("i32 integer type")
}

fn i64_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 64).expect("i64 integer type")
}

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

fn result_scalar(
    signature: &TerminalImportSignature,
    value: i128,
    unsigned: bool,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    if signature.result.is_unit() {
        return Ok(TerminalEffectResult::Unit);
    }
    let Some(ScalarType::Integer(carrier)) = signature.result.scalar() else {
        return Err(rejection("confined POSIX result lost its integer carrier"));
    };
    let integer = if unsigned {
        IntegerValue::Unsigned(
            u128::try_from(value)
                .map_err(|_| rejection("confined POSIX unsigned result overflowed"))?,
        )
    } else {
        IntegerValue::Signed(value)
    };
    if !carrier.admits(integer) {
        return Err(rejection(
            "confined POSIX status exceeds its result carrier",
        ));
    }
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type: carrier,
        value: integer,
    }))
}

impl ConfinedPosixLibcImport {
    pub(in super::super) fn admit(
        context: &FilesystemContext,
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let target = locator.target();
        let linux = matches!(target, TargetProfile::LinuxX64 | TargetProfile::LinuxArm64);
        let darwin = matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
        let linux_mapped =
            linux && context.is_mapped() && Some(target) == TargetProfile::host_if_supported();
        if context.private().is_none() && !linux_mapped {
            return Ok(None);
        }
        if !linux && !darwin {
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

        let matched: Option<(PrivatePosixOp, Option<(&'static [Formal], Formal)>)> = if linux {
            if glibc_realpath(locator)? {
                Some((
                    PrivatePosixOp::Realpath { darwin: false },
                    Some((&[PATH, OUT_PATH], Unsigned(64))),
                ))
            } else if glibc_errno_location(locator)? {
                Some((PrivatePosixOp::Errno, None))
            } else {
                None
            }
        } else {
            if let Some(private) = context.private() {
                private.borrow_mut().select_darwin();
            }
            if matches_c_library_symbol(
                binding,
                b"__error",
                &[b"/usr/lib/libSystem.B.dylib"],
                None,
            )? {
                Some((PrivatePosixOp::Errno, None))
            } else {
                let candidates: &[(&[u8], PrivatePosixOp, &'static [Formal], Formal)] = &[
                    (
                        b"realpath",
                        PrivatePosixOp::Realpath { darwin: true },
                        &[PATH, OUT_PATH],
                        Unsigned(64),
                    ),
                    (
                        b"open",
                        PrivatePosixOp::DarwinOpen {
                            has_mode: false,
                            create_only: false,
                        },
                        &[PATH, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"__open",
                        PrivatePosixOp::DarwinOpen {
                            has_mode: true,
                            create_only: false,
                        },
                        &[PATH, Signed(32), Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"creat",
                        PrivatePosixOp::DarwinOpen {
                            has_mode: true,
                            create_only: true,
                        },
                        &[PATH, Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"openat",
                        PrivatePosixOp::DarwinOpenAt,
                        &[Signed(32), PATH, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"close",
                        PrivatePosixOp::DarwinClose,
                        &[Signed(32)],
                        Signed(32),
                    ),
                    (b"dup", PrivatePosixOp::DarwinDup, &[Signed(32)], Signed(32)),
                    (
                        b"lseek",
                        PrivatePosixOp::DarwinLseek,
                        &[Signed(32), Signed(64), Signed(32)],
                        Signed(64),
                    ),
                    (
                        b"pread",
                        PrivatePosixOp::DarwinPread,
                        &[Signed(32), ByteView(MutableBorrow), Signed(64)],
                        Signed(64),
                    ),
                    (
                        b"pwrite",
                        PrivatePosixOp::DarwinPwrite,
                        &[Signed(32), ByteView(SharedBorrow), Signed(64)],
                        Signed(64),
                    ),
                    (b"unlink", PrivatePosixOp::DarwinUnlink, &[PATH], Signed(32)),
                    (b"rmdir", PrivatePosixOp::DarwinRmdir, &[PATH], Signed(32)),
                    (
                        b"unlinkat",
                        PrivatePosixOp::DarwinUnlinkAt,
                        &[Signed(32), PATH, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"mkdir",
                        PrivatePosixOp::DarwinMkdir,
                        &[PATH, Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"rename",
                        PrivatePosixOp::DarwinRename,
                        &[PATH, PATH],
                        Signed(32),
                    ),
                    (
                        b"link",
                        PrivatePosixOp::DarwinLink,
                        &[PATH, PATH],
                        Signed(32),
                    ),
                    (
                        b"symlink",
                        PrivatePosixOp::DarwinSymlink,
                        &[PATH, PATH],
                        Signed(32),
                    ),
                    (
                        b"readlink",
                        PrivatePosixOp::DarwinReadlink,
                        &[PATH, ByteView(MutableBorrow)],
                        Signed(64),
                    ),
                    (
                        b"fstat",
                        PrivatePosixOp::DarwinFstat,
                        &[Signed(32), STAT_BUF],
                        Signed(32),
                    ),
                    (
                        b"fstatat",
                        PrivatePosixOp::DarwinFstatAt,
                        &[Signed(32), PATH, STAT_BUF, Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"chmod",
                        PrivatePosixOp::DarwinChmod,
                        &[PATH, Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"fchmod",
                        PrivatePosixOp::DarwinFchmod,
                        &[Signed(32), Unsigned(16)],
                        Signed(32),
                    ),
                    (
                        b"chown",
                        PrivatePosixOp::DarwinChown { follow: true },
                        &[PATH, Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"lchown",
                        PrivatePosixOp::DarwinChown { follow: false },
                        &[PATH, Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"fchown",
                        PrivatePosixOp::DarwinFchown,
                        &[Signed(32), Unsigned(32), Unsigned(32)],
                        Signed(32),
                    ),
                    (
                        b"ftruncate",
                        PrivatePosixOp::DarwinFtruncate,
                        &[Signed(32), Signed(64)],
                        Signed(32),
                    ),
                    (
                        b"futimens",
                        PrivatePosixOp::DarwinFutimens,
                        &[Signed(32), TIMES],
                        Signed(32),
                    ),
                    (
                        b"fsync",
                        PrivatePosixOp::DarwinFsync,
                        &[Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"fdatasync",
                        PrivatePosixOp::DarwinFdatasync,
                        &[Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"flock",
                        PrivatePosixOp::DarwinFlock,
                        &[Signed(32), Signed(32)],
                        Signed(32),
                    ),
                    (
                        b"__getdirentries64",
                        PrivatePosixOp::DarwinGetdirentries64,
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
                    if matches_c_library_symbol(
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
            }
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
                        "confined POSIX errno import differs from its complete OS contract",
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
                        "confined POSIX filesystem import differs from its complete OS contract",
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
                                        "confined POSIX filesystem buffer lost its produced layout",
                                    )
                                })?
                                .clone();
                            captured.push((structural_index, Some(layout)));
                            structural_index += 1;
                        }
                        IntegerReference(_, _, _) => {
                            // Mutable scalar reference (e.g. `basep: @mutable i64`)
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
}

import_signature_via_clone!(ConfinedPosixLibcImport, contained: |_adapter| true);

impl TerminalEffectHandler for ConfinedPosixLibcImport {
    fn accepts_reference_results(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        boundary == self.boundary && matches!(self.op, PrivatePosixOp::Errno)
    }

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
        "confined POSIX filesystem entry requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        bytes: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = || rejection("confined POSIX invocation differs from its admitted signature");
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
        let errno_cell = self
            .context
            .posix_errno()
            .ok_or_else(|| rejection("confined POSIX adapter lost its errno slot"))?;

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
            PrivatePosixOp::Errno => {
                let referent = self.errno_referent.ok_or_else(invalid)?;
                let scalar_type = i32_type();
                let current = TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Signed(i128::from(errno_cell.get())),
                };
                return Ok(TerminalEffectResult::Reference(TerminalReferenceResult {
                    referent: TerminalReferencePayload::Resident {
                        aggregate: TerminalAggregateValue::from_scalars(
                            referent,
                            None,
                            vec![(Vec::new(), current)],
                        ),
                        scalars: vec![TerminalReferenceScalarBacking {
                            path: Vec::new(),
                            backing: Rc::new(ErrnoBacking {
                                errno: Rc::clone(errno_cell),
                                scalar_type,
                            }),
                        }],
                    },
                    references: Vec::new(),
                }));
            }
            PrivatePosixOp::Realpath { darwin } => {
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
                let resolved = if let Some(private) = self.context.private() {
                    private.borrow().realpath(input.to_bytes())
                } else {
                    #[cfg(target_os = "linux")]
                    {
                        self.context.linux.borrow().mapped_realpath(&input)
                    }
                    #[cfg(not(target_os = "linux"))]
                    return Err(invalid());
                };
                return match resolved {
                    Ok(resolved) => {
                        if resolved.len() + 1 > out_storage.bytes.len() {
                            let code = if darwin { 63 } else { 36 }; // ENAMETOOLONG
                            errno_cell.set(code);
                            return result_scalar(&self.signature, 0, true);
                        }
                        out_storage.bytes[..resolved.len()].copy_from_slice(&resolved);
                        out_storage.bytes[resolved.len()] = 0;
                        out_storage.stage(&mut buffers[1..=1], resolved.len() + 1)?;
                        result_scalar(&self.signature, 1, true)
                    }
                    Err(errno) => {
                        let code = if darwin {
                            PrivateLinuxFilesystem::darwin_errno(errno)
                        } else {
                            errno as i32
                        };
                        errno_cell.set(code);
                        result_scalar(&self.signature, 0, true)
                    }
                };
            }
            PrivatePosixOp::DarwinOpen { .. }
            | PrivatePosixOp::DarwinOpenAt
            | PrivatePosixOp::DarwinClose
            | PrivatePosixOp::DarwinDup
            | PrivatePosixOp::DarwinLseek
            | PrivatePosixOp::DarwinPread
            | PrivatePosixOp::DarwinPwrite
            | PrivatePosixOp::DarwinUnlink
            | PrivatePosixOp::DarwinRmdir
            | PrivatePosixOp::DarwinUnlinkAt
            | PrivatePosixOp::DarwinMkdir
            | PrivatePosixOp::DarwinRename
            | PrivatePosixOp::DarwinLink
            | PrivatePosixOp::DarwinSymlink
            | PrivatePosixOp::DarwinReadlink
            | PrivatePosixOp::DarwinFstat
            | PrivatePosixOp::DarwinFstatAt
            | PrivatePosixOp::DarwinChmod
            | PrivatePosixOp::DarwinFchmod
            | PrivatePosixOp::DarwinChown { .. }
            | PrivatePosixOp::DarwinFchown
            | PrivatePosixOp::DarwinFtruncate
            | PrivatePosixOp::DarwinFutimens
            | PrivatePosixOp::DarwinFsync
            | PrivatePosixOp::DarwinFdatasync
            | PrivatePosixOp::DarwinFlock
            | PrivatePosixOp::DarwinGetdirentries64 => {}
        }

        // Only the private adapter handles Darwin operations here. Mapped
        // Darwin calls are handled by the separate Darwin adapter.
        let private = self.context.private().ok_or_else(invalid)?;
        match self.op {
            PrivatePosixOp::Errno | PrivatePosixOp::Realpath { .. } => Err(invalid()),
            PrivatePosixOp::DarwinOpen {
                has_mode,
                create_only,
            } => {
                let path = path_at(0)?;
                let (flags, mode) = if create_only {
                    // creat(path, mode) == open(path, O_WRONLY | O_CREAT | O_TRUNC, mode)
                    (
                        PrivateLinuxFilesystem::darwin_open_flags(1 | 0x0200 | 0x0400),
                        s(0)?,
                    )
                } else if has_mode {
                    (
                        PrivateLinuxFilesystem::darwin_open_flags(s(0)? as i32),
                        s(1)?,
                    )
                } else {
                    (PrivateLinuxFilesystem::darwin_open_flags(s(0)? as i32), 0)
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
            PrivatePosixOp::DarwinOpenAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(s(0)? as i32);
                let path = path_at(0)?;
                let flags = PrivateLinuxFilesystem::darwin_open_flags(s(1)? as i32);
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
            PrivatePosixOp::DarwinClose => {
                let status = private.borrow_mut().close(s(0)? as i32);
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinDup => {
                let status = private
                    .borrow_mut()
                    .call(Op::Dup, &mut [KernelOperand::Descriptor(s(0)? as i32)]);
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinLseek => {
                let status = private.borrow_mut().call(
                    Op::Lseek,
                    &mut [
                        KernelOperand::Descriptor(s(0)? as i32),
                        KernelOperand::Value(s(1)?),
                        KernelOperand::Value(s(2)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinPread => {
                let fd = s(0)? as i32;
                let offset = s(1)?;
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
            PrivatePosixOp::DarwinPwrite => {
                let fd = s(0)? as i32;
                let offset = s(1)?;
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
            PrivatePosixOp::DarwinUnlink => {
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
            PrivatePosixOp::DarwinRmdir => {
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
            PrivatePosixOp::DarwinUnlinkAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(s(0)? as i32);
                let path = path_at(0)?;
                let flags = PrivateLinuxFilesystem::darwin_at_flags(s(1)? as i32);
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
            PrivatePosixOp::DarwinMkdir => {
                let path = path_at(0)?;
                let mode = s(0)?;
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
            PrivatePosixOp::DarwinRename => {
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
            PrivatePosixOp::DarwinLink => {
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
            PrivatePosixOp::DarwinSymlink => {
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
            PrivatePosixOp::DarwinReadlink => {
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
            PrivatePosixOp::DarwinFstat => {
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
            PrivatePosixOp::DarwinFstatAt => {
                let at = PrivateLinuxFilesystem::darwin_at_fd(s(0)? as i32);
                let flags = PrivateLinuxFilesystem::darwin_at_flags(s(1)? as i32);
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
            PrivatePosixOp::DarwinChmod => {
                let path = path_at(0)?;
                let mode = s(0)?;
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
            PrivatePosixOp::DarwinFchmod => {
                let status = private.borrow_mut().call(
                    Op::Fchmod,
                    &mut [
                        KernelOperand::Descriptor(s(0)? as i32),
                        KernelOperand::Value(s(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinChown { follow } => {
                let path = path_at(0)?;
                let uid = s(0)?;
                let gid = s(1)?;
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
            PrivatePosixOp::DarwinFchown => {
                let status = private.borrow_mut().call(
                    Op::Fchown,
                    &mut [
                        KernelOperand::Descriptor(s(0)? as i32),
                        KernelOperand::Value(s(1)?),
                        KernelOperand::Value(s(2)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinFtruncate => {
                let status = private.borrow_mut().call(
                    Op::Ftruncate,
                    &mut [
                        KernelOperand::Descriptor(s(0)? as i32),
                        KernelOperand::Value(s(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinFutimens => {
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
            PrivatePosixOp::DarwinFsync => {
                let status = private
                    .borrow_mut()
                    .call(Op::Fsync, &mut [KernelOperand::Descriptor(s(0)? as i32)]);
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinFdatasync => {
                let status = private.borrow_mut().call(
                    Op::Fdatasync,
                    &mut [KernelOperand::Descriptor(s(0)? as i32)],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinFlock => {
                let status = private.borrow_mut().call(
                    Op::Flock,
                    &mut [
                        KernelOperand::Descriptor(s(0)? as i32),
                        KernelOperand::Value(s(1)?),
                    ],
                );
                self.set_darwin_result(status)
            }
            PrivatePosixOp::DarwinGetdirentries64 => {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_i64_rejects_out_of_range_values_for_narrow_carriers() {
        let invalid = || rejection("invalid scalar");
        let i32_carrier = i32_type();
        let u16_carrier = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();

        let valid_i32 = TerminalScalarValue::Integer {
            scalar_type: i32_carrier,
            value: IntegerValue::Signed(-42),
        };
        assert_eq!(
            scalar_i64(&valid_i32, ScalarType::Integer(i32_carrier), invalid).unwrap(),
            -42
        );

        let overflowing_i32 = TerminalScalarValue::Integer {
            scalar_type: i32_carrier,
            value: IntegerValue::Signed(i128::from(i32::MAX) + 1),
        };
        assert!(scalar_i64(&overflowing_i32, ScalarType::Integer(i32_carrier), invalid).is_err());

        let overflowing_u16 = TerminalScalarValue::Integer {
            scalar_type: u16_carrier,
            value: IntegerValue::Unsigned(u128::from(u16::MAX) + 1),
        };
        assert!(scalar_i64(&overflowing_u16, ScalarType::Integer(u16_carrier), invalid).is_err());
    }

    #[test]
    fn expected_byte_buffers_matches_mutable_byte_view_operations() {
        assert_eq!(PrivatePosixOp::DarwinPread.expected_byte_buffers(), 1);
        assert_eq!(PrivatePosixOp::DarwinReadlink.expected_byte_buffers(), 1);
        assert_eq!(
            PrivatePosixOp::DarwinGetdirentries64.expected_byte_buffers(),
            1
        );
        assert_eq!(PrivatePosixOp::DarwinPwrite.expected_byte_buffers(), 0);
        assert_eq!(PrivatePosixOp::Errno.expected_byte_buffers(), 0);
        assert_eq!(PrivatePosixOp::DarwinClose.expected_byte_buffers(), 0);
    }
}

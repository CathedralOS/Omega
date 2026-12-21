// We admit and execute host process-identity imports (Linux `getpid`/`getpgid`
// syscalls and hosted Windows/macOS `_getpid`) alongside modeled Windows,
// Linux, and macOS command-line argument readers.

use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use std::sync::Arc;
use target::{ForeignLocatorCandidate, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::identities::SystemBoundary;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, ByteSequenceCarrier,
    StructuralAccess, StructuralMultiplicity, StructuralTypeShape,
};

use super::TerminalRuntimeError;
use super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::linux_arguments::LinuxArgumentFiles;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinuxProcessIdentityOperation {
    GetPid,
    GetPgid,
}

impl LinuxProcessIdentityOperation {
    fn from_syscall(target: TargetProfile, number: i64) -> Option<Self> {
        match (target, number) {
            (TargetProfile::LinuxX64, 39) | (TargetProfile::LinuxArm64, 172) => Some(Self::GetPid),
            (TargetProfile::LinuxX64, 121) | (TargetProfile::LinuxArm64, 155) => {
                Some(Self::GetPgid)
            }
            _ => None,
        }
    }
}

pub(super) struct LinuxProcessIdentityImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: LinuxProcessIdentityOperation,
    word: IntegerType,
}

impl LinuxProcessIdentityImport {
    pub(super) fn admit(
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(system_call) = binding.system_call() else {
            return Ok(None);
        };
        let Some(operation) =
            LinuxProcessIdentityOperation::from_syscall(system_call.target, system_call.number)
        else {
            return Ok(None);
        };
        let invalid = super::unprovisioned(
            "Linux process identity syscall differs from its exact declaration/ABI",
        );
        let word = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let scalar = ScalarType::Integer(word);
        let signature = TerminalImportSignature::from(declaration);
        let result = if signature.result.is_unit() {
            None
        } else if signature.result == BoundaryMachineResult::Scalar(scalar.into()) {
            Some(ValueShape::integer(4, 4))
        } else {
            return Err(invalid());
        };
        let (parameters_match, native_parameters) = match operation {
            LinuxProcessIdentityOperation::GetPid => (
                signature.scalar_parameters.is_empty()
                    && signature.structural_parameters.is_empty()
                    && declaration.parameter_order.is_empty(),
                Vec::new(),
            ),
            LinuxProcessIdentityOperation::GetPgid => (
                signature.scalar_parameters == [scalar]
                    && signature.structural_parameters.is_empty()
                    && declaration.parameter_order == [BoundaryParameterKind::Scalar],
                vec![ValueShape::integer(4, 4)],
            ),
        };
        if !parameters_match {
            return Err(invalid());
        }
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: native_parameters,
                result,
            },
        )?;
        if !super::host_supplies_target(system_call.target) {
            return Err(TerminalRuntimeError::missing(
                "runtime-linux-process-identity",
                format!(
                    "Linux process identity syscall {} for {} requires a matching Linux host",
                    system_call.number,
                    system_call.target.target_name(),
                ),
            ));
        }
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            word,
        }))
    }

    fn result(&self, status: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if self.signature.result.is_unit() {
            return Ok(TerminalEffectResult::Unit);
        }
        let value = IntegerValue::Signed(i128::from(status));
        if !self.word.admits(value) {
            return Err(TerminalEffectRejection::new(
                "Linux process identity result exceeds its signed 32-bit carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.word,
            value,
        }))
    }
}

import_signature_via_clone!(LinuxProcessIdentityImport);

impl TerminalEffectHandler for LinuxProcessIdentityImport {
    handle_effect_requires_dispatch!(
        "Linux process identity syscall requires authenticated scalar dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::refusal(
            "Linux process ID arguments do not match the expected syscall signature",
        );
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
            || !byte_buffers.is_empty()
            || !storage_buffers.is_empty()
        {
            return Err(invalid());
        }
        let status = match self.operation {
            LinuxProcessIdentityOperation::GetPid => {
                if !call.arguments.is_empty() {
                    return Err(invalid());
                }
                native_provider_runtime::linux_getpid()
            }
            LinuxProcessIdentityOperation::GetPgid => {
                let [
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Signed(pid),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *scalar_type != self.word || !self.word.admits(IntegerValue::Signed(*pid)) {
                    return Err(invalid());
                }
                let pid = i32::try_from(*pid).map_err(|_| invalid())?;
                native_provider_runtime::linux_getpgid(pid)
            }
        }
        .map_err(|error| {
            TerminalEffectRejection::new(format!("host Linux process identity syscall: {error}"))
        })?;
        self.result(status)
    }
}

pub(super) struct HostedProcessIdentityImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    word: IntegerType,
}

impl HostedProcessIdentityImport {
    fn target_from_binding(binding: &NormalizedForeignCallBinding) -> Option<TargetProfile> {
        let locator = binding.foreign_import_locator()?;
        let target = locator.target();
        let matched = match (target, locator.locator()) {
            (
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64,
                ForeignLocatorCandidate::PeByName { library, export },
            ) => library.as_slice() == b"msvcrt.dll" && export.as_slice() == b"_getpid",
            (
                TargetProfile::MacosArm64 | TargetProfile::MacosX64,
                ForeignLocatorCandidate::MachODylibSymbol {
                    install_name,
                    symbol,
                },
            ) => {
                install_name.as_slice() == b"/usr/lib/libSystem.B.dylib"
                    && symbol.as_slice() == b"_getpid"
            }
            _ => false,
        };
        matched.then_some(target)
    }

    pub(super) fn admit(
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(target) = Self::target_from_binding(binding) else {
            return Ok(None);
        };
        let invalid = super::unprovisioned(
            "hosted process identity import differs from its exact declaration/ABI",
        );
        let word = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let scalar = ScalarType::Integer(word);
        let signature = TerminalImportSignature::from(declaration);
        let result = if signature.result.is_unit() {
            None
        } else if signature.result == BoundaryMachineResult::Scalar(scalar.into()) {
            Some(ValueShape::integer(4, 4))
        } else {
            return Err(invalid());
        };
        if !signature.scalar_parameters.is_empty()
            || !signature.structural_parameters.is_empty()
            || !declaration.parameter_order.is_empty()
        {
            return Err(invalid());
        }
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: Vec::new(),
                result,
            },
        )?;
        if !super::host_supplies_target(target) {
            return Err(TerminalRuntimeError::missing(
                "runtime-hosted-process-identity",
                format!(
                    "hosted process identity import for {} requires a matching host",
                    target.target_name(),
                ),
            ));
        }
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            word,
        }))
    }

    fn result(&self, pid: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if self.signature.result.is_unit() {
            return Ok(TerminalEffectResult::Unit);
        }
        let value = IntegerValue::Signed(i128::from(pid));
        if !self.word.admits(value) {
            return Err(TerminalEffectRejection::new(
                "hosted process identity result exceeds its signed 32-bit carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.word,
            value,
        }))
    }
}

import_signature_via_clone!(HostedProcessIdentityImport);

impl TerminalEffectHandler for HostedProcessIdentityImport {
    handle_effect_requires_dispatch!(
        "hosted process identity import requires authenticated scalar dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::refusal(
            "hosted process ID arguments do not match the expected import signature",
        );
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.arguments.is_empty()
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
            || !byte_buffers.is_empty()
            || !storage_buffers.is_empty()
        {
            return Err(invalid());
        }
        let pid = i32::try_from(std::process::id()).map_err(|_| {
            TerminalEffectRejection::new(
                "hosted process identity result exceeds its signed 32-bit carrier",
            )
        })?;
        self.result(pid)
    }
}

const MODELED_WINDOWS_CMDLINE: &str = "omega-program.exe";

fn format_windows_cmdline(guest_arguments: &[String]) -> String {
    let extra_bytes: usize = guest_arguments.iter().map(|arg| arg.len() + 3).sum();
    let mut line = String::with_capacity(MODELED_WINDOWS_CMDLINE.len() + extra_bytes);
    line.push_str(MODELED_WINDOWS_CMDLINE);
    for arg in guest_arguments {
        line.push(' ');
        let needs_quotes =
            arg.is_empty() || arg.bytes().any(|b| b == b' ' || b == b'\t' || b == b'"');
        if !needs_quotes {
            line.push_str(arg);
            continue;
        }
        line.push('"');
        let mut backslashes = 0usize;
        for ch in arg.chars() {
            if ch == '\\' {
                backslashes += 1;
            } else if ch == '"' {
                for _ in 0..(backslashes * 2 + 1) {
                    line.push('\\');
                }
                line.push('"');
                backslashes = 0;
            } else {
                for _ in 0..backslashes {
                    line.push('\\');
                }
                backslashes = 0;
                line.push(ch);
            }
        }
        for _ in 0..(backslashes * 2) {
            line.push('\\');
        }
        line.push('"');
    }
    line
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CommandLineEncoding {
    Narrow,
    Wide,
}

impl CommandLineEncoding {
    fn unit_bytes(self) -> usize {
        match self {
            Self::Narrow => 1,
            Self::Wide => 2,
        }
    }

    // Disjoint synthetic pointer bases so `lstrcpynA` and `lstrcpynW` cannot
    // read across narrow and wide command-line buffers.
    fn base(self) -> u128 {
        match self {
            Self::Narrow => 1,
            Self::Wide => 1 << 32,
        }
    }

    fn encode(self, line: String) -> Result<Vec<u8>, TerminalRuntimeError> {
        // CreateProcessW limits the complete command line, terminator included.
        // Refuse an unrepresentable modeled launch before a reader could
        // mistake a truncated argument for the original one.
        match self {
            Self::Narrow => {
                if line.encode_utf16().count() >= 32_767 {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "guest arguments exceed the Windows command-line limit",
                    ));
                }
                Ok(line.into_bytes())
            }
            Self::Wide => {
                let mut wide = Vec::with_capacity(line.len().min(32_766) * 2);
                let mut units = 0usize;
                for unit in line.encode_utf16() {
                    units += 1;
                    if units >= 32_767 {
                        return Err(TerminalRuntimeError::InvalidProvision(
                            "guest arguments exceed the Windows command-line limit",
                        ));
                    }
                    wide.extend_from_slice(&unit.to_le_bytes());
                }
                Ok(wide)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WindowsCommandLineOperation {
    Get(CommandLineEncoding),
    Copy(CommandLineEncoding),
}

impl WindowsCommandLineOperation {
    fn from_binding(
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(locator) = binding.foreign_import_locator() else {
            return Ok(None);
        };
        let target = locator.target();
        if !matches!(
            target,
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
        ) {
            return Ok(None);
        }
        let ForeignLocatorCandidate::PeByName { library, export } = locator.locator() else {
            return Ok(None);
        };
        if library.as_slice() != b"kernel32.dll" {
            return Ok(None);
        }
        Ok(match export.as_slice() {
            b"GetCommandLineA" => Some(Self::Get(CommandLineEncoding::Narrow)),
            b"GetCommandLineW" => Some(Self::Get(CommandLineEncoding::Wide)),
            b"lstrcpynA" => Some(Self::Copy(CommandLineEncoding::Narrow)),
            b"lstrcpynW" => Some(Self::Copy(CommandLineEncoding::Wide)),
            _ => None,
        })
    }
}

pub(super) struct WindowsCommandLineImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: WindowsCommandLineOperation,
    u64_type: IntegerType,
    i32_type: IntegerType,
    layout: Option<NativeBorrowedStorageLayout>,
    command_line: Vec<u8>, // Encoded narrow or UTF-16LE line (no trailing NUL); empty for GetCommandLine*.
}

impl WindowsCommandLineImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
        guest_arguments: &[String],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = WindowsCommandLineOperation::from_binding(binding)? else {
            return Ok(None);
        };
        let invalid = super::unprovisioned(
            "Windows command-line import differs from its exact declaration/ABI",
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let u64_scalar = ScalarType::Integer(u64_type);
        let i32_scalar = ScalarType::Integer(i32_type);
        let signature = TerminalImportSignature::from(declaration);
        if signature.result != BoundaryMachineResult::Scalar(u64_scalar.into()) {
            return Err(invalid());
        }
        let (native_parameters, layout) = match operation {
            WindowsCommandLineOperation::Get(_) => {
                if !signature.scalar_parameters.is_empty()
                    || !signature.structural_parameters.is_empty()
                    || !declaration.parameter_order.is_empty()
                {
                    return Err(invalid());
                }
                (Vec::new(), None)
            }
            WindowsCommandLineOperation::Copy(_) => {
                let [formal] = signature.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if signature.scalar_parameters != [u64_scalar, i32_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                        ]
                    || formal.access != StructuralAccess::MutableBorrow
                    || formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !formal.qualifications.is_empty()
                    || !formal.projected_qualifications.is_empty()
                    || program.structural_type(formal.structural_type).is_none()
                {
                    return Err(invalid());
                }
                let layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == formal.structural_type)
                    .ok_or_else(invalid)?
                    .clone();
                (
                    vec![
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(4, 4),
                    ],
                    Some(layout),
                )
            }
        };
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: native_parameters,
                result: Some(ValueShape::integer(8, 8)),
            },
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            u64_type,
            i32_type,
            layout,
            command_line: match operation {
                WindowsCommandLineOperation::Get(_) => Vec::new(),
                WindowsCommandLineOperation::Copy(encoding) => {
                    encoding.encode(format_windows_cmdline(guest_arguments))?
                }
            },
        }))
    }

    fn u64_result(&self, value: u128) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let integer = IntegerValue::Unsigned(value);
        if !self.u64_type.admits(integer) {
            return Err(TerminalEffectRejection::new(
                "Windows command-line result exceeds u64",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.u64_type,
            value: integer,
        }))
    }
}

import_signature_via_clone!(WindowsCommandLineImport, contained: |_adapter| true);

impl TerminalEffectHandler for WindowsCommandLineImport {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    WindowsCommandLineOperation::Get(_) => &[],
                    WindowsCommandLineOperation::Copy(_) => &[0],
                }
            },
        }
    }

    handle_effect_requires_dispatch!(
        "Windows command-line import requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::refusal("Windows command-line arguments do not match the expected signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !byte_buffers.is_empty()
        {
            return Err(invalid());
        }
        match self.operation {
            WindowsCommandLineOperation::Get(encoding) => {
                if !call.arguments.is_empty()
                    || !call.structural_arguments.is_empty()
                    || !call.byte_sequence_arguments.is_empty()
                    || !storage_buffers.is_empty()
                {
                    return Err(invalid());
                }
                self.u64_result(encoding.base())
            }
            WindowsCommandLineOperation::Copy(encoding) => {
                if call.structural_arguments.len() != 1
                    || call.structural_arguments[0].structural_type
                        != self.signature.structural_parameters[0].structural_type
                    || !matches!(call.byte_sequence_arguments, [None])
                    || storage_buffers.len() != 1
                {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: src_type,
                        value: IntegerValue::Unsigned(source),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: len_type,
                        value: IntegerValue::Signed(max_len),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *src_type != self.u64_type
                    || *len_type != self.i32_type
                    || !self.u64_type.admits(IntegerValue::Unsigned(*source))
                    || !self.i32_type.admits(IntegerValue::Signed(*max_len))
                    || *max_len <= 0
                {
                    return Err(invalid());
                }
                let max_len = usize::try_from(*max_len).map_err(|_| invalid())?;
                let unit = encoding.unit_bytes();
                let Some(offset) = source
                    .checked_sub(encoding.base())
                    .and_then(|offset| usize::try_from(offset).ok())
                else {
                    return self.u64_result(0);
                };
                let Some(tail) = self.command_line.get(offset..) else {
                    return self.u64_result(0);
                };
                if !offset.is_multiple_of(unit) {
                    return self.u64_result(0);
                }
                let layout = self.layout.as_ref().ok_or_else(invalid)?;
                let copy_len = (tail.len() / unit).min(max_len - 1) * unit;
                let write_len = copy_len + unit;
                let mut captured = CapturedStorage::capture(
                    0,
                    storage_buffers,
                    StructuralAccess::MutableBorrow,
                    Some(layout),
                    write_len,
                    StorageTransfer::ReplacePrefix,
                )?;
                captured.bytes[..copy_len].copy_from_slice(&tail[..copy_len]);
                captured.bytes[copy_len..write_len].fill(0);
                captured.stage(storage_buffers, write_len)?;
                self.u64_result(*source)
            }
        }
    }
}

const MODELED_MACOS_PID: i32 = 1000;
const MODELED_POSIX_ARGV0: &str = "omega-program";

fn extract_nul_terminated_bytes(bytes: &[u8]) -> Option<&[u8]> {
    let nul_pos = bytes.iter().position(|&b| b == 0)?;
    Some(&bytes[..nul_pos])
}

fn clamped_sysctl_old_capacity(oldlen_bytes: [u8; 8], buffer_byte_size: u32) -> usize {
    let requested = usize::try_from(u64::from_le_bytes(oldlen_bytes)).unwrap_or(usize::MAX);
    let buffer_limit = usize::try_from(buffer_byte_size).unwrap_or(usize::MAX);
    requested.min(buffer_limit)
}

fn format_linux_proc_cmdline(guest_arguments: &[String]) -> Vec<u8> {
    let capacity = MODELED_POSIX_ARGV0.len()
        + 1
        + guest_arguments
            .iter()
            .map(|arg| arg.len() + 1)
            .sum::<usize>();
    let mut bytes = Vec::with_capacity(capacity);
    bytes.extend_from_slice(MODELED_POSIX_ARGV0.as_bytes());
    bytes.push(0);
    for arg in guest_arguments {
        bytes.extend_from_slice(arg.as_bytes());
        bytes.push(0);
    }
    bytes
}

fn format_macos_procargs2(guest_arguments: &[String]) -> Vec<u8> {
    let argc = u32::try_from(1 + guest_arguments.len()).unwrap_or(u32::MAX);
    let capacity = 4
        + (MODELED_POSIX_ARGV0.len() + 1) * 2
        + guest_arguments
            .iter()
            .map(|arg| arg.len() + 1)
            .sum::<usize>();
    let mut bytes = Vec::with_capacity(capacity);
    bytes.extend_from_slice(&argc.to_le_bytes());
    bytes.extend_from_slice(MODELED_POSIX_ARGV0.as_bytes());
    bytes.push(0);
    bytes.extend_from_slice(MODELED_POSIX_ARGV0.as_bytes());
    bytes.push(0);
    for arg in guest_arguments {
        bytes.extend_from_slice(arg.as_bytes());
        bytes.push(0);
    }
    bytes
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinuxCommandLineOperation {
    OpenAt,
    Read,
    Close,
}

impl LinuxCommandLineOperation {
    fn from_binding(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Option<Self> {
        let call = binding.system_call()?;
        let (role, operation) = match (call.target, call.number) {
            (TargetProfile::LinuxX64, 257) => (SystemBoundary::LinuxX64Openat, Self::OpenAt),
            (TargetProfile::LinuxX64, 0) => (SystemBoundary::LinuxX64Read, Self::Read),
            (TargetProfile::LinuxX64, 3) => (SystemBoundary::LinuxX64Close, Self::Close),
            (TargetProfile::LinuxArm64, 56) => (SystemBoundary::LinuxArm64Openat, Self::OpenAt),
            (TargetProfile::LinuxArm64, 63) => (SystemBoundary::LinuxArm64Read, Self::Read),
            (TargetProfile::LinuxArm64, 57) => (SystemBoundary::LinuxArm64Close, Self::Close),
            _ => return None,
        };
        program
            .module()
            .has_system_boundary(declaration, role)
            .then_some(operation)
    }
}

pub(super) struct LinuxCommandLineImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: LinuxCommandLineOperation,
    i32_type: IntegerType,
    i64_type: IntegerType,
    path_layout: Option<NativeBorrowedStorageLayout>,
    payload: Vec<u8>,
    files: Arc<LinuxArgumentFiles>, // Shared per-invocation /proc/self/cmdline cursor table across openat/read/close.
}

impl LinuxCommandLineImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
        guest_arguments: Option<&[String]>,
        files: Arc<LinuxArgumentFiles>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) =
            LinuxCommandLineOperation::from_binding(program, declaration, binding)
        else {
            return Ok(None);
        };
        let guest_arguments = guest_arguments.ok_or(TerminalRuntimeError::InvalidProvision(
            "guest argument supply was not installed",
        ))?;
        super::host_services::admit_services(
            program.module(),
            declaration,
            (operation != LinuxCommandLineOperation::Close)
                .then_some(language_core::core_vocabulary::CoreVocabulary::ProcessArgumentsService),
        )?;
        let invalid = super::unprovisioned(
            "Linux command-line import differs from its exact declaration/ABI",
        );
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
        let i32_scalar = ScalarType::Integer(i32_type);
        let i64_scalar = ScalarType::Integer(i64_type);
        let signature = TerminalImportSignature::from(declaration);
        let (native_parameters, result, path_layout) = match operation {
            LinuxCommandLineOperation::OpenAt => {
                let [formal] = signature.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if signature.scalar_parameters != [i32_scalar, i32_scalar, i32_scalar]
                    || signature.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                        ]
                    || formal.access != StructuralAccess::SharedBorrow
                    || formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !formal.qualifications.is_empty()
                    || !formal.projected_qualifications.is_empty()
                {
                    return Err(invalid());
                }
                let layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == formal.structural_type)
                    .ok_or_else(invalid)?
                    .clone();
                (
                    vec![
                        ValueShape::integer(4, 4),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(4, 4),
                        ValueShape::integer(4, 4),
                    ],
                    Some(ValueShape::integer(4, 4)),
                    Some(layout),
                )
            }
            LinuxCommandLineOperation::Read => {
                let [formal] = signature.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                let is_mutable_bytes = matches!(
                    program
                        .structural_type(formal.structural_type)
                        .map(|row| &row.shape),
                    Some(StructuralTypeShape::ByteSequence(
                        ByteSequenceCarrier::BorrowedView { access }
                    )) if access.is_none_or(|access| access == StructuralAccess::MutableBorrow)
                );
                if !is_mutable_bytes
                    || signature.scalar_parameters != [i32_scalar]
                    || signature.result != BoundaryMachineResult::Scalar(i64_scalar.into())
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                        ]
                    || formal.access != StructuralAccess::MutableBorrow
                    || formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !formal.qualifications.is_empty()
                    || !formal.projected_qualifications.is_empty()
                {
                    return Err(invalid());
                }
                (
                    vec![ValueShape::integer(4, 4), ValueShape::integer(16, 8)],
                    Some(ValueShape::integer(8, 8)),
                    None,
                )
            }
            LinuxCommandLineOperation::Close => {
                if signature.scalar_parameters != [i32_scalar]
                    || !signature.structural_parameters.is_empty()
                    || signature.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.parameter_order != [BoundaryParameterKind::Scalar]
                {
                    return Err(invalid());
                }
                (
                    vec![ValueShape::integer(4, 4)],
                    Some(ValueShape::integer(4, 4)),
                    None,
                )
            }
        };
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: native_parameters,
                result,
            },
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            i32_type,
            i64_type,
            path_layout,
            payload: format_linux_proc_cmdline(guest_arguments),
            files,
        }))
    }

    fn i32_result(&self, value: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.i32_type,
            value: IntegerValue::Signed(i128::from(value)),
        }))
    }

    fn i64_result(&self, value: i64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.i64_type,
            value: IntegerValue::Signed(i128::from(value)),
        }))
    }
}

import_signature_via_clone!(LinuxCommandLineImport, contained: |_adapter| true);

impl TerminalEffectHandler for LinuxCommandLineImport {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    LinuxCommandLineOperation::OpenAt => &[0],
                    LinuxCommandLineOperation::Read | LinuxCommandLineOperation::Close => &[],
                }
            },
        }
    }

    handle_effect_requires_dispatch!(
        "Linux command-line import requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::refusal("Linux command-line arguments do not match the expected signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary || *call.result != self.signature.result {
            return Err(invalid());
        }
        match self.operation {
            LinuxCommandLineOperation::OpenAt => {
                if !byte_buffers.is_empty()
                    || call.structural_arguments.len() != 1
                    || call.structural_arguments[0].structural_type
                        != self.signature.structural_parameters[0].structural_type
                    || !matches!(call.byte_sequence_arguments, [None])
                    || storage_buffers.len() != 1
                {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: dirfd_type,
                        value: IntegerValue::Signed(dirfd),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: flags_type,
                        value: IntegerValue::Signed(flags),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: mode_type,
                        value: IntegerValue::Signed(mode),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *dirfd_type != self.i32_type
                    || *flags_type != self.i32_type
                    || *mode_type != self.i32_type
                    || !self.i32_type.admits(IntegerValue::Signed(*dirfd))
                    || !self.i32_type.admits(IntegerValue::Signed(*flags))
                    || !self.i32_type.admits(IntegerValue::Signed(*mode))
                {
                    return Err(invalid());
                }
                let layout = self.path_layout.as_ref().ok_or_else(invalid)?;
                let byte_size = usize::try_from(layout.byte_size).map_err(|_| invalid())?;
                let captured = CapturedStorage::capture(
                    0,
                    storage_buffers,
                    StructuralAccess::SharedBorrow,
                    Some(layout),
                    byte_size,
                    StorageTransfer::Observe,
                )?;
                // AT_FDCWD (-100), O_RDONLY (0), mode 0 for NUL-terminated
                // `/proc/self/cmdline`; else -ENOENT (-2).
                let Some(path) = extract_nul_terminated_bytes(&captured.bytes) else {
                    return self.i32_result(-2);
                };
                if *dirfd == -100 && *flags == 0 && *mode == 0 && path == b"/proc/self/cmdline" {
                    self.i32_result(self.files.open()?)
                } else {
                    self.i32_result(-2)
                }
            }
            LinuxCommandLineOperation::Read => {
                if call.structural_arguments.len() != 1
                    || call.structural_arguments[0].structural_type
                        != self.signature.structural_parameters[0].structural_type
                    || !storage_buffers.is_empty()
                {
                    return Err(invalid());
                }
                let [Some(bytes)] = call.byte_sequence_arguments else {
                    return Err(invalid());
                };
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: fd_type,
                        value: IntegerValue::Signed(fd),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *fd_type != self.i32_type || !self.i32_type.admits(IntegerValue::Signed(*fd)) {
                    return Err(invalid());
                }
                let [buffer] = byte_buffers else {
                    return Err(invalid());
                };
                if buffer.argument_index() != 0
                    || buffer.bytes() != bytes.as_slice()
                    || u128::from(buffer.capacity()) != bytes.len() as u128
                {
                    return Err(invalid());
                }
                let destination = buffer.bytes_mut();
                let Some(range) =
                    self.files
                        .reserve_read(*fd, self.payload.len(), destination.len())?
                else {
                    return self.i64_result(-9); // -EBADF for closed or unknown descriptor.
                };
                let copy_len = range.len();
                let written = i64::try_from(copy_len).map_err(|_| invalid())?;
                destination[..copy_len].copy_from_slice(&self.payload[range]);
                self.i64_result(written)
            }
            LinuxCommandLineOperation::Close => {
                if !call.structural_arguments.is_empty()
                    || !call.byte_sequence_arguments.is_empty()
                    || !byte_buffers.is_empty()
                    || !storage_buffers.is_empty()
                {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: fd_type,
                        value: IntegerValue::Signed(fd),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *fd_type != self.i32_type || !self.i32_type.admits(IntegerValue::Signed(*fd)) {
                    return Err(invalid());
                }
                self.i32_result(self.files.close(*fd)?)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MacosCommandLineOperation {
    GetPid,
    Sysctl,
}

impl MacosCommandLineOperation {
    fn from_binding(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Option<Self> {
        let locator = binding.foreign_import_locator()?;
        let target = locator.target();
        if !matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64) {
            return None;
        }
        let ForeignLocatorCandidate::MachODylibSymbol {
            install_name,
            symbol,
        } = locator.locator()
        else {
            return None;
        };
        if install_name.as_slice() != b"/usr/lib/libSystem.B.dylib" {
            return None;
        }
        let (role, operation) = match symbol.as_slice() {
            b"_getpid" => (SystemBoundary::MacosGetpid, Self::GetPid),
            b"_sysctl" => (SystemBoundary::MacosSysctl, Self::Sysctl),
            _ => return None,
        };
        program
            .module()
            .has_system_boundary(declaration, role)
            .then_some(operation)
    }
}

pub(super) struct MacosCommandLineImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: MacosCommandLineOperation,
    i32_type: IntegerType,
    u32_type: IntegerType,
    u64_type: IntegerType,
    name_layout: Option<NativeBorrowedStorageLayout>,
    oldp_layout: Option<NativeBorrowedStorageLayout>,
    payload: Vec<u8>, // Modeled KERN_PROCARGS2 buffer: u32 argc, exec_path, argv[0], and guest args.
}

impl MacosCommandLineImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
        guest_arguments: Option<&[String]>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) =
            MacosCommandLineOperation::from_binding(program, declaration, binding)
        else {
            return Ok(None);
        };
        let guest_arguments = guest_arguments.ok_or(TerminalRuntimeError::InvalidProvision(
            "guest argument supply was not installed",
        ))?;
        super::host_services::admit_services(
            program.module(),
            declaration,
            (operation != MacosCommandLineOperation::GetPid)
                .then_some(language_core::core_vocabulary::CoreVocabulary::ProcessArgumentsService),
        )?;
        let invalid = super::unprovisioned(
            "macOS command-line import differs from its exact declaration/ABI",
        );
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).map_err(|_| invalid())?;
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
        let i32_scalar = ScalarType::Integer(i32_type);
        let u32_scalar = ScalarType::Integer(u32_type);
        let u64_scalar = ScalarType::Integer(u64_type);
        let signature = TerminalImportSignature::from(declaration);
        if signature.result != BoundaryMachineResult::Scalar(i32_scalar.into()) {
            return Err(invalid());
        }
        let (native_parameters, name_layout, oldp_layout) = match operation {
            MacosCommandLineOperation::GetPid => {
                if !signature.scalar_parameters.is_empty()
                    || !signature.structural_parameters.is_empty()
                    || !declaration.parameter_order.is_empty()
                {
                    return Err(invalid());
                }
                (Vec::new(), None, None)
            }
            MacosCommandLineOperation::Sysctl => {
                let [name_formal, oldp_formal, oldlenp_formal] =
                    signature.structural_parameters.as_slice()
                else {
                    return Err(invalid());
                };
                if signature.scalar_parameters != [u32_scalar, u64_scalar, u64_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                        ]
                    || name_formal.access != StructuralAccess::SharedBorrow
                    || name_formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !name_formal.qualifications.is_empty()
                    || !name_formal.projected_qualifications.is_empty()
                    || oldp_formal.access != StructuralAccess::MutableBorrow
                    || oldp_formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !oldp_formal.qualifications.is_empty()
                    || !oldp_formal.projected_qualifications.is_empty()
                    || oldlenp_formal.access != StructuralAccess::MutableBorrow
                    || oldlenp_formal.multiplicity != StructuralMultiplicity::Unrestricted
                    || !oldlenp_formal.qualifications.is_empty()
                    || !oldlenp_formal.projected_qualifications.is_empty()
                {
                    return Err(invalid());
                }
                let name_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == name_formal.structural_type)
                    .ok_or_else(invalid)?
                    .clone();
                let oldp_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == oldp_formal.structural_type)
                    .ok_or_else(invalid)?
                    .clone();
                (
                    vec![
                        ValueShape::integer(8, 8),
                        ValueShape::integer(4, 4),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                    ],
                    Some(name_layout),
                    Some(oldp_layout),
                )
            }
        };
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: native_parameters,
                result: Some(ValueShape::integer(4, 4)),
            },
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            i32_type,
            u32_type,
            u64_type,
            name_layout,
            oldp_layout,
            payload: format_macos_procargs2(guest_arguments),
        }))
    }

    fn i32_result(&self, value: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.i32_type,
            value: IntegerValue::Signed(i128::from(value)),
        }))
    }
}

import_signature_via_clone!(MacosCommandLineImport, contained: |_adapter| true);

impl TerminalEffectHandler for MacosCommandLineImport {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    MacosCommandLineOperation::GetPid => &[],
                    // `name` (`@[i32; 3]`, arg 0) and `oldp` (`@mutable [u8; 4096]`, arg 1)
                    // are aggregate structural buffers; `oldlenp` (`@mutable u64`, arg 2)
                    // is a scalar borrow delivered automatically by the interpreter.
                    MacosCommandLineOperation::Sysctl => &[0, 1],
                }
            },
        }
    }

    handle_effect_requires_dispatch!(
        "macOS command-line import requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::refusal("macOS command-line arguments do not match the expected signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !byte_buffers.is_empty()
        {
            return Err(invalid());
        }
        match self.operation {
            MacosCommandLineOperation::GetPid => {
                if !call.arguments.is_empty()
                    || !call.structural_arguments.is_empty()
                    || !call.byte_sequence_arguments.is_empty()
                    || !storage_buffers.is_empty()
                {
                    return Err(invalid());
                }
                self.i32_result(MODELED_MACOS_PID)
            }
            MacosCommandLineOperation::Sysctl => {
                if call.structural_arguments.len() != 3
                    || call
                        .structural_arguments
                        .iter()
                        .zip(&self.signature.structural_parameters)
                        .any(|(actual, formal)| actual.structural_type != formal.structural_type)
                    || !matches!(call.byte_sequence_arguments, [None, None, None])
                    || storage_buffers.len() != 3
                {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: namelen_type,
                        value: IntegerValue::Unsigned(namelen),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: newp_type,
                        value: IntegerValue::Unsigned(newp),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: newlen_type,
                        value: IntegerValue::Unsigned(newlen),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *namelen_type != self.u32_type
                    || *newp_type != self.u64_type
                    || *newlen_type != self.u64_type
                    || !self.u32_type.admits(IntegerValue::Unsigned(*namelen))
                    || !self.u64_type.admits(IntegerValue::Unsigned(*newp))
                    || !self.u64_type.admits(IntegerValue::Unsigned(*newlen))
                {
                    return Err(invalid());
                }
                if *namelen != 3 || *newp != 0 || *newlen != 0 {
                    return self.i32_result(-1);
                }
                let slot_for = |argument: usize| -> Result<usize, TerminalEffectRejection> {
                    storage_buffers
                        .iter()
                        .position(|buffer| match buffer {
                            TerminalBoundaryStorageBuffer::Scalar(b) => {
                                b.argument_index() == argument
                            }
                            TerminalBoundaryStorageBuffer::Structural(b) => {
                                b.argument_index() == argument
                            }
                            TerminalBoundaryStorageBuffer::ByteView(b) => {
                                b.argument_index() == argument
                            }
                        })
                        .ok_or_else(invalid)
                };
                let name_slot = slot_for(0)?;
                let oldp_slot = slot_for(1)?;
                let oldlenp_slot = slot_for(2)?;
                let name_layout = self.name_layout.as_ref().ok_or_else(invalid)?;
                let oldp_layout = self.oldp_layout.as_ref().ok_or_else(invalid)?;
                let mib = CapturedStorage::capture(
                    0,
                    &storage_buffers[name_slot..=name_slot],
                    StructuralAccess::SharedBorrow,
                    Some(name_layout),
                    12,
                    StorageTransfer::Observe,
                )?;
                let m0 = i32::from_le_bytes(mib.bytes[0..4].try_into().unwrap());
                let m1 = i32::from_le_bytes(mib.bytes[4..8].try_into().unwrap());
                let m2 = i32::from_le_bytes(mib.bytes[8..12].try_into().unwrap());
                // Match (CTL_KERN = 1, KERN_PROCARGS2 = 49, modeled pid).
                if (m0, m1, m2) != (1, 49, MODELED_MACOS_PID) {
                    return self.i32_result(-1);
                }
                let mut oldlenp = CapturedStorage::capture(
                    2,
                    &storage_buffers[oldlenp_slot..=oldlenp_slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    8,
                    StorageTransfer::Observe,
                )?;
                let cap = clamped_sysctl_old_capacity(
                    oldlenp.bytes[0..8].try_into().unwrap(),
                    oldp_layout.byte_size,
                );
                let write_len = self.payload.len().min(cap);
                let mut oldp = CapturedStorage::capture(
                    1,
                    &storage_buffers[oldp_slot..=oldp_slot],
                    StructuralAccess::MutableBorrow,
                    Some(oldp_layout),
                    write_len,
                    StorageTransfer::ReplacePrefix,
                )?;
                oldp.bytes[..write_len].copy_from_slice(&self.payload[..write_len]);
                oldp.stage(&mut storage_buffers[oldp_slot..=oldp_slot], write_len)?;
                oldlenp.bytes[0..8].copy_from_slice(&(write_len as u64).to_le_bytes());
                oldlenp.stage(&mut storage_buffers[oldlenp_slot..=oldlenp_slot], 8)?;
                self.i32_result(0)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{CallingPolicy, evaluate_ordinary_boundary_entry_plan};
    use semantic_vocabulary::BoundaryRequirementKind;
    use target_vocabulary::{
        NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedSystemCallBinding,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, NominalDeclarationIdentity, TerminalModule,
    };

    #[test]
    fn wide_command_line_limit_counts_utf16_units_and_the_terminator() {
        let fits = "😀".repeat(16_383);
        let encoded = CommandLineEncoding::Wide.encode(fits.clone()).unwrap();
        assert_eq!(encoded.len(), 32_766 * 2);
        assert!(CommandLineEncoding::Wide.encode(fits + "x").is_err());
    }

    fn i32_type() -> IntegerType {
        IntegerType::new(IntegerSign::Signed, 32).unwrap()
    }

    fn declaration(
        scalar_parameters: Vec<ScalarType>,
        result: BoundaryMachineResult,
    ) -> BoundaryMachineDeclaration {
        let parameter_order = vec![BoundaryParameterKind::Scalar; scalar_parameters.len()];
        let identity = TerminalModule::declarations()
            .identities
            .into_builder()
            .intern("ProcessProbe::syscall");
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order,
            scalar_parameters,
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    fn attach_provider(boundary: &mut BoundaryMachineDeclaration) {
        use terminal_psi::{
            CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        };

        boundary.declaration = Some(CheckedBoundaryCallable {
            service_declaration: [1; 32],
            source: CheckedMachineDeclaration {
                crypto_round: None,
                machine: boundary.owner.clone(),
                state: boundary.owner.clone(),
                semantic_declaration: boundary.identity,
                parameter_types: Vec::new(),
                callable: boundary.identity,
                result_type: boundary.identity,
                contract: [2; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            },
            execution: CheckedBoundaryExecution::Provider,
            method_arguments: Vec::new(),
        });
    }

    #[test]
    fn user_traits_containing_system_names_cannot_claim_the_installed_entries() {
        for (name, role) in [
            (
                "LinuxX64CommandLineIo::close",
                SystemBoundary::LinuxX64Close,
            ),
            (
                "LinuxArm64CommandLineIo::close",
                SystemBoundary::LinuxArm64Close,
            ),
            (
                "MacosArm64CommandLineIo::getpid",
                SystemBoundary::MacosGetpid,
            ),
            ("LinuxCpuTopologyIo::close", SystemBoundary::TopologyClose),
        ] {
            let mut module = TerminalModule::declarations();
            let mut identities = module.identities.into_builder();
            let mut boundary = declaration(Vec::new(), BoundaryMachineResult::Unit);
            boundary.identity = identities.intern(&format!("app::User{name}"));
            boundary.owner = NominalDeclarationIdentity::new(
                identities.intern(&format!("app::User{name}::entry")),
            );
            attach_provider(&mut boundary);
            let owner = semantic_vocabulary::ServiceId::new(1).unwrap();
            boundary.owning_service = Some(owner);
            module
                .interfaces
                .services
                .push(terminal_psi::ServiceDeclaration {
                    id: owner,
                    identity: identities.intern("app::User"),
                    parents: Vec::new(),
                });
            let trusted = NominalDeclarationIdentity::new(identities.intern(&role.entry()));
            module.identities = identities.build();
            assert!(!module.has_system_boundary(&boundary, role));
            boundary.declaration.as_mut().unwrap().source.state = trusted;
            assert!(module.has_system_boundary(&boundary, role));
            assert!(!module.has_system_boundary(&boundary, SystemBoundary::LinuxX64Read));
            assert!(super::super::host_services::admit_services(&module, &boundary, None).is_ok());
            boundary
                .published_service_ceiling
                .push(semantic_vocabulary::ServiceId::new(2).unwrap());
            assert!(super::super::host_services::admit_services(&module, &boundary, None).is_err());
        }
    }

    #[test]
    fn only_checked_non_suspending_providers_without_guest_entries_are_synchronous() {
        use super::super::synchronous_foreign_call;
        use terminal_psi::CheckedBoundaryExecution;
        let mut boundary = declaration(Vec::new(), BoundaryMachineResult::Unit);
        assert!(!synchronous_foreign_call(&boundary));
        attach_provider(&mut boundary);
        assert!(synchronous_foreign_call(&boundary));
        boundary
            .declaration
            .as_mut()
            .unwrap()
            .source
            .published_may_block = true;
        assert!(synchronous_foreign_call(&boundary));
        boundary
            .declaration
            .as_mut()
            .unwrap()
            .source
            .published_may_suspend = true;
        assert!(!synchronous_foreign_call(&boundary));
        boundary
            .declaration
            .as_mut()
            .unwrap()
            .source
            .published_may_suspend = false;
        boundary
            .published_synchronous_entries
            .push(semantic_vocabulary::ServiceId::new(1).unwrap());
        assert!(!synchronous_foreign_call(&boundary));
        boundary.published_synchronous_entries.clear();
        boundary.declaration.as_mut().unwrap().execution =
            CheckedBoundaryExecution::NumericPrimitive;
        assert!(!synchronous_foreign_call(&boundary));
    }

    #[test]
    fn platform_admission_requires_consent_and_checks_the_full_ceiling() {
        use super::super::host_services::{PlatformService, admit_platform_services};
        use crate::execution::TerminalNativeServiceDelegation::{MatchingHost, Unprovided};
        let module = TerminalModule::declarations();
        let mut boundary = declaration(Vec::new(), BoundaryMachineResult::Unit);
        let service = semantic_vocabulary::ServiceId::new(1).unwrap();
        for platform in [PlatformService::Gui, PlatformService::Network] {
            let admit = |boundary: &BoundaryMachineDeclaration, delegation| {
                admit_platform_services(&module, boundary, delegation, platform)
            };
            assert!(admit(&boundary, Unprovided).is_err());
            assert!(admit(&boundary, MatchingHost).is_ok());
            boundary.published_service_ceiling.push(service);
            assert!(admit(&boundary, MatchingHost).is_err());
            boundary.published_service_ceiling.clear();
            boundary.fixed_service_reach.push(service);
            assert!(admit(&boundary, MatchingHost).is_err());
            boundary.fixed_service_reach.clear();
            boundary.published_synchronous_entries.push(service);
            assert!(admit(&boundary, MatchingHost).is_err());
            boundary.published_synchronous_entries.clear();
        }
    }

    fn syscall_binding(
        target: TargetProfile,
        number: i64,
        policy: CallingPolicy,
        signature: &CallSignature,
    ) -> NormalizedForeignCallBinding {
        let boundary_entry_plan = evaluate_ordinary_boundary_entry_plan(policy, signature)
            .unwrap()
            .plan()
            .clone();
        NormalizedForeignCallBinding {
            mechanism: NormalizedForeignCallMechanism::SystemCall(NormalizedSystemCallBinding {
                target,
                number,
                requirement_identity: "ProcessProbe::syscall".into(),
                execution: NormalizedForeignExecution::NativeBinding([1; 32]),
            }),
            boundary_entry_plan,
        }
    }

    #[test]
    fn validates_syscall_plan_and_refuses_unavailable_target_host_before_execution() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let getpgid_decl = declaration(
            vec![i32_scalar],
            BoundaryMachineResult::Scalar(i32_scalar.into()),
        );

        for (target, policy, getpid_nr, getpgid_nr) in [
            (
                TargetProfile::LinuxX64,
                CallingPolicy::LinuxSyscallX86_64,
                39,
                121,
            ),
            (
                TargetProfile::LinuxArm64,
                CallingPolicy::LinuxSyscallAarch64,
                172,
                155,
            ),
        ] {
            let getpid_sig = CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            };
            let getpgid_sig = CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            };
            let getpid_binding = syscall_binding(target, getpid_nr, policy, &getpid_sig);
            let getpgid_binding = syscall_binding(target, getpgid_nr, policy, &getpgid_sig);

            let matches_host = Some(target) == TargetProfile::host_if_supported();
            for (decl, binding) in [
                (&getpid_decl, &getpid_binding),
                (&getpgid_decl, &getpgid_binding),
            ] {
                let admitted = LinuxProcessIdentityImport::admit(decl, binding);
                if matches_host {
                    assert!(admitted.unwrap().is_some());
                } else {
                    let error = admitted
                        .err()
                        .expect("non-matching host must refuse before execution");
                    assert!(error.unavailable_before_guest_effects(), "{error}");
                    assert!(
                        matches!(
                            error,
                            TerminalRuntimeError::MissingProvision {
                                capability: "runtime-linux-process-identity",
                                ..
                            }
                        ),
                        "{error}"
                    );
                }
            }
        }
    }

    #[test]
    fn rejects_invalid_syscall_plan_or_mismatched_declaration_on_every_host() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        // Wrong calling policy (ordinary C ABI instead of Linux syscall ABI) must fail plan validation.
        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let wrong_policy_binding = syscall_binding(
            TargetProfile::LinuxX64,
            39,
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(matches!(
            LinuxProcessIdentityImport::admit(&getpid_decl, &wrong_policy_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "foreign call binding has no valid entry mechanism"
            ))
        ));

        // Wrong parameter width on getpgid must fail declaration validation.
        let wrong_param_decl = declaration(
            vec![i64_scalar],
            BoundaryMachineResult::Scalar(i32_scalar.into()),
        );
        let getpgid_binding = syscall_binding(
            TargetProfile::LinuxX64,
            121,
            CallingPolicy::LinuxSyscallX86_64,
            &CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(matches!(
            LinuxProcessIdentityImport::admit(&wrong_param_decl, &getpgid_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "Linux process identity syscall differs from its exact declaration/ABI"
            ))
        ));

        // Unsupported syscall number returns Ok(None) so host_imports::bind refuses it as unavailable.
        let unknown_binding = syscall_binding(
            TargetProfile::LinuxX64,
            999_999,
            CallingPolicy::LinuxSyscallX86_64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(
            LinuxProcessIdentityImport::admit(&getpid_decl, &unknown_binding)
                .unwrap()
                .is_none()
        );
    }

    fn hosted_getpid_binding(
        target: TargetProfile,
        locator: ForeignLocatorCandidate,
        policy: CallingPolicy,
        signature: &CallSignature,
    ) -> NormalizedForeignCallBinding {
        let boundary_entry_plan = evaluate_ordinary_boundary_entry_plan(policy, signature)
            .unwrap()
            .plan()
            .clone();
        NormalizedForeignCallBinding {
            mechanism: NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator: target::normalize_foreign_locator(locator, target).unwrap(),
                receipt: [1; 32],
                requirement_identity: "HostProcessId::get".into(),
            },
            boundary_entry_plan,
        }
    }

    #[test]
    fn validates_hosted_getpid_plan_and_refuses_unavailable_target_host_before_execution() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let getpid_sig = CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(4, 4)),
        };

        for (target, policy, locator) in [
            (
                TargetProfile::WindowsX64,
                CallingPolicy::MicrosoftX64,
                ForeignLocatorCandidate::PeByName {
                    library: b"msvcrt.dll".to_vec(),
                    export: b"_getpid".to_vec(),
                },
            ),
            (
                TargetProfile::WindowsArm64,
                CallingPolicy::Aapcs64,
                ForeignLocatorCandidate::PeByName {
                    library: b"msvcrt.dll".to_vec(),
                    export: b"_getpid".to_vec(),
                },
            ),
            (
                TargetProfile::MacosArm64,
                CallingPolicy::DarwinAapcs64,
                ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                    symbol: b"_getpid".to_vec(),
                },
            ),
            (
                TargetProfile::MacosX64,
                CallingPolicy::SystemVAMD64,
                ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                    symbol: b"_getpid".to_vec(),
                },
            ),
        ] {
            let binding = hosted_getpid_binding(target, locator, policy, &getpid_sig);
            let admitted = HostedProcessIdentityImport::admit(&getpid_decl, &binding);
            if Some(target) == TargetProfile::host_if_supported() {
                let adapter = admitted
                    .unwrap()
                    .expect("matching host should admit _getpid");
                assert!(!adapter.serves_contained_execution());
            } else {
                let error = admitted
                    .err()
                    .expect("non-matching host must refuse before execution");
                assert!(error.unavailable_before_guest_effects(), "{error}");
                assert!(
                    matches!(
                        error,
                        TerminalRuntimeError::MissingProvision {
                            capability: "runtime-hosted-process-identity",
                            ..
                        }
                    ),
                    "{error}"
                );
            }
        }
    }

    #[test]
    fn rejects_invalid_hosted_getpid_declaration_or_abi_on_every_host() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let getpid_locator = ForeignLocatorCandidate::PeByName {
            library: b"msvcrt.dll".to_vec(),
            export: b"_getpid".to_vec(),
        };
        let getpid_sig = CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(4, 4)),
        };

        let wrong_result_decl =
            declaration(Vec::new(), BoundaryMachineResult::Scalar(i64_scalar.into()));
        let valid_binding = hosted_getpid_binding(
            TargetProfile::WindowsX64,
            getpid_locator.clone(),
            CallingPolicy::MicrosoftX64,
            &getpid_sig,
        );
        assert!(matches!(
            HostedProcessIdentityImport::admit(&wrong_result_decl, &valid_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "hosted process identity import differs from its exact declaration/ABI"
            ))
        ));

        let wrong_param_decl = declaration(
            vec![i32_scalar],
            BoundaryMachineResult::Scalar(i32_scalar.into()),
        );
        assert!(matches!(
            HostedProcessIdentityImport::admit(&wrong_param_decl, &valid_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "hosted process identity import differs from its exact declaration/ABI"
            ))
        ));

        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let wrong_policy_binding = hosted_getpid_binding(
            TargetProfile::WindowsX64,
            getpid_locator,
            CallingPolicy::LinuxSyscallX86_64,
            &getpid_sig,
        );
        assert!(matches!(
            HostedProcessIdentityImport::admit(&getpid_decl, &wrong_policy_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "foreign call binding has no valid entry mechanism"
            ))
        ));

        let unknown_binding = hosted_getpid_binding(
            TargetProfile::WindowsX64,
            ForeignLocatorCandidate::PeByName {
                library: b"msvcrt.dll".to_vec(),
                export: b"_getppid".to_vec(),
            },
            CallingPolicy::MicrosoftX64,
            &getpid_sig,
        );
        assert!(
            HostedProcessIdentityImport::admit(&getpid_decl, &unknown_binding)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn linux_cmdline_path_extraction_requires_nul_terminator() {
        assert_eq!(
            extract_nul_terminated_bytes(b"/proc/self/cmdline\0\0"),
            Some(b"/proc/self/cmdline".as_slice())
        );
        assert_eq!(
            extract_nul_terminated_bytes(b"/proc/self/cmdline\0ignored"),
            Some(b"/proc/self/cmdline".as_slice())
        );
        assert_eq!(extract_nul_terminated_bytes(b"/proc/self/cmdline"), None);
        assert_eq!(extract_nul_terminated_bytes(b""), None);
    }

    #[test]
    fn macos_sysctl_capacity_saturates_large_oldlen_to_buffer_size() {
        assert_eq!(clamped_sysctl_old_capacity(0u64.to_le_bytes(), 65536), 0);
        assert_eq!(
            clamped_sysctl_old_capacity(128u64.to_le_bytes(), 65536),
            128
        );
        assert_eq!(
            clamped_sysctl_old_capacity(u64::MAX.to_le_bytes(), 65536),
            65536
        );
        assert_eq!(
            clamped_sysctl_old_capacity(65536u64.to_le_bytes(), 4096),
            4096
        );
    }

    #[test]
    fn process_handlers_scope_storage_requirements_and_reject_unexpected_byte_arguments() {
        use semantic_vocabulary::{BlockId, MachineId, OperationId};
        use terminal_interpreter::TerminalEffectWait;
        use terminal_psi::{
            BoundaryCompletion, SemanticFingerprint, TerminalModule, TerminalPsiIdentity,
        };

        let i32_type = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let boundary = BoundaryMachineId::new(21).unwrap();
        let other_boundary = BoundaryMachineId::new(22).unwrap();
        let make_signature = |result: BoundaryMachineResult| TerminalImportSignature {
            completion: BoundaryCompletion::NormalReturn,
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            normal_qualifications: Vec::new(),
        };

        let win_copy = WindowsCommandLineImport {
            signature: make_signature(BoundaryMachineResult::Scalar(
                ScalarType::Integer(u64_type).into(),
            )),
            boundary,
            operation: WindowsCommandLineOperation::Copy(CommandLineEncoding::Narrow),
            u64_type,
            i32_type,
            layout: None,
            command_line: Vec::new(),
        };
        assert_eq!(win_copy.storage_requirements(boundary, &[]).arguments, &[0]);
        assert!(
            win_copy
                .storage_requirements(other_boundary, &[])
                .arguments
                .is_empty()
        );

        let linux_open = LinuxCommandLineImport {
            signature: make_signature(BoundaryMachineResult::Scalar(
                ScalarType::Integer(i32_type).into(),
            )),
            boundary,
            operation: LinuxCommandLineOperation::OpenAt,
            i32_type,
            i64_type,
            path_layout: None,
            payload: Vec::new(),
            files: Arc::new(LinuxArgumentFiles::default()),
        };
        assert_eq!(
            linux_open.storage_requirements(boundary, &[]).arguments,
            &[0]
        );
        assert!(
            linux_open
                .storage_requirements(other_boundary, &[])
                .arguments
                .is_empty()
        );

        let macos_sysctl = MacosCommandLineImport {
            signature: make_signature(BoundaryMachineResult::Scalar(
                ScalarType::Integer(i32_type).into(),
            )),
            boundary,
            operation: MacosCommandLineOperation::Sysctl,
            i32_type,
            u32_type,
            u64_type,
            name_layout: None,
            oldp_layout: None,
            payload: Vec::new(),
        };
        assert_eq!(
            macos_sysctl.storage_requirements(boundary, &[]).arguments,
            &[0, 1]
        );
        assert!(
            macos_sysctl
                .storage_requirements(other_boundary, &[])
                .arguments
                .is_empty()
        );

        let mut hosted_pid = HostedProcessIdentityImport {
            signature: make_signature(BoundaryMachineResult::Scalar(
                ScalarType::Integer(i32_type).into(),
            )),
            boundary,
            word: i32_type,
        };
        let make_pid_effect =
            |byte_sequence_arguments: Vec<Option<Vec<u8>>>| TerminalEffect::BoundaryCall {
                float_evaluation:
                    terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
                site: TerminalEffectWait {
                    program: terminal_codec::TerminalExecutionIdentity::portable(
                        TerminalPsiIdentity {
                            vocabulary_marker: TerminalModule::for_entry(
                                MachineId::new(1).unwrap(),
                            )
                            .vocabulary_marker,
                            program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                        },
                    ),
                    machine: MachineId::new(1).unwrap(),
                    block: BlockId::new(1).unwrap(),
                    operation: OperationId::new(1).unwrap(),
                    boundary,
                },
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                byte_sequence_arguments,
                completion_receipts: Vec::new(),
                result: BoundaryMachineResult::Scalar(ScalarType::Integer(i32_type).into()),
            };
        assert!(
            hosted_pid
                .handle_effect_with_buffers(&make_pid_effect(Vec::new()), &mut [], &mut [])
                .is_ok()
        );
        assert!(
            hosted_pid
                .handle_effect_with_buffers(&make_pid_effect(vec![None]), &mut [], &mut [])
                .is_err()
        );
    }
}

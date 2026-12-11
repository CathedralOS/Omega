//! Safe Psi host-import adapters for read-only CPU topology queries and
//! thread scheduling hints across hosted targets:
//! - Darwin (`/usr/lib/libSystem.B.dylib`): `_sysctlbyname`, `_sysconf`,
//!   `_pthread_set_qos_class_self_np`.
//! - Linux (`libc.so.6`): `sysconf`.
//! - Windows (`kernel32.dll`): `GetSystemInfo`, `GetLogicalProcessorInformation`.

use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::{ForeignLocatorCandidate, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
};

use super::TerminalRuntimeError;
use super::borrowed_storage::{CapturedStorage, StorageTransfer};

#[derive(Clone, Copy, PartialEq, Eq)]
enum TopologyOperation {
    DarwinSysctlByName,
    DarwinSysconf,
    DarwinSetQosClassSelf,
    LinuxSysconf,
    WindowsGetSystemInfo,
    WindowsGetLogicalProcessorInfo,
}

impl TopologyOperation {
    fn from_binding(binding: &NormalizedForeignCallBinding) -> Option<Self> {
        let locator = binding.foreign_import_locator()?;
        let target = locator.target();
        match target {
            TargetProfile::MacosArm64 | TargetProfile::MacosX64 => {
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
                match symbol.as_slice() {
                    b"_sysctlbyname" => Some(Self::DarwinSysctlByName),
                    b"_sysconf" => Some(Self::DarwinSysconf),
                    b"_pthread_set_qos_class_self_np" => Some(Self::DarwinSetQosClassSelf),
                    _ => None,
                }
            }
            TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
                let expected_version: &[u8] = match target {
                    TargetProfile::LinuxX64 => b"GLIBC_2.2.5",
                    TargetProfile::LinuxArm64 => b"GLIBC_2.17",
                    _ => unreachable!(),
                };
                match locator.locator() {
                    ForeignLocatorCandidate::ElfVersioned {
                        object,
                        symbol,
                        version,
                    } if object.as_slice() == b"libc.so.6"
                        && symbol.as_slice() == b"sysconf"
                        && version.as_slice() == expected_version =>
                    {
                        Some(Self::LinuxSysconf)
                    }
                    _ => None,
                }
            }
            TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
                let ForeignLocatorCandidate::PeByName { library, export } = locator.locator()
                else {
                    return None;
                };
                if library.as_slice() != b"kernel32.dll" {
                    return None;
                }
                match export.as_slice() {
                    b"GetSystemInfo" => Some(Self::WindowsGetSystemInfo),
                    b"GetLogicalProcessorInformation" => Some(Self::WindowsGetLogicalProcessorInfo),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

pub(super) struct SystemTopologyImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: TopologyOperation,
    i32_type: IntegerType,
    i64_type: IntegerType,
    primary_layout: Option<NativeBorrowedStorageLayout>,
}

impl SystemTopologyImport {
    pub(super) fn admit(
        _program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = TopologyOperation::from_binding(binding) else {
            return Ok(None);
        };
        let invalid = super::unprovisioned(
            "CPU topology / QoS import differs from its exact declaration/ABI",
        );
        let i32_type = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).map_err(|_| invalid())?;
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
        let i32_scalar = ScalarType::Integer(i32_type);
        let u32_scalar = ScalarType::Integer(u32_type);
        let i64_scalar = ScalarType::Integer(i64_type);
        let u64_scalar = ScalarType::Integer(u64_type);

        let (call_sig, primary_layout) = match operation {
            TopologyOperation::DarwinSysctlByName => {
                let [name_formal, oldp_formal, oldlenp_formal] =
                    declaration.structural_parameters.as_slice()
                else {
                    return Err(invalid());
                };
                if declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.scalar_parameters != [u64_scalar, u64_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Scalar,
                        ]
                    || name_formal.access != StructuralAccess::SharedBorrow
                    || oldp_formal.access != StructuralAccess::MutableBorrow
                    || oldlenp_formal.access != StructuralAccess::MutableBorrow
                {
                    return Err(invalid());
                }
                let name_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == name_formal.structural_type)
                    .ok_or_else(invalid)?;
                if name_layout.byte_size < 1 {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![
                            ValueShape::integer(8, 8),
                            ValueShape::integer(8, 8),
                            ValueShape::integer(8, 8),
                            ValueShape::integer(8, 8),
                            ValueShape::integer(8, 8),
                        ],
                        result: Some(ValueShape::integer(4, 4)),
                    },
                    Some(name_layout.clone()),
                )
            }
            TopologyOperation::DarwinSysconf | TopologyOperation::LinuxSysconf => {
                if declaration.result != BoundaryMachineResult::Scalar(i64_scalar.into())
                    || declaration.scalar_parameters != [i32_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.parameter_order != [BoundaryParameterKind::Scalar]
                {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(4, 4)],
                        result: Some(ValueShape::integer(8, 8)),
                    },
                    None,
                )
            }
            TopologyOperation::DarwinSetQosClassSelf => {
                if declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.scalar_parameters != [u32_scalar, i32_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.parameter_order
                        != [BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar]
                {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(4, 4), ValueShape::integer(4, 4)],
                        result: Some(ValueShape::integer(4, 4)),
                    },
                    None,
                )
            }
            TopologyOperation::WindowsGetSystemInfo => {
                let [info_formal] = declaration.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if !declaration.result.is_unit()
                    || !declaration.scalar_parameters.is_empty()
                    || declaration.parameter_order != [BoundaryParameterKind::Structural]
                    || info_formal.access != StructuralAccess::MutableBorrow
                {
                    return Err(invalid());
                }
                let info_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == info_formal.structural_type)
                    .ok_or_else(invalid)?;
                if info_layout.byte_size < 48 {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(8, 8)],
                        result: None,
                    },
                    Some(info_layout.clone()),
                )
            }
            TopologyOperation::WindowsGetLogicalProcessorInfo => {
                let [buf_formal, len_formal] = declaration.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || !declaration.scalar_parameters.is_empty()
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                        ]
                    || buf_formal.access != StructuralAccess::MutableBorrow
                    || len_formal.access != StructuralAccess::MutableBorrow
                {
                    return Err(invalid());
                }
                let buf_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == buf_formal.structural_type)
                    .ok_or_else(invalid)?;
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(8, 8), ValueShape::integer(8, 8)],
                        result: Some(ValueShape::integer(4, 4)),
                    },
                    Some(buf_layout.clone()),
                )
            }
        };

        let signature = TerminalImportSignature::from(declaration);

        super::admit_exact_foreign_call_allowing_crash_routes(
            &signature,
            declaration,
            binding,
            &call_sig,
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            i32_type,
            i64_type,
            primary_layout,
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

fn host_logical_cpus() -> u64 {
    std::thread::available_parallelism()
        .map(|n| n.get() as u64)
        .unwrap_or(1)
        .max(1)
}

fn query_darwin_sysctl_u64(key: &str) -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        let output = std::process::Command::new("/usr/sbin/sysctl")
            .args(["-n", key])
            .output()
            .ok()?;
        if !output.status.success() {
            return None;
        }
        let text = std::str::from_utf8(&output.stdout).ok()?.trim();
        text.parse::<u64>().ok()
    }
    #[cfg(not(target_os = "macos"))]
    {
        match key {
            "hw.physicalcpu" | "hw.logicalcpu" | "hw.perflevel0.physicalcpu" => {
                Some(host_logical_cpus())
            }
            "hw.perflevel1.physicalcpu" => Some(0),
            "hw.cachelinesize" => Some(64),
            "hw.l1dcachesize" => Some(32768),
            "hw.l2cachesize" => Some(524288),
            _ => None,
        }
    }
}

import_signature_via_clone!(SystemTopologyImport, contained: |_adapter| true);

impl TerminalEffectHandler for SystemTopologyImport {
    fn storage_requirements(
        &self,
        _boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: match self.operation {
                TopologyOperation::DarwinSysctlByName
                | TopologyOperation::WindowsGetSystemInfo
                | TopologyOperation::WindowsGetLogicalProcessorInfo => &[0],
                TopologyOperation::DarwinSysconf
                | TopologyOperation::LinuxSysconf
                | TopologyOperation::DarwinSetQosClassSelf => &[],
            },
        }
    }

    handle_effect_requires_dispatch!(
        "CPU topology / QoS import requires authenticated buffer dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid =
            super::refusal("CPU topology / QoS arguments do not match the expected signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !byte_buffers.is_empty()
        {
            return Err(invalid());
        }
        let slot_for = |argument: usize| -> Result<usize, TerminalEffectRejection> {
            storage_buffers
                .iter()
                .position(|buffer| match buffer {
                    TerminalBoundaryStorageBuffer::Scalar(b) => b.argument_index() == argument,
                    TerminalBoundaryStorageBuffer::Structural(b) => b.argument_index() == argument,
                    TerminalBoundaryStorageBuffer::ByteView(b) => b.argument_index() == argument,
                })
                .ok_or_else(invalid)
        };

        match self.operation {
            TopologyOperation::DarwinSysctlByName => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(newp),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(newlen),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *newp != 0 || *newlen != 0 {
                    return self.i32_result(-1);
                }
                let name_slot = slot_for(0)?;
                let oldp_slot = slot_for(1)?;
                let oldlenp_slot = slot_for(2)?;
                let name_layout = self.primary_layout.as_ref().ok_or_else(invalid)?;
                let name_len = usize::try_from(name_layout.byte_size).map_err(|_| invalid())?;
                let name_buf = CapturedStorage::capture(
                    0,
                    &storage_buffers[name_slot..=name_slot],
                    StructuralAccess::SharedBorrow,
                    Some(name_layout),
                    name_len,
                    StorageTransfer::Observe,
                )?;
                let nul = name_buf
                    .bytes
                    .iter()
                    .position(|&b| b == 0)
                    .unwrap_or(name_buf.bytes.len());
                let Ok(key) = std::str::from_utf8(&name_buf.bytes[..nul]) else {
                    return self.i32_result(-1);
                };
                let Some(value) = query_darwin_sysctl_u64(key) else {
                    return self.i32_result(-1);
                };
                let mut oldlenp = CapturedStorage::capture(
                    2,
                    &storage_buffers[oldlenp_slot..=oldlenp_slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    8,
                    StorageTransfer::Observe,
                )?;
                let cap = u64::from_le_bytes(oldlenp.bytes[0..8].try_into().unwrap());
                if cap < 8 {
                    return self.i32_result(-1);
                }
                let mut oldp = CapturedStorage::capture(
                    1,
                    &storage_buffers[oldp_slot..=oldp_slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    8,
                    StorageTransfer::ReplacePrefix,
                )?;
                oldp.bytes[0..8].copy_from_slice(&value.to_le_bytes());
                oldp.stage(&mut storage_buffers[oldp_slot..=oldp_slot], 8)?;
                oldlenp.bytes[0..8].copy_from_slice(&8u64.to_le_bytes());
                oldlenp.stage(&mut storage_buffers[oldlenp_slot..=oldlenp_slot], 8)?;
                self.i32_result(0)
            }
            TopologyOperation::DarwinSysconf => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(name),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                // Darwin `_SC_NPROCESSORS_ONLN` = 58.
                let value = match *name {
                    58 => host_logical_cpus() as i64,
                    _ => -1,
                };
                self.i64_result(value)
            }
            TopologyOperation::LinuxSysconf => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(name),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                // Linux glibc: _SC_NPROCESSORS_ONLN=84, L1d=188, line=190, L2=191.
                let value = match *name {
                    84 => host_logical_cpus() as i64,
                    188 => 32768,
                    190 => 64,
                    191 => 524288,
                    _ => -1,
                };
                self.i64_result(value)
            }
            TopologyOperation::DarwinSetQosClassSelf => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(qos_class),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(rel_prio),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                let valid_class = matches!(*qos_class, 0x21 | 0x19 | 0x15 | 0x11 | 0x09 | 0x00);
                let valid_prio = (-15..=0).contains(rel_prio);
                self.i32_result(if valid_class && valid_prio { 0 } else { 22 })
            }
            TopologyOperation::WindowsGetSystemInfo => {
                let info_slot = slot_for(0)?;
                let info_layout = self.primary_layout.as_ref().ok_or_else(invalid)?;
                let mut info = CapturedStorage::capture(
                    0,
                    &storage_buffers[info_slot..=info_slot],
                    StructuralAccess::MutableBorrow,
                    Some(info_layout),
                    48,
                    StorageTransfer::ReplacePrefix,
                )?;
                info.bytes[..48].fill(0);
                let cpus = u32::try_from(host_logical_cpus()).unwrap_or(1);
                // `dwNumberOfProcessors` is bytes 32..36 of 64-bit SYSTEM_INFO.
                info.bytes[32..36].copy_from_slice(&cpus.to_le_bytes());
                info.stage(&mut storage_buffers[info_slot..=info_slot], 48)?;
                Ok(TerminalEffectResult::Unit)
            }
            TopologyOperation::WindowsGetLogicalProcessorInfo => {
                // Return 0 so `WindowsCpuTopologyHost` cleanly uses its `GetSystemInfo` fallback.
                self.i32_result(0)
            }
        }
    }
}

// We adapt read-only CPU topology queries and thread QoS hints across Darwin,
// Linux, and Windows onto safe host-side probes and a synthetic sysfs table.

use calling_conventions::{CallSignature, ValueShape};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use std::sync::{Arc, Mutex};
use target::{ForeignLocatorCandidate, TargetProfile};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature, TerminalProgram,
    TerminalScalarValue,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
};

use super::TerminalRuntimeError;
use super::borrowed_storage::{CapturedStorage, StorageTransfer};

const LINUX_O_RDONLY_CLOEXEC: i128 = 524_288; // @Volatile: Linux `O_RDONLY | O_CLOEXEC`.
const LINUX_TOPOLOGY_PATH_BYTES: usize = 80;
const LINUX_TOPOLOGY_READ_BYTES: usize = 4096;
// Offset synthetic fds far above normal POSIX descriptor numbers so they never
// collide with real host fds or stdin/stdout/stderr.
const FIRST_LINUX_TOPOLOGY_FD: i32 = 0x4001_0000;
// Bound simultaneous open synthetic sysfs descriptors so a guest cannot exhaust
// host memory by calling `open_topology` in a loop without closing.
const MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES: usize = 256;

struct LinuxTopologyFile {
    bytes: Vec<u8>, // Full snapshot captured at `open` time, capped at `LINUX_TOPOLOGY_READ_BYTES`.
    offset: usize,  // Byte cursor advanced by each `LinuxTopologyRead`.
}

/// Synthetic read-only file table shared across `LinuxCpuTopologyIo`
/// `open_topology`, `read`, and `close` calls in one Psi instance.
#[derive(Default)]
pub(super) struct LinuxTopologyFiles {
    entries: Vec<Option<LinuxTopologyFile>>, // Indexed by `fd - FIRST_LINUX_TOPOLOGY_FD`; closed slots are reused.
}

impl LinuxTopologyFiles {
    fn open(&mut self, bytes: Vec<u8>) -> Option<i32> {
        let slot = self
            .entries
            .iter()
            .position(Option::is_none)
            .unwrap_or(self.entries.len());
        if slot >= MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES {
            return None;
        }
        let fd = FIRST_LINUX_TOPOLOGY_FD.checked_add(i32::try_from(slot).ok()?)?;
        let file = LinuxTopologyFile { bytes, offset: 0 };
        if slot == self.entries.len() {
            self.entries.push(Some(file));
        } else {
            self.entries[slot] = Some(file);
        }
        Some(fd)
    }

    fn slot(&mut self, fd: i128) -> Option<&mut Option<LinuxTopologyFile>> {
        let slot = fd.checked_sub(i128::from(FIRST_LINUX_TOPOLOGY_FD))?;
        self.entries.get_mut(usize::try_from(slot).ok()?)
    }
}

// Strict allowlist: we only allow `/sys/devices/system/cpu/online` and
// `cpu<digits>/topology/thread_siblings_list` so guest calls cannot read
// arbitrary host files or traverse with `..`.
fn is_allowed_linux_cpu_topology_path(path: &str) -> bool {
    if path == "/sys/devices/system/cpu/online" {
        return true;
    }
    let Some(rest) = path.strip_prefix("/sys/devices/system/cpu/cpu") else {
        return false;
    };
    let Some(digits) = rest.strip_suffix("/topology/thread_siblings_list") else {
        return false;
    };
    !digits.is_empty() && digits.len() <= 5 && digits.bytes().all(|byte| byte.is_ascii_digit())
}

fn read_host_linux_cpu_topology_file(path: &str) -> Option<Vec<u8>> {
    if !is_allowed_linux_cpu_topology_path(path) {
        return None;
    }
    #[cfg(target_os = "linux")]
    {
        use std::io::Read;

        let file = std::fs::File::open(path).ok()?;
        let mut bytes = Vec::new();
        file.take(LINUX_TOPOLOGY_READ_BYTES as u64)
            .read_to_end(&mut bytes)
            .ok()?;
        Some(bytes)
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TopologyOperation {
    DarwinSysctlByName,
    DarwinSysconf,
    DarwinSetQosClassSelf,
    LinuxSysconf,
    LinuxTopologyOpen,
    LinuxTopologyRead,
    LinuxTopologyClose,
    WindowsGetSystemInfo,
    WindowsGetLogicalProcessorInfo,
}

impl TopologyOperation {
    fn from_binding(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Option<Self> {
        let locator = binding.foreign_import_locator()?;
        let target = locator.target();
        match target {
            TargetProfile::MacosArm64
            | TargetProfile::MacosX64
            | TargetProfile::IosArm64
            | TargetProfile::IosArm64Simulator => {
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
                let expected_base_version: &[u8] = match target {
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
                    | TargetProfile::LinuxRiscv64
                    | TargetProfile::IosArm64
                    | TargetProfile::IosArm64Simulator => unreachable!(),
                };
                let expected_open2_version: &[u8] = match target {
                    TargetProfile::LinuxX64 => b"GLIBC_2.7",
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
                    | TargetProfile::LinuxRiscv64
                    | TargetProfile::IosArm64
                    | TargetProfile::IosArm64Simulator => unreachable!(),
                };
                let ForeignLocatorCandidate::ElfVersioned {
                    object,
                    symbol,
                    version,
                } = locator.locator()
                else {
                    return None;
                };
                if object.as_slice() != b"libc.so.6" {
                    return None;
                }
                use terminal_psi::identities::SystemBoundary;
                let (role, operation) = match (symbol.as_slice(), version.as_slice()) {
                    (b"sysconf", version) if version == expected_base_version => {
                        (SystemBoundary::TopologySysconf, Self::LinuxSysconf)
                    }
                    (b"__open_2", version) if version == expected_open2_version => {
                        (SystemBoundary::TopologyOpen, Self::LinuxTopologyOpen)
                    }
                    (b"read", version) if version == expected_base_version => {
                        (SystemBoundary::TopologyRead, Self::LinuxTopologyRead)
                    }
                    (b"close", version) if version == expected_base_version => {
                        (SystemBoundary::TopologyClose, Self::LinuxTopologyClose)
                    }
                    _ => return None,
                };
                program
                    .module()
                    .has_system_boundary(declaration, role)
                    .then_some(operation)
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
            TargetProfile::UefiX64
            | TargetProfile::CrossPlatformCli
            | TargetProfile::LocalUnchecked
            | TargetProfile::AlphaBootstrap
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm32Freestanding
            | TargetProfile::Wasm32WasiP2
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm64Freestanding
            | TargetProfile::LinuxRiscv64 => None,
        }
    }
}

pub(super) struct SystemTopologyImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: TopologyOperation,
    i32_type: IntegerType,
    i64_type: IntegerType,
    primary_layout: Option<NativeBorrowedStorageLayout>, // Layout of structural arg 0 when the op stages borrowed storage.
    filesystem: super::filesystem::FilesystemContext, // Confines Linux sysfs reads to host namespace or mapped grants.
    linux_topology_files: Arc<Mutex<LinuxTopologyFiles>>, // Shared across open/read/close adapters in the same instance.
}

impl SystemTopologyImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        filesystem: &super::filesystem::FilesystemContext,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
        linux_topology_files: Arc<Mutex<LinuxTopologyFiles>>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = TopologyOperation::from_binding(program, declaration, binding) else {
            return Ok(None);
        };
        use language_core::core_vocabulary::{CoreVocabulary, FilesystemService};
        let module = program.module();
        match operation {
            TopologyOperation::LinuxTopologyOpen | TopologyOperation::LinuxTopologyRead => {
                if !filesystem.supplies_host_namespace() && !filesystem.is_mapped() {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "sysfs topology requires the host namespace or mapped directories",
                    ));
                }
                super::host_services::admit_services(
                    module,
                    declaration,
                    Some(CoreVocabulary::FilesystemService(
                        FilesystemService::ContentRead,
                    )),
                )?;
            }
            TopologyOperation::LinuxTopologyClose => {
                super::host_services::admit_services(module, declaration, None)?
            }
            TopologyOperation::LinuxSysconf => super::host_services::admit_services(
                module,
                declaration,
                Some(CoreVocabulary::WaitWakeService),
            )?,
            TopologyOperation::DarwinSysctlByName
            | TopologyOperation::DarwinSysconf
            | TopologyOperation::DarwinSetQosClassSelf
            | TopologyOperation::WindowsGetSystemInfo
            | TopologyOperation::WindowsGetLogicalProcessorInfo => {}
        }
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

        let (call_signature, primary_layout) = match operation {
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
            TopologyOperation::LinuxTopologyOpen => {
                let [path_formal] = declaration.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.scalar_parameters != [i32_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ]
                    || path_formal.access != StructuralAccess::SharedBorrow
                {
                    return Err(invalid());
                }
                let path_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == path_formal.structural_type)
                    .ok_or_else(invalid)?;
                if path_layout.byte_size != LINUX_TOPOLOGY_PATH_BYTES as u32 {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(8, 8), ValueShape::integer(4, 4)],
                        result: Some(ValueShape::integer(4, 4)),
                    },
                    Some(path_layout.clone()),
                )
            }
            TopologyOperation::LinuxTopologyRead => {
                let [output_formal] = declaration.structural_parameters.as_slice() else {
                    return Err(invalid());
                };
                if declaration.result != BoundaryMachineResult::Scalar(i64_scalar.into())
                    || declaration.scalar_parameters != [i32_scalar, u64_scalar]
                    || declaration.parameter_order
                        != [
                            BoundaryParameterKind::Scalar,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ]
                    || output_formal.access != StructuralAccess::MutableBorrow
                {
                    return Err(invalid());
                }
                let output_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == output_formal.structural_type)
                    .ok_or_else(invalid)?;
                if output_layout.byte_size != LINUX_TOPOLOGY_READ_BYTES as u32 {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![
                            ValueShape::integer(4, 4),
                            ValueShape::integer(8, 8),
                            ValueShape::integer(8, 8),
                        ],
                        result: Some(ValueShape::integer(8, 8)),
                    },
                    Some(output_layout.clone()),
                )
            }
            TopologyOperation::LinuxTopologyClose => {
                if declaration.result != BoundaryMachineResult::Scalar(i32_scalar.into())
                    || declaration.scalar_parameters != [i32_scalar]
                    || !declaration.structural_parameters.is_empty()
                    || declaration.parameter_order != [BoundaryParameterKind::Scalar]
                {
                    return Err(invalid());
                }
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(4, 4)],
                        result: Some(ValueShape::integer(4, 4)),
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
                let buffer_layout = storage_layouts
                    .iter()
                    .find(|layout| layout.structural_type == buf_formal.structural_type)
                    .ok_or_else(invalid)?;
                (
                    CallSignature {
                        parameters: vec![ValueShape::integer(8, 8), ValueShape::integer(8, 8)],
                        result: Some(ValueShape::integer(4, 4)),
                    },
                    Some(buffer_layout.clone()),
                )
            }
        };

        let signature = TerminalImportSignature::from(declaration);

        super::admit_exact_foreign_call_allowing_crash_routes(
            &signature,
            declaration,
            binding,
            &call_signature,
        )?;
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            i32_type,
            i64_type,
            primary_layout,
            filesystem: filesystem.clone(),
            linux_topology_files,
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
        .map(|count| count.get() as u64)
        .unwrap_or(1)
        .max(1)
}

// Strict allowlist of read-only Darwin CPU topology sysctl keys so contained
// guests cannot inject flags (such as `-a`) or query arbitrary host kernel
// state through `/usr/sbin/sysctl`.
fn is_allowed_darwin_cpu_topology_sysctl_key(key: &str) -> bool {
    matches!(
        key,
        "hw.physicalcpu"
            | "hw.logicalcpu"
            | "hw.perflevel0.physicalcpu"
            | "hw.perflevel1.physicalcpu"
            | "hw.cachelinesize"
            | "hw.l1dcachesize"
            | "hw.l2cachesize"
    )
}

fn query_darwin_sysctl_u64(key: &str) -> Option<u64> {
    if !is_allowed_darwin_cpu_topology_sysctl_key(key) {
        return None;
    }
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
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    TopologyOperation::DarwinSysctlByName
                    | TopologyOperation::LinuxTopologyOpen
                    | TopologyOperation::LinuxTopologyRead
                    | TopologyOperation::WindowsGetSystemInfo
                    | TopologyOperation::WindowsGetLogicalProcessorInfo => &[0],
                    TopologyOperation::DarwinSysconf
                    | TopologyOperation::LinuxSysconf
                    | TopologyOperation::LinuxTopologyClose
                    | TopologyOperation::DarwinSetQosClassSelf => &[],
                }
            },
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        let invalid =
            super::refusal("CPU topology / QoS arguments do not match the expected signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || call.arguments.len() != self.signature.scalar_parameters.len()
            || !call
                .arguments
                .iter()
                .zip(&self.signature.scalar_parameters)
                .all(|(value, expected)| {
                    value.scalar_type() == *expected
                        && matches!(
                            value,
                            TerminalScalarValue::Integer { scalar_type, value }
                                if scalar_type.admits(*value)
                        )
                })
            || call.structural_arguments.len() != self.signature.structural_parameters.len()
            || call
                .structural_arguments
                .iter()
                .zip(&self.signature.structural_parameters)
                .any(|(actual, formal)| actual.structural_type != formal.structural_type)
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
            || call.byte_sequence_arguments.iter().any(Option::is_some)
            || storage_buffers.len() != self.signature.structural_parameters.len()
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
                let Some(nul) = name_buf.bytes.iter().position(|&byte| byte == 0) else {
                    return self.i32_result(-1);
                };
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
                // @Volatile: Darwin `_SC_NPROCESSORS_ONLN` = 58.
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
                // @Volatile: Linux glibc `_SC_NPROCESSORS_ONLN`=84, L1d=188, line=190, L2=191.
                let value = match *name {
                    #[cfg(target_os = "linux")]
                    84 => native_provider_runtime::linux_online_processors(),
                    #[cfg(not(target_os = "linux"))]
                    84 => host_logical_cpus() as i64,
                    188 => 32768,
                    190 => 64,
                    191 => 524288,
                    _ => -1,
                };
                self.i64_result(value)
            }
            TopologyOperation::LinuxTopologyOpen => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(flags),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *flags != LINUX_O_RDONLY_CLOEXEC {
                    return self.i32_result(-1);
                }
                let path_slot = slot_for(0)?;
                let path_layout = self.primary_layout.as_ref().ok_or_else(invalid)?;
                let path_bytes = CapturedStorage::capture(
                    0,
                    &storage_buffers[path_slot..=path_slot],
                    StructuralAccess::SharedBorrow,
                    Some(path_layout),
                    LINUX_TOPOLOGY_PATH_BYTES,
                    StorageTransfer::Observe,
                )?;
                let Some(nul_position) = path_bytes.bytes.iter().position(|&byte| byte == 0) else {
                    return self.i32_result(-1);
                };
                let Ok(path_text) = std::str::from_utf8(&path_bytes.bytes[..nul_position]) else {
                    return self.i32_result(-1);
                };
                let contents = if !is_allowed_linux_cpu_topology_path(path_text) {
                    None
                } else if self.filesystem.supplies_host_namespace() {
                    read_host_linux_cpu_topology_file(path_text)
                } else if self.filesystem.is_mapped() {
                    self.filesystem
                        .read_mapped_linux_file(path_text, LINUX_TOPOLOGY_READ_BYTES)
                } else {
                    None
                };
                let Some(contents) = contents else {
                    return self.i32_result(-1);
                };
                let mut files = self.linux_topology_files.lock().map_err(|_| {
                    TerminalEffectRejection::new("Linux topology file table poisoned")
                })?;
                self.i32_result(files.open(contents).unwrap_or(-1))
            }
            TopologyOperation::LinuxTopologyRead => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(fd),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(requested_count),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                let output_slot = slot_for(0)?;
                let output_layout = self.primary_layout.as_ref().ok_or_else(invalid)?;
                let requested = usize::try_from(*requested_count)
                    .unwrap_or(LINUX_TOPOLOGY_READ_BYTES)
                    .min(LINUX_TOPOLOGY_READ_BYTES);
                let chunk: Vec<u8> = {
                    let mut files = self.linux_topology_files.lock().map_err(|_| {
                        TerminalEffectRejection::new("Linux topology file table poisoned")
                    })?;
                    let Some(file) = files.slot(*fd).and_then(Option::as_mut) else {
                        return self.i64_result(-1);
                    };
                    let remaining = file.bytes.get(file.offset..).unwrap_or(&[]);
                    let copy_len = remaining.len().min(requested);
                    let slice = remaining[..copy_len].to_vec();
                    file.offset += copy_len;
                    slice
                };
                if !chunk.is_empty() {
                    let mut output = CapturedStorage::capture(
                        0,
                        &storage_buffers[output_slot..=output_slot],
                        StructuralAccess::MutableBorrow,
                        Some(output_layout),
                        chunk.len(),
                        StorageTransfer::ReplacePrefix,
                    )?;
                    output.bytes[..chunk.len()].copy_from_slice(&chunk);
                    output.stage(&mut storage_buffers[output_slot..=output_slot], chunk.len())?;
                }
                self.i64_result(i64::try_from(chunk.len()).unwrap_or(-1))
            }
            TopologyOperation::LinuxTopologyClose => {
                if !storage_buffers.is_empty() {
                    return Err(invalid());
                }
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(fd),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                let mut files = self.linux_topology_files.lock().map_err(|_| {
                    TerminalEffectRejection::new("Linux topology file table poisoned")
                })?;
                self.i32_result(if files.slot(*fd).and_then(Option::take).is_some() {
                    0
                } else {
                    -1
                })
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
                // @Volatile: `dwNumberOfProcessors` is bytes 32..36 of 64-bit `SYSTEM_INFO`.
                info.bytes[32..36].copy_from_slice(&cpus.to_le_bytes());
                info.stage(&mut storage_buffers[info_slot..=info_slot], 48)?;
                Ok(TerminalEffectResult::Unit)
            }
            TopologyOperation::WindowsGetLogicalProcessorInfo => {
                let buffer_slot = slot_for(0)?;
                let length_slot = slot_for(1)?;
                let buffer_layout = self.primary_layout.as_ref().ok_or_else(invalid)?;
                let mut returned_length = CapturedStorage::capture(
                    1,
                    &storage_buffers[length_slot..=length_slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    4,
                    StorageTransfer::Observe,
                )?;
                let requested =
                    u32::from_le_bytes(returned_length.bytes[0..4].try_into().unwrap()) as usize;
                let capacity = requested.min(buffer_layout.byte_size as usize);
                let Some(records) =
                    native_provider_runtime::windows_logical_processor_information(capacity)
                else {
                    return self.i32_result(0);
                };
                if !records.is_empty() {
                    let mut output = CapturedStorage::capture(
                        0,
                        &storage_buffers[buffer_slot..=buffer_slot],
                        StructuralAccess::MutableBorrow,
                        Some(buffer_layout),
                        records.len(),
                        StorageTransfer::ReplacePrefix,
                    )?;
                    output.bytes[..records.len()].copy_from_slice(&records);
                    output.stage(
                        &mut storage_buffers[buffer_slot..=buffer_slot],
                        records.len(),
                    )?;
                }
                let actual_length = u32::try_from(records.len()).map_err(|_| invalid())?;
                returned_length.bytes[0..4].copy_from_slice(&actual_length.to_le_bytes());
                returned_length.stage(&mut storage_buffers[length_slot..=length_slot], 4)?;
                self.i32_result(1)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        LinuxTopologyFiles, MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES,
        is_allowed_darwin_cpu_topology_sysctl_key, is_allowed_linux_cpu_topology_path,
        query_darwin_sysctl_u64,
    };

    #[test]
    fn darwin_sysctl_allowlist_blocks_flags_and_unrelated_host_keys() {
        for allowed in [
            "hw.physicalcpu",
            "hw.logicalcpu",
            "hw.perflevel0.physicalcpu",
            "hw.perflevel1.physicalcpu",
            "hw.cachelinesize",
            "hw.l1dcachesize",
            "hw.l2cachesize",
        ] {
            assert!(
                is_allowed_darwin_cpu_topology_sysctl_key(allowed),
                "expected {allowed} to be allowed"
            );
        }
        for rejected in [
            "",
            "-a",
            "-A",
            "-w",
            "kern.boottime",
            "kern.osversion",
            "hw.memsize",
            "hw.physicalcpu ",
            "hw.physicalcpu\n",
            "hw.optional.neon",
        ] {
            assert!(
                !is_allowed_darwin_cpu_topology_sysctl_key(rejected),
                "unexpectedly allowed {rejected}"
            );
            assert_eq!(query_darwin_sysctl_u64(rejected), None);
        }
    }

    #[test]
    fn linux_topology_path_allowlist_accepts_only_sysfs_cpu_topology_files() {
        assert!(is_allowed_linux_cpu_topology_path(
            "/sys/devices/system/cpu/online"
        ));
        assert!(is_allowed_linux_cpu_topology_path(
            "/sys/devices/system/cpu/cpu0/topology/thread_siblings_list"
        ));
        assert!(is_allowed_linux_cpu_topology_path(
            "/sys/devices/system/cpu/cpu65535/topology/thread_siblings_list"
        ));

        for rejected in [
            "",
            "/etc/passwd",
            "/proc/self/environ",
            "/sys/devices/system/cpu/offline",
            "/sys/devices/system/cpu/online/extra",
            "/sys/devices/system/cpu/cpu/topology/thread_siblings_list",
            "/sys/devices/system/cpu/cpu-1/topology/thread_siblings_list",
            "/sys/devices/system/cpu/cpu1a/topology/thread_siblings_list",
            "/sys/devices/system/cpu/cpu123456/topology/thread_siblings_list",
            "/sys/devices/system/cpu/cpu0/../cpu1/topology/thread_siblings_list",
            "/sys/devices/system/cpu/cpu0/topology/core_siblings_list",
        ] {
            assert!(
                !is_allowed_linux_cpu_topology_path(rejected),
                "unexpectedly allowed {rejected}"
            );
        }
    }

    #[test]
    fn linux_topology_file_table_tracks_open_read_and_close_slots() {
        let mut table = LinuxTopologyFiles::default();
        let first_fd = table.open(b"0-15\n".to_vec()).unwrap();
        let second_fd = table.open(b"0,8\n".to_vec()).unwrap();
        assert_ne!(first_fd, second_fd);
        assert!(
            table
                .slot(i128::from(first_fd))
                .and_then(Option::as_mut)
                .is_some()
        );
        assert!(
            table
                .slot(i128::from(first_fd))
                .and_then(Option::take)
                .is_some()
        );
        assert!(
            table
                .slot(i128::from(first_fd))
                .and_then(Option::as_mut)
                .is_none()
        );
        let reused_fd = table.open(b"1,9\n".to_vec()).unwrap();
        assert_eq!(reused_fd, first_fd);
        assert!(table.slot(0).is_none());
        assert!(table.slot(-1).is_none());

        // Table enforces MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES and reuses freed slots.
        let mut table = LinuxTopologyFiles::default();
        let mut opened = Vec::with_capacity(MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES);
        for _ in 0..MAXIMUM_LINUX_TOPOLOGY_OPEN_FILES {
            opened.push(table.open(b"0\n".to_vec()).unwrap());
        }
        assert!(table.open(b"0\n".to_vec()).is_none());
        assert!(
            table
                .slot(i128::from(opened[0]))
                .and_then(Option::take)
                .is_some()
        );
        assert_eq!(table.open(b"0\n".to_vec()), Some(opened[0]));
    }

    #[test]
    fn topology_handler_scopes_storage_requirements_and_rejects_invalid_operands() {
        use super::*;
        use semantic_vocabulary::{BlockId, MachineId, OperationId};
        use terminal_interpreter::TerminalEffectWait;
        use terminal_psi::{
            BoundaryCompletion, SemanticFingerprint, TerminalModule, TerminalPsiIdentity,
        };

        let i32_type = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let boundary = BoundaryMachineId::new(11).unwrap();
        let other_boundary = BoundaryMachineId::new(12).unwrap();
        let mut handler = SystemTopologyImport {
            signature: TerminalImportSignature {
                completion: BoundaryCompletion::NormalReturn,
                scalar_parameters: vec![ScalarType::Integer(i32_type)],
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Scalar(ScalarType::Integer(i64_type).into()),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
                normal_qualifications: Vec::new(),
            },
            boundary,
            operation: TopologyOperation::DarwinSysconf,
            i32_type,
            i64_type,
            primary_layout: None,
            filesystem: super::super::filesystem::FilesystemContext::new(
                crate::execution::TerminalFilesystemDelegation::Unprovided,
            )
            .unwrap(),
            linux_topology_files: Arc::new(Mutex::new(LinuxTopologyFiles::default())),
        };

        let storage_handler = SystemTopologyImport {
            signature: handler.signature.clone(),
            boundary,
            operation: TopologyOperation::DarwinSysctlByName,
            i32_type,
            i64_type,
            primary_layout: None,
            filesystem: super::super::filesystem::FilesystemContext::new(
                crate::execution::TerminalFilesystemDelegation::Unprovided,
            )
            .unwrap(),
            linux_topology_files: Arc::new(Mutex::new(LinuxTopologyFiles::default())),
        };
        assert_eq!(
            storage_handler
                .storage_requirements(boundary, &[])
                .arguments,
            &[0]
        );
        assert!(
            storage_handler
                .storage_requirements(other_boundary, &[])
                .arguments
                .is_empty()
        );

        let make_effect = |name: i128, byte_sequence_arguments: Vec<Option<Vec<u8>>>| {
            TerminalEffect::BoundaryCall {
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
                arguments: vec![TerminalScalarValue::Integer {
                    scalar_type: i32_type,
                    value: IntegerValue::Signed(name),
                }],
                structural_arguments: Vec::new(),
                byte_sequence_arguments,
                completion_receipts: Vec::new(),
                result: BoundaryMachineResult::Scalar(ScalarType::Integer(i64_type).into()),
            }
        };

        // Positive: admitted _SC_NPROCESSORS_ONLN (58) succeeds.
        assert!(
            handler
                .handle_effect(
                    &make_effect(58, Vec::new()),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_ok()
        );
        // Negative: out-of-range i32 value rejected by `admits`.
        assert!(
            handler
                .handle_effect(
                    &make_effect(i128::from(i32::MAX) + 1, Vec::new()),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        // Negative: unexpected byte_sequence_arguments rejected.
        assert!(
            handler
                .handle_effect(
                    &make_effect(58, vec![None]),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_mapped_topology_reads_only_allowlisted_files_within_granted_directories() {
        use super::*;
        use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
        use platform_custody::temporary_directory::TemporaryDirectory;

        let unmounted_dir = TemporaryDirectory::create("topology-unmounted", false).unwrap();
        let mut unmounted_mappings = DirectoryMappings::default();
        unmounted_mappings
            .grant(unmounted_dir.path(), "/", DirectoryAccess::ReadOnly)
            .unwrap();
        let unmounted_context = super::super::filesystem::FilesystemContext::new(
            crate::execution::TerminalFilesystemDelegation::Mapped(unmounted_mappings),
        )
        .unwrap();
        assert!(
            unmounted_context
                .read_mapped_linux_file("/sys/devices/system/cpu/online", LINUX_TOPOLOGY_READ_BYTES)
                .is_none(),
            "mapped filesystem without a /sys/devices/system/cpu grant must not read host sysfs"
        );

        let synthetic_sysfs = TemporaryDirectory::create("topology-mapped", false).unwrap();
        std::fs::write(synthetic_sysfs.path().join("online"), b"0-3\n").unwrap();
        std::fs::create_dir_all(synthetic_sysfs.path().join("cpu0/topology")).unwrap();
        std::fs::write(
            synthetic_sysfs
                .path()
                .join("cpu0/topology/thread_siblings_list"),
            b"0,2\n",
        )
        .unwrap();
        std::fs::write(synthetic_sysfs.path().join("offline"), b"secret\n").unwrap();

        let mut mapped = DirectoryMappings::default();
        mapped
            .grant(
                synthetic_sysfs.path(),
                "/sys/devices/system/cpu",
                DirectoryAccess::ReadOnly,
            )
            .unwrap();
        let mapped_context = super::super::filesystem::FilesystemContext::new(
            crate::execution::TerminalFilesystemDelegation::Mapped(mapped),
        )
        .unwrap();
        assert_eq!(
            mapped_context.read_mapped_linux_file(
                "/sys/devices/system/cpu/online",
                LINUX_TOPOLOGY_READ_BYTES
            ),
            Some(b"0-3\n".to_vec())
        );
        assert_eq!(
            mapped_context.read_mapped_linux_file(
                "/sys/devices/system/cpu/cpu0/topology/thread_siblings_list",
                LINUX_TOPOLOGY_READ_BYTES
            ),
            Some(b"0,2\n".to_vec())
        );
        assert!(!is_allowed_linux_cpu_topology_path(
            "/sys/devices/system/cpu/offline"
        ));
    }
}

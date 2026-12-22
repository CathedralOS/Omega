// Maps macOS AArch64 and x86-64 targets to their Mach-O header CPU IDs, page
// geometry, import thunk sizes, and entry-point alignment.

use diagnostics::Diagnostic;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MachoIsa {
    Aarch64,
    X86_64,
}

pub(crate) fn macho_isa_for(target: target::NativeTarget) -> Result<MachoIsa, Diagnostic> {
    MachoIsa::from_format(target.object_format, target.architecture).ok_or_else(|| {
        Diagnostic::error(format!(
            "Mach-O emission and validation require a macOS ARM64 or x86-64 target, not {:?}",
            target,
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
    })
}

impl MachoIsa {
    pub(crate) fn from_format(
        object_format: target::ObjectFormat,
        architecture: target::Architecture,
    ) -> Option<Self> {
        match (object_format, architecture) {
            (target::ObjectFormat::MachO, target::Architecture::Aarch64) => Some(Self::Aarch64),
            (target::ObjectFormat::MachO, target::Architecture::X86_64) => Some(Self::X86_64),
            _ => None,
        }
    }

    pub(crate) fn native_target(self) -> target::NativeTarget {
        match self {
            Self::Aarch64 => target::NativeTarget::macos_arm64(),
            Self::X86_64 => target::NativeTarget::macos_x64(),
        }
    }

    pub(crate) fn target_profile(self, platform: target::MachoPlatform) -> target::TargetProfile {
        match (self, platform) {
            (Self::Aarch64, target::MachoPlatform::Macos) => target::TargetProfile::MacosArm64,
            (Self::Aarch64, target::MachoPlatform::Ios) => target::TargetProfile::IosArm64,
            (Self::Aarch64, target::MachoPlatform::IosSimulator) => {
                target::TargetProfile::IosArm64Simulator
            }
            (Self::X86_64, _) => target::TargetProfile::MacosX64,
        }
    }

    pub(crate) fn cpu_type(self) -> u32 {
        match self {
            Self::Aarch64 => 0x0100_000c, // CPU_TYPE_ARM64 (CPU_ARCH_ABI64 | 12)
            Self::X86_64 => 0x0100_0007,  // CPU_TYPE_X86_64 (CPU_ARCH_ABI64 | 7)
        }
    }

    pub(crate) fn cpu_subtype(self) -> u32 {
        match self {
            Self::Aarch64 => 0,          // CPU_SUBTYPE_ARM64_ALL
            Self::X86_64 => 0x8000_0003, // CPU_SUBTYPE_X86_64_ALL | CPU_SUBTYPE_LIB64
        }
    }

    pub(crate) fn page_size(self) -> u64 {
        match self {
            Self::Aarch64 => 0x4000, // 16 KiB Apple Silicon VM page
            Self::X86_64 => 0x1000,  // 4 KiB x86-64 VM page
        }
    }

    pub(crate) fn code_signature_page_power(self) -> u8 {
        match self {
            Self::Aarch64 => 14, // log2(0x4000)
            Self::X86_64 => 12,  // log2(0x1000)
        }
    }

    pub(crate) fn import_thunk_size(self) -> usize {
        match self {
            Self::Aarch64 => target_aarch64::import_thunk::AARCH64_IMPORT_THUNK_BYTE_COUNT,
            Self::X86_64 => target_x86_64::import_thunk::X86_64_IMPORT_THUNK_BYTE_COUNT,
        }
    }

    pub(crate) fn entry_alignment(self) -> u64 {
        match self {
            Self::Aarch64 => 4,
            Self::X86_64 => 1,
        }
    }

    pub(crate) fn format_name(self) -> &'static str {
        match self {
            Self::Aarch64 => "mach-o-arm64-executable",
            Self::X86_64 => "mach-o-x86_64-executable",
        }
    }
}

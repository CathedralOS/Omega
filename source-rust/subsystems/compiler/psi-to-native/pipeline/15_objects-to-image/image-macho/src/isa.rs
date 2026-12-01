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

    pub(crate) fn target_profile(self) -> target::TargetProfile {
        match self {
            Self::Aarch64 => target::TargetProfile::MacosArm64,
            Self::X86_64 => target::TargetProfile::MacosX64,
        }
    }

    pub(crate) fn cpu_type(self) -> u32 {
        match self {
            Self::Aarch64 => 0x0100_000c,
            Self::X86_64 => 0x0100_0007,
        }
    }

    pub(crate) fn cpu_subtype(self) -> u32 {
        match self {
            Self::Aarch64 => 0,
            Self::X86_64 => 0x8000_0003,
        }
    }

    pub(crate) fn page_size(self) -> u64 {
        match self {
            Self::Aarch64 => 0x4000,
            Self::X86_64 => 0x1000,
        }
    }

    pub(crate) fn code_signature_page_power(self) -> u8 {
        match self {
            Self::Aarch64 => 14,
            Self::X86_64 => 12,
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

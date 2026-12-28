// Selectable CPU microarchitecture tuning profiles (`MicroarchProfile`).
//
// A deployment `NativeTarget` fixes an ISA and object format rather than a
// specific CPU microarchitecture. `MicroarchProfile` exposes the closed catalog
// of microarchitectural scheduling models (`SimdProfile` / `MicroarchModel`) so
// native selectors, loop optimizers, pre-allocation schedulers, and post-
// allocation schedulers can all tune against one validated profile chosen once
// at the compilation entry boundary.
//
// Scope boundary: `MicroarchProfile` affects scheduling, latency, port-pressure,
// and spill-cost ranking only. It never admits ISA extensions, alters language
// semantics, or probes the build host CPU.

use crate::{Architecture, NativeTarget, ObjectFormat};

/// Environment variable selecting an explicit CPU microarchitecture tuning
/// profile for native realization (validated fail-closed against the target
/// architecture at compilation entry).
pub const TUNE_CPU_ENV_VAR: &str = "OMEGA_TUNE_CPU";

/// Closed catalog of target microarchitecture tuning profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MicroarchProfile {
    Generic = 0,
    AppleM4 = 1,
    Arm64NeoverseV2 = 2,
    Arm64NeoverseN2 = 3,
    X86_64Zen4 = 4,
    X86_64Skylake = 5,
    X86_64AlderLakeP = 6,
    Riscv64Rvv = 7,
}

impl MicroarchProfile {
    pub const ALL: [Self; 8] = [
        Self::Generic,
        Self::AppleM4,
        Self::Arm64NeoverseV2,
        Self::Arm64NeoverseN2,
        Self::X86_64Zen4,
        Self::X86_64Skylake,
        Self::X86_64AlderLakeP,
        Self::Riscv64Rvv,
    ];

    /// Stable discriminant tag for domain-separated contract digests.
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Canonical lowercase name accepted by `parse_name` and `OMEGA_TUNE_CPU`.
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::Generic => "generic",
            Self::AppleM4 => "apple_m4",
            Self::Arm64NeoverseV2 => "neoverse_v2",
            Self::Arm64NeoverseN2 => "neoverse_n2",
            Self::X86_64Zen4 => "zen4",
            Self::X86_64Skylake => "skylake",
            Self::X86_64AlderLakeP => "alder_lake_p",
            Self::Riscv64Rvv => "riscv64_rvv",
        }
    }

    /// Parse a canonical microarchitecture profile name (fail-closed on unknown names).
    pub fn parse_name(name: &str) -> Option<Self> {
        match name.trim() {
            "generic" => Some(Self::Generic),
            "apple_m4" => Some(Self::AppleM4),
            "neoverse_v2" => Some(Self::Arm64NeoverseV2),
            "neoverse_n2" => Some(Self::Arm64NeoverseN2),
            "zen4" => Some(Self::X86_64Zen4),
            "skylake" => Some(Self::X86_64Skylake),
            "alder_lake_p" => Some(Self::X86_64AlderLakeP),
            "riscv64_rvv" => Some(Self::Riscv64Rvv),
            _ => None,
        }
    }

    /// Default tuning profile for a deployment target when no explicit CPU
    /// profile is requested.
    pub const fn default_for_target(target: NativeTarget) -> Self {
        match (target.architecture, target.object_format) {
            (Architecture::Aarch64, ObjectFormat::MachO) => Self::AppleM4,
            (Architecture::Aarch64, ObjectFormat::Elf | ObjectFormat::Coff) => {
                Self::Arm64NeoverseV2
            }
            (Architecture::X86_64, _) => Self::X86_64Zen4,
            (Architecture::Riscv64, _) => Self::Riscv64Rvv,
            (
                Architecture::Aarch64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64,
                _,
            ) => Self::Generic,
        }
    }

    /// Whether `self` is a valid tuning profile for `architecture`.
    pub const fn is_compatible_with(self, architecture: Architecture) -> bool {
        match self {
            Self::Generic => true,
            Self::AppleM4 | Self::Arm64NeoverseV2 | Self::Arm64NeoverseN2 => {
                matches!(architecture, Architecture::Aarch64)
            }
            Self::X86_64Zen4 | Self::X86_64Skylake | Self::X86_64AlderLakeP => {
                matches!(architecture, Architecture::X86_64)
            }
            Self::Riscv64Rvv => matches!(architecture, Architecture::Riscv64),
        }
    }

    /// Comma-separated list of valid profile names for `architecture`.
    pub const fn valid_names_for_architecture(architecture: Architecture) -> &'static str {
        match architecture {
            Architecture::X86_64 => "zen4, skylake, alder_lake_p, generic",
            Architecture::Aarch64 => "apple_m4, neoverse_v2, neoverse_n2, generic",
            Architecture::Riscv64 => "riscv64_rvv, generic",
            Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => "generic",
        }
    }

    /// Resolve an optional requested profile name against `target`, failing
    /// closed on unknown names or cross-architecture mismatches.
    pub fn resolve_for_target(
        target: NativeTarget,
        requested: Option<&str>,
    ) -> Result<Self, String> {
        let Some(raw) = requested.map(str::trim).filter(|text| !text.is_empty()) else {
            return Ok(Self::default_for_target(target));
        };
        let Some(profile) = Self::parse_name(raw) else {
            return Err(format!(
                "unknown CPU tuning profile `{raw}` for target architecture {:?}; valid profiles: {}",
                target.architecture,
                Self::valid_names_for_architecture(target.architecture),
            ));
        };
        if !profile.is_compatible_with(target.architecture) {
            return Err(format!(
                "CPU tuning profile `{}` is incompatible with target architecture {:?}; valid profiles: {}",
                profile.canonical_name(),
                target.architecture,
                Self::valid_names_for_architecture(target.architecture),
            ));
        }
        Ok(profile)
    }

    /// Read and validate `OMEGA_TUNE_CPU` for `target`.
    ///
    /// Returns `Ok(None)` when unset or empty, `Ok(Some(profile))` when valid
    /// and compatible with `target.architecture`, or `Err(message)` otherwise.
    pub fn from_env_for_target(target: NativeTarget) -> Result<Option<Self>, String> {
        let Some(raw) = std::env::var_os(TUNE_CPU_ENV_VAR) else {
            return Ok(None);
        };
        let Some(text) = raw.to_str() else {
            return Err(format!(
                "{TUNE_CPU_ENV_VAR} contains invalid UTF-8; valid profiles for {:?}: {}",
                target.architecture,
                Self::valid_names_for_architecture(target.architecture),
            ));
        };
        if text.trim().is_empty() {
            return Ok(None);
        }
        Self::resolve_for_target(target, Some(text)).map(Some)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_profiles_match_deployment_targets() {
        for (target, expected) in [
            (NativeTarget::macos_arm64(), MicroarchProfile::AppleM4),
            (
                NativeTarget::linux_arm64(),
                MicroarchProfile::Arm64NeoverseV2,
            ),
            (
                NativeTarget::windows_arm64(),
                MicroarchProfile::Arm64NeoverseV2,
            ),
            (NativeTarget::linux_x64(), MicroarchProfile::X86_64Zen4),
            (NativeTarget::macos_x64(), MicroarchProfile::X86_64Zen4),
            (NativeTarget::windows_x64(), MicroarchProfile::X86_64Zen4),
            (NativeTarget::linux_riscv64(), MicroarchProfile::Riscv64Rvv),
            (NativeTarget::wasm32_wasi(), MicroarchProfile::Generic),
            (NativeTarget::wasm64_wasi(), MicroarchProfile::Generic),
            (NativeTarget::alpha_bootstrap(), MicroarchProfile::Generic),
        ] {
            assert_eq!(MicroarchProfile::default_for_target(target), expected);
            assert!(expected.is_compatible_with(target.architecture));
        }
    }

    #[test]
    fn canonical_names_roundtrip_and_unknown_or_mismatched_fail_closed() {
        for profile in MicroarchProfile::ALL {
            assert_eq!(
                MicroarchProfile::parse_name(profile.canonical_name()),
                Some(profile)
            );
        }
        assert_eq!(MicroarchProfile::parse_name("pentium4"), None);
        assert_eq!(MicroarchProfile::parse_name("ZEN4"), None);

        assert_eq!(
            MicroarchProfile::resolve_for_target(NativeTarget::windows_x64(), Some("skylake")),
            Ok(MicroarchProfile::X86_64Skylake)
        );
        assert_eq!(
            MicroarchProfile::resolve_for_target(NativeTarget::linux_x64(), Some("alder_lake_p")),
            Ok(MicroarchProfile::X86_64AlderLakeP)
        );
        assert_eq!(
            MicroarchProfile::resolve_for_target(NativeTarget::linux_arm64(), Some("neoverse_n2")),
            Ok(MicroarchProfile::Arm64NeoverseN2)
        );
        assert_eq!(
            MicroarchProfile::resolve_for_target(NativeTarget::windows_x64(), None),
            Ok(MicroarchProfile::X86_64Zen4)
        );
        assert_eq!(
            MicroarchProfile::resolve_for_target(NativeTarget::windows_x64(), Some("   ")),
            Ok(MicroarchProfile::X86_64Zen4)
        );

        assert!(
            MicroarchProfile::resolve_for_target(NativeTarget::windows_x64(), Some("apple_m4"))
                .is_err()
        );
        assert!(
            MicroarchProfile::resolve_for_target(NativeTarget::macos_arm64(), Some("skylake"))
                .is_err()
        );
        assert!(
            MicroarchProfile::resolve_for_target(NativeTarget::windows_x64(), Some("unknown_cpu"))
                .is_err()
        );
    }
}

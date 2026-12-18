// Normalizes caller-supplied target-profile lists into a deduplicated, canonically ordered `ExplicitTargetSet` without wildcard expansion.

use crate::TargetProfile;
use diagnostics::Diagnostic;
use std::fmt;

#[derive(Clone, Eq)]
pub struct ExplicitTargetSet {
    len: u8, // Active prefix length of `profiles` (1..=TargetProfile::ALL.len()).
    profiles: [TargetProfile; TargetProfile::ALL.len()], // Inline buffer holding deduplicated profiles in `TargetProfile::ALL` order.
}

impl fmt::Debug for ExplicitTargetSet {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ExplicitTargetSet")
            .field("profiles", &self.profiles())
            .finish()
    }
}

impl PartialEq for ExplicitTargetSet {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.profiles() == other.profiles()
    }
}

impl ExplicitTargetSet {
    pub fn from_caller_names<I, S>(names: I) -> Result<Self, Vec<Diagnostic>>
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let mut any_input = false;
        // Bitmask keyed by `TargetProfile::identity_tag()` (1..=16) so we
        // deduplicate in one pass and materialize in `TargetProfile::ALL` order.
        let mut requested_mask = 0u32;
        let mut diagnostics = Vec::new();
        for name in names {
            any_input = true;
            let name = name.as_ref();
            if matches!(name, "all" | "*") {
                diagnostics.push(Diagnostic::error(format!(
                    "target-set input `{name}` is not an exact target profile; name each requested profile explicitly",
                )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid));
                continue;
            }
            match TargetProfile::from_omega_target_name(Some(name)) {
                Ok(profile) => requested_mask |= 1u32 << profile.identity_tag(),
                Err(diagnostic) => diagnostics.push(diagnostic),
            }
        }
        if !any_input {
            return Err(vec![
                Diagnostic::error(
                    "explicit target set must contain at least one exact target profile",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProfileInvalid),
            ]);
        }
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }

        let mut profiles = [TargetProfile::LinuxArm64; TargetProfile::ALL.len()];
        let mut profile_count = 0usize;
        for profile in TargetProfile::ALL {
            if (requested_mask & (1u32 << profile.identity_tag())) != 0 {
                profiles[profile_count] = profile;
                profile_count += 1;
            }
        }
        Ok(Self {
            len: profile_count as u8,
            profiles,
        })
    }

    #[inline]
    pub const fn profiles(&self) -> &[TargetProfile] {
        self.profiles.split_at(self.len as usize).0
    }
}

#[cfg(test)]
mod tests {
    use super::{ExplicitTargetSet, TargetProfile};

    #[test]
    fn rejects_empty_and_catalog_expansion_spellings() {
        let empty = ExplicitTargetSet::from_caller_names::<[&str; 0], &str>([])
            .expect_err("empty target set must reject");
        assert_eq!(empty.len(), 1);
        assert!(empty[0].message.contains("at least one exact target"));

        for spelling in ["all", "*"] {
            let diagnostics = ExplicitTargetSet::from_caller_names([spelling])
                .expect_err("catalog expansion must reject");
            assert_eq!(diagnostics.len(), 1);
            assert!(
                diagnostics[0]
                    .message
                    .contains("name each requested profile")
            );
        }
    }

    #[test]
    fn rejects_unknown_profiles_without_losing_other_invalid_inputs() {
        let diagnostics = ExplicitTargetSet::from_caller_names(["unknown", "*", "also_unknown"])
            .expect_err("every invalid supplied profile must reject");
        assert_eq!(diagnostics.len(), 3);
        for diagnostic in &diagnostics {
            assert_eq!(
                diagnostic.refusal_kind,
                Some(diagnostics::RefusalKind::Native(
                    diagnostics::NativeRefusalKind::TargetProfileInvalid
                ))
            );
        }
        assert!(
            diagnostics[0]
                .message
                .contains("unknown target profile `unknown`")
        );
        assert!(diagnostics[1].message.contains("target-set input `*`"));
        assert!(
            diagnostics[2]
                .message
                .contains("unknown target profile `also_unknown`")
        );
    }

    #[test]
    fn retired_cli_aliases_reject_like_any_unknown_profile() {
        for retired in ["linux_x64", "windows_x64", "uefi_x64"] {
            let diagnostics = ExplicitTargetSet::from_caller_names([retired])
                .expect_err("retired CLI alias must reject");
            assert_eq!(diagnostics.len(), 1);
            assert!(
                diagnostics[0]
                    .message
                    .contains(&format!("unknown target profile `{retired}`")),
                "{:?}",
                diagnostics[0].message
            );
        }
        let diagnostics =
            ExplicitTargetSet::from_caller_names(["linux_x64", "linux_x86_64"]).unwrap_err();
        assert_eq!(diagnostics.len(), 1);
    }

    #[test]
    fn exact_names_deduplicate_and_sort_in_catalog_order() {
        let targets = ExplicitTargetSet::from_caller_names([
            "windows_x86_64",
            "linux_x86_64",
            "linux_x86_64",
            "macos_arm64",
        ])
        .expect("exact names normalize");
        assert_eq!(
            targets.profiles(),
            &[
                TargetProfile::LinuxX64,
                TargetProfile::MacosArm64,
                TargetProfile::WindowsX64,
            ]
        );
    }

    #[test]
    fn input_order_does_not_change_canonical_order() {
        let forward =
            ExplicitTargetSet::from_caller_names(["linux_arm64", "uefi_x86_64", "local_unchecked"])
                .expect("forward request");
        let reverse =
            ExplicitTargetSet::from_caller_names(["local_unchecked", "uefi_x86_64", "linux_arm64"])
                .expect("reverse request");
        assert_eq!(forward, reverse);
    }

    #[test]
    fn one_target_preserves_exact_identity() {
        let targets = ExplicitTargetSet::from_caller_names(["cross_platform_cli"])
            .expect("one exact target is a valid set");
        assert_eq!(targets.profiles(), &[TargetProfile::CrossPlatformCli]);
    }

    #[test]
    fn normalization_never_adds_an_unrequested_catalog_profile() {
        let targets = ExplicitTargetSet::from_caller_names(["linux_x86_64", "windows_x86_64"])
            .expect("two exact targets");
        assert_eq!(targets.profiles().len(), 2);
        assert!(targets.profiles().contains(&TargetProfile::LinuxX64));
        assert!(targets.profiles().contains(&TargetProfile::WindowsX64));
        assert!(
            TargetProfile::ALL
                .into_iter()
                .filter(|profile| !matches!(
                    profile,
                    TargetProfile::LinuxX64 | TargetProfile::WindowsX64
                ))
                .all(|profile| !targets.profiles().contains(&profile))
        );
    }

    #[test]
    fn wasm_profiles_normalize_while_bare_wasm32_and_wasm64_reject() {
        let targets = ExplicitTargetSet::from_caller_names([
            "wasm64_freestanding",
            "wasm32_wasi",
            "wasm32_wasi_p2",
            "wasm32_freestanding",
            "wasm64_wasi",
        ])
        .expect("all concrete wasm profiles normalize");
        assert_eq!(
            targets.profiles(),
            &[
                TargetProfile::Wasm32Wasi,
                TargetProfile::Wasm32Freestanding,
                TargetProfile::Wasm32WasiP2,
                TargetProfile::Wasm64Wasi,
                TargetProfile::Wasm64Freestanding,
            ]
        );
        for bare in ["wasm32", "wasm64"] {
            let diagnostics = ExplicitTargetSet::from_caller_names([bare])
                .expect_err("bare wasm architecture aliases must reject");
            assert_eq!(diagnostics.len(), 1);
            assert_eq!(
                diagnostics[0].refusal_kind,
                Some(diagnostics::NativeRefusalKind::TargetProfileInvalid.into())
            );
        }
    }
}

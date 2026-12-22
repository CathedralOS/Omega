//! Resources the registered-test runners can actually delegate for a target.
//! Provider admission checks the resulting ceiling against the checked closure
//! for both native images and runtime-only Products.

use super::{TargetProfile, TestInvocationInputs};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Filesystem {
    Unavailable,
    Virtual,
    HostDirectory,
}

#[derive(Clone, Copy)]
pub(super) struct Runner {
    pub(super) available: bool,
    pub(super) filesystem: Filesystem,
}

impl Runner {
    pub(super) fn unavailable(self, inputs: &TestInvocationInputs) -> Option<&'static str> {
        if !self.available {
            Some("its target does not execute on this host")
        } else if inputs.private_filesystem && self.filesystem == Filesystem::Unavailable {
            Some("the target has no private filesystem adapter")
        } else {
            None
        }
    }
}

pub(super) struct Capabilities {
    pub(super) psi: Runner,
    pub(super) native: Runner,
}

impl Capabilities {
    pub(super) fn for_target(target: TargetProfile) -> Self {
        use target::TargetPlatformFamily;
        let local = TargetProfile::host_if_supported() == Some(target);
        let wasi = super::wasm::supports_private_filesystem(target);
        use Filesystem::{HostDirectory, Unavailable, Virtual};
        // Each row describes the two implementations of the same target contract.
        // Only the local Linux runner can confine a native process to a directory.
        let (psi, native) = match target.platform_family() {
            TargetPlatformFamily::Linux if local => (Virtual, HostDirectory),
            TargetPlatformFamily::Linux
            | TargetPlatformFamily::Macos
            | TargetPlatformFamily::Ios => (Virtual, Unavailable),
            TargetPlatformFamily::Wasm if wasi => (Virtual, HostDirectory),
            TargetPlatformFamily::Windows if local => (HostDirectory, Unavailable),
            TargetPlatformFamily::Windows
            | TargetPlatformFamily::Wasm
            | TargetPlatformFamily::Uefi
            | TargetPlatformFamily::Alpha
            | TargetPlatformFamily::CompilerAbstract => (Unavailable, Unavailable),
        };
        Self {
            psi: Runner {
                available: true,
                filesystem: psi,
            },
            native: Runner {
                available: local || target.is_wasm(),
                filesystem: native,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_runners_require_a_private_adapter_only_for_file_inputs() {
        let mut inputs = TestInvocationInputs::default();
        let bare = Capabilities::for_target(TargetProfile::Wasm32Freestanding);
        let wasi = Capabilities::for_target(TargetProfile::Wasm32Wasi);
        for runner in [bare.psi, bare.native] {
            assert_eq!(runner.unavailable(&inputs), None);
        }
        inputs.private_filesystem = true;
        for runner in [bare.psi, bare.native] {
            assert_eq!(
                runner.unavailable(&inputs),
                Some("the target has no private filesystem adapter")
            );
        }
        for runner in [wasi.psi, wasi.native] {
            assert_eq!(runner.unavailable(&inputs), None);
        }
    }
}

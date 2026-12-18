// Offline validation of representation target coordinates against fixed backend profiles.

use crate::record::{
    PackageReviewRepresentationArchitecture as Architecture,
    PackageReviewRepresentationObjectFormat as ObjectFormat,
    PackageReviewRepresentationTarget as Target,
    PackageReviewRepresentationTargetProfile as Profile,
};

impl Target {
    pub(crate) fn validate_canonical_structure(self) -> Result<(), &'static str> {
        let target = self;
        // Host-dependent profiles have no single fixed backend geometry, so we only verify that
        // the recorded pointer size and alignment are realizable rather than pinning to this host.
        if matches!(
            target.profile,
            Profile::CrossPlatformCli | Profile::LocalUnchecked
        ) {
            return if target.pointer_alignment.is_power_of_two()
                && target.pointer_size != 0
                && target.pointer_size.is_multiple_of(target.pointer_alignment)
            {
                Ok(())
            } else {
                Err("calling host-profile pointer geometry is unrealizable")
            };
        }
        let expected = target.profile.backend_profile().native_target();
        let architecture = match target.architecture {
            Architecture::Aarch64 => target::Architecture::Aarch64,
            Architecture::X86_64 => target::Architecture::X86_64,
            Architecture::Wasm32 => target::Architecture::Wasm32,
            Architecture::Wasm64 => target::Architecture::Wasm64,
            Architecture::Alpha => target::Architecture::Alpha,
            Architecture::Riscv64 => target::Architecture::Riscv64,
        };
        let object_format = match target.object_format {
            ObjectFormat::Elf => target::ObjectFormat::Elf,
            ObjectFormat::MachO => target::ObjectFormat::MachO,
            ObjectFormat::Coff => target::ObjectFormat::Coff,
            ObjectFormat::WasmModule => target::ObjectFormat::WasmModule,
            ObjectFormat::WasmComponent => target::ObjectFormat::WasmComponent,
            ObjectFormat::AlphaTape => target::ObjectFormat::AlphaTape,
        };
        if architecture != expected.architecture
            || object_format != expected.object_format
            || usize::from(target.pointer_size) != expected.pointer_size
            || usize::from(target.pointer_alignment) != expected.pointer_alignment
        {
            return Err("calling target coordinates disagree with their exact profile");
        }
        Ok(())
    }
}

// Target import-stub recipes, resource footprints, and hosted AArch64 CPU-probe locators.
use machine_code::import_code::ImportBodyResources;
use target::{NativeTarget, NormalizedImportLocator};
pub type PhysicalImportProgram<Origin> = crate::PhysicalRecipe<Origin, ImportInstructions>;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportInstructions {
    pub target: NativeTarget,
    pub imports: Vec<NormalizedImportLocator>,
    pub recipe: ImportRecipe,
    pub entry_resources: machine_code::import_code::ImportBodyResources,
    pub resolver_resources: Option<machine_code::import_code::ImportBodyResources>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportRecipe {
    Empty,
    X86Indirect,
    Aarch64Indirect,
    X86Elf,
    Aarch64Elf,
}

impl<Origin> PhysicalImportProgram<Origin> {
    pub fn target(&self) -> NativeTarget {
        self.instructions.target
    }
    pub fn recipe(&self) -> ImportRecipe {
        self.instructions.recipe
    }
    pub fn entry_resources(&self) -> &ImportBodyResources {
        &self.instructions.entry_resources
    }
    pub fn resolver_resources(&self) -> Option<&ImportBodyResources> {
        self.instructions.resolver_resources.as_ref()
    }
    pub fn into_imports(self) -> Vec<NormalizedImportLocator> {
        self.instructions.imports
    }
}

// Maps each hosted AArch64 OS ABI to its canonical runtime CPU-feature query symbol and
// rejects other architectures so the probe import thunk and ISA query always share an ABI.
pub fn cpu_probe(target: NativeTarget) -> Result<target::NormalizedForeignLocator, &'static str> {
    use target::{ForeignLocatorCandidate, ObjectFormat, TargetProfile};
    let (profile, candidate) = match target.object_format {
        ObjectFormat::Elf => (
            TargetProfile::LinuxArm64,
            ForeignLocatorCandidate::ElfVersioned {
                object: b"libc.so.6".to_vec(),
                symbol: b"getauxval".to_vec(),
                version: b"GLIBC_2.17".to_vec(),
            },
        ),
        ObjectFormat::MachO => (
            TargetProfile::MacosArm64,
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: b"/usr/lib/libSystem.B.dylib".to_vec(),
                symbol: b"_sysctlbyname".to_vec(),
            },
        ),
        ObjectFormat::Coff => (
            TargetProfile::WindowsArm64,
            ForeignLocatorCandidate::PeByName {
                library: b"KERNEL32.dll".to_vec(),
                export: b"IsProcessorFeaturePresent".to_vec(),
            },
        ),
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            return Err("unsupported AArch64 CPU probe target");
        }
    };
    if profile.native_target() != target {
        return Err("CPU probe belongs to another architecture");
    }

    target::normalize_foreign_locator(candidate, profile).map_err(|_| "invalid CPU probe import")
}

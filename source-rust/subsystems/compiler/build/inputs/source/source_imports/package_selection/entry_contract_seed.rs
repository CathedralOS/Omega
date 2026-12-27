// Seeds each target's physical entry contract from either the unique resolved
// package whose captured closure matches byte-for-byte or the compiler's own
// embedded target-contract tree (without requiring an installed `system` directory).

use super::{ImportQueue, SourceStorage};
use build_consent::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
use diagnostics::Diagnostic;
use source_compiler::representations::declaration_selection::ProductEntryBinding;
use std::path::PathBuf;
use std::sync::{Arc, OnceLock};
use target::ProgramEntryPhysicalContractPackage as ContractPackage;

static EMBEDDED_TARGET_CONTRACT_TREE: OnceLock<Result<Arc<CapturedSourceTree>, String>> =
    OnceLock::new();

// @Volatile: keep `ALL_CONTRACT_PACKAGES` and `contract_bit` in sync with
// `target::ProgramEntryPhysicalContractPackage` (bitmask fits in `u16` up to 16 targets).
const ALL_CONTRACT_PACKAGES: [ContractPackage; 16] = [
    ContractPackage::UefiX64,
    ContractPackage::MacosArm64,
    ContractPackage::MacosX64,
    ContractPackage::LinuxX86_64,
    ContractPackage::LinuxArm64,
    ContractPackage::WindowsX64,
    ContractPackage::WindowsArm64,
    ContractPackage::Wasm32Wasi,
    ContractPackage::Wasm32Freestanding,
    ContractPackage::Wasm32WasiP2,
    ContractPackage::Wasm64Wasi,
    ContractPackage::Wasm64Freestanding,
    ContractPackage::AlphaBootstrap,
    ContractPackage::LinuxRiscv64,
    ContractPackage::IosArm64,
    ContractPackage::IosArm64Simulator,
];

macro_rules! embedded_contract_file {
    ($path:literal) => {
        (
            $path,
            include_bytes!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../source/library/system/",
                $path
            )) as &'static [u8],
        )
    };
}

const CALLING_SOURCE: (&str, &[u8]) = embedded_contract_file!("calling/calling.omg");
const ENTRY_SHAPES_SOURCE: (&str, &[u8]) = embedded_contract_file!("entry/entry_shapes.omg");

const LINUX_X86_64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/linux/x86_64/entry.omg"),
];
const LINUX_ARM64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/linux/arm64/entry.omg"),
];
const LINUX_RISCV64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/linux/riscv64/entry.omg"),
];
const MACOS_ARM64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/darwin/arm64/entry.omg"),
];
const IOS_ARM64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/darwin/ios_arm64/entry.omg"),
];
const IOS_ARM64_SIMULATOR_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/darwin/ios_arm64_simulator/entry.omg"),
];
const MACOS_X86_64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/darwin/x86_64/entry.omg"),
];
const WINDOWS_X86_64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/windows/x86_64/entry.omg"),
];
const WINDOWS_ARM64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/windows/arm64/entry.omg"),
];
const WASM32_WASI_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/wasm/wasm32_wasi/entry.omg"),
];
const WASM32_FREESTANDING_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/wasm/wasm32_freestanding/entry.omg"),
];
const WASM32_WASI_P2_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/wasm/wasm32_wasi_p2/entry.omg"),
];
const WASM64_WASI_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/wasm/wasm64_wasi/entry.omg"),
];
const WASM64_FREESTANDING_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/wasm/wasm64_freestanding/entry.omg"),
];
const ALPHA_BOOTSTRAP_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    ENTRY_SHAPES_SOURCE,
    embedded_contract_file!("entry/platforms/alpha_bootstrap/entry.omg"),
];
const UEFI_X86_64_CLOSURE: &[(&str, &[u8])] = &[
    CALLING_SOURCE,
    embedded_contract_file!("calling/platforms/shared_c_abi.omg"),
    embedded_contract_file!("calling/platforms/windows/x86_64/calling.omg"),
    embedded_contract_file!("calling/platforms/uefi/x86_64/calling.omg"),
    embedded_contract_file!("firmware/platforms/uefi/x86_64/tables.omg"),
    embedded_contract_file!("firmware/platforms/uefi/x86_64/session.omg"),
    embedded_contract_file!("firmware/platforms/uefi/x86_64/table_views.omg"),
    embedded_contract_file!("firmware/platforms/uefi/x86_64/handoff.omg"),
    embedded_contract_file!("entry/platforms/uefi/x86_64/entry.omg"),
];

pub(super) const fn contract_closure_sources(
    contract: ContractPackage,
) -> &'static [(&'static str, &'static [u8])] {
    match contract {
        ContractPackage::LinuxX86_64 => LINUX_X86_64_CLOSURE,
        ContractPackage::LinuxArm64 => LINUX_ARM64_CLOSURE,
        ContractPackage::LinuxRiscv64 => LINUX_RISCV64_CLOSURE,
        ContractPackage::MacosArm64 => MACOS_ARM64_CLOSURE,
        ContractPackage::IosArm64 => IOS_ARM64_CLOSURE,
        ContractPackage::IosArm64Simulator => IOS_ARM64_SIMULATOR_CLOSURE,
        ContractPackage::MacosX64 => MACOS_X86_64_CLOSURE,
        ContractPackage::WindowsX64 => WINDOWS_X86_64_CLOSURE,
        ContractPackage::WindowsArm64 => WINDOWS_ARM64_CLOSURE,
        ContractPackage::UefiX64 => UEFI_X86_64_CLOSURE,
        ContractPackage::Wasm32Wasi => WASM32_WASI_CLOSURE,
        ContractPackage::Wasm32Freestanding => WASM32_FREESTANDING_CLOSURE,
        ContractPackage::Wasm32WasiP2 => WASM32_WASI_P2_CLOSURE,
        ContractPackage::Wasm64Wasi => WASM64_WASI_CLOSURE,
        ContractPackage::Wasm64Freestanding => WASM64_FREESTANDING_CLOSURE,
        ContractPackage::AlphaBootstrap => ALPHA_BOOTSTRAP_CLOSURE,
    }
}

/// Virtual root under the verified toolchain library for compiler-supplied
/// target physical entry contracts when no resolved package supplies them.
/// It is disjoint from `core/` and from any ordinary package directory.
pub(crate) fn target_contract_root() -> Result<PathBuf, Vec<Diagnostic>> {
    Ok(super::bundled_omega_root()?.join(".target-entry-contracts"))
}

fn push_captured_file(
    entries: &mut Vec<(PathBuf, CapturedSourceNode)>,
    relative: &str,
    bytes: &[u8],
) {
    let path = PathBuf::from(relative);
    let mut ancestor = path.parent();
    while let Some(dir) = ancestor {
        if dir.as_os_str().is_empty() {
            break;
        }
        entries.push((dir.to_path_buf(), CapturedSourceNode::Directory));
        ancestor = dir.parent();
    }
    entries.push((
        path,
        CapturedSourceNode::File {
            bytes: build_consent::source_acquisition::capture::SlabBytes::from(bytes),
            executable: false,
        },
    ));
}

fn finalize_captured_entries(
    mut entries: Vec<(PathBuf, CapturedSourceNode)>,
) -> Vec<(PathBuf, CapturedSourceNode)> {
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    entries.dedup_by(|later, kept| {
        if later.0 == kept.0 {
            std::mem::swap(kept, later);
            true
        } else {
            false
        }
    });
    entries
}

const fn contract_bit(contract: ContractPackage) -> u16 {
    1u16 << match contract {
        ContractPackage::UefiX64 => 0,
        ContractPackage::MacosArm64 => 1,
        ContractPackage::MacosX64 => 2,
        ContractPackage::LinuxX86_64 => 3,
        ContractPackage::LinuxArm64 => 4,
        ContractPackage::WindowsX64 => 5,
        ContractPackage::WindowsArm64 => 6,
        ContractPackage::Wasm32Wasi => 7,
        ContractPackage::Wasm32Freestanding => 8,
        ContractPackage::Wasm32WasiP2 => 9,
        ContractPackage::Wasm64Wasi => 10,
        ContractPackage::Wasm64Freestanding => 11,
        ContractPackage::AlphaBootstrap => 12,
        ContractPackage::LinuxRiscv64 => 13,
        ContractPackage::IosArm64 => 14,
        ContractPackage::IosArm64Simulator => 15,
    }
}

fn embedded_target_contract_tree() -> Result<Arc<CapturedSourceTree>, Vec<Diagnostic>> {
    let built = EMBEDDED_TARGET_CONTRACT_TREE.get_or_init(|| {
        let mut entries = Vec::new();
        for contract in ALL_CONTRACT_PACKAGES {
            for &(relative, bytes) in contract_closure_sources(contract) {
                push_captured_file(&mut entries, relative, bytes);
            }
        }
        CapturedSourceTree::new(finalize_captured_entries(entries))
            .map(Arc::new)
            .map_err(|error| error.to_string())
    });
    built.as_ref().map(Arc::clone).map_err(|error| {
        vec![
            Diagnostic::error(format!(
                "cannot construct embedded target entry contract tree: {error}"
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

/// Find the unique resolved package whose captured sources supply the exact
/// physical entry contract closure for `contract`. Selection checks exact file
/// contents rather than package name or distribution directory path.
pub(super) fn package_entry_contract_supplier(
    inputs: &crate::PackageCompilationInputs,
    contract: ContractPackage,
) -> Result<Option<(semantic_vocabulary::PackageKeyIdentity, PathBuf)>, Vec<Diagnostic>> {
    let closure = contract_closure_sources(contract);
    // Captured roots use the host's separator. Spelling the members the same way
    // lets every probe use the capture's exact path index.
    let native_closure: Vec<(PathBuf, &[u8])> = closure
        .iter()
        .map(|&(relative, expected)| {
            (
                std::path::Path::new(relative).components().collect(),
                expected,
            )
        })
        .collect();
    let filesystem = inputs.source_filesystem();
    let mut matches = inputs.packages().filter(|(_, root)| {
        // Check target-specific `entry.omg` (the final closure member) first so
        // non-matching packages short-circuit on a single lookup without comparing
        // shared `calling/calling.omg` / `entry/entry_shapes.omg` files.
        native_closure
            .iter()
            .rev()
            .all(|(relative, expected)| filesystem.file_bytes_eq(&root.join(relative), expected))
    });
    match (matches.next(), matches.next()) {
        (None, None) => Ok(None),
        (Some((identity, root)), None) => Ok(Some((identity, root.to_owned()))),
        (Some(_), Some(_)) => Err(vec![
            Diagnostic::error(format!(
                "multiple resolved packages supply the {} physical entry contract",
                contract.contract_name()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]),
        (None, Some(_)) => unreachable!("an iterator cannot yield a second item without a first"),
    }
}

pub(crate) fn seed_entry_contracts(
    storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    packages: Option<&crate::PackageCompilationInputs>,
    bindings: &[ProductEntryBinding],
    has_target_selected_entry: bool,
    allow_non_entry_slots: bool,
) -> Result<(), Vec<Diagnostic>> {
    let mut contracts = Vec::new();
    let mut seen_contracts = 0u16;
    let mut push_contract = |contract: ContractPackage| {
        let bit = contract_bit(contract);
        if seen_contracts & bit == 0 {
            seen_contracts |= bit;
            contracts.push(contract);
        }
    };
    if has_target_selected_entry {
        // A default main or registered test gets its target after source assembly.
        for profile in target::TargetProfile::ALL {
            if let Some(contract) = profile.program_entry_slot().physical_contract_package {
                push_contract(contract);
            }
        }
    }
    for binding in bindings {
        match target::ProgramEntrySlots::resolve(&binding.slot) {
            Ok(slot) => {
                if let Some(contract) = slot.physical_contract_package {
                    push_contract(contract);
                }
            }
            Err(_) if allow_non_entry_slots => {
                // `BuildProduct::SharedLibrary` binds `PrivateCallbackSlot`
                // conformances via `Build::bind`; source compilation validates
                // every non-entry slot against the Product's declarations.
            }
            Err(error) => {
                return Err(vec![Diagnostic::error(error).with_refusal_kind(
                    diagnostics::BuildRefusalKind::SourceImportInvalid,
                )]);
            }
        }
    }
    if contracts.is_empty() {
        return Ok(());
    }
    let mut toolchain_contracts = Vec::new();
    for contract in contracts {
        let package_root = match packages {
            Some(inputs) => {
                package_entry_contract_supplier(inputs, contract)?.map(|(_, root)| root)
            }
            None => None,
        };
        if let Some(root) = package_root {
            imports.seed(
                root.join(contract.package_relative_source()),
                source_provenance::DependencyScope::Product,
            );
        } else {
            toolchain_contracts.push(contract);
        }
    }
    if !toolchain_contracts.is_empty() {
        let root = storage.admit_captured_installed_root(
            &target_contract_root()?,
            embedded_target_contract_tree()?,
            super::frontier::InstalledSourceKind::EntryContract,
        )?;
        for contract in toolchain_contracts {
            imports.seed(
                root.join(contract.package_relative_source()),
                source_provenance::DependencyScope::Product,
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BuildDeclarationKind, PackageCompilationInputs, PackageSourceBinding};

    fn captured_closure(
        contract: ContractPackage,
        extra: &[(&str, &str)],
    ) -> Arc<CapturedSourceTree> {
        let mut entries = Vec::new();
        for &(relative, bytes) in contract_closure_sources(contract) {
            push_captured_file(&mut entries, relative, bytes);
        }
        for &(relative, text) in extra {
            push_captured_file(&mut entries, relative, text.as_bytes());
        }
        Arc::new(CapturedSourceTree::new(finalize_captured_entries(entries)).unwrap())
    }

    // A supplier can provide one contract independently. A helper imported by
    // its ABI must be present even when no other target is installed.
    #[test]
    fn each_entry_contract_contains_its_local_imports() {
        for contract in ALL_CONTRACT_PACKAGES {
            let closure = contract_closure_sources(contract);
            for &(path, bytes) in closure {
                let module = source_syntax::parse_text(std::str::from_utf8(bytes).unwrap())
                    .unwrap_or_else(|error| panic!("cannot parse {path}: {error:?}"));
                for import in module.imports().filter(|import| import.package.is_none()) {
                    assert!(
                        closure
                            .iter()
                            .any(|&(member, _)| member == import.path.as_ref()),
                        "{}: {path} imports missing file {}",
                        contract.package_relative_source(),
                        import.path
                    );
                }
            }
        }
    }

    #[test]
    fn embedded_contract_closures_match_target_entry_digests() {
        for contract in ALL_CONTRACT_PACKAGES {
            let relative = contract.package_relative_source();
            let (_, bytes) = contract_closure_sources(contract)
                .iter()
                .copied()
                .find(|(path, _)| *path == relative)
                .unwrap();
            let digest = source_provenance::entry_contract_digest(
                contract.manifest_identity(),
                relative,
                bytes,
            );
            assert_eq!(
                digest,
                *target::entry_contract::exact_physical_contract_package_source_digest(contract)
                    .as_bytes()
            );
        }
    }

    fn test_abs_path(relative: &str) -> PathBuf {
        #[cfg(windows)]
        {
            PathBuf::from(format!("C:\\{}", relative.replace('/', "\\")))
        }
        #[cfg(not(windows))]
        {
            PathBuf::from(format!("/{relative}"))
        }
    }

    #[test]
    fn alternate_compatible_package_supplies_entry_contract_regardless_of_name_or_path() {
        let alt_root = test_abs_path("workspace/vendor/custom-os-rev2");
        let alt_id = semantic_vocabulary::PackageKeyIdentity::from_digest([41; 32]).unwrap();
        let inputs = PackageCompilationInputs::new(
            alt_id,
            BuildDeclarationKind::Package,
            vec![
                PackageSourceBinding::new(alt_id, "custom_os", alt_root.clone())
                    .with_captured_source(captured_closure(
                        ContractPackage::LinuxX86_64,
                        &[("console.omg", "public data CustomConsole {}")],
                    ))
                    .unwrap(),
            ],
            Vec::new(),
        )
        .unwrap();
        assert_eq!(
            package_entry_contract_supplier(&inputs, ContractPackage::LinuxX86_64).unwrap(),
            Some((alt_id, alt_root))
        );
        assert_eq!(
            package_entry_contract_supplier(&inputs, ContractPackage::MacosArm64).unwrap(),
            None
        );
    }

    #[test]
    fn modified_or_impostor_contract_closure_is_not_selected_and_competing_suppliers_refuse() {
        let impostor_root = test_abs_path("workspace/impostor/system");
        let impostor_id = semantic_vocabulary::PackageKeyIdentity::from_digest([42; 32]).unwrap();
        let impostor = PackageCompilationInputs::new(
            impostor_id,
            BuildDeclarationKind::Package,
            vec![
                PackageSourceBinding::new(impostor_id, "system", impostor_root)
                    .with_captured_source(captured_closure(
                        ContractPackage::LinuxX86_64,
                        &[("entry/entry_shapes.omg", "// tampered helper")],
                    ))
                    .unwrap(),
            ],
            Vec::new(),
        )
        .unwrap();
        assert_eq!(
            package_entry_contract_supplier(&impostor, ContractPackage::LinuxX86_64).unwrap(),
            None,
            "a package named `system` with a tampered contract closure must not be selected"
        );

        let first_id = semantic_vocabulary::PackageKeyIdentity::from_digest([43; 32]).unwrap();
        let second_id = semantic_vocabulary::PackageKeyIdentity::from_digest([44; 32]).unwrap();
        let competing = PackageCompilationInputs::new(
            first_id,
            BuildDeclarationKind::Package,
            vec![
                PackageSourceBinding::new(first_id, "os_a", test_abs_path("workspace/os-a"))
                    .with_captured_source(captured_closure(ContractPackage::LinuxX86_64, &[]))
                    .unwrap(),
                PackageSourceBinding::new(second_id, "os_b", test_abs_path("workspace/os-b"))
                    .with_captured_source(captured_closure(ContractPackage::LinuxX86_64, &[]))
                    .unwrap(),
            ],
            vec![crate::PackageDependencyBinding::new(
                first_id, "os_b", second_id,
            )],
        )
        .unwrap();
        assert!(
            package_entry_contract_supplier(&competing, ContractPackage::LinuxX86_64).is_err(),
            "two resolved packages supplying the same physical entry contract must refuse"
        );
    }

    #[test]
    fn repeated_embedded_entry_seeding_reuses_the_first_captured_namespace() {
        let root = test_abs_path("virtual/omega/.target-entry-contracts");
        let tree = embedded_target_contract_tree().unwrap();
        let tree_again = embedded_target_contract_tree().unwrap();
        assert!(Arc::ptr_eq(&tree, &tree_again));
        let mut storage = SourceStorage::default();
        let first = storage
            .admit_captured_installed_root(
                &root,
                Arc::clone(&tree),
                super::super::frontier::InstalledSourceKind::EntryContract,
            )
            .unwrap();
        let second = storage
            .admit_captured_installed_root(
                &root,
                tree,
                super::super::frontier::InstalledSourceKind::EntryContract,
            )
            .unwrap();
        assert_eq!(first, root);
        assert_eq!(second, root);
        assert!(storage.is_installed_source(&root.join("entry/platforms/linux/x86_64/entry.omg")));
        assert!(
            storage
                .filesystem
                .read_to_string(&root.join("entry/platforms/linux/x86_64/entry.omg"))
                .is_ok()
        );
    }
}

// Support data structures for pre-admitted target profiles, entry slots, and physical entry contract custody checks.

use diagnostics::{Diagnostic, DriverRefusalKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceEntrySlot {
    pub entry: semantic_vocabulary::ProgramEntrySourceContract, // Slot owner, name, schema, and arrival args.
    pub boundary_schema: Option<&'static str>, // Optional target-owned boundary trait path.
}

#[derive(Debug, Clone)]
pub struct SourceTarget {
    pub name: &'static str, // Canonical target profile name.
    pub entry: semantic_vocabulary::ProgramEntrySourceContract, // Primary entry slot contract.
    pub boundary_schema: Option<&'static str>, // Primary entry's boundary trait path, if physical.
    pub alternate_entries: Vec<SourceEntrySlot>, // Secondary entry slots admitted for this target.
    pub entry_contract: Option<SourceEntryContract>, // Custody record for physical entry source files.
    pub layout: Option<layout_plans::LayoutTargetFacts>, // Target data layout facts, if supplied.
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>, // Target address width carrier.
    pub cpu_feature_policies: Option<language_core::cpu_features::TargetCpuFeaturePolicies>, // Target CPU feature gate.
    pub numeric_support: language_core::float_operations::NumericTargetCapabilities, // Supported float ops.
}

impl SourceTarget {
    pub fn primary_entry_slot(&self) -> SourceEntrySlot {
        SourceEntrySlot {
            entry: self.entry,
            boundary_schema: self.boundary_schema,
        }
    }

    pub fn entry_slot_named(&self, slot_name: &str) -> Option<SourceEntrySlot> {
        if self.entry.slot_name == slot_name {
            return Some(self.primary_entry_slot());
        }
        self.alternate_entries
            .iter()
            .copied()
            .find(|slot| slot.entry.slot_name == slot_name)
    }

    pub fn entry_slot_for_binding(&self, binding_slot: &str) -> Option<SourceEntrySlot> {
        let semantic_vocabulary::ProgramEntrySlotName { owner, name } =
            semantic_vocabulary::ProgramEntrySlotName::parse(binding_slot)?;
        if owner != self.entry.owner {
            return None;
        }
        self.entry_slot_named(name)
    }

    pub fn owns_boundary_schema(&self, path: &str) -> bool {
        self.boundary_schema == Some(path)
            || self
                .alternate_entries
                .iter()
                .any(|slot| slot.boundary_schema == Some(path))
    }
}

#[derive(Debug, Clone)]
pub struct SourceEntryContract {
    pub manifest_identity: &'static str, // Target manifest identity folded into `source_digest`.
    pub relative_source: &'static str,   // Expected path relative to `installed_root`.
    pub package_owner: Option<semantic_vocabulary::PackageKeyIdentity>, // `None` for toolchain contracts.
    pub installed_root: Box<std::path::Path>, // Installed package root that must contain the file.
    pub source_digest: [u8; 32], // Exact content + manifest digest authenticating the file.
}

impl SourceEntryContract {
    // We pin package identity, installed root, relative path, Base stratum,
    // Product scope, origin/package pairing, and content digest together so a
    // Build-scoped copy or impostor file can never spoof a physical entry trait.
    pub(crate) fn owns(&self, file: &source_admission::SourceFile) -> bool {
        file.package_identity == self.package_owner
            && file.package_root == self.installed_root
            && file.path.strip_prefix(&file.package_root).ok()
                == Some(std::path::Path::new(self.relative_source))
            && file.resolution_stratum == source_admission::SourceResolutionStratum::Base
            && file.dependency_scope == source_provenance::DependencyScope::Product
            && matches!(
                (file.origin, file.package_identity),
                (source_admission::SourceOrigin::ToolchainContract, None)
                    | (source_admission::SourceOrigin::User, Some(_))
            )
            && source_provenance::entry_contract_digest(
                self.manifest_identity,
                self.relative_source,
                file.source.as_bytes(),
            ) == self.source_digest
    }

    pub(crate) fn owns_companion(
        &self,
        file: &source_admission::SourceFile,
        relative: &str,
    ) -> bool {
        file.package_identity == self.package_owner
            && file.package_root == self.installed_root
            && file.path.strip_prefix(&file.package_root).ok()
                == Some(std::path::Path::new(relative))
            && file.resolution_stratum == source_admission::SourceResolutionStratum::Base
            && file.dependency_scope == source_provenance::DependencyScope::Product
            && matches!(
                (file.origin, file.package_identity),
                (source_admission::SourceOrigin::ToolchainContract, None)
                    | (source_admission::SourceOrigin::User, Some(_))
            )
    }
}

pub(crate) fn target_named<'a>(
    targets: &'a [SourceTarget],
    name: &str,
) -> Result<&'a SourceTarget, Diagnostic> {
    targets
        .iter()
        .find(|target| target.name == name)
        .ok_or_else(|| {
            Diagnostic::error(format!("unknown target profile `{name}`"))
                .with_refusal_kind(DriverRefusalKind::UnknownTargetProfile)
        })
}

pub(crate) fn target_owner<'a>(
    targets: &'a [SourceTarget],
    owner: &str,
) -> Result<&'a SourceTarget, Diagnostic> {
    targets
        .iter()
        .find(|target| target.entry.owner == owner)
        .ok_or_else(|| {
            Diagnostic::error(format!("unknown target root-slot owner `{owner}`"))
                .with_refusal_kind(DriverRefusalKind::UnknownTargetProfile)
        })
}

#[cfg(test)]
mod tests {
    use super::SourceEntryContract;
    use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;

    #[test]
    fn entry_custody_requires_the_designated_package_file_and_product_occurrence() {
        let mut contract = SourceEntryContract {
            package_owner: None,
            installed_root: Box::from(std::path::Path::new("/installed/system")),
            manifest_identity: "target::entry",
            relative_source: "target/entry.omg",
            source_digest: source_provenance::entry_contract_digest(
                "target::entry",
                "target/entry.omg",
                b"contract",
            ),
        };
        let mut file = SourceFile {
            source_id: source_text::SourceId(0),
            path: contract
                .installed_root
                .join(contract.relative_source)
                .into_boxed_path(),
            package_root: contract.installed_root.clone(),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin: SourceOrigin::ToolchainContract,
            resolution_stratum: SourceResolutionStratum::Base,
            source: "contract".into(),
        };
        assert!(contract.owns(&file));
        file.origin = SourceOrigin::User;
        assert!(!contract.owns(&file));
        file.package_identity =
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap());
        assert!(!contract.owns(&file));
        contract.package_owner =
            Some(semantic_vocabulary::PackageKeyIdentity::from_digest([2; 32]).unwrap());
        assert!(!contract.owns(&file));
        contract.package_owner = file.package_identity;
        assert!(contract.owns(&file));
        file.package_root = std::path::Path::new("/dependency").into();
        file.path = file
            .package_root
            .join(contract.relative_source)
            .into_boxed_path();
        assert!(!contract.owns(&file));
        file.package_root = contract.installed_root.clone();
        file.path = file
            .package_root
            .join("impostor")
            .join(contract.relative_source)
            .into_boxed_path();
        assert!(!contract.owns(&file));
        file.path = file
            .package_root
            .join(contract.relative_source)
            .into_boxed_path();
        file.dependency_scope = DependencyScope::Build;
        assert!(!contract.owns(&file));
        file.dependency_scope = DependencyScope::Product;
        file.source = "changed".into();
        assert!(!contract.owns(&file));
    }
}

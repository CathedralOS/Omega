// Builds and validates the AArch64 ABI callee-saved preservation-storage catalog
// (`x19`..`x29` and low-64-bit `d8`..`d15`) for Linux, macOS, and Windows ARM64.

use register_model::{
    PreservationStorageCatalog, PreservationStorageCatalogValidationError,
    PreservationStorageGroup, PreservationStorageGroupId, RegisterViewId,
    ValidatedPhysicalRegisterModel, ValidatedPreservationStorageCatalog,
    validate_preservation_storage_catalog,
};
use target::NativeTarget;

use crate::register_model::{aarch64_preservation_convention_for_target, view_d, view_x};

// AAPCS64, Darwin, and Windows ARM64 all preserve x19..x29 and only the low
// 64-bit `d8`..`d15` halves of v8..v15 (19 * 8 = 152 bytes total).
const AARCH64_PRESERVATION_GROUPS: [(&str, RegisterViewId); 19] = [
    ("x19", view_x(19)),
    ("x20", view_x(20)),
    ("x21", view_x(21)),
    ("x22", view_x(22)),
    ("x23", view_x(23)),
    ("x24", view_x(24)),
    ("x25", view_x(25)),
    ("x26", view_x(26)),
    ("x27", view_x(27)),
    ("x28", view_x(28)),
    ("x29", view_x(29)),
    ("d8", view_d(8)),
    ("d9", view_d(9)),
    ("d10", view_d(10)),
    ("d11", view_d(11)),
    ("d12", view_d(12)),
    ("d13", view_d(13)),
    ("d14", view_d(14)),
    ("d15", view_d(15)),
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Aarch64PreservationStorageCatalogError {
    UnsupportedTarget,
    PhysicalRegisterModelMismatch,
    InvalidCatalog(PreservationStorageCatalogValidationError),
}

impl std::fmt::Display for Aarch64PreservationStorageCatalogError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "invalid AArch64 preservation-storage catalog: {self:?}"
        )
    }
}

impl std::error::Error for Aarch64PreservationStorageCatalogError {}

pub fn aarch64_preservation_storage_catalog(
    model: &ValidatedPhysicalRegisterModel,
    target: NativeTarget,
) -> Result<ValidatedPreservationStorageCatalog, Aarch64PreservationStorageCatalogError> {
    if model.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Aarch64PreservationStorageCatalogError::PhysicalRegisterModelMismatch);
    }
    if ![
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ]
    .contains(&target)
    {
        return Err(Aarch64PreservationStorageCatalogError::UnsupportedTarget);
    }
    let convention = aarch64_preservation_convention_for_target(model, target)
        .ok_or(Aarch64PreservationStorageCatalogError::UnsupportedTarget)?;
    let views = &model.model().views;
    let mut groups = Vec::with_capacity(AARCH64_PRESERVATION_GROUPS.len());
    for (index, &(name, view_id)) in AARCH64_PRESERVATION_GROUPS.iter().enumerate() {
        let view = &views[usize::from(view_id.0)];
        debug_assert_eq!(view.name.as_ref(), name);
        groups.push(PreservationStorageGroup {
            id: PreservationStorageGroupId(
                u16::try_from(index).expect("AArch64 preservation group id fits u16"),
            ),
            name: std::sync::Arc::clone(&view.name),
            storage_view: view.id,
            preserved_units: view.units.clone(),
            size_bytes: 8,
            alignment_bytes: 8,
        });
    }
    validate_preservation_storage_catalog(
        PreservationStorageCatalog {
            physical_register_model: model.identity(),
            convention: convention.name.clone(),
            groups,
        },
        model,
    )
    .map_err(Aarch64PreservationStorageCatalogError::InvalidCatalog)
}

#[cfg(test)]
mod tests {
    use super::{
        Aarch64PreservationStorageCatalogError, NativeTarget, ValidatedPhysicalRegisterModel,
        ValidatedPreservationStorageCatalog, aarch64_preservation_storage_catalog,
    };
    use crate::aarch64_physical_register_model;
    use register_model::validate_physical_register_model;
    use target::{Architecture, ObjectFormat};

    fn model() -> &'static ValidatedPhysicalRegisterModel {
        crate::validated_aarch64_physical_register_model()
    }

    fn assert_exact_groups(catalog: &ValidatedPreservationStorageCatalog) {
        let groups = &catalog.catalog().groups;
        assert_eq!(groups.len(), 19);
        assert_eq!(
            groups.iter().map(|group| &*group.name).collect::<Vec<_>>(),
            [
                "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "d8",
                "d9", "d10", "d11", "d12", "d13", "d14", "d15",
            ]
        );
        assert!(groups.iter().all(|group| {
            group.preserved_units.len() == 1 && group.size_bytes == 8 && group.alignment_bytes == 8
        }));
        assert_eq!(
            groups.iter().map(|group| group.size_bytes).sum::<u64>(),
            152
        );
    }

    #[test]
    fn aapcs_and_darwin_have_exact_distinct_catalogs() {
        let model = model();
        let aapcs =
            aarch64_preservation_storage_catalog(model, NativeTarget::linux_arm64()).unwrap();
        let darwin =
            aarch64_preservation_storage_catalog(model, NativeTarget::macos_arm64()).unwrap();
        assert_exact_groups(&aapcs);
        assert_exact_groups(&darwin);
        assert_eq!(&*aapcs.catalog().convention, "aapcs64");
        assert_eq!(&*darwin.catalog().convention, "darwin-aapcs64");
        assert_ne!(aapcs.identity(), darwin.identity());
        assert_eq!(aapcs.catalog().groups, darwin.catalog().groups);
    }

    #[test]
    fn vector_preservation_uses_only_d8_through_d15_low_halves() {
        let model = model();
        let catalog =
            aarch64_preservation_storage_catalog(model, NativeTarget::linux_arm64()).unwrap();
        for group in &catalog.catalog().groups[11..] {
            let index = group.name.trim_start_matches('d');
            let vector_register = model.model().view_named(&format!("q{index}")).unwrap();
            assert_eq!(group.preserved_units, vec![vector_register.units[0]]);
            assert!(!group.preserved_units.contains(&vector_register.units[1]));
        }
        let convention = model
            .model()
            .conventions
            .iter()
            .find(|row| &*row.name == "aapcs64")
            .unwrap();
        assert_eq!(
            catalog
                .catalog()
                .groups
                .iter()
                .flat_map(|group| group.preserved_units.iter().copied())
                .collect::<Vec<_>>(),
            convention.callee_saved
        );
    }

    #[test]
    fn exact_target_and_canonical_model_are_mandatory() {
        let model = model();
        assert_eq!(
            aarch64_preservation_storage_catalog(model, NativeTarget::linux_x64()),
            Err(Aarch64PreservationStorageCatalogError::UnsupportedTarget)
        );
        assert_eq!(
            aarch64_preservation_storage_catalog(
                model,
                NativeTarget {
                    architecture: Architecture::Aarch64,
                    object_format: ObjectFormat::Elf,
                    pointer_size: 4,
                    pointer_alignment: 4,
                },
            ),
            Err(Aarch64PreservationStorageCatalogError::UnsupportedTarget)
        );

        let mut changed = aarch64_physical_register_model();
        changed.units[0].name = format!("{}.changed", changed.units[0].name).into();
        let changed = validate_physical_register_model(changed).unwrap();
        assert_eq!(
            aarch64_preservation_storage_catalog(&changed, NativeTarget::linux_arm64()),
            Err(Aarch64PreservationStorageCatalogError::PhysicalRegisterModelMismatch)
        );
    }
}

// Defines and validates the x86-64 callee-saved preservation-storage catalog
// across System V AMD64 (`linux_x86_64`, `macos_x86_64`) and Microsoft x64.

use register_model::{
    PreservationStorageCatalog, PreservationStorageCatalogValidationError,
    PreservationStorageGroup, PreservationStorageGroupId, RegisterViewId,
    ValidatedPhysicalRegisterModel, ValidatedPreservationStorageCatalog,
    validate_preservation_storage_catalog,
};
use target::NativeTarget;

use crate::register_model::{
    VIEW_R12, VIEW_R13, VIEW_R14, VIEW_R15, VIEW_RBP, VIEW_RBX, VIEW_RDI, VIEW_RSI, VIEW_XMM0_BASE,
    x86_64_preservation_convention_for_target,
};

// System V AMD64 preserves 6 GPRs (48 bytes total); each GPR view coalesces its
// 4 physical sub-register units into one 8-byte, 8-byte-aligned save group.
const SYSTEM_V_GROUPS: [(&str, RegisterViewId, bool); 6] = [
    ("rbx", VIEW_RBX, false),
    ("rbp", VIEW_RBP, false),
    ("r12", VIEW_R12, false),
    ("r13", VIEW_R13, false),
    ("r14", VIEW_R14, false),
    ("r15", VIEW_R15, false),
];

// Microsoft x64 preserves 8 GPRs (adding `rsi`, `rdi`) plus 10 full 128-bit
// `xmm6`..`xmm15` registers (224 bytes total; XMM slots are 16-byte aligned).
const MICROSOFT_X64_GROUPS: [(&str, RegisterViewId, bool); 18] = [
    ("rbx", VIEW_RBX, false),
    ("rsi", VIEW_RSI, false),
    ("rdi", VIEW_RDI, false),
    ("rbp", VIEW_RBP, false),
    ("r12", VIEW_R12, false),
    ("r13", VIEW_R13, false),
    ("r14", VIEW_R14, false),
    ("r15", VIEW_R15, false),
    ("xmm6", RegisterViewId(VIEW_XMM0_BASE + 6), true),
    ("xmm7", RegisterViewId(VIEW_XMM0_BASE + 7), true),
    ("xmm8", RegisterViewId(VIEW_XMM0_BASE + 8), true),
    ("xmm9", RegisterViewId(VIEW_XMM0_BASE + 9), true),
    ("xmm10", RegisterViewId(VIEW_XMM0_BASE + 10), true),
    ("xmm11", RegisterViewId(VIEW_XMM0_BASE + 11), true),
    ("xmm12", RegisterViewId(VIEW_XMM0_BASE + 12), true),
    ("xmm13", RegisterViewId(VIEW_XMM0_BASE + 13), true),
    ("xmm14", RegisterViewId(VIEW_XMM0_BASE + 14), true),
    ("xmm15", RegisterViewId(VIEW_XMM0_BASE + 15), true),
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86_64PreservationStorageCatalogError {
    UnsupportedTarget,
    PhysicalRegisterModelMismatch,
    InvalidCatalog(PreservationStorageCatalogValidationError),
}

wire::invalid_error_display!(
    X86_64PreservationStorageCatalogError,
    "x86-64 preservation-storage catalog"
);

pub fn x86_64_preservation_storage_catalog(
    model: &ValidatedPhysicalRegisterModel,
    target: NativeTarget,
) -> Result<ValidatedPreservationStorageCatalog, X86_64PreservationStorageCatalogError> {
    if model.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64PreservationStorageCatalogError::PhysicalRegisterModelMismatch);
    }
    let group_specs: &[(&str, RegisterViewId, bool)] =
        if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
            &SYSTEM_V_GROUPS
        } else if target == NativeTarget::windows_x64() {
            &MICROSOFT_X64_GROUPS
        } else {
            return Err(X86_64PreservationStorageCatalogError::UnsupportedTarget);
        };
    let convention = x86_64_preservation_convention_for_target(model, target)
        .ok_or(X86_64PreservationStorageCatalogError::UnsupportedTarget)?;
    let views = &model.model().views;
    let mut groups = Vec::with_capacity(group_specs.len());
    for (index, &(name, view_id, vector)) in group_specs.iter().enumerate() {
        let view = &views[usize::from(view_id.0)];
        debug_assert_eq!(view.name, name);
        groups.push(PreservationStorageGroup {
            id: PreservationStorageGroupId(
                u16::try_from(index).expect("x86 preservation group id fits u16"),
            ),
            name: name.to_owned(),
            storage_view: view.id,
            preserved_units: view.units.clone(),
            size_bytes: if vector { 16 } else { 8 },
            alignment_bytes: if vector { 16 } else { 8 },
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
    .map_err(X86_64PreservationStorageCatalogError::InvalidCatalog)
}

#[cfg(test)]
mod tests {
    use super::{
        NativeTarget, ValidatedPhysicalRegisterModel, X86_64PreservationStorageCatalogError,
        x86_64_preservation_storage_catalog,
    };
    use crate::x86_64_physical_register_model;
    use register_model::{RegisterUnitId, validate_physical_register_model};
    use target::{Architecture, ObjectFormat};

    fn model() -> &'static ValidatedPhysicalRegisterModel {
        crate::validated_x86_64_physical_register_model()
    }

    #[test]
    fn system_v_catalog_coalesces_each_fragmented_gpr_into_one_group() {
        let model = model();
        let catalog =
            x86_64_preservation_storage_catalog(model, NativeTarget::linux_x64()).unwrap();
        let groups = &catalog.catalog().groups;
        assert_eq!(
            groups
                .iter()
                .map(|group| group.name.as_str())
                .collect::<Vec<_>>(),
            ["rbx", "rbp", "r12", "r13", "r14", "r15"]
        );
        assert_eq!(groups.len(), 6);
        assert!(groups.iter().all(|group| {
            group.preserved_units.len() == 4 && group.size_bytes == 8 && group.alignment_bytes == 8
        }));
        assert_eq!(
            groups
                .iter()
                .flat_map(|group| group.preserved_units.iter().copied())
                .collect::<Vec<_>>(),
            model.model().conventions[0].callee_saved
        );
        assert_eq!(groups.iter().map(|group| group.size_bytes).sum::<u64>(), 48);
    }

    #[test]
    fn microsoft_catalog_has_eight_gpr_and_ten_distinct_xmm_groups() {
        let model = model();
        let catalog =
            x86_64_preservation_storage_catalog(model, NativeTarget::windows_x64()).unwrap();
        let groups = &catalog.catalog().groups;
        assert_eq!(groups.len(), 18);
        assert_eq!(
            groups[..8]
                .iter()
                .map(|group| group.name.as_str())
                .collect::<Vec<_>>(),
            ["rbx", "rsi", "rdi", "rbp", "r12", "r13", "r14", "r15"]
        );
        assert_eq!(
            groups[8..]
                .iter()
                .map(|group| group.name.as_str())
                .collect::<Vec<_>>(),
            [
                "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14",
                "xmm15",
            ]
        );
        assert!(groups[..8].iter().all(|group| {
            group.preserved_units.len() == 4 && group.size_bytes == 8 && group.alignment_bytes == 8
        }));
        assert!(groups[8..].iter().all(|group| {
            group.preserved_units.len() == 1
                && group.size_bytes == 16
                && group.alignment_bytes == 16
        }));
        assert_eq!(
            groups.iter().map(|group| group.size_bytes).sum::<u64>(),
            224
        );
        let convention = model
            .model()
            .conventions
            .iter()
            .find(|row| row.name == "microsoft-x64")
            .unwrap();
        assert_eq!(
            groups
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
            x86_64_preservation_storage_catalog(model, NativeTarget::macos_arm64()),
            Err(X86_64PreservationStorageCatalogError::UnsupportedTarget)
        );
        assert_eq!(
            x86_64_preservation_storage_catalog(
                model,
                NativeTarget {
                    architecture: Architecture::X86_64,
                    object_format: ObjectFormat::Elf,
                    pointer_size: 4,
                    pointer_alignment: 4,
                },
            ),
            Err(X86_64PreservationStorageCatalogError::UnsupportedTarget)
        );

        let mut changed = x86_64_physical_register_model();
        changed.units[0].name.push_str(".changed");
        let changed = validate_physical_register_model(changed).unwrap();
        assert_eq!(
            x86_64_preservation_storage_catalog(&changed, NativeTarget::linux_x64()),
            Err(X86_64PreservationStorageCatalogError::PhysicalRegisterModelMismatch)
        );
    }

    #[test]
    fn convention_and_group_shape_are_identity_bound() {
        let model = model();
        let system_v =
            x86_64_preservation_storage_catalog(model, NativeTarget::linux_x64()).unwrap();
        let microsoft =
            x86_64_preservation_storage_catalog(model, NativeTarget::windows_x64()).unwrap();
        assert_ne!(system_v.identity(), microsoft.identity());
        assert_eq!(
            system_v.identity(),
            x86_64_preservation_storage_catalog(model, NativeTarget::linux_x64())
                .unwrap()
                .identity()
        );
        assert_eq!(
            system_v.identity(),
            x86_64_preservation_storage_catalog(model, NativeTarget::macos_x64())
                .unwrap()
                .identity()
        );
        assert_ne!(
            system_v.catalog().groups[0].preserved_units,
            vec![RegisterUnitId(u16::MAX)]
        );
    }
}

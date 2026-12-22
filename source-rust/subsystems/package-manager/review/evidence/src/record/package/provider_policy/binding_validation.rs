// Validation of closed provider bindings, target-specific foreign locators, and producer ownership.
use crate::record::PackagePolicyProviderBinding;
use crate::record::PackagePolicyProviderRow;
use crate::record::{
    PackagePolicyEvaluatedBindingProducer, PackageReviewForeignLocator, PackageReviewNominalOwner,
};
use target::TargetProfile;

impl PackagePolicyProviderBinding {
    // Validates bindings that appear in native inventories (only concrete
    // foreign mechanisms: `FunctionField`, `Import`, or evaluated Linux `Syscall`).
    pub(crate) fn validate_native(&self, target: TargetProfile) -> Result<(), &'static str> {
        match self {
            Self::FunctionField {
                target: selected,
                selector,
                producer,
            } if selected == target.identity().as_str() => {
                let table = &selector.table;
                let field = &selector.field;
                if table.requirement_identity.is_empty()
                    || table.requirement_application.is_empty()
                    || table.parameter_identity.is_empty()
                    || table.qualified_type.is_empty()
                    || table.source_revision.is_empty()
                    || field.member_identity.is_empty()
                    || field.owner_identity.is_empty()
                    || field.owner_application.is_empty()
                    || field.name.is_empty()
                    || field.qualified_type.is_empty()
                    || field.source_revision.is_empty()
                    || field.is_erased
                    || !field.case_identity.is_empty()
                {
                    return Err(
                        "function table binding lost its live record field or declared formal",
                    );
                }
                validate_producer(producer)
            }
            Self::Import {
                target: selected,
                producer,
                locator,
            } if selected == target.identity().as_str() => {
                validate_producer(producer)?;
                validate_locator(locator, target)
            }
            Self::Syscall {
                number,
                evaluated: Some(evaluated),
            } if evaluated.target == target.identity().as_str()
                && target.platform_family() == target::TargetPlatformFamily::Linux
                && u32::try_from(*number).is_ok() =>
            {
                validate_producer(&evaluated.producer)
            }
            Self::FunctionField { .. }
            | Self::Import { .. }
            | Self::Syscall { .. }
            | Self::CompilerIntrinsic { .. }
            | Self::CheckedAdapter { .. } => {
                Err("native inventory has an invalid target, coordinate or producer")
            }
        }
    }
    pub(super) fn validate_canonical_structure(
        &self,
        target: TargetProfile,
        row: &PackagePolicyProviderRow,
    ) -> Result<(), &'static str> {
        if row.compiler_intrinsic_execution.is_some()
            && !matches!(self, Self::CompilerIntrinsic { .. })
        {
            return Err("provider intrinsic execution is attached to another mechanism");
        }
        match self {
            Self::FunctionField { .. } => self.validate_native(target)?,
            Self::Import {
                target: binding_target,
                producer,
                locator,
            } => {
                if binding_target != target.identity().as_str() {
                    return Err("provider import changes selected target");
                }
                validate_producer(producer)?;
                validate_locator(locator, target)?;
            }
            Self::Syscall { number, evaluated } => {
                if u32::try_from(*number).is_err() {
                    return Err("provider syscall number does not fit its integer type");
                }
                if let Some(evaluated) = evaluated {
                    if evaluated.target != target.identity().as_str()
                        || target.platform_family() != target::TargetPlatformFamily::Linux
                    {
                        return Err("evaluated provider syscall has an invalid target or number");
                    }
                    validate_producer(&evaluated.producer)?;
                }
            }
            Self::CompilerIntrinsic { machine } => {
                if machine.is_empty() {
                    return Err("provider intrinsic lacks its overload identity");
                }
            }
            Self::CheckedAdapter {
                machine_identity,
                machine_package_identity,
            } => {
                if machine_identity.is_empty()
                    || !row.realization.as_ref().is_some_and(|realization| {
                        matches_owner(realization.owner, *machine_package_identity)
                    })
                {
                    return Err("provider adapter has inconsistent exact ownership");
                }
            }
        }
        Ok(())
    }
}

// Required names must be non-empty and NUL-free. An empty ELF version
// selects ordinary lookup. Wasm module and export names also require UTF-8.
fn validate_locator(
    locator: &PackageReviewForeignLocator,
    target: TargetProfile,
) -> Result<(), &'static str> {
    let valid = |bytes: &[u8]| !bytes.is_empty() && !bytes.contains(&0);
    let supported = match locator {
        PackageReviewForeignLocator::PeByName { library, export } => {
            target.imports_through_pe() && valid(library) && valid(export)
        }
        PackageReviewForeignLocator::PeByOrdinal { library, ordinal } => {
            target.imports_through_pe() && valid(library) && *ordinal != 0
        }
        PackageReviewForeignLocator::ElfVersioned {
            object,
            symbol,
            version,
        } => {
            matches!(target, TargetProfile::LinuxArm64 | TargetProfile::LinuxX64)
                && valid(object)
                && valid(symbol)
                && !version.contains(&0)
        }
        PackageReviewForeignLocator::MachODylibSymbol {
            install_name,
            symbol,
        } => {
            matches!(
                target,
                TargetProfile::MacosArm64
                    | TargetProfile::MacosX64
                    | TargetProfile::IosArm64
                    | TargetProfile::IosArm64Simulator
            ) && valid(install_name)
                && valid(symbol)
        }
        PackageReviewForeignLocator::WasmImport { module, name } => {
            target.is_wasm()
                && valid(module)
                && valid(name)
                && std::str::from_utf8(module).is_ok()
                && std::str::from_utf8(name).is_ok()
        }
    };
    if supported {
        Ok(())
    } else {
        Err("internal compiler error: provider locator has an invalid target or byte offset")
    }
}

fn validate_producer(producer: &PackagePolicyEvaluatedBindingProducer) -> Result<(), &'static str> {
    producer.declaration.validate_resolved()?;
    if producer.callable_identity.is_empty()
        || !matches_owner(producer.declaration.owner, producer.package)
    {
        return Err("evaluated provider binding has inconsistent producer ownership");
    }
    Ok(())
}

// Toolchain-owned declarations have no package key (`None`); package-owned
// declarations must match the exact `PackageKeyIdentity`.
pub(super) fn matches_owner(
    owner: PackageReviewNominalOwner,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> bool {
    match (owner, package) {
        (PackageReviewNominalOwner::Package(actual), Some(expected)) => actual == expected,
        (PackageReviewNominalOwner::ToolchainSource(_), None) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elf_review_preserves_global_and_versioned_lookup() {
        let locator = |object: &[u8], symbol: &[u8], version: &[u8]| {
            PackageReviewForeignLocator::ElfVersioned {
                object: object.to_vec(),
                symbol: symbol.to_vec(),
                version: version.to_vec(),
            }
        };
        let global = locator(b"libX11.so.6", b"XOpenDisplay", b"");
        let pinned = locator(b"libX11.so.6", b"XOpenDisplay", b"VERSION_1");
        assert_ne!(global, pinned);
        for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
            assert_eq!(validate_locator(&global, target), Ok(()));
            assert_eq!(validate_locator(&pinned, target), Ok(()));
            for invalid in [
                locator(b"", b"symbol", b""),
                locator(b"object", b"", b""),
                locator(b"object", b"symbol", b"bad\0version"),
            ] {
                assert!(validate_locator(&invalid, target).is_err());
            }
        }
        assert!(validate_locator(&global, TargetProfile::MacosArm64).is_err());
    }
}

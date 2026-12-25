// Projects deduplicated `TargetProfile` values and optional package entry-contract
// suppliers into `SourceTarget` descriptors before source closure begins.

use source_compiler::compile_product::source_targets::{
    SourceEntryContract, SourceEntrySlot, SourceTarget,
};
use std::path::PathBuf;

fn source_target(
    profile: target::TargetProfile,
    packages: Option<&crate::PackageCompilationInputs>,
    fallback_root: &std::path::Path,
) -> Result<SourceTarget, Vec<diagnostics::Diagnostic>> {
    let slot = profile.program_entry_slot();
    let alternate_entries = profile
        .alternate_entry_slot()
        .map(|alternate| SourceEntrySlot {
            entry: alternate.source_contract(),
            boundary_schema: alternate.boundary_schema,
        })
        .into_iter()
        .collect();
    let entry_contract = match slot.physical_contract_package {
        Some(contract) => {
            let (package_owner, installed_root): (
                Option<semantic_vocabulary::PackageKeyIdentity>,
                PathBuf,
            ) = match packages {
                Some(inputs) => {
                    match super::entry_contract_seed::package_entry_contract_supplier(
                        inputs, contract,
                    )? {
                        Some((identity, root)) => (Some(identity), root),
                        None => (None, fallback_root.to_owned()),
                    }
                }
                None => (None, fallback_root.to_owned()),
            };
            Some(SourceEntryContract {
                manifest_identity: contract.manifest_identity(),
                relative_source: contract.package_relative_source(),
                package_owner,
                installed_root: installed_root.into_boxed_path(),
                source_digest:
                    *target::entry_contract::exact_physical_contract_package_source_digest(contract)
                        .as_bytes(),
            })
        }
        None => None,
    };
    Ok(SourceTarget {
        name: profile.target_name(),
        entry: slot.source_contract(),
        boundary_schema: slot.boundary_schema,
        alternate_entries,
        entry_contract,
        layout: profile.layout_target_facts(),
        address_model: target::TargetSemantics::close_address_model(profile).map(|model| {
            semantic_vocabulary::ScalarAddressModel {
                target: profile.target_name().into(),
                carrier: model.carrier(),
                semantics_version: model.semantics_version(),
                commitment: model.commitment(),
            }
        }),
        cpu_feature_policies: None,
        numeric_support: profile.numeric_source_capabilities(),
    })
}

pub fn source_targets(
    packages: Option<&crate::PackageCompilationInputs>,
    profiles: &[target::TargetProfile],
) -> Result<Vec<SourceTarget>, Vec<diagnostics::Diagnostic>> {
    let fallback_root = super::entry_contract_seed::target_contract_root()?;
    let mut selected = Vec::with_capacity(profiles.len());
    for &profile in profiles {
        if !selected.contains(&profile) {
            selected.push(profile);
        }
    }
    selected
        .into_iter()
        .map(|profile| source_target(profile, packages, &fallback_root))
        .collect()
}

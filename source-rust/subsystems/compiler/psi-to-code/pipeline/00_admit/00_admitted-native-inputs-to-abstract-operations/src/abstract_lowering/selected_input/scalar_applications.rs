// Support module for `abstract_lowering::selected_input`: binds a completed `AdmittedScalarApplications` closure to a native execution scope after verifying artifact, target, carrier, address-model, provider, and demand compatibility.

use psi_scalar_applications::AdmittedScalarApplications;
use psi_target_layouts::{AdmittedTargetLayouts, TerminalTargetContext};

pub struct NativeScalarApplications<'request> {
    pub completed: &'request AdmittedScalarApplications,
}

impl<'request> NativeScalarApplications<'request> {
    pub(super) fn bind(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        profile: target::TargetProfile,
        targets: &TerminalTargetContext,
        layouts: &AdmittedTargetLayouts,
        plans: &build_providers::selections::SelectedProviderPlanFacts,
        scalar_providers: &[crate::abstract_lowering::SelectedProviderAdapter],
        scalar_demand: &[semantic_vocabulary::ScalarApplicationId],
        execution_machines: Option<&[semantic_vocabulary::MachineId]>,
    ) -> Result<&'request AdmittedScalarApplications, String> {
        let completed = self.completed;
        completed.require_product_formation()?;
        let primary = completed.primary();
        if completed.terminal() != artifact.view().identity()
            || primary.targets() != Some(targets)
            || primary.layouts() != Some(layouts)
        {
            return Err(
                "native scalar closure belongs to another artifact, target or layout selection"
                    .into(),
            );
        }
        let module = artifact.semantic_module();
        let check_machine = |row: &terminal_psi::TerminalMachine| -> Result<(), String> {
            if row.declaration.is_some() && !primary.admits_machine(module, row.id) {
                return Err("native execution reaches an authored body outside the completed scalar application closure".into());
            }
            Ok(())
        };
        match execution_machines {
            Some(selected) => selected.iter().try_for_each(|&machine| {
                check_machine(
                    module
                        .machine(machine)
                        .ok_or("native scalar selection references an unknown machine")?,
                )
            })?,
            None => module.machines.iter().try_for_each(check_machine)?,
        }
        // Every primary and supplemental target in the scalar closure must match the compiler's own carrier layout and closed address-model commitment so host-evaluated scalars cannot disagree with target lowering.
        for inputs in std::iter::once(primary).chain(completed.supplemental()) {
            let selected_target = inputs
                .targets()
                .ok_or("native scalar closure has no deployment selection")?
                .target();
            let profile = target::TargetProfile::from_canonical_target_name(selected_target)
                .map_err(|error| format!("scalar closure address-model target: {error:?}"))?;
            if inputs.carrier_layout()
                != profile
                    .native_realization()
                    .map(runtime_abi::target_carrier_layout)
            {
                return Err(format!(
                    "scalar closure for {} has different target carrier geometry",
                    selected_target
                ));
            }
            let Some(model) = inputs.address_model() else {
                continue;
            };
            let expected = target::TargetSemantics::close_address_model(profile)
                .ok_or("scalar closure requires an unavailable address model")?;
            if model.target.as_ref() != profile.target_name()
                || model.carrier != expected.carrier()
                || model.semantics_version != expected.semantics_version()
                || model.commitment != expected.commitment()
            {
                return Err(format!(
                    "scalar closure for {} has a different target address model",
                    selected_target,
                ));
            }
        }
        let providers = target_provider_admission::admit_selected_checked_providers(
            artifact.view(),
            profile.target_name(),
            plans,
        )?;
        if primary.providers() != &providers {
            return Err(
                "native scalar closure differs from exact provider installation custody".into(),
            );
        }
        let full_adapters = provider_admission::retain_selected_provider_adapters(plans)?;
        if scalar_providers
            .iter()
            .any(|adapter| !full_adapters.contains(adapter))
        {
            return Err("native local provider differs from the completed scalar selection".into());
        }
        for &application in scalar_demand {
            if completed.values().value(application).is_none() {
                return Err(format!(
                    "native execution requires uncompleted scalar application {application}"
                ));
            }
        }
        Ok(completed)
    }
}

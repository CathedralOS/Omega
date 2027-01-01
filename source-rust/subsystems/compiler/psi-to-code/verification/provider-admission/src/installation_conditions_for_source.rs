// Derive the conditional x86 installation requirements of a source build.
// No receiver decision is made here. A later admission checks the actual
// deployment against both intervals and the exact published configuration.
use build_providers::selections::SelectedProviderPlanFacts;
use installation_conditions::{
    BootstrapAssumptionInterval, BootstrapEnvironmentAssumption,
    InstallationEnvironmentAssumption as Condition, InterruptDeliveryInterval,
    X86InterruptDeliveryAssumption, X86InterruptDeliveryProfile,
};
use semantic_vocabulary::MachineId;
use wire::crypto::sha256::Sha256;

/// Canonical per-binder correspondence for independent deployment review.
/// Ordinals identify the registrar's static operands, never CPU vectors.
pub fn installed_completion_contract(
    module: &terminal_psi::TerminalModule,
    registration: &terminal_psi::TerminalInstalledInterruptRegistration,
) -> Result<String, String> {
    use terminal_semantics::plain_affine::completion_effects::{Location, Write, required};
    let mut cases = Vec::new();
    for callback in &registration.callbacks {
        let mut entries = module.machines.iter().filter(|body| {
            body.declaration.as_ref().is_some_and(|declaration| {
                declaration.same_identity_as(&module.identities, &callback.body, &module.identities)
            })
        });
        let (Some(body), None) = (entries.next(), entries.next()) else {
            return Err("completion policy has no unique installed entry".into());
        };
        if !body
            .structural_parameters
            .first()
            .is_some_and(|formal| formal.access == terminal_psi::StructuralAccess::Owned)
        {
            continue;
        }
        let writes = required(body)?;
        let statement = if writes.is_empty() {
            String::from("none")
        } else {
            writes
                .into_iter()
                .map(|Write(location, value)| match location {
                    Location::Port(port) => format!("out8({port},{value})"),
                    Location::Msr(index) => format!("wrmsr({index},{value})"),
                })
                .collect::<Vec<_>>()
                .join("+")
        };
        cases.push((callback.static_machine_ordinal, statement));
    }
    cases.sort_unstable_by_key(|row| row.0);
    if cases.is_empty() || cases.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("missing or ambiguous installed completion policy".into());
    }
    Ok(cases
        .into_iter()
        .map(|(slot, action)| format!("{slot}={action}"))
        .collect::<Vec<_>>()
        .join(","))
}

pub fn installation_conditions_for_source(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    profile: target::TargetProfile,
    entry: MachineId,
    plans: &SelectedProviderPlanFacts,
    grants: &[usize],
) -> Result<Vec<Condition>, String> {
    let module = artifact.module();
    let psi = artifact.identity();
    let providers = target_provider_admission::admit_selected_checked_providers(
        artifact,
        profile.target_name(),
        plans,
    )?;
    let calls =
        crate::selected_synchronous_call_graph(artifact, None, None, Some(&providers), profile)?;
    let closure = calls.from_root(entry)?;
    let mut accepted = Vec::new();
    for &index in grants {
        let plan = plans
            .plans()
            .get(index)
            .ok_or("unknown installation provider grant")?;
        for row in target_provider_admission::selected_provider_candidate_rows(plan, module)? {
            for position in row.candidate_positions {
                let candidate = &module.interfaces.provider_candidates[position];
                if providers.contains_candidate(candidate) {
                    accepted.push((candidate.boundary, candidate.candidate));
                }
            }
        }
    }
    accepted.sort_unstable();
    let mut requirements = Vec::new();
    for registration in &module.interfaces.installed_interrupt_registrations {
        if !closure
            .machines
            .iter()
            .any(|body| body.id == registration.machine)
        {
            continue;
        }
        let site = (registration.registrar_boundary, registration.machine);
        if calls.boundary_callee(site.0)? != Some(site.1)
            || accepted.iter().filter(|row| **row == site).count() != 1
        {
            return Err(format!(
                "installation {:?} in {:?} requires one root Build grant for the selected registrar {:?} and its external conditions",
                registration.operation, registration.machine, site.0,
            ));
        }
        let installation = registration.operation;
        let source = format!(
            "x86 static installation {:?} at {:?}, selected registrar {:?}",
            installation, registration.machine, registration.registrar_boundary,
        );
        let issuer = "conditional source requirement from the root Build grant";
        let mut bootstrap = BootstrapEnvironmentAssumption {
            psi,
            profile,
            entry,
            installation,
            interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
            environment_description_sha256: [0; 32],
            source_provenance: source.clone().into(),
            caller_provenance: issuer.into(),
        };
        let cases = installed_completion_contract(module, registration)?;
        let mut delivery = X86InterruptDeliveryAssumption {
            psi,
            profile,
            entry,
            installation,
            interval: InterruptDeliveryInterval::InstalledScopeLifetime,
            delivery: X86InterruptDeliveryProfile::ArchitecturalExceptionsAndExternalIrqs,
            environment_description_sha256: [0; 32],
            source_provenance: format!("{source}. During this installation the external routes and device mode must require exactly these completion commands by registrar operand, including empty cases: {cases}").into(),
            caller_provenance: issuer.into(),
        };
        let commitment = |statement: &str| {
            let mut hash = Sha256::new();
            hash.update(b"omega.installation.requirement.v1\0");
            hash.update(psi.program_fingerprint.as_bytes());
            hash.update(plans.identity_digest().as_bytes());
            hash.update(registration.slot_commitment);
            hash.update(entry.get().to_le_bytes());
            hash.update(registration.machine.get().to_le_bytes());
            hash.update(installation.get().to_le_bytes());
            hash.update(profile.target_name().as_bytes());
            hash.update([0]);
            hash.update(statement.as_bytes());
            hash.finalize()
        };
        bootstrap.environment_description_sha256 =
            commitment(Condition::Bootstrap(bootstrap.clone()).description());
        delivery.environment_description_sha256 =
            commitment(Condition::InterruptDelivery(delivery.clone()).description());
        requirements.push(Condition::Bootstrap(bootstrap));
        requirements.push(Condition::InterruptDelivery(delivery));
    }
    Ok(requirements)
}

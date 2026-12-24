// Role: binds and verifies the unique checked physical arrival adapter machine (`PhysicalProgramEntry`) for a settled program entry.

use super::ValidatedNativeProgramEntrySettlement;
use psi_publication_records::CheckedProgramEntryTerminalReceipt;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalProgramEntry {
    pub(crate) provider_selection: build_providers::selections::SelectedProviderClosureDigest, // Digest of the provider selection that supplied this adapter.
    artifact: terminal_codec::TerminalArtifactIdentity, // Canonical artifact identity owning the adapter machine.
    checked_entry: CheckedProgramEntryTerminalReceipt, // Checked program entry receipt paired with this adapter.
    calling_application: [u8; 32], // Commitment of the physical `BoundaryCallingApplication` verified at bind time.
    machine: MachineId,            // Concrete adapter machine invoked by the physical entry shell.
    parameter_formals: Vec<u32>, // Scalar-then-structural formal ordinals verified against `body.runtime_parameter_formals()`.
    candidate: terminal_psi::ProviderCandidateConformance, // Exact checked provider-candidate conformance row for `machine`.
}

impl PhysicalProgramEntry {
    pub const fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.checked_entry.terminal_psi_identity()
    }
    pub const fn machine(&self) -> MachineId {
        self.machine
    }

    pub fn parameter_formals(&self) -> &[u32] {
        &self.parameter_formals
    }

    pub(super) fn belongs_to(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        checked_entry: &CheckedProgramEntryTerminalReceipt,
        application: Option<&calling_conventions::BoundaryCallingApplication>,
    ) -> bool {
        self.artifact == artifact.manifest().identity()
            && self.checked_entry == *checked_entry
            && application
                .is_some_and(|application| application.commitment == self.calling_application)
    }

    pub(super) fn bind(
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        entry: &ValidatedNativeProgramEntrySettlement,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        adapters: &crate::SelectedProviderAdapters,
    ) -> Result<Self, String> {
        let module = artifact.semantic_module();
        let application = entry
            .physical_calling_application()
            .ok_or("physical adapter selected without a physical arrival contract")?;
        let target = entry.source().target_slot().owner.target_name();
        let target_prefix = format!("targets::{target}::");
        let requirement = &application.requirement_identity;
        let mut rows = adapters.rows().iter().filter(|row| {
            row.requirement_identity.as_ref() == requirement.as_str()
                || requirement
                    .strip_prefix(target_prefix.as_str())
                    .is_some_and(|local| row.requirement_identity.as_ref() == local)
        });
        let (Some(adapter), None) = (rows.next(), rows.next()) else {
            return Err("physical arrival requires exactly one selected checked adapter".into());
        };
        if module.program_entry_contract(target)?.entry != entry.checked_entry().terminal_entry() {
            return Err("physical arrival belongs to another program entry".into());
        }
        let plan = providers
            .plans()
            .iter()
            .find(|plan| {
                plan.target == target
                    && plan.provider_declaration.as_deref()
                        == Some(adapter.provider_declaration.as_ref())
                    && plan.identity_digest() == adapter.provider_plan_digest
            })
            .ok_or("physical adapter has no selected provider plan for this target")?;
        target_provider_admission::validate_selected_service_schemas(
            std::slice::from_ref(plan),
            module,
        )?;
        let projected = target_provider_admission::selected_checked_invocation_rows(
            std::slice::from_ref(plan),
            module,
        )?;
        let row = projected
            .iter()
            .find(|row| {
                plan.identity_text(row.row.requirement_identity)
                    == adapter.selected_requirement_identity.as_ref()
            })
            .ok_or("physical adapter lost its checked requirement row")?;
        let mut candidates = row
            .candidates
            .iter()
            .map(|candidate| candidate.conformance)
            .filter(|candidate| {
                module.identities.text(candidate.requirement_identity) == Some(requirement.as_str())
                    && module.identities.text(candidate.candidate_identity)
                        == Some(adapter.machine_identity.as_ref())
                    && module.calling_abi_identity(candidate.boundary).as_ref()
                        == Ok(&application.abi)
            });
        let candidate = candidates
            .next()
            .ok_or("physical adapter has no exact selected checked conformance")?;
        if candidates.next().is_some() {
            return Err("physical adapter selection is ambiguous".into());
        }
        let machine = candidate.candidate;
        let body = module
            .machine(machine)
            .ok_or("physical adapter body is absent")?;
        let boundary = module
            .boundary_machine(candidate.boundary)
            .ok_or("physical adapter requirement is absent")?;
        if boundary.scalar_parameters.len() != body.parameters.len()
            || boundary.structural_parameters.len() != body.structural_parameters.len()
        {
            return Err("physical adapter formals differ from its retained body".into());
        }
        if !boundary.has_valid_parameter_order()
            || boundary.parameter_order.len() != application.plan.plan().call.parameters.len()
        {
            return Err("physical adapter formals are not the complete arrival signature".into());
        }
        terminal_semantics::validate_empty_erased_invocation_inputs(module, machine)?;
        let parameter_formals = boundary
            .parameter_positions(terminal_psi::BoundaryParameterKind::Scalar)
            .chain(boundary.parameter_positions(terminal_psi::BoundaryParameterKind::Structural))
            .map(|position| u32::try_from(position).map_err(|_| "physical formal index overflows"))
            .collect::<Result<Vec<_>, _>>()?;
        if body.runtime_parameter_formals()? != parameter_formals {
            return Err(
                "physical adapter body changes the retained arrival parameter order".into(),
            );
        }
        Ok(Self {
            artifact: artifact.manifest().identity(),
            checked_entry: entry.checked_entry().clone(),
            provider_selection: adapters.selection_digest(),
            calling_application: application.commitment,
            machine,
            parameter_formals,
            candidate: candidate.clone(),
        })
    }
}

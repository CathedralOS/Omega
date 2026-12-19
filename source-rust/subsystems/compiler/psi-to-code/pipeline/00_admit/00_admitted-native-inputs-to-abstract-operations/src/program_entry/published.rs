// Support module for `program_entry` that nominates the published program's
// entry and plans its calling conventions against settled providers.
use super::{
    ProgramEntryCallingPlanRequest, SelectedCompilerProgramEntry, SelectedProgramEntryCallingPlans,
};
use declaration_scope::{DeclarationSelectionAuthority, ProductDeclarationScope};
use diagnostics::Diagnostic;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedEntryNomination {
    program: terminal_psi::TerminalPsiIdentity, // Identity of the published artifact this nomination came from.
    selected: SelectedCompilerProgramEntry, // Entry signature validated against the target slot (plans not yet attached).
    schema_declaration: terminal_psi::TerminalIdentityIndex, // Identity index of the entry's declaring service schema in `module.identities`.
}

impl PublishedEntryNomination {
    pub(crate) fn from_module(
        module: &terminal_psi::TerminalModule,
        program: terminal_psi::TerminalPsiIdentity,
        target: Option<target::TargetProfile>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let profile = target.unwrap_or_else(target::TargetProfile::host);
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        };
        let contract = module
            .program_entry_contract(profile.target_name())
            .map_err(&refuse)?;
        let declared = module
            .service_schema(contract.schema_declaration, contract.schema_application)
            .map_err(&refuse)?;
        let slot = profile
            .entry_slot_for_boundary_schema(
                declared.surface.identity_text(declared.surface.trait_name),
            )
            .unwrap_or_else(|| profile.program_entry_slot());
        let selected = SelectedCompilerProgramEntry::from_terminal(module, contract.entry, slot)?;
        Ok(Self {
            program,
            selected,
            schema_declaration: contract.schema_declaration,
        })
    }

    pub fn program(&self) -> terminal_psi::TerminalPsiIdentity {
        self.program
    }
    pub fn source_signature(&self) -> &program_entry_contracts::SelectedProgramEntrySignature {
        self.selected.source_signature()
    }
    pub fn schema_declaration(&self) -> terminal_psi::TerminalIdentityIndex {
        self.schema_declaration
    }
}

pub(crate) fn plan_published_entry_calling_conventions_with_analyses(
    nomination: &PublishedEntryNomination,
    artifact: &Arc<CanonicalTerminalArtifact>,
    providers: &build_providers::selections::SelectedProviderPlanFacts,
    requester: DeclarationCustody,
    permissions: Option<&ProductDeclarationScope>,
    shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
) -> Result<SelectedCompilerProgramEntry, Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
        ]
    };
    let selected = nomination.selected.clone();
    let slot = selected.source_signature().target_slot();
    let module = artifact.semantic_module();
    let contract = module
        .program_entry_contract(slot.owner.target_name())
        .map_err(refuse)?;
    let declared = module
        .service_schema(contract.schema_declaration, contract.schema_application)
        .map_err(refuse)?;
    let schema = build_providers::plans::ServiceSchema::from_declaration(std::sync::Arc::clone(
        &declared.surface,
    ));
    let declaring_schema = module
        .identities
        .text(contract.schema_declaration)
        .ok_or_else(|| refuse("entry schema lost its canonical declaration identity".into()))?;
    admit_entry_schema(slot, &schema, requester).map_err(refuse)?;
    let physical = slot
        .physical_arrival_requirement
        .ok_or_else(|| refuse("selected entry slot has no physical arrival requirement".into()))?;
    let semantic = requirement_identity(&declared.surface, slot.semantic_arrival_requirement)
        .map_err(refuse)?;
    let physical = requirement_identity(&declared.surface, physical).map_err(refuse)?;
    let authority = permissions.map(|scope| scope as &dyn DeclarationSelectionAuthority);
    let owner = schema
        .root_application_identity()
        .ok_or_else(|| refuse("entry schema has no exact root application identity".into()))?;
    let policy = super::entry_calling_policy(module, declaring_schema, owner).map_err(refuse)?;
    let admitted_providers =
        target_provider_admission::admit_selected_checked_providers_with_analyses(
            artifact.view(),
            slot.owner.target_name(),
            providers,
            shared_analyses.and_then(|access| access.get().ok()),
        )
        .map_err(refuse)?;
    let admission = build_model::admission::admit_compiler_evaluation(
        artifact.view(),
        slot.owner.target_name(),
        *policy
            .policy_declaration
            .as_ref()
            .map_err(|reason| refuse(reason.clone()))?,
        admitted_providers,
        requester,
        authority,
    )
    .map_err(refuse)?;
    let refuse_calling = |reason: String| {
        crate::calling_policy_plans::refuse_at_calling_declaration(
            artifact,
            contract.schema_declaration,
            reason,
        )
    };
    let plans = SelectedProgramEntryCallingPlans::evaluate_with_analyses(
        &crate::calling_policy_plans::CallingProgram::new(std::sync::Arc::clone(artifact)),
        ProgramEntryCallingPlanRequest {
            slot,
            schema,
            declaring_schema,
            semantic_requirement: semantic,
            physical_requirement: physical,
            physical_source_digest: contract.physical_source_digest,
            providers: providers.plans(),
            admission,
        },
        shared_analyses,
    )
    .map_err(refuse_calling)?;
    let mut entry = selected.with_calling_plans(plans)?;
    entry.bind_physical_adapter(module, providers.plans())?;
    Ok(entry)
}

fn requirement_identity<'surface>(
    surface: &'surface build_providers::plans::ServiceSurface,
    nominated: &str,
) -> Result<&'surface str, String> {
    let method = surface.entry_requirement(nominated)?;
    let identity = surface.identity_text(method.requirement_identity);
    if identity.is_empty() {
        return Err(format!(
            "entry requirement `{nominated}` lost its checked identity"
        ));
    }
    Ok(identity)
}

// Verifies that the published entry's schema trait belongs to the authenticated
// package or toolchain contract designated by `slot.boundary_schema`.
fn admit_entry_schema(
    slot: target::ProgramEntrySlotDeclaration,
    schema: &build_providers::plans::ServiceSchema,
    custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
) -> Result<(), String> {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    let owner = match custody {
        DeclarationCustody::Package(owner) => Some(owner),
        DeclarationCustody::ToolchainContract => None,
        DeclarationCustody::Toolchain
        | DeclarationCustody::UnownedUser
        | DeclarationCustody::Missing => {
            return Err("entry schema lacks authenticated contract custody".into());
        }
    };
    if schema.declaration.trait_package_identity != owner
        || slot.boundary_schema != Some(schema.identity_text(schema.declaration.trait_name))
    {
        return Err("published entry schema differs from the designated target declaration".into());
    }
    Ok(())
}

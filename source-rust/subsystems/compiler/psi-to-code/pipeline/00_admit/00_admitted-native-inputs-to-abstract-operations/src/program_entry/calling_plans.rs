// Support module for `program_entry` that evaluates the selected entry calling
// policy against its semantic and physical signatures and binds both to the
// target's storage contract.

use super::SelectedProgramEntryCallingPlans;
use crate::calling_policy_plans::CallingProgram;
use build_providers::plans::{
    BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise, ServiceCallingApplication,
    ServiceCallingPlan, ServiceSchema,
};
use program_entry_contracts::{
    ProgramEntryPhysicalContractPackageSourceDigest, ProgramEntryPhysicalContractPlan,
    SelectedProgramStorageEntryPlan,
};
use semantic_vocabulary::CallingSignatureId;
use terminal_psi::{CallingPolicyInstance, TerminalModule};

/// The checked program supplies the exact schema, requirement identities and
/// physical source commitment. Package permission remains a separate input.
pub struct ProgramEntryCallingPlanRequest<'source> {
    pub slot: target::ProgramEntrySlotDeclaration, // Target-owned entry slot governing schema and arrival roles.
    pub schema: ServiceSchema, // Declared service schema; populated with calling applications below.
    pub declaring_schema: &'source str, // Canonical source declaration identity for `schema`.
    pub semantic_requirement: &'source str, // Requirement identity for the logical entry continuation.
    pub physical_requirement: &'source str, // Requirement identity for the physical arrival handoff (equals semantic for UEFI).
    pub physical_source_digest: [u8; 32], // Source commitment verified against `slot.physical_contract_package`.
    pub providers: &'source [build_providers::plans::ProviderPlan], // Selected provider plans visible during policy evaluation.
    pub admission: crate::calling_policy_plans::TerminalCallingPolicyAdmission, // Authenticated evaluation grant for the calling policy.
}

pub fn entry_calling_policy<'module>(
    module: &'module TerminalModule,
    declaration: &str,
    owner: &str,
) -> Result<&'module CallingPolicyInstance, String> {
    let mut selected = None;
    for request in &module.interfaces.calling_policy_requests {
        if request
            .declaration
            .as_ref()
            .ok()
            .and_then(|identity| module.identities.text(*identity))
            != Some(declaration)
        {
            continue;
        }
        let instances = request
            .instances
            .as_ref()
            .map_err(|reasons| reasons.join("; "))?;
        for instance in instances {
            if module.identities.text(instance.declaring_application) != Some(owner) {
                continue;
            }
            if selected.replace(instance).is_some() {
                return Err(format!(
                    "entry schema `{owner}` has competing checked calling-policy instances"
                ));
            }
        }
    }
    selected.ok_or_else(|| format!(
        "no product route yet: entry schema `{owner}` has no calling policy in its accepted program",
    ))
}

fn signature(
    module: &TerminalModule,
    policy: &CallingPolicyInstance,
    requirement: &str,
) -> Result<CallingSignatureId, String> {
    let signatures = policy.signatures.as_ref().map_err(ToString::to_string)?;
    let mut selected = None;
    for &identity in signatures {
        let declaration = module
            .calling_abi_signature(identity)
            .ok_or("entry calling policy names an absent ABI declaration")?;
        if module.identities.text(declaration.requirement_identity) != Some(requirement) {
            continue;
        }
        if selected.replace(identity).is_some() {
            return Err(format!(
                "entry requirement `{requirement}` has competing checked calling signatures"
            ));
        }
    }
    selected.ok_or_else(|| format!(
        "no product route yet: entry requirement `{requirement}` has no checked calling signature",
    ))
}

impl SelectedProgramEntryCallingPlans {
    pub(crate) fn evaluate_with_analyses(
        program: &CallingProgram,
        request: ProgramEntryCallingPlanRequest<'_>,
        shared_analyses: Option<&crate::execution::CallAnalysesAccess<'_, '_>>,
    ) -> Result<Self, String> {
        let ProgramEntryCallingPlanRequest {
            slot,
            mut schema,
            declaring_schema,
            semantic_requirement,
            physical_requirement,
            physical_source_digest,
            providers,
            admission,
        } = request;
        let package = slot
            .physical_contract_package
            .ok_or("entry slot has no physical contract package")?;
        let source_digest = ProgramEntryPhysicalContractPackageSourceDigest::verify(
            package,
            physical_source_digest,
        )?;
        let owner = schema
            .root_application_identity()
            .ok_or("entry schema has no exact root application identity")?;
        let mut semantic_count = 0usize;
        let mut physical_count = 0usize;
        let mut physical_method_index = None;
        for (index, method) in schema.declaration.methods.iter().enumerate() {
            let requirement = schema.identity_text(method.requirement_identity);
            if requirement == semantic_requirement {
                semantic_count += 1;
            }
            if requirement == physical_requirement {
                physical_count += 1;
                physical_method_index = Some(index);
            }
        }
        if semantic_count != 1 {
            return Err(format!(
                "entry schema `{owner}` does not contain exactly one `{semantic_requirement}`"
            ));
        }
        let Some(physical_method_index) = physical_method_index.filter(|_| physical_count == 1)
        else {
            return Err(format!(
                "entry schema `{owner}` does not contain exactly one `{physical_requirement}`"
            ));
        };
        let module = program.artifact.semantic_module();
        if declaring_schema.is_empty() {
            return Err("entry schema has no canonical source declaration identity".into());
        }
        let policy = entry_calling_policy(module, declaring_schema, owner)?;
        // Direct physical entries (UEFI) arrive straight at the entry machine,
        // so semantic and physical signatures must coincide; hosted/storage
        // entries bridge through an adapter and require two distinct signatures.
        let is_direct_physical = slot.schema == target::ProgramEntrySchema::UefiPhysicalImage;
        let semantic = signature(module, policy, semantic_requirement)?;
        let physical = if physical_requirement == semantic_requirement {
            semantic
        } else {
            signature(module, policy, physical_requirement)?
        };
        if !is_direct_physical && semantic == physical {
            return Err("semantic and physical entry signatures must be distinct".into());
        }
        if is_direct_physical && semantic != physical {
            return Err(
                "direct physical entry must use one single physical arrival signature".into(),
            );
        }
        let target = slot.owner;
        let terminal = program
            .terminal_program()
            .map_err(|error| error.to_string())?;
        let analysis = match shared_analyses
            .and_then(|access| access.get().ok())
            .filter(|analyses| std::ptr::eq(analyses.module(), module))
        {
            Some(analyses) => {
                terminal.callable_analysis_with_shared(analyses, Some(admission.providers()))
            }
            None => terminal.callable_analysis(Some(admission.providers())),
        };
        let (semantic_calling_application, physical_calling_application) = if is_direct_physical {
            let physical_app =
                program.evaluate(&analysis, policy, target, physical, providers, admission)?;
            (physical_app.clone(), physical_app)
        } else {
            program.evaluate_pair(
                &analysis, policy, target, semantic, physical, providers, admission,
            )?
        };
        let direct_applications = [&physical_calling_application];
        let paired_applications = [&semantic_calling_application, &physical_calling_application];
        let applications: &[&calling_conventions::BoundaryCallingApplication] =
            if is_direct_physical {
                &direct_applications
            } else {
                &paired_applications
            };
        for &application in applications {
            // Host/firmware invokes the program entry directly without a trait
            // table, so an omitted dispatch-only lookup argument is illegal.
            if application.dispatch_only_formal.is_some() {
                return Err("a program entry cannot omit a table lookup argument".into());
            }
            let requirement = schema
                .declaration
                .identities
                .id_at(&application.requirement_identity)
                .ok_or("evaluated entry application names a requirement outside its schema")?;
            if schema.calling_application(&application.abi).is_some() {
                return Err("entry schema already contains this calling application".into());
            }
            schema.calling_applications.push(ServiceCallingApplication {
                requirement,
                abi: application.abi.clone(),
                plan: ServiceCallingPlan {
                    report_fingerprint: application.report_fingerprint,
                    commitment: BoundaryCallingPlanCommitment::from_digest(application.commitment),
                    promise: BoundaryCallingPlanPromise::from_digest(
                        application.plan.contract_commitment_digest(),
                    ),
                },
            });
        }
        let method = &schema.declaration.methods[physical_method_index];
        let parameters = method
            .parameter_type_identities
            .iter()
            .map(|identity| schema.identity_text(*identity).to_owned())
            .collect();
        let result = schema.identity_text(method.result_type_identity).to_owned();
        let physical_contract = ProgramEntryPhysicalContractPlan::new(
            slot,
            physical_requirement.to_owned(),
            source_digest,
            parameters,
            result,
            physical_calling_application
                .plan
                .contract_report_fingerprint(),
            physical_calling_application.plan.plan().clone(),
        )?;
        let storage_entry = SelectedProgramStorageEntryPlan::from_target_slot(
            slot,
            schema,
            semantic_requirement.to_owned(),
        )
        .map_err(|reason| reason.to_string())?
        .with_physical_contract(physical_contract)
        .map_err(|reason| reason.to_string())?;
        Ok(Self {
            semantic_calling_application,
            physical_calling_application,
            storage_entry,
        })
    }
}

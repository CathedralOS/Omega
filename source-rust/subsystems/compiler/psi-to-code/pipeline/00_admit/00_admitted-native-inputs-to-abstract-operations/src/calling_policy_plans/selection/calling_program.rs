// Support module for `calling_policy_plans`: defines `CallingProgram`, which materializes canonical calling storage and runs compiler-owned calling policies under a finite 100,000-unit semantic work budget.

use super::{CanonicalCallingSignature, TerminalCallingPolicyInvocation};
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity, TerminalStorageScheduleIdentity,
};
use calling_conventions::BoundaryCallingApplication;
use semantic_vocabulary::MachineId;
use terminal_codec::CanonicalTerminalArtifact;

const CALLING_EVALUATION_WORK: u64 = 100_000;

enum CallingStorageScope<'account> {
    Policy {
        entry: MachineId,
        account: &'account build_model::accounting::EvaluationInvocationAccount,
        admission: &'account super::TerminalCallingPolicyAdmission,
    },
    Description,
}

#[derive(Debug)]
pub struct CallingProgram {
    pub artifact: std::sync::Arc<CanonicalTerminalArtifact>,
    // Lazily computed once per `CallingProgram` and shared across every `materialize_storage` call.
    inhabitation: std::sync::OnceLock<
        Result<terminal_semantics::inhabitation::Inhabitation, std::sync::Arc<str>>,
    >,
}

// Identity is pointer equality on the shared artifact `Arc`, not deep structural comparison.
impl PartialEq for CallingProgram {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.artifact, &other.artifact)
    }
}

impl Eq for CallingProgram {}

impl CallingProgram {
    pub fn new(artifact: std::sync::Arc<CanonicalTerminalArtifact>) -> Self {
        Self {
            artifact,
            inhabitation: std::sync::OnceLock::new(),
        }
    }

    fn inhabitation(&self) -> Result<&terminal_semantics::inhabitation::Inhabitation, String> {
        self.inhabitation
            .get_or_init(|| {
                let contracts = terminal_semantics::inhabitation::TerminalContracts::new(
                    &self.artifact.semantic_module().types.structural_types,
                );
                terminal_semantics::inhabitation::Inhabitation::prepare(&contracts).map_err(
                    |error| {
                        std::sync::Arc::from(format!(
                            "calling result domain is malformed: {error:?}"
                        ))
                    },
                )
            })
            .as_ref()
            .map_err(|error| error.to_string())
    }
    /// The interpreter's view of this artifact. Build one view and one
    /// [`terminal_interpreter::TerminalCallableAnalysis`] per provider
    /// selection, and pass that analysis to every [`Self::evaluate`] under
    /// those providers, so the whole-program callable projection is built once
    /// rather than twice per policy.
    pub fn terminal_program(
        &self,
    ) -> Result<terminal_interpreter::TerminalProgram<'_>, psi_authorization::ArtifactTrustError>
    {
        terminal_interpreter::TerminalProgram::borrow_admitted(self.artifact.view())
    }

    pub fn evaluate(
        &self,
        analysis: &terminal_interpreter::TerminalCallableAnalysis<'_, '_>,
        policy: &terminal_psi::CallingPolicyInstance,
        target: target::TargetProfile,
        declaration: semantic_vocabulary::CallingSignatureId,
        providers: &[build_providers::plans::ProviderPlan],
        admission: super::TerminalCallingPolicyAdmission,
    ) -> Result<BoundaryCallingApplication, String> {
        let owner = self
            .artifact
            .semantic_module()
            .identities
            .text(policy.declaring_application)
            .ok_or("calling policy lost its exact declaring application")?;
        let policy = *policy.policy.as_ref().map_err(ToString::to_string)?;
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let limits = BuildEvaluationSponsorLimits::new(
            CALLING_EVALUATION_WORK,
            1,
            1,
            1,
            1_000_000,
            1_000_000,
            1_000_000,
            1_000_000,
        )
        .ok_or("invalid compiler calling-policy resource limits")?;
        let sponsor = BuildEvaluationSponsor::new_with_measurement(limits, measurement)
            .map_err(|error| error.to_string())?;
        let account = sponsor
            .begin_invocation(measurement, limits.work_budget())
            .map_err(|error| error.to_string())?;
        let selected =
            psi_target_layouts::terminal_target_context(self.artifact.view(), target.target_name());
        let selected_entry = selected
            .entry(
                selected.terminal_psi(),
                self.artifact.semantic_module(),
                policy,
            )
            .map_err(|error| format!("calling policy canonical selection: {error}"))?;
        admission.require_invocation(
            self.artifact.view(),
            target.target_name(),
            terminal_psi::TargetMachineCallable::Machine(selected_entry),
        )?;
        let abi = self
            .artifact
            .semantic_module()
            .calling_abi_signature(declaration)
            .ok_or("calling policy lost its exact declaration ABI")?
            .identity(&self.artifact.semantic_module().identities)?;
        let canonical = self.materialize_storage(
            &abi,
            target,
            CallingStorageScope::Policy {
                entry: selected_entry,
                account: &account,
                admission: &admission,
            },
            providers,
        )?;
        let (plan, dispatch_only, _) =
            super::execution::evaluate_terminal_calling_policy(TerminalCallingPolicyInvocation {
                artifact: &self.artifact,
                analysis,
                entry: policy,
                target,
                signature: &canonical.policy,
                account,
                admission,
            })?;
        canonical.validate_opaque_movements(&plan, dispatch_only)?;
        canonical.native_application_with_owner(&plan, dispatch_only, owner)
    }

    /// Evaluate two declarations against the same calling policy, target, and
    /// provider admission, hoisting layout admission, runtime supply admission,
    /// execution requirements, and scalar completion once across both calls.
    pub fn evaluate_pair(
        &self,
        analysis: &terminal_interpreter::TerminalCallableAnalysis<'_, '_>,
        policy: &terminal_psi::CallingPolicyInstance,
        target: target::TargetProfile,
        first: semantic_vocabulary::CallingSignatureId,
        second: semantic_vocabulary::CallingSignatureId,
        providers: &[build_providers::plans::ProviderPlan],
        admission: super::TerminalCallingPolicyAdmission,
    ) -> Result<(BoundaryCallingApplication, BoundaryCallingApplication), String> {
        let owner = self
            .artifact
            .semantic_module()
            .identities
            .text(policy.declaring_application)
            .ok_or("calling policy lost its exact declaring application")?;
        let policy = *policy.policy.as_ref().map_err(ToString::to_string)?;
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let limits = BuildEvaluationSponsorLimits::new(
            CALLING_EVALUATION_WORK,
            1,
            1,
            1,
            1_000_000,
            1_000_000,
            1_000_000,
            1_000_000,
        )
        .ok_or("invalid compiler calling-policy resource limits")?;
        let new_account =
            || -> Result<build_model::accounting::EvaluationInvocationAccount, String> {
                let sponsor = BuildEvaluationSponsor::new_with_measurement(limits, measurement)
                    .map_err(|error| error.to_string())?;
                sponsor
                    .begin_invocation(measurement, limits.work_budget())
                    .map_err(|error| error.to_string())
            };
        let setup_account = new_account()?;
        let mut setup_meter = build_model::work::sponsored_meter(setup_account, None)
            .map_err(|error| format!("calling policy work: {error:?}"))?;
        let selected =
            psi_target_layouts::terminal_target_context(self.artifact.view(), target.target_name());
        let selected_entry = selected
            .entry(
                selected.terminal_psi(),
                self.artifact.semantic_module(),
                policy,
            )
            .map_err(|error| format!("calling policy canonical selection: {error}"))?;
        let prepared = super::execution::prepare_terminal_calling_policy(
            &self.artifact,
            analysis,
            policy,
            target,
            &admission,
            &mut setup_meter,
        )?;
        let mut prior_execution: Option<(
            super::CallingPolicySignature,
            calling_conventions::ValidatedBoundaryEntryPlan,
            Option<u32>,
        )> = None;
        let mut run_one =
            |declaration: semantic_vocabulary::CallingSignatureId| -> Result<BoundaryCallingApplication, String> {
                let account = new_account()?;
                let abi = self
                    .artifact
                    .semantic_module()
                    .calling_abi_signature(declaration)
                    .ok_or("calling policy lost its exact declaration ABI")?
                    .identity(&self.artifact.semantic_module().identities)?;
                let canonical = self.materialize_storage(
                    &abi,
                    target,
                    CallingStorageScope::Policy {
                        entry: selected_entry,
                        account: &account,
                        admission: &admission,
                    },
                    providers,
                )?;
                let (plan, dispatch_only) = match prior_execution.as_ref() {
                    Some((prior_signature, prior_plan, prior_dispatch))
                        if *prior_signature == canonical.policy =>
                    {
                        (prior_plan.clone(), *prior_dispatch)
                    }
                    _ => {
                        let mut meter = build_model::work::sponsored_meter(account.clone(), None)
                            .map_err(|error| format!("calling policy work: {error:?}"))?;
                        let (plan, dispatch_only) =
                            prepared.execute(&canonical.policy, account, &mut meter)?;
                        prior_execution =
                            Some((canonical.policy.clone(), plan.clone(), dispatch_only));
                        (plan, dispatch_only)
                    }
                };
                canonical.validate_opaque_movements(&plan, dispatch_only)?;
                canonical.native_application_with_owner(&plan, dispatch_only, owner)
            };
        Ok((run_one(first)?, run_one(second)?))
    }

    /// Evaluate multiple policy requests that share the exact same calling
    /// policy machine, target, and admitted providers, hoisting
    /// `prepare_terminal_calling_policy` once across all requests while still
    /// enforcing every request's own admission and declaring owner.
    pub fn evaluate_shared_policy_requests(
        &self,
        analysis: &terminal_interpreter::TerminalCallableAnalysis<'_, '_>,
        policy: terminal_psi::TargetMachineCallable,
        target: target::TargetProfile,
        requests: &[(
            terminal_psi::TerminalIdentityIndex,
            &[semantic_vocabulary::CallingSignatureId],
            &super::TerminalCallingPolicyAdmission,
        )],
        providers: &[build_providers::plans::ProviderPlan],
    ) -> Result<Vec<Vec<BoundaryCallingApplication>>, (usize, String)> {
        let Some(&(_, _, first_admission)) = requests.first() else {
            return Ok(Vec::new());
        };
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let limits = BuildEvaluationSponsorLimits::new(
            CALLING_EVALUATION_WORK,
            1,
            1,
            1,
            1_000_000,
            1_000_000,
            1_000_000,
            1_000_000,
        )
        .ok_or_else(|| {
            (
                0,
                "invalid compiler calling-policy resource limits".to_owned(),
            )
        })?;
        let new_account =
            || -> Result<build_model::accounting::EvaluationInvocationAccount, String> {
                let sponsor = BuildEvaluationSponsor::new_with_measurement(limits, measurement)
                    .map_err(|error| error.to_string())?;
                sponsor
                    .begin_invocation(measurement, limits.work_budget())
                    .map_err(|error| error.to_string())
            };
        let setup_account = new_account().map_err(|err| (0, err))?;
        let mut setup_meter = build_model::work::sponsored_meter(setup_account, None)
            .map_err(|error| (0, format!("calling policy work: {error:?}")))?;
        let selected =
            psi_target_layouts::terminal_target_context(self.artifact.view(), target.target_name());
        let selected_entry = selected
            .entry(
                selected.terminal_psi(),
                self.artifact.semantic_module(),
                policy,
            )
            .map_err(|error| (0, format!("calling policy canonical selection: {error}")))?;
        let prepared = super::execution::prepare_terminal_calling_policy(
            &self.artifact,
            analysis,
            policy,
            target,
            first_admission,
            &mut setup_meter,
        )
        .map_err(|err| (0, err))?;
        let mut all_results = Vec::with_capacity(requests.len());
        let mut settled_by_signature: Vec<(
            super::CallingPolicySignature,
            calling_conventions::ValidatedBoundaryEntryPlan,
            Option<u32>,
        )> = Vec::new();
        for (req_pos, &(declaring_application, declarations, admission)) in
            requests.iter().enumerate()
        {
            let owner = self
                .artifact
                .semantic_module()
                .identities
                .text(declaring_application)
                .ok_or_else(|| {
                    (
                        req_pos,
                        "calling policy lost its exact declaring application".to_owned(),
                    )
                })?;
            admission
                .require_invocation(
                    self.artifact.view(),
                    target.target_name(),
                    terminal_psi::TargetMachineCallable::Machine(selected_entry),
                )
                .map_err(|err| (req_pos, err))?;
            let mut results = Vec::with_capacity(declarations.len());
            for &declaration in declarations {
                let account = new_account().map_err(|err| (req_pos, err))?;
                let abi = self
                    .artifact
                    .semantic_module()
                    .calling_abi_signature(declaration)
                    .ok_or_else(|| {
                        (
                            req_pos,
                            "calling policy lost its exact declaration ABI".to_owned(),
                        )
                    })?
                    .identity(&self.artifact.semantic_module().identities)
                    .map_err(|err| (req_pos, err))?;
                let canonical = self
                    .materialize_storage(
                        &abi,
                        target,
                        CallingStorageScope::Policy {
                            entry: selected_entry,
                            account: &account,
                            admission,
                        },
                        providers,
                    )
                    .map_err(|err| (req_pos, err))?;
                let (plan, dispatch_only) = if let Some((_, existing_plan, existing_dispatch)) =
                    settled_by_signature
                        .iter()
                        .find(|(existing_signature, _, _)| *existing_signature == canonical.policy)
                {
                    (existing_plan.clone(), *existing_dispatch)
                } else {
                    let mut meter = build_model::work::sponsored_meter(account.clone(), None)
                        .map_err(|error| (req_pos, format!("calling policy work: {error:?}")))?;
                    let (plan, dispatch_only) = prepared
                        .execute(&canonical.policy, account, &mut meter)
                        .map_err(|err| (req_pos, err))?;
                    settled_by_signature.push((
                        canonical.policy.clone(),
                        plan.clone(),
                        dispatch_only,
                    ));
                    (plan, dispatch_only)
                };
                canonical
                    .validate_opaque_movements(&plan, dispatch_only)
                    .map_err(|err| (req_pos, err))?;
                results.push(
                    canonical
                        .native_application_with_owner(&plan, dispatch_only, owner)
                        .map_err(|err| (req_pos, err))?,
                );
            }
            all_results.push(results);
        }
        Ok(all_results)
    }

    pub(crate) fn materialize_default(
        &self,
        declaration: &semantic_vocabulary::CallingAbiIdentity,
        target: target::TargetProfile,
    ) -> Result<CanonicalCallingSignature, String> {
        let row = self
            .artifact
            .semantic_module()
            .calling_abi_signature(declaration.id())
            .ok_or("default calling application has no published ABI declaration")?;
        if !row.default_eligible {
            return Err(
                "default calling application is outside the Product declaration census".into(),
            );
        }
        row.physical_owner.as_ref().map_err(ToString::to_string)?;
        self.materialize_storage(declaration, target, CallingStorageScope::Description, &[])
    }

    fn materialize_storage(
        &self,
        declaration: &semantic_vocabulary::CallingAbiIdentity,
        target: target::TargetProfile,
        scope: CallingStorageScope<'_>,
        providers: &[build_providers::plans::ProviderPlan],
    ) -> Result<CanonicalCallingSignature, String> {
        let demand = psi_scalar_applications::CallingAbiStorageDemand::new(
            self.artifact.view(),
            target.target_name(),
            declaration,
        )?;
        let inhabitation = self.inhabitation()?;
        let extents = self.storage_extents(&demand, target, scope, providers)?;
        let lookup = |application| {
            extents
                .iter()
                .find(|(identity, _)| *identity == application)
                .map(|(_, value)| *value)
                .ok_or(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                    application,
                ))
        };
        CanonicalCallingSignature::materialize(
            self.artifact.closed_module(),
            demand.declaration().id(),
            target,
            &lookup,
            Some(inhabitation),
        )
    }

    fn storage_extents(
        &self,
        demand: &psi_scalar_applications::CallingAbiStorageDemand,
        target: target::TargetProfile,
        scope: CallingStorageScope<'_>,
        providers: &[build_providers::plans::ProviderPlan],
    ) -> Result<Vec<(semantic_vocabulary::ScalarApplicationId, u64)>, String> {
        let mut extents = Vec::with_capacity(demand.applications().len());
        if !demand.applications().is_empty() {
            let default_providers;
            let providers = match &scope {
                CallingStorageScope::Policy { admission, .. } => admission.providers(),
                CallingStorageScope::Description => {
                    default_providers =
                        target_provider_admission::TerminalTargetProviderSelection::from_plans(
                            providers.to_vec(),
                            self.artifact.view(),
                        )?
                        .admit(self.artifact.view(), target.target_name())
                        .map_err(|error| format!("calling ABI scalar providers: {error}"))?;
                    &default_providers
                }
            };
            let (request, mut meter) = match scope {
                CallingStorageScope::Policy { entry, account, .. } => {
                    let declaration = self
                        .artifact
                        .view()
                        .module()
                        .scalars
                        .scalar_applications
                        .proof_scope
                        .callable_declaration(terminal_psi::TargetMachineCallable::Machine(entry))
                        .ok_or("calling policy entry has no exact checked proof declaration")?;
                    (
                        super::scalar_completion::CallingScalarScope::Invocation {
                            declaration,
                            applications: demand.applications(),
                        },
                        build_model::work::sponsored_meter(account.clone(), None)
                            .map_err(|error| format!("calling ABI scalar work: {error:?}"))?,
                    )
                }
                CallingStorageScope::Description => (
                    super::scalar_completion::CallingScalarScope::AbiStorage(demand),
                    build_model::work::unsponsored_meter(Some(CALLING_EVALUATION_WORK)),
                ),
            };
            let completed = super::scalar_completion::complete_calling_scalar_inputs(
                &self.artifact,
                target,
                request,
                providers,
                &mut meter,
            )?;
            for &application in demand.applications() {
                let value = match completed.values().value(application) {
                    Some(terminal_semantics::entry_values::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(value),
                        ..
                    }) => u64::try_from(value).map_err(|_| "calling ABI extent exceeds u64")?,
                    Some(terminal_semantics::entry_values::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Signed(value),
                        ..
                    }) => u64::try_from(value)
                        .map_err(|_| "calling ABI extent is negative or exceeds u64")?,
                    _ => return Err("calling ABI extent has no completed integer value".into()),
                };
                extents.push((application, value));
            }
        }
        Ok(extents)
    }
}

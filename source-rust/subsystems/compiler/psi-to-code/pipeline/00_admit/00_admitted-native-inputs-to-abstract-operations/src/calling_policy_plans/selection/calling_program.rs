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
        admission: &'account build_model::admission::AdmittedCompilerEvaluation,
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
                let contracts = terminal_semantics::inhabitation::TerminalContracts::from_slice(
                    &self.artifact.semantic_module().types.structural_types,
                );
                prepare_inhabitation(&contracts).map_err(|error| {
                    std::sync::Arc::from(format!("calling result domain is malformed: {error:?}"))
                })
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
        admission: build_model::admission::AdmittedCompilerEvaluation,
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
        admission: build_model::admission::AdmittedCompilerEvaluation,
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
            &build_model::admission::AdmittedCompilerEvaluation,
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
        let mut settled_by_signature = Vec::new();
        let execute =
            |signature: &super::CallingPolicySignature,
             account: build_model::accounting::EvaluationInvocationAccount| {
                let mut meter = build_model::work::sponsored_meter(account.clone(), None)
                    .map_err(|error| format!("calling policy work: {error:?}"))?;
                prepared.execute(signature, account, &mut meter)
            };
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
            let materialize = |&declaration: &semantic_vocabulary::CallingSignatureId| {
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
                Ok::<_, (usize, String)>((canonical, account))
            };
            // Keep materialization errors interleaved with execution errors and
            // reuse each distinct signature's settled execution across requests.
            let parallel = worker_budget::current_workers() > 1 && declarations.len() >= 4;
            let mut staged = Vec::new();
            if parallel {
                use worker_budget::prelude::*;
                staged = declarations.par_iter().map(&materialize).collect_vec();
                let mut distinct = Vec::new();
                for input in &staged {
                    let Ok((canonical, account)) = input else {
                        break;
                    };
                    if !settled_by_signature
                        .iter()
                        .any(|(signature, _)| *signature == canonical.policy)
                        && !distinct
                            .iter()
                            .any(|(signature, _)| *signature == &canonical.policy)
                    {
                        distinct.push((&canonical.policy, account.clone()));
                    }
                }
                let executions = distinct
                    .par_iter()
                    .map(|(signature, account)| execute(signature, account.clone()))
                    .collect_vec();
                for ((signature, _), result) in distinct.into_iter().zip(executions) {
                    settled_by_signature.push((signature.clone(), result));
                }
            }
            let mut staged = staged.into_iter();
            for declaration in declarations {
                let (canonical, account) = match staged.next() {
                    Some(result) => result?,
                    None => materialize(declaration)?,
                };
                let result = if let Some((_, result)) = settled_by_signature
                    .iter()
                    .find(|(signature, _)| *signature == canonical.policy)
                {
                    result
                } else {
                    let result = execute(&canonical.policy, account);
                    settled_by_signature.push((canonical.policy.clone(), result));
                    &settled_by_signature.last().expect("just settled").1
                };
                let (plan, dispatch_only) =
                    result.as_ref().map_err(|err| (req_pos, err.clone()))?;
                canonical
                    .validate_opaque_movements(plan, *dispatch_only)
                    .map_err(|err| (req_pos, err))?;
                results.push(
                    canonical
                        .native_application_with_owner(plan, *dispatch_only, owner)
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

// Extract owned edges in parallel. The fixed point must cover the complete
// family because a field can reference a type in any other chunk.
fn prepare_inhabitation(
    contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
) -> Result<terminal_semantics::inhabitation::Inhabitation, terminal_semantics::inhabitation::Error>
{
    use semantic_vocabulary::{Proposition, StructuralCaseId, StructuralTypeId};
    use terminal_semantics::inhabitation::{Inhabitation, TerminalContracts, TypeContracts};
    use worker_budget::prelude::*;
    let workers = worker_budget::current_workers();
    if workers <= 1 || contracts.len() < 256 {
        return Inhabitation::prepare(contracts);
    }

    type Field = (Option<usize>, StructuralTypeId);
    struct Chunk {
        offsets: Box<[usize]>,
        fields: Box<[Field]>,
    }
    struct PreparedContracts<'view> {
        source: &'view TerminalContracts<'view>,
        width: usize,
        chunks: &'view [Chunk],
    }
    impl TypeContracts for PreparedContracts<'_> {
        fn len(&self) -> usize {
            self.source.len()
        }
        fn type_id(&self, index: usize) -> StructuralTypeId {
            self.source.type_id(index)
        }
        fn requires(&self, index: usize) -> &[Proposition] {
            self.source.requires(index)
        }
        fn cases(&self, index: usize) -> Option<usize> {
            self.source.cases(index)
        }
        fn case_id(&self, index: usize, case: usize) -> Option<StructuralCaseId> {
            self.source.case_id(index, case)
        }
        fn visit_owned_fields(
            &self,
            index: usize,
            mut visit: impl FnMut(Option<usize>, StructuralTypeId),
        ) {
            let chunk = &self.chunks[index / self.width];
            let row = index % self.width;
            for &(case, child) in &chunk.fields[chunk.offsets[row]..chunk.offsets[row + 1]] {
                visit(case, child);
            }
        }
    }
    let width = contracts.len().div_ceil(workers).max(64);
    let chunks = (0..contracts.len().div_ceil(width))
        .into_par_iter()
        .map(|chunk| {
            let start = chunk * width;
            let end = (start + width).min(contracts.len());
            let mut offsets = Vec::with_capacity(end - start + 1);
            let mut fields = Vec::new();
            offsets.push(0);
            for index in start..end {
                contracts.visit_owned_fields(index, |case, child| fields.push((case, child)));
                offsets.push(fields.len());
            }
            Chunk {
                offsets: offsets.into(),
                fields: fields.into(),
            }
        })
        .collect_vec();
    Inhabitation::prepare(&PreparedContracts {
        source: contracts,
        width,
        chunks: &chunks,
    })
}

#[test]
fn inhabitation_crosses_worker_chunks_and_retains_first_missing_child() {
    use semantic_vocabulary::{Proposition, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };
    use terminal_semantics::inhabitation::{Error, Status, TerminalContracts};
    let id = |raw| StructuralTypeId::new(raw).unwrap();
    let mut declarations = (1..=300)
        .map(|raw| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(raw),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex::ABSENT,
                    relevance: Default::default(),
                    field_type: StructuralFieldType::Structural(id((raw + 1).min(300))),
                    inline_carrier: None,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        })
        .collect::<Vec<_>>();
    declarations[299].requires.push(Proposition::Falsehood);
    let run = |workers, rows: &[StructuralTypeDeclaration]| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                prepare_inhabitation(&TerminalContracts::from_slice(rows)).map(|proof| {
                    rows.iter()
                        .map(|row| proof.status(row.id))
                        .collect::<Vec<_>>()
                })
            })
    };
    assert_eq!(run(1, &declarations), Ok(vec![Status::ProvedEmpty; 300]));
    assert_eq!(run(16, &declarations), run(1, &declarations));
    declarations.retain(|row| row.id != id(70) && row.id != id(270));
    assert_eq!(run(1, &declarations), Err(Error::MissingType(id(70))));
    assert_eq!(run(16, &declarations), run(1, &declarations));
}

// Groups requested targets that share an opened `PlannedProduct` so each distinct product is staged, checked, or published once across its deployments.
use super::{
    BuildObserver, CompilationTargets, OpenedProduct, ProjectBuildMode, ProjectBuildRequest,
    attribute_error, output_error,
};
use artifacts::compile_timings::CompileTimings;
use compiler::stage_validators::NativeValidationError;
use diagnostics::Diagnostic;
use package_compilation::optimization_requests::OptimizationRollbackReceipt;
use project_build::{
    PlannedProduct, ProductStage, PublishedDeployment, RegisteredTestPlan, TestExecution,
};
use std::path::Path;
use std::rc::Rc;
use target::TargetProfile;

pub(super) struct SharedProductCheck<'a> {
    pub stage: ProductStage<'a>,
    pub deployments: Vec<TargetProfile>,
    pub checked: std::cell::OnceCell<Result<project_build::CheckedProduct, Vec<Diagnostic>>>, // Runs once on the first target and replays the result to siblings.
    pub shared_advisories_reported: std::cell::Cell<bool>, // Ensures shared advisories and Psi hooks fire once across all targets.
}

enum NativePublicationState<'a> {
    Pending {
        stage: Option<ProductStage<'a>>,
        deployments: Vec<TargetProfile>,
    },
    Published(Vec<(TargetProfile, PublishedDeployment<'a>)>),
    Failed(Vec<Diagnostic>),
}

/// Publish each distinct opened Product only when its targets reach native
/// compilation, releasing each deployment as soon as its target finishes.
pub(super) struct SharedNativePublication<'a> {
    state: std::cell::RefCell<NativePublicationState<'a>>,
}

impl<'a> SharedNativePublication<'a> {
    fn new(stage: ProductStage<'a>, deployments: Vec<TargetProfile>) -> Self {
        Self {
            state: std::cell::RefCell::new(NativePublicationState::Pending {
                stage: Some(stage),
                deployments,
            }),
        }
    }

    fn plan_registered_tests(
        &self,
        profile: TargetProfile,
        assumptions: &[installation_conditions::InstallationEnvironmentAssumption],
        execution: TestExecution,
        selection: &compiler::TestSelection,
        timings: &mut CompileTimings,
    ) -> Result<RegisteredTestPlan, Vec<Diagnostic>> {
        let state = self.state.borrow();
        let NativePublicationState::Pending {
            stage: Some(stage), ..
        } = &*state
        else {
            unreachable!("test planning runs before native publication")
        };
        stage.plan_registered_tests(profile, assumptions, execution, selection, timings)
    }

    pub(super) fn take_deployment(
        &self,
        timings_enabled: bool,
        planned: &'a PlannedProduct,
        profile: TargetProfile,
        usage: &mut project_build::DeclarationUsageAdvisories,
        observer: &mut impl BuildObserver,
    ) -> Result<PublishedDeployment<'a>, Vec<Diagnostic>> {
        let mut state = self.state.borrow_mut();
        if let NativePublicationState::Pending { stage, deployments } = &mut *state {
            let stage = stage
                .take()
                .expect("pending native publication retains its ProductStage");
            let mut advisories = Vec::new();
            let mut timings = if timings_enabled {
                CompileTimings::enabled()
            } else {
                CompileTimings::default()
            };
            observer.finish_interval("configure_product");
            let publication = observer.record_timeline("publish_product", || {
                stage.publish(&mut advisories, usage, &mut timings)
            });
            if timings_enabled {
                observer.on_phase_timings("Product (source)", &timings);
                observer.finish_interval("report_product");
            }
            match publication {
                Ok(publication) => {
                    observer.record_timeline("attribute_product_advisories", || {
                        planned.attribute_diagnostics(&mut advisories)
                    });
                    observer.on_target_advisories(&advisories);
                    observer.finish_interval("report_product_advisories");
                    let deployments = observer.record_timeline("prepare_native_program", || {
                        let built_deployments = publication.into_deployments(deployments);
                        std::mem::take(deployments)
                            .into_iter()
                            .zip(built_deployments)
                            .collect::<Vec<_>>()
                    });
                    *state = NativePublicationState::Published(deployments);
                }
                Err(errors) => {
                    *state = NativePublicationState::Failed(errors);
                }
            }
        }
        match &mut *state {
            NativePublicationState::Published(deployments) => {
                let deployment_index = deployments
                    .iter()
                    .position(|(target, _)| *target == profile)
                    .expect("prepared native deployment matches its requested target");
                Ok(deployments.swap_remove(deployment_index).1)
            }
            NativePublicationState::Failed(errors) => {
                Err(observer.record_timeline("copy_product_errors", || errors.clone()))
            }
            NativePublicationState::Pending { .. } => unreachable!(),
        }
    }
}

pub(super) enum PreparedProduct<'a> {
    BuildOutputs(Rc<ProductStage<'a>>),
    Psi(Rc<ProductStage<'a>>),
    Check(Rc<SharedProductCheck<'a>>),
    Native(Rc<SharedNativePublication<'a>>),
}

impl<'a> PreparedProduct<'a> {
    fn new(
        request: &ProjectBuildRequest,
        planned: &'a PlannedProduct,
        deployments: &[TargetProfile],
        owned_syntax: Option<project_build::SourceSyntax>,
    ) -> Result<(Vec<Self>, Option<OptimizationRollbackReceipt>), Vec<Diagnostic>> {
        let mut stage = planned.product_stage(deployments)?;
        if let Some(syntax) = owned_syntax {
            stage = stage.with_owned_syntax(syntax);
        }
        if matches!(
            request.mode,
            ProjectBuildMode::Check {
                floor_only: true,
                ..
            }
        ) {
            stage.set_automatic_discharge(project_build::AutomaticDischargeMode::FloorOnly);
        }
        let package_check = matches!(request.mode, ProjectBuildMode::Build)
            && matches!(
                planned.evaluated().configuration.project_declaration,
                Some(package_compilation::build_declarations::BuildDeclaration::Package(_))
            );
        if (stage.artifact_only() || package_check) && !request.optimization_rollback.is_empty() {
            return Err(vec![
                Diagnostic::error("optimization rollback requires a Psi or native product")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let rollback = stage.apply_rollback(&request.optimization_rollback);
        let products = if stage.artifact_only() {
            let stage = Rc::new(stage);
            deployments
                .iter()
                .map(|_| Self::BuildOutputs(Rc::clone(&stage)))
                .collect()
        } else if matches!(request.mode, ProjectBuildMode::EmitPsi { .. }) {
            let stage = Rc::new(stage);
            deployments
                .iter()
                .map(|_| Self::Psi(Rc::clone(&stage)))
                .collect()
        } else if matches!(request.mode, ProjectBuildMode::Check { .. }) || package_check {
            let shared = Rc::new(SharedProductCheck {
                stage,
                deployments: deployments.to_vec(),
                checked: std::cell::OnceCell::new(),
                shared_advisories_reported: std::cell::Cell::new(false),
            });
            deployments
                .iter()
                .map(|_| Self::Check(Rc::clone(&shared)))
                .collect()
        } else {
            let shared = Rc::new(SharedNativePublication::new(stage, deployments.to_vec()));
            deployments
                .iter()
                .map(|_| Self::Native(Rc::clone(&shared)))
                .collect()
        };
        Ok((products, rollback))
    }

    fn plan_registered_tests(
        &self,
        profile: TargetProfile,
        assumptions: &[installation_conditions::InstallationEnvironmentAssumption],
        execution: TestExecution,
        selection: &compiler::TestSelection,
        timings: &mut CompileTimings,
    ) -> Result<RegisteredTestPlan, Vec<Diagnostic>> {
        match self {
            Self::BuildOutputs(stage) | Self::Psi(stage) => {
                stage.plan_registered_tests(profile, assumptions, execution, selection, timings)
            }
            Self::Check(shared) => shared.stage.plan_registered_tests(
                profile,
                assumptions,
                execution,
                selection,
                timings,
            ),
            Self::Native(shared) => {
                shared.plan_registered_tests(profile, assumptions, execution, selection, timings)
            }
        }
    }
}

pub(super) struct PreparedTarget<'a> {
    pub planned: &'a PlannedProduct,
    pub product: PreparedProduct<'a>,
    pub profile: TargetProfile,
    pub directory: &'a Path,
    pub rollback: Option<OptimizationRollbackReceipt>,
    pub tests: RegisteredTestPlan,
}

type TargetResult<'a> = (
    TargetProfile,
    Result<PreparedTarget<'a>, NativeValidationError>,
);

struct ProductOutputs<'a> {
    planned: &'a PlannedProduct,
    outputs: Vec<(usize, TargetProfile, &'a Path)>,
}

pub(super) fn prepare_targets<'a>(
    request: &ProjectBuildRequest,
    plans: Option<&'a OpenedProduct>,
    mut owned_syntax: Vec<(usize, project_build::SourceSyntax)>,
    targets: &CompilationTargets<'a>,
    test_timings: &mut CompileTimings,
) -> Vec<TargetResult<'a>> {
    let all_tests = compiler::TestSelection::default();
    let test_selection = request
        .test_selection
        .as_ref()
        .or(request.compare_tests.then_some(&all_tests));
    let mut prepared: Vec<_> = targets.profiles.iter().map(|_| None).collect();
    let mut products = Vec::<ProductOutputs<'_>>::new();
    for (index, (&profile, lease)) in targets.profiles.iter().zip(targets.leases).enumerate() {
        let selected = (|| {
            let directory = lease.as_ref().map_err(output_error)?.directory();
            let plans = plans
                .expect("an acquired target lease opens a Product")
                .as_ref()
                .map_err(Clone::clone)?;
            Ok::<_, NativeValidationError>((directory, plans.select(profile)?))
        })();
        match selected {
            Ok((directory, planned)) => {
                let output = (index, profile, directory);
                // Deduplicate by `PlannedProduct` identity so targets sharing one opened plan share one `ProductStage`.
                if let Some(group) = products
                    .iter_mut()
                    .find(|group| std::ptr::eq(group.planned, planned))
                {
                    group.outputs.push(output);
                } else {
                    products.push(ProductOutputs {
                        planned,
                        outputs: vec![output],
                    });
                }
            }
            Err(error) => prepared[index] = Some((profile, Err(error))),
        }
    }

    for ProductOutputs {
        planned,
        mut outputs,
    } in products
    {
        let owned_deployments;
        let deployments = if matches!(request.mode, ProjectBuildMode::EmitPsi { .. }) {
            // Each independently opened plan must agree on the complete portable artifact.
            outputs.truncate(1);
            targets.profiles
        } else {
            owned_deployments = outputs
                .iter()
                .map(|&(_, profile, _)| profile)
                .collect::<Vec<_>>();
            &owned_deployments
        };
        let planned_key = (planned as *const PlannedProduct) as usize;
        let syntax = owned_syntax
            .iter()
            .position(|(key, _)| *key == planned_key)
            .map(|position| owned_syntax.swap_remove(position).1);
        let (products, rollback) = match PreparedProduct::new(request, planned, deployments, syntax)
        {
            Ok(prepared) => prepared,
            Err(errors) => {
                for (index, profile, _) in outputs {
                    prepared[index] = Some((
                        profile,
                        Err(attribute_error(planned, errors.clone().into())),
                    ));
                }
                continue;
            }
        };
        for ((index, profile, directory), product) in outputs.into_iter().zip(products) {
            let target = (|| {
                let tests = if let Some(selection) =
                    test_selection.filter(|_| matches!(request.mode, ProjectBuildMode::Build))
                {
                    let execution = if request.compare_tests {
                        TestExecution::Compare
                    } else {
                        TestExecution::Available
                    };
                    product
                        .plan_registered_tests(
                            profile,
                            &request.installation_assumptions,
                            execution,
                            selection,
                            test_timings,
                        )?
                        .with_psi_work_budget(request.test_psi_work_budget)
                } else {
                    RegisteredTestPlan::default()
                };
                Ok(PreparedTarget {
                    planned,
                    product,
                    profile,
                    directory,
                    rollback: rollback.clone(),
                    tests,
                })
            })();
            prepared[index] = Some((
                profile,
                target.map_err(|error| attribute_error(planned, error)),
            ));
        }
    }
    prepared.into_iter().flatten().collect()
}

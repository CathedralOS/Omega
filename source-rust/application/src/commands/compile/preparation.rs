//! Prepare each distinct opened Product once, then plan its exact requested outputs.
use super::{
    CompilationTargets, OpenedProduct, Timeline, attribute_error, output_error, print_advisories,
    print_phases,
};
use crate::arguments::CompileArguments;
use artifacts::compile_timings::CompileTimings;
use compiler::stage_validators::NativeValidationError;
use diagnostics::Diagnostic;
use optimization_requests::OptimizationRollbackReceipt;
use project_build::{
    PlannedProduct, ProductStage, PublishedDeployment, RegisteredTestPlan, TestExecution,
};
use std::path::Path;
use std::rc::Rc;
use target::TargetProfile;

pub(super) struct SharedProductCheck<'a> {
    pub stage: ProductStage<'a>,
    pub deployments: Vec<TargetProfile>,
    pub checked: std::cell::OnceCell<Result<project_build::CheckedProduct, Vec<Diagnostic>>>,
    pub shared_advisories_reported: std::cell::Cell<bool>,
}

pub(super) enum PreparedProduct<'a> {
    BuildOutputs(Rc<ProductStage<'a>>),
    Psi(Rc<ProductStage<'a>>),
    Check(Rc<SharedProductCheck<'a>>),
    Native(Box<PublishedDeployment<'a>>),
}

impl<'a> PreparedProduct<'a> {
    fn new(
        arguments: &CompileArguments,
        planned: &'a PlannedProduct,
        deployments: &[TargetProfile],
        usage: &mut project_build::DeclarationUsageAdvisories,
        timeline: &std::cell::RefCell<Timeline>,
    ) -> Result<(Vec<Self>, Option<OptimizationRollbackReceipt>), Vec<Diagnostic>> {
        let mut stage = planned.product_stage(deployments)?;
        if arguments.floor_only {
            stage.set_automatic_discharge(project_build::AutomaticDischargeMode::FloorOnly);
        }
        let rollback = stage.apply_rollback(&arguments.optimization_rollback);
        let products = if stage.artifact_only() {
            let stage = Rc::new(stage);
            deployments
                .iter()
                .map(|_| Self::BuildOutputs(Rc::clone(&stage)))
                .collect()
        } else if arguments.emit_psi.is_some() {
            let stage = Rc::new(stage);
            deployments
                .iter()
                .map(|_| Self::Psi(Rc::clone(&stage)))
                .collect()
        } else if arguments.check_only
            || matches!(
                planned.evaluated().configuration.project_declaration,
                Some(build_declarations::BuildDeclaration::Package(_))
            )
        {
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
            let mut advisories = Vec::new();
            let mut timings = if arguments.timings {
                CompileTimings::enabled()
            } else {
                CompileTimings::default()
            };
            let publication = stage.publish(&mut advisories, usage, &mut timings);
            if arguments.timings {
                print_phases("Product (source)", &timings);
            }
            let publication = publication?;
            print_advisories(planned, &mut advisories);
            timeline
                .borrow_mut()
                .record("prepare_native_program", || {
                    publication.into_deployments(deployments)
                })
                .into_iter()
                .map(|target| Self::Native(Box::new(target)))
                .collect()
        };
        Ok((products, rollback))
    }

    fn stage(&self) -> &ProductStage<'a> {
        match self {
            Self::BuildOutputs(stage) | Self::Psi(stage) => stage,
            Self::Check(shared) => &shared.stage,
            Self::Native(deployment) => deployment.stage(),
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
    arguments: &CompileArguments,
    plans: Option<&'a OpenedProduct>,
    targets: &CompilationTargets<'a>,
    usage: &mut project_build::DeclarationUsageAdvisories,
) -> Vec<TargetResult<'a>> {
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
        let deployments: Vec<_> = outputs.iter().map(|&(_, profile, _)| profile).collect();
        let deployments = if arguments.emit_psi.is_some() {
            // Each independently opened plan must agree on the complete portable artifact.
            outputs.truncate(1);
            targets.profiles
        } else {
            &deployments
        };
        let (products, rollback) =
            match PreparedProduct::new(arguments, planned, deployments, usage, targets.timeline) {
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
                let tests = if arguments.check_only || arguments.emit_psi.is_some() {
                    RegisteredTestPlan::default()
                } else {
                    let execution = if arguments.compare_tests {
                        TestExecution::Compare
                    } else {
                        TestExecution::Available
                    };
                    product.stage().plan_registered_tests(
                        profile,
                        &arguments.installation_assumptions,
                        execution,
                    )?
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

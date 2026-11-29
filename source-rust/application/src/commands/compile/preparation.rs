//! Prepare each distinct opened Product once, then plan its exact requested outputs.
use super::{
    CompilationTargets, OpenedProduct, attribute_error, output_error, print_advisories,
    print_phases,
};
use crate::arguments::CompileArguments;
use artifacts::compile_timings::CompileTimings;
use compiler::stage_validators::NativeValidationError;
use diagnostics::Diagnostic;
use optimization_requests::OptimizationRollbackReceipt;
use project_build::{
    PlannedProduct, ProductStage, PublishedProduct, RegisteredTestPlan, TestExecution,
};
use std::path::Path;
use std::rc::Rc;
use target::TargetProfile;

pub(super) enum PreparedProduct<'a> {
    BuildOutputs(ProductStage<'a>),
    Psi(ProductStage<'a>),
    Check(ProductStage<'a>),
    Native(Box<PublishedProduct<'a>>),
}

// Checking and registered-test planning for an artifact-only product currently
// take an exact target. Only native and portable requests share a source publication.
fn shares_publication(arguments: &CompileArguments, planned: &PlannedProduct) -> bool {
    if arguments.emit_psi.is_some() {
        return true;
    }
    if arguments.check_only {
        return false;
    }
    match &planned.evaluated().configuration.project_declaration {
        Some(build_declarations::BuildDeclaration::Package(_)) => false,
        Some(build_declarations::BuildDeclaration::Application(app)) => !app.artifact_only,
        _ => true,
    }
}

impl<'a> PreparedProduct<'a> {
    fn new(
        arguments: &CompileArguments,
        planned: &'a PlannedProduct,
        deployments: &[TargetProfile],
        usage: &mut project_build::DeclarationUsageAdvisories,
    ) -> Result<(Rc<Self>, Option<OptimizationRollbackReceipt>), Vec<Diagnostic>> {
        let mut stage = planned.product_stage(deployments)?;
        let rollback = stage.apply_rollback(&arguments.optimization_rollback);
        let mode = if stage.artifact_only() {
            Self::BuildOutputs(stage)
        } else if arguments.emit_psi.is_some() {
            Self::Psi(stage)
        } else if arguments.check_only
            || matches!(
                planned.evaluated().configuration.project_declaration,
                Some(build_declarations::BuildDeclaration::Package(_))
            )
        {
            Self::Check(stage)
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
            Self::Native(Box::new(publication))
        };
        Ok((Rc::new(mode), rollback))
    }

    fn stage(&self) -> &ProductStage<'a> {
        match self {
            Self::BuildOutputs(stage) | Self::Psi(stage) | Self::Check(stage) => stage,
            Self::Native(publication) => publication.stage(),
        }
    }
}

pub(super) struct PreparedTarget<'a> {
    pub planned: &'a PlannedProduct,
    pub product: Rc<PreparedProduct<'a>>,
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
                if shares_publication(arguments, planned)
                    && let Some(group) = products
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
        let product = PreparedProduct::new(arguments, planned, deployments, usage);
        for (index, profile, directory) in outputs {
            let target = (|| {
                let (product, rollback) = product.as_ref().map_err(Clone::clone)?;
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
                    product: Rc::clone(product),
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

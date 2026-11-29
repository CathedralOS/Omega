//! Check an opened Product once and retain each requested target's own result.
use super::ProductStage;
use build_declarations::BuildDeclaration;
use diagnostics::Diagnostic;
use rayon::iter::{IntoParallelIterator, ParallelIterator};
use target::TargetProfile;

/// A single source judgment, the Build rows checked for every output, and each
/// requested deployment's own provider and entry result.
pub struct CheckedProduct {
    source_advisories: Vec<Diagnostic>,
    unrequested_rows: Result<Vec<Diagnostic>, Vec<Diagnostic>>,
    deployments: Vec<CheckedDeployment>,
}

struct CheckedDeployment {
    target: TargetProfile,
    result: Result<Vec<Diagnostic>, Vec<Diagnostic>>,
}

impl CheckedProduct {
    /// Advisories produced once for the shared source judgment and any bound
    /// Build rows outside the requested deployments.
    pub fn shared_advisories(&self) -> Vec<Diagnostic> {
        let mut advisories = self.source_advisories.clone();
        if let Ok(rows) = &self.unrequested_rows {
            advisories.extend_from_slice(rows);
        }
        advisories
    }

    /// Return `target`'s own advisories after checking its provider and entry
    /// row and any refusal on an unrequested bound Build row. Callers report
    /// [`Self::shared_advisories`] once for the Product.
    pub fn for_target(&self, target: TargetProfile) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        let deployment = self
            .deployments
            .iter()
            .find(|row| row.target == target)
            .ok_or_else(|| {
                vec![Diagnostic::error(format!(
                    "the checked Product did not select deployment `{}`",
                    target.target_name()
                ))]
            })?;
        let advisories = deployment.result.as_ref().map_err(Clone::clone)?.clone();
        if let Err(errors) = &self.unrequested_rows {
            return Err(errors.clone());
        }
        Ok(advisories)
    }
}

impl ProductStage<'_> {
    pub fn check(
        &self,
        profile: TargetProfile,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        let checked = self.check_targets(&[profile], None, timings)?;
        let target_advisories = checked.for_target(profile)?;
        let mut advisories = checked.shared_advisories();
        advisories.extend(target_advisories);
        Ok(advisories)
    }

    pub fn check_targets(
        &self,
        requested: &[TargetProfile],
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<CheckedProduct, Vec<Diagnostic>> {
        if requested.is_empty()
            || requested
                .iter()
                .any(|profile| !self.deployments.contains(&profile.target_name()))
        {
            return Err(vec![Diagnostic::error(
                "checking requires a nonempty subset of the Product's requested deployments",
            )]);
        }
        let application = matches!(
            self.product.evaluated().configuration.project_declaration,
            Some(BuildDeclaration::Application(_))
        );
        // Calling contracts for unrequested, bound entries are available only when
        // the target installs a physical contract. Source judges every authored entry.
        let needs_target_check = |profile: TargetProfile| application || self.binds_entry(profile);
        let declared = |profile: TargetProfile| {
            self.binds_entry(profile)
                && profile
                    .program_entry_slot()
                    .physical_contract_package
                    .is_some()
        };
        let checked = TargetProfile::ALL
            .into_iter()
            .filter(|&profile| {
                (requested.contains(&profile) && needs_target_check(profile)) || declared(profile)
            })
            .collect::<Vec<_>>();
        let realization_targets = requested
            .iter()
            .copied()
            .filter(|&target| needs_target_check(target))
            .map(|target| target.target_name())
            .collect::<Vec<_>>();
        let mut source = self.source();
        source.product.realization_targets = &realization_targets;
        if checked.is_empty() {
            return Ok(CheckedProduct {
                source_advisories: compiler::check_with_declaration_usage(
                    source,
                    declaration_usage,
                    timings,
                )?,
                unrequested_rows: Ok(Vec::new()),
                deployments: requested
                    .iter()
                    .map(|&target| CheckedDeployment {
                        target,
                        result: Ok(Vec::new()),
                    })
                    .collect(),
            });
        }

        let calling_targets = checked
            .iter()
            .map(|profile| profile.target_name())
            .collect::<Vec<_>>();
        source.product.calling_targets = &calling_targets;
        let mut source_advisories = Vec::new();
        let published = source_compiler::publish_product_source(
            source,
            Some(&mut source_advisories),
            declaration_usage,
            timings,
        )?;
        let publications = checked
            .iter()
            .map(|&target| (target, published.for_target(target.target_name())))
            .collect::<Vec<_>>();
        let enabled = timings.is_enabled();
        let prepared = timings.record_result(
            artifacts::compile_timings::CHECKED_TARGET_PREPARATION,
            || {
                Ok::<_, Vec<Diagnostic>>(worker_budget::within_budget(|| {
                    publications
                        .into_par_iter()
                        .map(|(target, publication)| {
                            let mut target_timings = if enabled {
                                source_compiler::CompileTimings::enabled()
                            } else {
                                source_compiler::CompileTimings::default()
                            };
                            let selected = requested.contains(&target);
                            let result = publication
                                .and_then(|publication| {
                                    self.published_program(target, publication, Vec::new())
                                })
                                .and_then(|program| program.check_target(None, &mut target_timings))
                                .and_then(|row| {
                                    if selected {
                                        row.require_complete()
                                    } else {
                                        Ok(row.advisories)
                                    }
                                });
                            (target_timings, target, selected, result)
                        })
                        .collect::<Vec<_>>()
                }))
            },
        )?;
        let mut deployments = Vec::with_capacity(requested.len());
        let mut unrequested_rows = Ok(Vec::new());
        for (target_timings, target, selected, result) in prepared {
            timings.extend(&target_timings);
            if selected {
                deployments.push(CheckedDeployment { target, result });
            } else {
                unrequested_rows = unrequested_rows.and_then(|mut advisories| {
                    let row_advisories = result.map_err(|mut diagnostics| {
                        for diagnostic in &mut diagnostics {
                            diagnostic.message = format!(
                                "the `{}` Build row: {}",
                                target.target_name(),
                                diagnostic.message
                            );
                        }
                        diagnostics
                    })?;
                    advisories.extend(row_advisories);
                    Ok(advisories)
                });
            }
        }
        for &target in requested {
            if !deployments.iter().any(|row| row.target == target) {
                deployments.push(CheckedDeployment {
                    target,
                    result: Ok(Vec::new()),
                });
            }
        }
        Ok(CheckedProduct {
            source_advisories,
            unrequested_rows,
            deployments,
        })
    }
}

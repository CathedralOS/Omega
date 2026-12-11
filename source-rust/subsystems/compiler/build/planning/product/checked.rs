//! Check an opened Product once and retain each requested target's own result.
use super::ProductStage;
use super::outgoing_operations::{
    CheckedEntry, CheckedEntryOutgoingOperations, query_checked_entry,
};
use diagnostics::Diagnostic;
use package_compilation::build_declarations::BuildDeclaration;
use target::TargetProfile;
use worker_budget::prelude::*;

/// A single source judgment, the Build rows checked for every output, and each
/// requested deployment's own provider and entry result.
pub struct CheckedProduct {
    source_advisories: Vec<Diagnostic>,
    unrequested_rows: Result<Vec<Diagnostic>, Vec<Diagnostic>>,
    deployments: Vec<CheckedDeployment>,
    published_psi: Option<source_compiler::PublishedPsi>,
}

struct CheckedDeployment {
    target: TargetProfile,
    result: Result<Vec<Diagnostic>, Vec<Diagnostic>>,
    program: Option<compiler::NativeProgram>,
}

impl CheckedProduct {
    /// Portable Psi artifact produced for the shared source judgment, when
    /// source checking published one for bound targets.
    pub fn published_psi(&self) -> Option<&source_compiler::PublishedPsi> {
        self.published_psi.as_ref()
    }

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
                vec![
                    Diagnostic::error(format!(
                        "the checked Product did not select deployment `{}`",
                        target.target_name()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        let advisories = deployment.result.as_ref().map_err(Clone::clone)?.clone();
        if let Err(errors) = &self.unrequested_rows {
            return Err(errors.clone());
        }
        Ok(advisories)
    }

    /// Read-only, in-memory query for the boundary operations and authority
    /// reachable from one entry of this checked Product on `target`.
    pub fn outgoing_operations(
        &self,
        target: TargetProfile,
        entry: CheckedEntry<'_>,
    ) -> Result<CheckedEntryOutgoingOperations, Vec<Diagnostic>> {
        let deployment = self
            .deployments
            .iter()
            .find(|row| row.target == target)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "the checked Product did not select deployment `{}`",
                        target.target_name()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        if let Err(errors) = &deployment.result {
            return Err(errors.clone());
        }
        if let Err(errors) = &self.unrequested_rows {
            return Err(errors.clone());
        }
        let program = deployment.program.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "checked deployment `{}` has no checked target program to query",
                    target.target_name()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
        query_checked_entry(program, target, entry)
    }

    /// Consume this checked Product to obtain the checked native program for
    /// `target`, allowing native emission from the exact inputs already queried.
    pub fn into_native_program(
        self,
        target: TargetProfile,
    ) -> Result<compiler::NativeProgram, Vec<Diagnostic>> {
        self.unrequested_rows?;
        let deployment = self
            .deployments
            .into_iter()
            .find(|row| row.target == target)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "the checked Product did not select deployment `{}`",
                        target.target_name()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        deployment.result?;
        deployment.program.ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "checked deployment `{}` has no checked target program to emit",
                    target.target_name()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })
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
        self.check_targets_with_retained_typing(requested, None, declaration_usage, timings)
    }

    pub fn check_targets_with_retained_typing(
        &self,
        requested: &[TargetProfile],
        retained_typing: Option<source_compiler::RetainedProductTyping>,
        mut declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<CheckedProduct, Vec<Diagnostic>> {
        if requested.is_empty()
            || requested
                .iter()
                .any(|profile| !self.deployments.contains(&profile.target_name()))
        {
            return Err(vec![
                Diagnostic::error(
                    "checking requires a nonempty subset of the Product's requested deployments",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let application = matches!(
            self.product.evaluated().configuration.project_declaration,
            Some(BuildDeclaration::Application(_) | BuildDeclaration::SharedLibrary(_))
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
            self.product.release_frontend_caches();
            let source_advisories = compiler::check_with_retained_typing_and_declaration_usage(
                source,
                retained_typing,
                declaration_usage,
                timings,
            )?;
            return Ok(CheckedProduct {
                source_advisories,
                unrequested_rows: Ok(Vec::new()),
                deployments: requested
                    .iter()
                    .map(|&target| CheckedDeployment {
                        target,
                        result: Ok(Vec::new()),
                        program: None,
                    })
                    .collect(),
                published_psi: None,
            });
        }

        let checked_64 = checked
            .iter()
            .copied()
            .filter(|profile| profile.native_target().pointer_size == 8)
            .collect::<Vec<_>>();
        let checked_32 = checked
            .iter()
            .copied()
            .filter(|profile| profile.native_target().pointer_size == 4)
            .collect::<Vec<_>>();
        let partitions: Vec<Vec<target::TargetProfile>> =
            match (checked_64.is_empty(), checked_32.is_empty()) {
                (false, false) => vec![checked_64, checked_32],
                (false, true) => vec![checked_64],
                (true, false) => vec![checked_32],
                (true, true) => vec![checked],
            };
        let multi_partition = partitions.len() > 1;
        let mut source_advisories = Vec::new();
        let mut published_psi = None;
        let mut retained_typing = retained_typing;
        let partition_count = partitions.len();
        let mut deployments = Vec::with_capacity(requested.len());
        let mut unrequested_rows = Ok(Vec::new());
        let enabled = timings.is_enabled();

        for (partition_index, partition) in partitions.into_iter().enumerate() {
            let part_realization_targets = if multi_partition {
                requested
                    .iter()
                    .copied()
                    .filter(|&target| needs_target_check(target) && partition.contains(&target))
                    .map(|target| target.target_name())
                    .collect::<Vec<_>>()
            } else {
                realization_targets.clone()
            };
            let calling_targets = partition
                .iter()
                .map(|profile| profile.target_name())
                .collect::<Vec<_>>();
            let mut part_source = self.source();
            part_source.product.realization_targets = &part_realization_targets;
            part_source.product.calling_targets = &calling_targets;
            let mut part_advisories = Vec::new();
            let partition_typing = if partition_index + 1 == partition_count {
                retained_typing.take()
            } else {
                retained_typing.clone()
            };
            let published = source_compiler::publish_product_source_with_retained_typing(
                part_source,
                partition_typing,
                Some(&mut part_advisories),
                declaration_usage.as_deref_mut(),
                timings,
            )?;
            if partition_index == 0 {
                source_advisories = part_advisories;
            }
            if !multi_partition {
                published_psi = Some(published.artifact().clone());
            }
            let publications = partition
                .iter()
                .map(|&target| (target, published.for_target(target.target_name())))
                .collect::<Vec<_>>();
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
                                    .and_then(|program| {
                                        program.check_target(None, &mut target_timings)
                                    })
                                    .and_then(|row| {
                                        if selected {
                                            row.into_complete().map(|(advisories, program)| {
                                                (advisories, Some(program))
                                            })
                                        } else {
                                            Ok((row.advisories, None))
                                        }
                                    });
                                (target_timings, target, selected, result)
                            })
                            .collect::<Vec<_>>()
                    }))
                },
            )?;
            for (target_timings, target, selected, result) in prepared {
                timings.extend(&target_timings);
                if selected {
                    let (result, program) = match result {
                        Ok((advisories, program)) => (Ok(advisories), program),
                        Err(errors) => (Err(errors), None),
                    };
                    deployments.push(CheckedDeployment {
                        target,
                        result,
                        program,
                    });
                } else {
                    unrequested_rows = unrequested_rows.and_then(|mut advisories| {
                        let (row_advisories, _) = result.map_err(|mut diagnostics| {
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
        }
        for &target in requested {
            if !deployments.iter().any(|row| row.target == target) {
                deployments.push(CheckedDeployment {
                    target,
                    result: Ok(Vec::new()),
                    program: None,
                });
            }
        }
        Ok(CheckedProduct {
            source_advisories,
            unrequested_rows,
            deployments,
            published_psi,
        })
    }

    pub fn analyze_source_rewrites(
        &self,
        query: compiler::SourceRewriteQuery,
        writable_root: &std::path::Path,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<compiler::SourceRewriteAnalysis, Vec<Diagnostic>> {
        compiler::analyze_source_rewrites(self.source(), query, writable_root, timings)
    }

    pub fn recheck_staged_source_rewrites(
        &self,
        overrides: &[compiler::StagedSourceOverride],
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        compiler::recheck_staged_source_rewrites(self.source(), overrides, timings)
    }
}

// Checks an opened Product across requested deployments (plus bound unrequested targets with physical contracts) and retains per-target results and native programs.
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
    source_advisories: Vec<Diagnostic>, // Captured from partition 0 so shared advisories are reported once.
    unrequested_rows: Result<Vec<Diagnostic>, Vec<Diagnostic>>, // Advisories or refusal from bound targets outside `requested`.
    deployments: Vec<CheckedDeployment>,
    published_psi: Option<source_compiler::PublishedPsi>, // Retained only when all checked targets share one source partition.
}

struct CheckedDeployment {
    target: TargetProfile,
    result: Result<Vec<Diagnostic>, Vec<Diagnostic>>,
    program: Option<compiler::NativeProgram>, // Present for requested deployments that required target checking.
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
        entry: CheckedEntry,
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
        self.product.release_frontend_caches();
        if checked.is_empty() {
            let mut source = self.source();
            source.product.realization_targets = &realization_targets;
            if retained_typing.is_none() && self.is_side_table_eligible(&source) {
                let mut side_table_timings = if timings.is_enabled() {
                    source_compiler::CompileTimings::enabled()
                } else {
                    source_compiler::CompileTimings::default()
                };
                let mut observed_usage = declaration_usage
                    .as_ref()
                    .map(|_| source_compiler::DeclarationUsageAdvisories::default());
                if let Ok(compiled) = compiler::compile_product_via_side_tables(
                    &source,
                    None,
                    observed_usage.as_mut(),
                    &mut side_table_timings,
                ) && Self::side_table_product_ready(
                    &compiled,
                    &source,
                    &realization_targets,
                    false,
                ) {
                    if let (Some(target_usage), Some(observed)) =
                        (declaration_usage, observed_usage)
                    {
                        target_usage.extend(&observed);
                    }
                    timings.extend(&side_table_timings);
                    return Ok(CheckedProduct {
                        source_advisories: compiled.advisories,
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
            }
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

        let partitions =
            self.source_partitions(checked.iter().map(|profile| profile.target_name()))?;
        let multi_partition = partitions.len() > 1;
        let mut source_advisories = Vec::new();
        let mut published_psi = None;
        let mut retained_typing = retained_typing;
        let partition_count = partitions.len();
        let mut deployments = Vec::with_capacity(requested.len());
        let mut unrequested_rows = Ok(Vec::new());
        let enabled = timings.is_enabled();

        for (partition_index, calling_targets) in partitions.into_iter().enumerate() {
            let partition = checked
                .iter()
                .copied()
                .filter(|profile| calling_targets.contains(&profile.target_name()))
                .collect::<Vec<_>>();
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
            let mut part_source = self.source();
            part_source.product.realization_targets = &part_realization_targets;
            part_source.product.calling_targets = &calling_targets;
            let mut part_advisories = Vec::new();
            let partition_typing = if partition_index + 1 == partition_count {
                retained_typing.take()
            } else {
                retained_typing.clone()
            };
            if partition_typing.is_none() && self.is_side_table_eligible(&part_source) {
                let mut side_table_timings = if enabled {
                    source_compiler::CompileTimings::enabled()
                } else {
                    source_compiler::CompileTimings::default()
                };
                let mut observed_usage = declaration_usage
                    .as_ref()
                    .map(|_| source_compiler::DeclarationUsageAdvisories::default());
                if let Ok(compiled) = compiler::compile_product_via_side_tables(
                    &part_source,
                    None,
                    observed_usage.as_mut(),
                    &mut side_table_timings,
                ) && Self::side_table_product_ready(
                    &compiled,
                    &part_source,
                    &calling_targets,
                    true,
                ) {
                    let compiled = std::sync::Arc::new(compiled);
                    let prepared = side_table_timings.record_result(
                        artifacts::compile_timings::CHECKED_TARGET_PREPARATION,
                        || {
                            Ok::<_, Vec<Diagnostic>>(worker_budget::within_budget(|| {
                                partition
                                    .par_iter()
                                    .copied()
                                    .map(|target| {
                                        let mut target_timings = if enabled {
                                            source_compiler::CompileTimings::enabled()
                                        } else {
                                            source_compiler::CompileTimings::default()
                                        };
                                        let selected = requested.contains(&target);
                                        let result = self
                                            .published_side_table_program(
                                                target,
                                                std::sync::Arc::clone(&compiled),
                                                part_source.product.subject,
                                                Vec::new(),
                                            )
                                            .and_then(|program| {
                                                program.check_target(None, &mut target_timings)
                                            })
                                            .and_then(|row| {
                                                if selected {
                                                    row.into_complete().map(
                                                        |(advisories, program)| {
                                                            (advisories, Some(program))
                                                        },
                                                    )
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
                    // Only accept the side-table result when every target in the partition
                    // succeeded; any target error falls through to the legacy path so
                    // diagnostics stay consistent with the reference pipeline.
                    if prepared.iter().all(|(_, _, _, result)| result.is_ok()) {
                        if let (Some(target_usage), Some(observed)) =
                            (declaration_usage.as_deref_mut(), observed_usage)
                        {
                            target_usage.extend(&observed);
                        }
                        timings.extend(&side_table_timings);
                        if partition_index == 0 {
                            source_advisories = compiled.advisories.clone();
                        }
                        if !multi_partition {
                            published_psi = Some(std::sync::Arc::clone(&compiled.psi));
                        }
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
                                    let (row_advisories, _) = result?;
                                    advisories.extend(row_advisories);
                                    Ok(advisories)
                                });
                            }
                        }
                        continue;
                    }
                }
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PlanningRequest, PlanningSources, interpret, prepare};
    use package_manager::operations::begin_local_project_preparation;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::path::{Path, PathBuf};

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(4)
            .expect("project-build crate should live under source-rust/subsystems/compiler/build")
            .to_path_buf()
    }

    fn open_standalone_product(path: &Path, target: TargetProfile) -> crate::PlannedProduct {
        let _ =
            package_compilation::toolchain_library::configure(&repo_root().join("source/library"));
        let acquired = begin_local_project_preparation(path, &[target], true)
            .unwrap()
            .acquire_root()
            .unwrap();
        let evaluation = prepare(
            PlanningRequest {
                root: path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: Default::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let stage = interpret(evaluation, &mut ()).unwrap();
        stage.open_product(None).unwrap()
    }

    #[test]
    fn bubble_sort_admits_the_system_build_native_bindings() {
        let root = repo_root();
        let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));
        let output = TemporaryDirectory::create("system-native-bindings", false).unwrap();
        let target = TargetProfile::WindowsX64;
        let product = package_manager::project::open_product(
            &root.join("samples/programs/algorithms/bubble_sort/build.omg"),
            target,
            true,
            output.path(),
            None,
        )
        .expect("execute the application and bundled system Builds");
        let stage = product.product_stage(&[target]).unwrap();
        let checked = stage
            .check_targets(&[target], None, &mut Default::default())
            .expect("check the application with the selected system providers");
        let program = checked.into_native_program(target).unwrap();
        let module = program.semantic_module();
        let bindings = &program
            .native_realization_proposal()
            .providers()
            .native_bindings;
        assert!(!bindings.rows.is_empty(), "system must supply native calls");
        for row in &bindings.rows {
            native_binding_admission::CheckedNativeBinding::admit(row, bindings, module, target)
                .expect("admit the system Build receipt and complete checked service declaration");
        }

        // Changing only the declared signature must invalidate the same receipt.
        let mut altered = bindings.rows[0].clone();
        let schema = std::sync::Arc::make_mut(&mut altered.schema);
        std::sync::Arc::make_mut(&mut schema.declaration).methods[0].declared_type_signature[0] ^=
            1;
        assert!(
            native_binding_admission::CheckedNativeBinding::admit(
                &altered, bindings, module, target
            )
            .is_err()
        );
    }

    #[test]
    fn bubble_sort_side_table_publish_retains_system_native_bindings() {
        let root = repo_root();
        let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));
        let output =
            TemporaryDirectory::create("system-side-table-native-bindings", false).unwrap();
        let target = TargetProfile::WindowsX64;
        let product = package_manager::project::open_product(
            &root.join("samples/programs/algorithms/bubble_sort/build.omg"),
            target,
            true,
            output.path(),
            None,
        )
        .expect("execute the application and bundled system Builds");
        let stage = product.product_stage(&[target]).unwrap();
        let mut advisories = Vec::new();
        let mut declaration_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut publish_timings = source_compiler::CompileTimings::default();
        let published = stage
            .publish(
                &mut advisories,
                &mut declaration_usage,
                &mut publish_timings,
            )
            .expect("publish bubble_sort via side-table product pipeline");
        let program = published
            .program(target, Vec::new())
            .expect("assemble target program for bubble_sort");
        let compiler::Program::SideTableCheckedSource { ref compiled, .. } = program else {
            panic!("bubble_sort must publish live Program::SideTableCheckedSource");
        };
        let native_bindings = compiled
            .target_native_bindings(target.target_name())
            .expect("materialize side-table native bindings for windows_x86_64");
        assert!(
            !native_bindings.is_empty(),
            "side-table publication must retain bundled system native bindings"
        );
        let mut target_timings = source_compiler::CompileTimings::default();
        program
            .check_target(None, &mut target_timings)
            .expect("side-table native demand must resolve WindowsConsoleIo bindings");
    }

    #[test]
    fn standalone_product_check_and_publish_route_through_side_tables_and_refuse_invalid_contract()
    {
        let target = TargetProfile::host();
        let project = TemporaryDirectory::create("product-side-table-routing", false).unwrap();

        // 1. Positive standalone program with proved contract.
        let ok_path = project.path().join("ok.omg");
        std::fs::write(
            &ok_path,
            "machine add_one(value: i32) -> i32\n\
             requires value >= 0\n\
             requires value < 100\n\
             ensures result == value + 1\n\
             {\n\
                 value + 1\n\
             }\n\
             \n\
             machine main() {\n\
                 let answer: i32 = add_one(41);\n\
             }\n",
        )
        .unwrap();
        let ok_product = open_standalone_product(&ok_path, target);
        let ok_stage = ok_product.product_stage(&[target]).unwrap();
        let ok_source = ok_stage.source();
        assert!(
            ok_stage.is_side_table_eligible(&ok_source),
            "standalone policy-free ProductStage should be eligible for side-table compilation"
        );
        let mut check_timings = source_compiler::CompileTimings::enabled();
        let checked = ok_stage
            .check_targets(&[target], None, &mut check_timings)
            .expect("valid standalone Product should pass check_targets");
        checked
            .for_target(target)
            .expect("valid standalone target row should pass");
        assert!(
            checked.published_psi().is_some(),
            "single-partition check_targets should retain published Psi"
        );
        assert!(
            !check_timings.phases().is_empty(),
            "enabled CompileTimings should record Product phases"
        );

        let mut publish_advisories = Vec::new();
        let mut publish_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut publish_timings = source_compiler::CompileTimings::enabled();
        let published = ok_stage
            .publish(
                &mut publish_advisories,
                &mut publish_usage,
                &mut publish_timings,
            )
            .expect("valid standalone Product should publish");
        let mut target_timings = source_compiler::CompileTimings::default();
        published
            .program(target, Vec::new())
            .expect("published standalone deployment should build Program")
            .check_target(None, &mut target_timings)
            .expect("published standalone Program should pass check_target")
            .require_complete()
            .expect("published standalone Program should be complete");

        // 2. Negative twin: invalid contract must fail closed.
        let bad_dir = TemporaryDirectory::create("product-side-table-invalid", false).unwrap();
        let bad_path = bad_dir.path().join("bad.omg");
        std::fs::write(
            &bad_path,
            "machine positive(value: i32) -> i32\n\
             requires value > 0\n\
             {\n\
                 value\n\
             }\n\
             \n\
             machine main() {\n\
                 let answer: i32 = positive(0);\n\
             }\n",
        )
        .unwrap();
        let bad_product = open_standalone_product(&bad_path, target);
        let bad_stage = bad_product.product_stage(&[target]).unwrap();
        let mut bad_timings = source_compiler::CompileTimings::default();
        assert!(
            bad_stage
                .check_targets(&[target], None, &mut bad_timings)
                .is_err(),
            "invalid contract must fail closed in ProductStage::check_targets"
        );

        // 3. Check the standalone source in isolation. A package review in the sample
        // directory can leave an omega.lock bound to a different compiler.
        let sample_dir = TemporaryDirectory::create("product-side-table-sample", false).unwrap();
        let sample_path = sample_dir.path().join("main.omg");
        std::fs::copy(
            repo_root().join("samples/spec/language/abstract_signature_call/local/main.omg"),
            &sample_path,
        )
        .expect("copy the abstract_signature_call/local sample");
        let sample_product = open_standalone_product(&sample_path, target);
        let sample_stage = sample_product.product_stage(&[target]).unwrap();
        assert!(
            sample_stage.is_side_table_eligible(&sample_stage.source()),
            "standalone sample ProductStage should be eligible for side-table compilation"
        );
        let mut sample_timings = source_compiler::CompileTimings::enabled();
        let sample_checked = sample_stage
            .check_targets(&[target], None, &mut sample_timings)
            .expect("abstract_signature_call/local sample should pass check_targets");
        sample_checked
            .for_target(target)
            .expect("abstract_signature_call/local sample should pass for_target");
    }

    #[test]
    fn boundary_trait_product_stage_is_eligible_and_publishes_via_side_table_gate() {
        let target = TargetProfile::host();
        let project = TemporaryDirectory::create("product-side-table-boundary", false).unwrap();
        let console_path = project.path().join("console_app.omg");
        std::fs::write(
            &console_path,
            "boundary trait Console {\n\
                 machine write(code: u64) -> u64 reaches none;\n\
             }\n\
             \n\
             machine main() {\n\
                 let value: u64 = 42u64;\n\
             }\n",
        )
        .unwrap();
        let product = open_standalone_product(&console_path, target);
        let stage = product.product_stage(&[target]).unwrap();
        let source = stage.source();
        assert!(
            stage.is_side_table_eligible(&source),
            "boundary-trait ProductStage should be eligible for side-table compilation"
        );
        let mut check_timings = source_compiler::CompileTimings::enabled();
        let checked = stage
            .check_targets(&[target], None, &mut check_timings)
            .expect("boundary-trait ProductStage should pass check_targets");
        checked
            .for_target(target)
            .expect("boundary-trait target row should pass");

        let mut publish_advisories = Vec::new();
        let mut publish_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut publish_timings = source_compiler::CompileTimings::enabled();
        let published = stage
            .publish(
                &mut publish_advisories,
                &mut publish_usage,
                &mut publish_timings,
            )
            .expect("boundary-trait ProductStage should publish");
        let mut target_timings = source_compiler::CompileTimings::default();
        published
            .program(target, Vec::new())
            .expect("published boundary-trait deployment should build Program")
            .check_target(None, &mut target_timings)
            .expect("published boundary-trait Program should pass check_target")
            .require_complete()
            .expect("published boundary-trait Program should be complete");
    }
}

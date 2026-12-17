//! Check an authored Build under its package scope, retain its costs, and compare
//! its actual constant reads when a returned Build rejoins the Product.

use crate::build_evaluation_result::{BuildConstants, BuildSubjectValidation, CompileFailure};
#[cfg(feature = "legacy-typed-trees")]
use artifacts::compile_timings::StageMeta;
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use package_compilation::PackageCompilationInputs;
#[cfg(feature = "legacy-typed-trees")]
use std::sync::Arc;

#[cfg(feature = "legacy-typed-trees")]
const BUILD_SOURCE_JUDGMENT: StageMeta = StageMeta::new(
    "build-source-judgment",
    "TypedTrees",
    "AcceptedTerminalSource",
);

/*
Build and Product have distinct typed inputs. A rejoined Build slice therefore
prepares its own Build-purpose request and evaluates its own demanded constants.
The old declaration/value ledger checks correspondence; it cannot authorize an
old result or receipt on the new source. Both invocation occurrences remain
chargeable, while a cloned history of either occurrence is counted only once.
Provider-dependent folding still requires a provider-aware producer and is
refused before an unsupported rejoin can be treated as settled.
*/
#[cfg(feature = "legacy-typed-trees")]
pub fn settle_rejoined_build_slice(
    constants: &BuildConstants,
    interpreter_providers: &source_compiler::InterpretedProviderSelections,
    rejoined: &source_compiler::representations::source_state::TypedTrees,
    entry: symbols::SymbolHandle,
    packages: Option<&PackageCompilationInputs>,
    anonymous_source: Option<&package_compilation::AnonymousSourceCapture>,
    libraries: &Arc<[package_compilation::source_imports::SuppliedBuildLibrary]>,
    subject_validation: BuildSubjectValidation,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<source_compiler::compile_time_invocations::SourceCompletionAccounting, CompileFailure> {
    if constants.folded_under_providers {
        return Err(vec![Diagnostic::error(
            "unsupported Build constant: constants folded during Build cannot yet be used in a Product typed after Build",
        ).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)].into());
    }
    // A subject checked under a provisional owner still owes the check under
    // its real owner, even when it read no constants.
    if constants.read.is_empty() && subject_validation != BuildSubjectValidation::NeedsOwnerCheck {
        return Ok(Default::default());
    }
    let refusals = constants.read.iter().filter(|read| read.declaration.is_none() || read.value.is_none()).map(|read| {
        Diagnostic::error(format!(
            "unsupported Build constant `{}`: constants read by Build cannot yet be used in a Product typed after Build", read.name
        )).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
    }).collect::<Vec<_>>();
    if !refusals.is_empty() {
        return Err(refusals.into());
    }
    // A retyped Build is a new request in its actual Build context. Nothing
    // copies its old result into Product or uses an old receipt for this input.
    let (accepted, _, current, accounting, _) = prepare_admitted_build(
        rejoined,
        entry,
        packages,
        anonymous_source,
        libraries,
        interpreter_providers,
        subject_validation != BuildSubjectValidation::EntryOnly,
        timings,
    )?;
    let const_index = RejoinableConstIndex::from_entries(accepted.rejoinable_const_declarations());
    let result = compare_rejoined_constants(constants, &current, &const_index);
    result
        .map(|()| accounting.clone())
        .map_err(|diagnostics| CompileFailure::source_completion(diagnostics, accounting))
}

/// Settle a rejoined Build slice directly from a compiled
/// [`source_compiler::SideTableBuildInvocation`] without constructing legacy `TypedTrees`.
///
/// Fails closed if constants were folded under providers, if any read lacks a
/// rejoinable declaration or value, or if `rejoinable_constants` differs from
/// `current_constants`.
pub fn settle_rejoined_build_slice_from_side_tables(
    constants: &BuildConstants,
    current_constants: &BuildConstants,
    rejoined: &source_compiler::SideTableBuildInvocation,
    subject_validation: BuildSubjectValidation,
) -> Result<source_compiler::compile_time_invocations::SourceCompletionAccounting, CompileFailure> {
    if constants.folded_under_providers {
        return Err(vec![Diagnostic::error(
            "unsupported Build constant: constants folded during Build cannot yet be used in a Product typed after Build",
        )
        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)]
        .into());
    }
    if constants.read.is_empty() && subject_validation != BuildSubjectValidation::NeedsOwnerCheck {
        return Ok(Default::default());
    }
    let refusals = constants
        .read
        .iter()
        .filter(|read| read.declaration.is_none() || read.value.is_none())
        .map(|read| {
            Diagnostic::error(format!(
                "unsupported Build constant `{}`: constants read by Build cannot yet be used in a Product typed after Build",
                read.name
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
        })
        .collect::<Vec<_>>();
    if !refusals.is_empty() {
        return Err(refusals.into());
    }
    let const_index =
        RejoinableConstIndex::from_entries(rejoined.rejoinable_constants.iter().cloned());
    compare_rejoined_constants(constants, current_constants, &const_index)?;
    Ok(Default::default())
}

/// Source-free sorted index of `const` declarations used to rejoin and compare
/// Build constant reads without holding a `TypedTrees` handle.
pub(crate) struct RejoinableConstIndex {
    entries: Vec<(source_admission::SourceFile, source_text::Span, u64)>,
}

impl RejoinableConstIndex {
    pub(crate) fn from_entries(
        entries: impl IntoIterator<Item = (source_admission::SourceFile, source_text::Span, u64)>,
    ) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        if entries.len() > 1
            && !entries
                .is_sorted_by_key(|row| (row.0.path.as_path(), row.1.start, row.1.end, row.2))
        {
            entries.sort_unstable_by(|left, right| {
                (left.0.path.as_path(), left.1.start, left.1.end, left.2).cmp(&(
                    right.0.path.as_path(),
                    right.1.start,
                    right.1.end,
                    right.2,
                ))
            });
        }
        Self { entries }
    }

    #[cfg(all(test, feature = "legacy-typed-trees"))]
    pub(crate) fn from_typed(
        typed: &source_compiler::representations::source_state::TypedTrees,
    ) -> Self {
        Self::from_entries(typed.const_declarations().iter().filter_map(|constant| {
            let span = typed.symbols.symbol_source_span(constant.symbol)?;
            let source = typed.symbols.source_file(span)?;
            let identity = (u64::from(constant.symbol.arena_index()) << 32)
                | u64::from(constant.symbol.generation());
            Some((source.clone(), span.span, identity))
        }))
    }

    #[cfg(test)]
    pub(crate) fn from_syntax(
        syntax: &syntax_trees::SyntaxTrees,
        files: &source_compiler::representations::source_inputs::SourceMap,
    ) -> Self {
        Self::from_entries(syntax.roots.items.iter().enumerate().filter_map(
            |(ordinal, &handle)| {
                let syntax_trees::item::Item::Const(constant) = syntax.root_item(handle) else {
                    return None;
                };
                let span = constant.name.source_span();
                let source = files.file_at(span)?;
                Some((source.clone(), span.span, ordinal as u64))
            },
        ))
    }

    fn rejoin(
        &self,
        declaration: &source_admission::RetainedDeclaration,
    ) -> Result<u64, &'static str> {
        if declaration.kind() != symbols::SymbolKind::Const {
            return Err("retained declaration is absent or changed in the admitted source context");
        }
        let span = declaration.span();
        let key = (declaration.source().path.as_path(), span.start, span.end);
        let start = self
            .entries
            .partition_point(|row| (row.0.path.as_path(), row.1.start, row.1.end) < key);
        let mut selected: Option<u64> = None;
        for row in self.entries[start..]
            .iter()
            .take_while(|row| (row.0.path.as_path(), row.1.start, row.1.end) == key)
        {
            if !row.0.continues_capture_of(declaration.source()) {
                continue;
            }
            if let Some(existing) = selected
                && existing != row.2
            {
                return Err("retained declaration is ambiguous in the admitted source context");
            }
            selected = Some(row.2);
        }
        selected.ok_or("retained declaration is absent or changed in the admitted source context")
    }
}

fn compare_rejoined_constants(
    original: &BuildConstants,
    current: &BuildConstants,
    const_index: &RejoinableConstIndex,
) -> Result<(), Vec<Diagnostic>> {
    let resolve = |reads: &[source_compiler::publication::ConstantRead]| {
        let mut values = Vec::with_capacity(reads.len());
        for read in reads {
            let declaration = read.declaration.as_ref().ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "Build constant `{}` has no rejoinable declaration",
                        read.name
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                ]
            })?;
            let const_id = const_index.rejoin(declaration).map_err(|reason| {
                vec![
                    Diagnostic::error(format!("Build constant `{}` rejoin: {reason}", read.name))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                ]
            })?;
            let value = read.value.clone().ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "Build constant `{}` has no evaluated value in its own context",
                        read.name
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                ]
            })?;
            values.push((const_id, value));
        }
        if values.len() > 1 {
            if !values.is_sorted_by_key(|row| row.0) {
                values.sort_unstable_by_key(|row| row.0);
            }
            // A staged Build names a constant once in every stage that reads
            // it, and the Build retyped whole names it once.
            values.dedup();
        }
        Ok::<_, Vec<Diagnostic>>(values)
    };
    if resolve(&original.read)? != resolve(&current.read)? {
        return Err(vec![
            Diagnostic::error(
                "retyped Build constant demand or value differs from the executed Build context",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]);
    }
    Ok(())
}

/*
The compiler checks the whole Build file before Build runs
(`wiki/spec/build/command_line.md`). A root without a package graph has no
owner until Build returns, so `check_only` is the same Build stage typed with
the root's own files under the capture's provisional owner, and the boundaries
it declares can be named. Nothing this judgment produces runs or is published:
its invocation and its evaluation receipts are dropped here. Its verdict stands,
and the constants it read are anchored again on the unowned sources Build runs,
so the check under the real owner compares the same full set.
*/
#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn check_subject_before_execution(
    check_only: &source_compiler::representations::source_state::TypedTrees,
    executed: &source_compiler::representations::source_state::TypedTrees,
    build_source: package_compilation::BuildSourceSelection,
    anonymous_source: &package_compilation::AnonymousSourceCapture,
    libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
    interpreter_providers: &source_compiler::InterpretedProviderSelections,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<(BuildConstants, source_compiler::DeclarationUsageAdvisories), CompileFailure> {
    let owner = anonymous_source
        .provisional_check_owner()
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
        })?;
    let check_only_sources = check_only.symbols.source_map().ok_or_else(|| {
        vec![
            Diagnostic::error("the provisional Build check has no source map")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let unowned = executed.symbols.source_map().ok_or_else(|| {
        vec![
            Diagnostic::error("the executed Build has no source map to anchor its constants")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let check_only_build = unowned
        .get(build_source.entry().source_id)
        .and_then(|file| check_only_sources.rejoined_source_id(file))
        .map_or(build_source, |rejoined| build_source.rejoined(rejoined));
    let entry =
        package_compilation::build_execution::select_build_machine(check_only, check_only_build)?
            .symbol;
    let judged = timings
        .record_scope(BUILD_SOURCE_JUDGMENT, |timings| {
            let scope =
                package_compilation::source_imports::SuppliedBuildLibrary::declaration_scope(
                    libraries,
                    Some(owner),
                )
                .map(Arc::new);
            source_compiler::CheckedBuildInvocation::judge_with_timings(
                check_only,
                entry,
                &[Some(owner)],
                scope,
                None,
                interpreter_providers,
                timings,
            )
        })
        .map_err(|failure| CompileFailure::from(failure.diagnostics))?;
    let read = judged
        .constants
        .into_iter()
        .map(|read| unbind_provisional_owner(read, &unowned, &check_only_sources, owner))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((
        BuildConstants {
            folded_under_providers: false,
            read,
        },
        judged.declaration_usage,
    ))
}

/// Anchor a constant read by the check-only judgment on the same file Build
/// runs. The two files must differ only in the provisional owner.
#[cfg(feature = "legacy-typed-trees")]
fn unbind_provisional_owner(
    read: source_compiler::publication::ConstantRead,
    unowned: &source_compiler::representations::source_inputs::SourceMap,
    check_only_sources: &source_compiler::representations::source_inputs::SourceMap,
    owner: semantic_vocabulary::PackageKeyIdentity,
) -> Result<source_compiler::publication::ConstantRead, Vec<Diagnostic>> {
    let Some(declaration) = &read.declaration else {
        return Ok(read);
    };
    let checked = declaration.source();
    let rejoined_from = check_only_sources
        .source_rejoins()
        .find_map(|(original, selected)| (selected == checked.source_id).then_some(original));
    let target_id = rejoined_from.unwrap_or(checked.source_id);
    let file =
        unowned
            .get(target_id)
            .filter(|file| {
                let mut unbound = checked.clone();
                if rejoined_from.is_some() && check_only_sources.get(target_id) == Some(*file) {
                    unbound.source_id = file.source_id;
                }
                if unbound.package_identity == Some(owner) && file.package_identity.is_none() {
                    unbound.package_identity = None;
                }
                **file == unbound
            })
            .ok_or_else(|| {
                vec![Diagnostic::error(format!(
                "Build constant `{}` was read from a source the executed Build does not hold",
                read.name
            )).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)]
            })?;
    let declaration = source_admission::RetainedDeclaration::from_source_occurrence(
        file.clone(),
        declaration.span(),
        declaration.kind(),
    );
    Ok(source_compiler::publication::ConstantRead {
        declaration: Some(declaration),
        ..read
    })
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn prepare_admitted_build(
    typed: &source_compiler::representations::source_state::TypedTrees,
    entry: symbols::SymbolHandle,
    packages: Option<&PackageCompilationInputs>,
    anonymous_source: Option<&package_compilation::AnonymousSourceCapture>,
    libraries: &Arc<[package_compilation::source_imports::SuppliedBuildLibrary]>,
    interpreter_providers: &source_compiler::InterpretedProviderSelections,
    check_subject: bool,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<
    (
        source_compiler::CheckedBuildInvocation,
        super::provider_execution::BuildProviderScope,
        BuildConstants,
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
        source_compiler::DeclarationUsageAdvisories,
    ),
    CompileFailure,
> {
    if packages.is_some() && anonymous_source.is_some() {
        return Err(CompileFailure::source_completion(
            vec![Diagnostic::error(
                "Build scope cannot combine anonymous source custody with supplied package inputs",
            ).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)],
            Default::default(),
        ));
    }
    let owner = packages.map(PackageCompilationInputs::root).or_else(|| {
        let source = anonymous_source?;
        let source_map = typed.symbols.source_map()?;
        source.acquired_for_sources(&source_map)?;
        source.build_owner()
    });
    let subject = check_subject.then_some(owner);
    let providers =
        super::provider_execution::BuildProviderScope::for_packages(packages, libraries, owner);
    let judged = timings
        .record_scope(BUILD_SOURCE_JUDGMENT, |timings| {
            source_compiler::CheckedBuildInvocation::judge_with_timings(
                typed,
                entry,
                subject.as_slice(),
                providers
                    .selection_scope(
                        package_compilation::build_declarations::DependencyPurpose::Build,
                    )
                    .map(Arc::new),
                anonymous_source.map(|capture| capture.invocation_consent(Arc::clone(libraries))),
                interpreter_providers,
                timings,
            )
        })
        .map_err(|failure| {
            CompileFailure::source_completion(failure.diagnostics, failure.accounting)
        })?;
    Ok((
        judged.invocation,
        providers,
        BuildConstants {
            folded_under_providers: false,
            read: judged.constants,
        },
        judged.accounting,
        judged.declaration_usage,
    ))
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod legacy_tests {
    use super::settle_rejoined_build_slice;
    use crate::build_evaluation_result::{BuildConstants, BuildSubjectValidation, CompileFailure};

    fn assert_admission_error(refusal: &diagnostics::Diagnostic) {
        assert_eq!(refusal.severity, diagnostics::DiagnosticSeverity::Error);
        assert_eq!(
            refusal.refusal_kind,
            Some(diagnostics::BuildRefusalKind::BuildAdmissionInvalid.into()),
            "{refusal:?}"
        );
    }

    fn settle(constants: &BuildConstants) -> Result<(), Vec<diagnostics::Diagnostic>> {
        let typed = source_compiler::representations::source_state::TypedTrees::default();
        settle_rejoined_build_slice(
            constants,
            &Default::default(),
            &typed,
            symbols::SymbolHandle::invalid(),
            None,
            None,
            &Default::default(),
            BuildSubjectValidation::Checked,
            &mut artifacts::compile_timings::CompileTimings::default(),
        )
        .map(|_| ())
        .map_err(CompileFailure::into_diagnostics)
    }

    /// An admission that folded nothing, for a module that names no
    /// constant, leaves a later Product frontier nothing to settle.
    #[test]
    fn a_build_that_evaluated_no_constant_has_nothing_to_settle() {
        assert_eq!(settle(&BuildConstants::default()), Ok(()));
    }

    fn read(name: &str, value: Option<&str>) -> source_compiler::publication::ConstantRead {
        source_compiler::publication::ConstantRead {
            name: name.to_owned(),
            declaration: None,
            value: value.map(|value| value.to_owned().into()),
        }
    }

    #[test]
    fn missing_declarations_are_refused_by_name_even_with_a_cached_value() {
        let refusals = settle(&BuildConstants {
            folded_under_providers: false,
            read: vec![
                read("LIMIT", None),
                read("linux_x86_64", Some("integer8:1")),
            ],
        })
        .unwrap_err();
        assert_eq!(refusals.len(), 2);
        for (refusal, name) in refusals.iter().zip(["LIMIT", "linux_x86_64"]) {
            assert_admission_error(refusal);
            assert!(
                refusal.message.contains(&format!("`{name}`")),
                "{refusal:?}"
            );
            assert!(refusal.message.contains("Product"), "{refusal:?}");
        }
    }

    #[test]
    fn a_provider_fold_is_refused_without_any_recorded_read() {
        let refusals = settle(&BuildConstants {
            folded_under_providers: true,
            read: Vec::new(),
        })
        .unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);
        let message = &refusals[0].message;
        assert!(
            message.contains("folded") && message.contains("Product"),
            "{message}"
        );
    }

    fn source(text: &str) -> source_compiler::representations::source_state::TypedTrees {
        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        let id = sources
            .add_checked_instance(
                "/unit/build.omg".into(),
                text,
                "/unit".into(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let sources = std::sync::Arc::new(sources);
        let tokens = crate::build_execution::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax =
            crate::build_execution::frontend_fixture::parse_syntax_trees_with_id(id, &tokens)
                .unwrap();
        let mut request = source_compiler::test_support::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(sources);
        let resolved =
            source_compiler::test_support::resolution::test_support::resolve_complete(request)
                .unwrap();
        source_compiler::test_support::typing::lower_symbol_resolved_trees(&resolved).unwrap()
    }

    fn prepare(
        typed: source_compiler::representations::source_state::TypedTrees,
    ) -> Result<
        source_compiler::test_support::FrozenSource,
        source_compiler::SourcePreparationFailure,
    > {
        let entry = typed.realized_machine_named("build").unwrap().symbol;
        source_compiler::test_support::prepare_source_for_test(
            source_compiler::test_support::SourcePreparationRequest {
                program: typed,
                accounting: Default::default(),
                admission: Default::default(),
                compilation: source_compiler::test_support::TerminalSourceCompilation {
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[],
                    purpose: source_provenance::DependencyScope::Build,
                    selected: &[],
                    bindings: &[],
                    calling: None,
                    providers: None,
                    supplies: &[],
                },
            },
        )
    }

    #[test]
    fn staged_reads_must_match_the_retyped_build_by_declaration_and_value() {
        let prepared = prepare(source(
            "const FIRST:u64=4u64; const SECOND:u64=9u64; machine build()->u64 {FIRST + SECOND}",
        ))
        .unwrap();
        let current = BuildConstants {
            folded_under_providers: false,
            read: source_compiler::publication::ConstantRead::from_preparation(&prepared.program),
        };
        assert_eq!(current.read.len(), 2);
        let const_index = super::RejoinableConstIndex::from_typed(prepared.program.trees());
        let compare = |staged: &BuildConstants| {
            super::compare_rejoined_constants(staged, &current, &const_index)
        };
        // Separate stages can execute in a different order and demand a constant twice.
        let mut staged = current.clone();
        staged.read.reverse();
        staged.read.push(staged.read[0].clone());
        compare(&staged).unwrap();

        let mut incomplete = staged.clone();
        incomplete.read[2].value = None;
        let refusals = settle(&incomplete).unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);
        assert!(refusals[0].message.contains(&incomplete.read[2].name));

        // A conflicting repeat must survive deduplication and fail the comparison.
        staged.read[2].value = staged.read[1].value.clone();
        let refusals = compare(&staged).unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);
        assert!(refusals[0].message.contains("value"), "{refusals:?}");
    }

    #[test]
    fn independent_build_contexts_keep_actual_constant_demands_and_charge_each_run() {
        for (initializer, executions) in [("answer()", 1), ("4u64", 0)] {
            let text = format!(
                "const VALUE:u64={initializer}; const OTHER:u64=9u64; machine answer()->u64 {{4u64}} machine build()->u64 {{VALUE}}"
            );
            let first = prepare(source(&text)).unwrap();
            let next = prepare(source(&text)).unwrap();
            let first_constants =
                source_compiler::publication::ConstantRead::from_preparation(&first.program);
            let next_constants =
                source_compiler::publication::ConstantRead::from_preparation(&next.program);
            assert_ne!(
                first.program.trees().identity.get(),
                next.program.trees().identity.get()
            );
            assert_eq!(
                first_constants.len(),
                1,
                "the actual demand survives literal substitution"
            );
            assert_eq!(first_constants[0].name, "VALUE");
            let old = BuildConstants {
                folded_under_providers: false,
                read: first_constants.clone(),
            };
            let current = BuildConstants {
                folded_under_providers: false,
                read: next_constants.clone(),
            };
            let next_const_index = super::RejoinableConstIndex::from_typed(next.program.trees());
            super::compare_rejoined_constants(&old, &current, &next_const_index).unwrap();
            let missing = BuildConstants::default();
            assert!(super::compare_rejoined_constants(&old, &missing, &next_const_index).is_err());
            let other = next
                .program
                .trees()
                .const_declarations()
                .iter()
                .find(|declaration| {
                    next.program.trees().symbols.name(declaration.symbol) == "OTHER"
                })
                .unwrap();
            let mut wrong = current.clone();
            wrong.read[0].value = other.evaluated_value.clone();
            assert!(super::compare_rejoined_constants(&old, &wrong, &next_const_index).is_err());
            assert_eq!(first.accounting.receipts().len(), executions);
            let mut joined = first.accounting.clone();
            joined.append(first.accounting.clone());
            assert_eq!(
                joined.receipts().len(),
                executions,
                "a held occurrence is charged once"
            );
            joined.append(next.accounting.clone());
            assert_eq!(
                joined.receipts().len(),
                executions * 2,
                "a fresh invocation is a second charge"
            );
            let retyped = source(&text);
            let entry = retyped.realized_machine_named("build").unwrap().symbol;
            let fresh = super::settle_rejoined_build_slice(
                &old,
                &Default::default(),
                &retyped,
                entry,
                None,
                None,
                &Default::default(),
                BuildSubjectValidation::Checked,
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .unwrap();
            assert_eq!(fresh.receipts().len(), executions);
            joined.append(fresh);
            assert_eq!(
                joined.receipts().len(),
                executions * 3,
                "settlement executes a third independent Build request"
            );
            joined.validate_charges().unwrap();
        }
    }

    #[test]
    fn a_retyped_value_cannot_replace_its_fresh_computation_receipt() {
        let mut typed = source(
            "const VALUE:u64=answer(); const OTHER:u64=9u64; machine answer()->u64 {4u64} machine build()->u64 {VALUE}",
        );
        let other = typed
            .const_declarations()
            .iter()
            .find(|declaration| typed.symbols.name(declaration.symbol) == "OTHER")
            .unwrap()
            .evaluated_value
            .clone();
        let value = typed
            .roots
            .const_declarations
            .handles()
            .find(|handle| {
                typed
                    .symbols
                    .name(typed.tables.const_declarations.get(*handle).symbol)
                    == "VALUE"
            })
            .unwrap();
        typed
            .tables
            .const_declarations
            .get_mut(value)
            .evaluated_value = other;
        let failure = match prepare(typed) {
            Err(failure) => failure,
            Ok(_) => panic!("a retyped value is not a receipt"),
        };
        assert!(diagnostics::join_messages(&failure.diagnostics).contains("receipt"));
        assert!(failure.accounting.receipts().is_empty());
    }

    #[test]
    fn later_refusal_and_pending_consent_retain_the_actual_earlier_work() {
        use package_compilation::build_execution::{
            RestrictedBuildBounds, RestrictedBuildOperation, RestrictedBuildRequest,
        };
        let prepared = prepare(source(
            "const VALUE:u64=answer(); machine answer()->u64 {4u64} machine build()->u64 {VALUE}",
        ))
        .unwrap();
        assert_eq!(prepared.accounting.receipts().len(), 1);
        let failure = CompileFailure::Diagnostics(vec![
            diagnostics::Diagnostic::error("later admission refused")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ])
        .with_source_completion_accounting(prepared.accounting.clone());
        assert_eq!(
            failure
                .source_completion_accounting()
                .unwrap()
                .receipts()
                .len(),
            1
        );
        let request = RestrictedBuildRequest::from_retained(
            RestrictedBuildOperation::ScopedFilesystemExecution,
            Vec::new(),
            Vec::new(),
            RestrictedBuildBounds::from_retained(None, None, Vec::new(), false),
            None,
            None,
        );
        let failure = CompileFailure::BuildConsentRequired {
            site: package_compilation::build_execution::RestrictedBuildSite {
                subject: None,
                entry: "build".into(),
                program: [7; 32],
            },
            requests: vec![request.clone()],
            accounting: prepared.accounting.clone(),
        }
        .with_source_completion_accounting(prepared.accounting.clone());
        let CompileFailure::BuildConsentRequired {
            requests,
            accounting,
            ..
        } = failure
        else {
            panic!("costs cannot replace the pending consent kind")
        };
        assert_eq!(requests, vec![request]);
        assert_eq!(accounting.receipts().len(), 1);
        accounting.validate_charges().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_admission_error(refusal: &diagnostics::Diagnostic) {
        assert_eq!(refusal.severity, diagnostics::DiagnosticSeverity::Error);
        assert_eq!(
            refusal.refusal_kind,
            Some(diagnostics::BuildRefusalKind::BuildAdmissionInvalid.into()),
            "{refusal:?}"
        );
    }

    #[test]
    fn compare_rejoined_constants_accepts_and_refuses_via_frozen_syntax_without_typed_trees() {
        let text =
            "const FIRST:u64=4u64; const SECOND:u64=9u64; machine build()->u64 {FIRST + SECOND}";
        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        let source_file = sources
            .add_checked_instance(
                "/unit/build.omg".into(),
                text,
                "/unit".into(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .clone();
        let tokens = crate::build_execution::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::build_execution::frontend_fixture::parse_syntax_trees_with_id(
            source_file.source_id,
            &tokens,
        )
        .unwrap();
        let index = super::RejoinableConstIndex::from_syntax(&syntax, &sources);

        let first_offset = text.find("FIRST").unwrap();
        let second_offset = text.find("SECOND").unwrap();
        let first_decl = source_admission::RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            source_text::Span::new(first_offset, first_offset + "FIRST".len()),
            symbols::SymbolKind::Const,
        );
        let second_decl = source_admission::RetainedDeclaration::from_source_occurrence(
            source_file,
            source_text::Span::new(second_offset, second_offset + "SECOND".len()),
            symbols::SymbolKind::Const,
        );
        let current = BuildConstants {
            folded_under_providers: false,
            read: vec![
                source_compiler::publication::ConstantRead {
                    name: "FIRST".to_owned(),
                    declaration: Some(first_decl),
                    value: Some("u64:4".to_owned().into()),
                },
                source_compiler::publication::ConstantRead {
                    name: "SECOND".to_owned(),
                    declaration: Some(second_decl),
                    value: Some("u64:9".to_owned().into()),
                },
            ],
        };

        // Reversed order + matching duplicate passes without TypedTrees.
        let mut staged = current.clone();
        staged.read.reverse();
        staged.read.push(staged.read[0].clone());
        super::compare_rejoined_constants(&staged, &current, &index).unwrap();

        // Conflicting duplicate value fails closed.
        staged.read[2].value = Some("u64:99".to_owned().into());
        let refusals = super::compare_rejoined_constants(&staged, &current, &index).unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);

        // Missing constant demand fails closed.
        assert!(
            super::compare_rejoined_constants(&BuildConstants::default(), &current, &index)
                .is_err()
        );
    }
}

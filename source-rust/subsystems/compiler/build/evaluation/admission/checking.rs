// Compares Build constant reads against a frozen-syntax `RejoinableConstIndex` when a returned Build rejoins the Product.

use crate::build_evaluation_result::{BuildConstants, BuildSubjectValidation, CompileFailure};
use diagnostics::Diagnostic;

/// Settle a rejoined Build slice directly from a compiled
/// [`source_compiler::SideTableBuildInvocation`] without constructing legacy `TypedTrees`.
///
/// Fails closed if provider-folding provenance differs between the executed and
/// retyped Build contexts, if any read in either context lacks a rejoinable
/// declaration or evaluated value, or if the rejoined `(const_id, value)` sets
/// differ between `constants` and `current_constants`.
pub fn settle_rejoined_build_slice_from_side_tables(
    constants: &BuildConstants,
    current_constants: &BuildConstants,
    rejoined: &source_compiler::SideTableBuildInvocation,
    subject_validation: BuildSubjectValidation,
) -> Result<source_compiler::compile_time_invocations::SourceCompletionAccounting, CompileFailure> {
    if constants.folded_under_providers != current_constants.folded_under_providers {
        return Err(vec![
            Diagnostic::error(
                "retyped Build constant provider-folding provenance differs from the executed Build context",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
        .into());
    }
    if constants.read.is_empty()
        && current_constants.read.is_empty()
        && subject_validation != BuildSubjectValidation::NeedsOwnerCheck
    {
        return Ok(Default::default());
    }
    let refusals = constants
        .read
        .iter()
        .chain(current_constants.read.iter())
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
    entries: Vec<(source_admission::SourceFile, source_text::Span, u64)>, // Sorted by `(path, start, end, ordinal)` for `partition_point` lookup.
}

impl RejoinableConstIndex {
    pub(crate) fn from_entries(
        entries: impl IntoIterator<Item = (source_admission::SourceFile, source_text::Span, u64)>,
    ) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        if entries.len() > 1
            && !entries.is_sorted_by_key(|row| (row.0.path.as_ref(), row.1.start, row.1.end, row.2))
        {
            entries.sort_unstable_by(|left, right| {
                (left.0.path.as_ref(), left.1.start, left.1.end, left.2).cmp(&(
                    right.0.path.as_ref(),
                    right.1.start,
                    right.1.end,
                    right.2,
                ))
            });
        }
        Self { entries }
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
        let key = (declaration.source().path.as_ref(), span.start, span.end);
        let start = self
            .entries
            .partition_point(|row| (row.0.path.as_ref(), row.1.start, row.1.end) < key);
        let mut selected: Option<u64> = None;
        for row in self.entries[start..]
            .iter()
            .take_while(|row| (row.0.path.as_ref(), row.1.start, row.1.end) == key)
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

// The compiler checks the whole Build file before Build runs
// (`wiki/spec/build/command_line.md`). A root without a package graph has no
// owner until Build returns, so `check_only` is the same Build stage typed with
// the root's own files under the capture's provisional owner, and the boundaries
// it declares can be named. Nothing this judgment produces runs or is published:
// its invocation and its evaluation receipts are dropped here. Its verdict stands,
// and the constants it read are anchored again on the unowned sources Build runs,
// so the check under the real owner compares the same full set.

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
        let first_declaration = source_admission::RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            source_text::Span::new(first_offset, first_offset + "FIRST".len()),
            symbols::SymbolKind::Const,
        );
        let second_declaration = source_admission::RetainedDeclaration::from_source_occurrence(
            source_file,
            source_text::Span::new(second_offset, second_offset + "SECOND".len()),
            symbols::SymbolKind::Const,
        );
        let current = BuildConstants {
            folded_under_providers: false,
            read: vec![
                source_compiler::publication::ConstantRead {
                    name: Box::from("FIRST"),
                    declaration: Some(first_declaration),
                    value: Some("u64:4".to_owned().into()),
                },
                source_compiler::publication::ConstantRead {
                    name: Box::from("SECOND"),
                    declaration: Some(second_declaration),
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

        // Missing declaration or value in compare_rejoined_constants fails closed.
        let mut missing_decl = current.clone();
        missing_decl.read[0].declaration = None;
        let refusals =
            super::compare_rejoined_constants(&missing_decl, &current, &index).unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);

        let mut missing_value = current.clone();
        missing_value.read[1].value = None;
        let refusals =
            super::compare_rejoined_constants(&current, &missing_value, &index).unwrap_err();
        assert_eq!(refusals.len(), 1);
        assert_admission_error(&refusals[0]);
    }
}

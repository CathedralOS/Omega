// Editable dependency projection from parsed `build.omg` syntax trees.
//
// We parse `build.omg`, locate its free `build` entry via `editable_build`, project
// unconditional direct Product registrations in source order via `calls`, and then sweep
// the entire expression arena with `reject_unprojected_dependency_syntax` so no conditional
// or computed dependency calls slip past the editor.

// This projection exists only to find conservative edit windows and verify automated edits;
// the executed Build plan decides the actual dependencies during resolution and compilation.

use super::DependencySourceRequest;
use super::error::DependencyProjectionError;
use super::policy::reject_unprojected_dependency_syntax;
use crate::declarations::editable_build;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionHandle;

mod calls;

pub(crate) struct EditableDependency {
    pub request: DependencySourceRequest,
    pub source: ExpressionHandle, // AST handle of the `Source::...` literal, used for targeted span edits like Git revision updates.
}

pub(crate) struct EditableSource<'a> {
    pub parsed: source_syntax::ParsedText<'a>,
    pub entry: editable_build::BuildEntrySyntaxProjection,
    pub rows: Vec<EditableDependency>,
}

pub(crate) fn extract_requests_from_source(
    source: &str,
) -> Result<Vec<DependencySourceRequest>, DependencyProjectionError> {
    let parsed = parse_build(source)?;
    let entry = project_entry(&parsed.syntax)?;
    Ok(project_editable_dependencies(&parsed.syntax, &entry)?
        .into_iter()
        .map(|row| row.request)
        .collect())
}

pub(crate) fn project_source_for_edit(
    source: &str,
) -> Result<EditableSource<'_>, DependencyProjectionError> {
    let parsed = parse_build(source)?;
    let entry = project_entry(&parsed.syntax)?;
    let rows = project_editable_dependencies(&parsed.syntax, &entry)?;
    Ok(EditableSource {
        parsed,
        entry,
        rows,
    })
}

fn parse_build(source: &str) -> Result<source_syntax::ParsedText<'_>, DependencyProjectionError> {
    source_syntax::parse_text(source).map_err(|error| match error {
        source_syntax::SourceParseError::Lex { message, .. } => DependencyProjectionError::Lex {
            message: message.as_ref().to_owned(),
        },
        source_syntax::SourceParseError::Parse { message, .. } => {
            DependencyProjectionError::Parse {
                message: message.as_ref().to_owned(),
            }
        }
    })
}

fn project_entry(
    syntax_trees: &SyntaxTrees,
) -> Result<editable_build::BuildEntrySyntaxProjection, DependencyProjectionError> {
    match editable_build::project_build_entry_syntax(syntax_trees) {
        Ok(projection) => Ok(projection),
        Err(error @ DependencyProjectionError::MissingBuildMachine) => {
            // Even without a `build` machine, reject stray dependency literals or calls
            // so callers see `UnsupportedDependencyShape` rather than a misleading missing-entry error.
            reject_unprojected_dependency_syntax(syntax_trees, &[], &[])?;
            Err(error)
        }
        Err(error) => Err(error),
    }
}

fn project_editable_dependencies(
    syntax_trees: &SyntaxTrees,
    build_entry: &editable_build::BuildEntrySyntaxProjection,
) -> Result<Vec<EditableDependency>, DependencyProjectionError> {
    let dependencies = calls::project_direct_dependencies(syntax_trees, build_entry)?;
    let sources: Vec<_> = dependencies.rows.iter().map(|row| row.source).collect();
    reject_unprojected_dependency_syntax(syntax_trees, &sources, &dependencies.accepted_calls)?;
    Ok(dependencies.rows)
}

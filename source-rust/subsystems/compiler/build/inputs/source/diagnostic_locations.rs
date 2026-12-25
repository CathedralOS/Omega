// Resolves diagnostic `SourceSpan` locations against the admitted `SourceMap` and active package names while both are in scope.
use crate::PackageCompilationInputs;
use diagnostics::Diagnostic;

pub fn attribute_diagnostics(
    diagnostics: &mut [Diagnostic],
    sources: &source_compiler::representations::source_inputs::SourceMap,
    package_inputs: Option<&PackageCompilationInputs>,
) {
    let mut cursor = diagnostics::DiagnosticLineCursor::default();
    for diagnostic in diagnostics {
        // Leave already-attributed diagnostics untouched so earlier stage attributions survive.
        if diagnostic.resolved_location.is_some() {
            continue;
        }
        let Some(source_span) = diagnostic.source_span else {
            continue;
        };
        if source_span == source_text::SourceSpan::default() {
            continue;
        }
        let Some(file) = sources.file_at(source_span) else {
            continue;
        };
        let position = cursor.resolve(&file.source, source_span.span);
        let package = file
            .package_identity
            .and_then(|identity| package_inputs.and_then(|inputs| inputs.package_name(identity)))
            .map(str::to_string);
        diagnostic.resolved_location = Some(diagnostics::ResolvedSourceLocation {
            package,
            path: file.path.to_path_buf(),
            line: position.line as u32,
            column: position.column as u32,
        });
    }
}

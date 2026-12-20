// Console adapters for `omega` subcommands.
//
// Each submodule translates a validated `arguments::Invocation` variant into
// calls on `omega::build`, `package_manager`, `execution`, `inspection`, or
// `omega_source`, formats human-readable or machine-readable output, and maps
// failure verdicts to the CLI's documented exit codes. This file also holds
// shared warning printers for unused imports and unused declarations so
// `compile` and `execution` format them identically.
//
// Scope boundary: compiler semantics, package transactions, and artifact
// admission do not live here. Keep these modules thin presentation and exit
// adapters over the library crates.

#[path = "analyze/analyze.rs"]
pub(crate) mod analyze;
#[path = "compile/compile.rs"]
pub(crate) mod compile;
pub(crate) mod format;
#[path = "inspect/inspect.rs"]
pub(crate) mod inspect;
#[path = "packages/packages.rs"]
pub(crate) mod packages;
pub(crate) mod parse;
pub(crate) mod rewrite;
#[path = "run/run.rs"]
pub(crate) mod run;

pub(crate) fn report_unused_imports(imports: &project_build::FileImportAdvisories) {
    let warnings = imports.warnings();
    if !warnings.is_empty() {
        let mut text = String::new();
        diagnostics::write_diagnostics(&mut text, &warnings).expect("writing to a String succeeds");
        eprintln!("{text}");
    }
}

pub(crate) fn report_unused_declarations(declarations: &project_build::DeclarationUsageAdvisories) {
    let warnings = declarations.warnings();
    if !warnings.is_empty() {
        let mut text = String::new();
        diagnostics::write_diagnostics(&mut text, &warnings).expect("writing to a String succeeds");
        eprintln!("{text}");
    }
}

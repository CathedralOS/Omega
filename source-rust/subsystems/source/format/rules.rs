//! Internal formatting ruleset for `omega source format`.
//!
//! Kept crate-private for now so the default formatting policy can evolve
//! freely without committing to a public configuration file schema yet.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BraceStyle {
    /// Opening `{` stays on the same line as the header (`transition x {`).
    SameLine,
    /// Opening `{` moves to its own line when contract/effect clauses are
    /// present, and stays on the same line when no clauses are present.
    HybridByClauses,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ParamLayout {
    /// Parameters stack vertically, one per indented line.
    Vertical,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TrailingComma {
    /// Never emit a trailing comma after the last item in a list.
    Never,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RedundantImportAlias {
    /// Omit `as <name>` on `use .../<name>.omg as <name>;` when `<name>` is
    /// already the implicit default alias produced by the parser.
    Strip,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FormatRules {
    pub indent_width: usize,
    pub max_width: usize,
    pub array_width: usize,
    pub chain_width: usize,
    pub max_blank_lines: usize,
    pub machine_braces: BraceStyle,
    pub control_braces: BraceStyle,
    pub decl_braces: BraceStyle,
    pub param_layout: ParamLayout,
    /// Break empty `()` across two lines when followed by `-> RetType`
    /// (`machine f(\n) -> bool {`), keeping `machine f() {` compact when
    /// neither parameters nor a return type are present.
    pub break_empty_params_before_return: bool,
    pub clause_indent: usize,
    pub trailing_comma: TrailingComma,
    pub redundant_import_alias: RedundantImportAlias,
}

impl Default for FormatRules {
    fn default() -> Self {
        Self {
            indent_width: 4,
            max_width: 160,
            array_width: 64,
            chain_width: 64,
            max_blank_lines: 1,
            machine_braces: BraceStyle::HybridByClauses,
            control_braces: BraceStyle::SameLine,
            decl_braces: BraceStyle::HybridByClauses,
            param_layout: ParamLayout::Vertical,
            break_empty_params_before_return: true,
            clause_indent: 4,
            trailing_comma: TrailingComma::Never,
            redundant_import_alias: RedundantImportAlias::Strip,
        }
    }
}

// Crate-private formatting policy knobs consumed by the formatter printer.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BraceStyle {
    /// Opening `{` stays on the same line as the header (`transition x {`).
    SameLine,
    /// Opening `{` moves to its own line when contract/effect clauses are
    /// present, and stays on the same line when no clauses are present.
    HybridByClauses,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ParameterLayout {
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
    // Indentation and byte-column wrapping thresholds.
    pub indent_width: usize, // Spaces per block/continuation nesting level.
    pub max_width: usize,    // Soft byte-column limit before clauses, chains, and lists wrap.
    pub array_width: usize, // Max inline byte width for `[...]` and `{...}` literals before stacking.
    pub chain_wrap_width: usize, // Byte column past indent where `.method(...)` call chains start breaking.
    pub max_blank_lines: usize, // Consecutive blank lines allowed (`0` suppresses all blank lines).

    // Brace placement, parameter stacking, and lossless token-stripping policy.
    pub machine_brace_style: BraceStyle,
    pub control_flow_brace_style: BraceStyle,
    pub declaration_brace_style: BraceStyle,
    pub parameter_layout: ParameterLayout,
    /// Break empty `()` across two lines when followed by `-> RetType`
    /// (`machine f(\n) -> bool {`), keeping `machine f() {` compact when
    /// neither parameters nor a return type are present.
    pub break_empty_parameters_before_return_type: bool,
    pub clause_indent_width: usize, // Extra indent for machine/declaration header clauses (`requires`, etc.).
    pub trailing_comma: TrailingComma,
    pub redundant_import_alias: RedundantImportAlias,
}

impl Default for FormatRules {
    fn default() -> Self {
        Self {
            indent_width: 4,
            max_width: 160,
            array_width: 64,
            chain_wrap_width: 64,
            max_blank_lines: 1,
            machine_brace_style: BraceStyle::HybridByClauses,
            control_flow_brace_style: BraceStyle::SameLine,
            declaration_brace_style: BraceStyle::HybridByClauses,
            parameter_layout: ParameterLayout::Vertical,
            break_empty_parameters_before_return_type: true,
            clause_indent_width: 4,
            trailing_comma: TrailingComma::Never,
            redundant_import_alias: RedundantImportAlias::Strip,
        }
    }
}

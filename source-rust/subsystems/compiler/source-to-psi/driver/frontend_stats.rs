//! Per-stage frontend counts and timing/RSS baseline hooks for `source-to-psi`.
//!
//! Mechanism (Notes Last Updated: 2026-12-16)
//!
//! This module records flat, copyable `u64` counts at each representation
//! boundary of the target-neutral frontend (`00_ingest` through `03_check`):
//! - Stage 01 (`SyntaxStageCounts`): root item, item, expression, statement,
//!   and type-reference arena counts from `SyntaxTrees`.
//! - Stage 02 (`ResolvedStageCounts`): resolved symbol counts from `SymbolTable`.
//! - Stage 03 (`TypedStageCounts`): typed machine, expression, statement, and
//!   type-reference counts from `TypedTrees`.
//! - Stage 04 (`PreparedStageCounts`): prepared machine, specialization,
//!   constant, and domain-schema counts from `PreparedTypedTrees`.
//! - Stage 05/06 (`LoweredPsiStageCounts`): lowered Psi machine, basic-block,
//!   operation, and checking-obligation counts from `TerminalModule` /
//!   `Elaboration`.
//! - Baseline (`StageBaselineSnapshot`): elapsed wall-clock microseconds plus
//!   optional Linux `/proc/self/status` RSS / peak-RSS KiB snapshots.
//!
//! Scope Boundary
//!
//! Every count constructor reads existing arena/slice lengths in O(1) (or
//! linear over machine headers for block/operation totals) without mutating
//! representations or walking AST bodies. Default driver calls (`publish_stage`)
//! pass `None` for stats so quiet compilations pay zero overhead.

use std::time::Duration;

use crate::driver::compile_product::CompletedProductSource;

/// Stage 01 syntax arena counts captured from `SyntaxTrees`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SyntaxStageCounts {
    pub root_item_count: u64,
    pub item_count: u64,
    pub expression_count: u64,
    pub statement_count: u64,
    pub type_reference_count: u64,
    pub total_node_count: u64,
}

impl SyntaxStageCounts {
    pub fn from_syntax_trees(syntax: &syntax_trees::SyntaxTrees) -> Self {
        let table_counts = syntax.table_counts();
        Self {
            root_item_count: syntax.root_item_count() as u64,
            item_count: table_counts.item_count as u64,
            expression_count: table_counts.expression_count as u64,
            statement_count: table_counts.statement_count as u64,
            type_reference_count: table_counts.type_reference_count as u64,
            total_node_count: table_counts.total_count() as u64,
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.root_item_count = self.root_item_count.saturating_add(other.root_item_count);
        self.item_count = self.item_count.saturating_add(other.item_count);
        self.expression_count = self.expression_count.saturating_add(other.expression_count);
        self.statement_count = self.statement_count.saturating_add(other.statement_count);
        self.type_reference_count = self
            .type_reference_count
            .saturating_add(other.type_reference_count);
        self.total_node_count = self.total_node_count.saturating_add(other.total_node_count);
    }
}

/// Stage 02 symbol-resolution counts captured from `SymbolTable`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ResolvedStageCounts {
    pub symbol_count: u64,
}

impl ResolvedStageCounts {
    pub fn from_symbol_table(symbols: &source_symbol_table::source_symbols::SymbolTable) -> Self {
        Self {
            symbol_count: symbols.symbols().nodes().len() as u64,
        }
    }

    /// Captures resolved symbol count from Stage 02's additive [`symbol_resolved_trees::side_table::ResolvedSideTable`].
    pub fn from_side_table(
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    ) -> Self {
        let max_symbol_raw = resolved
            .expr_syms
            .as_slice()
            .iter()
            .chain(resolved.type_syms.as_slice().iter())
            .chain(resolved.item_syms.as_slice().iter())
            .chain(resolved.local_syms.as_slice().iter())
            .copied()
            .max()
            .unwrap_or(0);
        Self {
            symbol_count: max_symbol_raw as u64,
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.symbol_count = self.symbol_count.saturating_add(other.symbol_count);
    }
}

/// Stage 03 typed-tree counts captured from `TypedTrees`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TypedStageCounts {
    pub machine_count: u64,
    pub expression_count: u64,
    pub statement_count: u64,
    pub type_reference_count: u64,
    pub total_node_count: u64,
}

impl TypedStageCounts {
    pub fn from_typed_trees(typed: &typed_trees::TypedTrees) -> Self {
        let expression_count = typed.expression_table.expression_count() as u64;
        let statement_count = typed.statement_table.statement_count() as u64;
        let type_reference_count = typed.type_reference_table.type_reference_count() as u64;
        Self {
            machine_count: typed.machines().len() as u64,
            expression_count,
            statement_count,
            type_reference_count,
            total_node_count: expression_count
                .saturating_add(statement_count)
                .saturating_add(type_reference_count),
        }
    }

    /// Captures Stage 03 counts from the additive [`typed_trees::side_table::TypedSideTable`].
    pub fn from_side_table(typed: &typed_trees::side_table::TypedSideTable) -> Self {
        let machine_count = typed
            .item_types
            .as_slice()
            .iter()
            .copied()
            .filter_map(typed_trees::side_table::TypeId::new)
            .filter(|&type_id| {
                typed.type_pool.kind(type_id) == Some(typed_trees::side_table::TypeKind::Machine)
            })
            .count() as u64;
        let expression_count = typed.expr_types.len() as u64;
        let statement_count = typed.local_types.len() as u64;
        let type_reference_count = typed.type_ref_types.len() as u64;
        Self {
            machine_count,
            expression_count,
            statement_count,
            type_reference_count,
            total_node_count: expression_count
                .saturating_add(statement_count)
                .saturating_add(type_reference_count),
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.machine_count = self.machine_count.saturating_add(other.machine_count);
        self.expression_count = self.expression_count.saturating_add(other.expression_count);
        self.statement_count = self.statement_count.saturating_add(other.statement_count);
        self.type_reference_count = self
            .type_reference_count
            .saturating_add(other.type_reference_count);
        self.total_node_count = self.total_node_count.saturating_add(other.total_node_count);
    }
}

/// Stage 04 preparation counts captured from `PreparedTypedTrees`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PreparedStageCounts {
    pub machine_count: u64,
    pub specialization_count: u64,
    pub constant_count: u64,
    pub domain_schema_count: u64,
}

impl PreparedStageCounts {
    pub fn from_prepared_trees(prepared: &prepared_source::PreparedTypedTrees) -> Self {
        let typed = prepared.trees();
        Self {
            machine_count: typed.machines().len() as u64,
            specialization_count: typed.machine_specializations.len() as u64,
            constant_count: prepared.constants().count() as u64,
            domain_schema_count: prepared.domain_schemas().len() as u64,
        }
    }

    /// Captures Stage 04 counts from the additive [`prepared_source::side_table::PreparedSideTable`].
    pub fn from_side_table(prepared: &prepared_source::side_table::PreparedSideTable) -> Self {
        let specialization_count = prepared.specs.len() as u64;
        Self {
            machine_count: specialization_count,
            specialization_count,
            constant_count: prepared.const_values.len() as u64,
            domain_schema_count: prepared.provider_bindings.len() as u64,
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.machine_count = self.machine_count.saturating_add(other.machine_count);
        self.specialization_count = self
            .specialization_count
            .saturating_add(other.specialization_count);
        self.constant_count = self.constant_count.saturating_add(other.constant_count);
        self.domain_schema_count = self
            .domain_schema_count
            .saturating_add(other.domain_schema_count);
    }
}

/// Stage 05/06 lowered Psi counts captured from `TerminalModule` / `Elaboration`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LoweredPsiStageCounts {
    pub machine_count: u64,
    pub block_count: u64,
    pub operation_count: u64,
    pub obligation_count: u64,
}

impl LoweredPsiStageCounts {
    pub fn from_terminal_module(module: &terminal_psi::TerminalModule) -> Self {
        let block_count = module
            .machines
            .iter()
            .map(|machine| machine.blocks.len() as u64)
            .sum();
        Self {
            machine_count: module.machines.len() as u64,
            block_count,
            operation_count: module.operation_count(),
            obligation_count: 0,
        }
    }

    pub fn from_elaboration(elaboration: &terminal_check_tables::program::Elaboration) -> Self {
        let mut counts = Self::from_terminal_module(&elaboration.module);
        counts.operation_count = elaboration.lowered_instruction_count();
        counts.obligation_count = elaboration.obligation_count();
        counts
    }

    pub fn merge(&mut self, other: &Self) {
        self.machine_count = self.machine_count.saturating_add(other.machine_count);
        self.block_count = self.block_count.saturating_add(other.block_count);
        self.operation_count = self.operation_count.saturating_add(other.operation_count);
        self.obligation_count = self.obligation_count.saturating_add(other.obligation_count);
    }
}

/// Wall-clock duration and optional process-memory baseline snapshot.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct StageBaselineSnapshot {
    pub wall_microseconds: u64,
    pub rss_kib: Option<u64>,
    pub peak_rss_kib: Option<u64>,
}

impl StageBaselineSnapshot {
    pub fn capture(elapsed: Duration) -> Self {
        let (rss_kib, peak_rss_kib) = current_process_memory_kib();
        Self {
            wall_microseconds: elapsed.as_micros().min(u64::MAX as u128) as u64,
            rss_kib,
            peak_rss_kib,
        }
    }
}

/// Aggregated per-stage counts and baseline snapshot across `source-to-psi`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FrontendStageStats {
    pub syntax: SyntaxStageCounts,
    pub resolved: ResolvedStageCounts,
    pub typed: TypedStageCounts,
    pub prepared: PreparedStageCounts,
    pub lowered_psi: LoweredPsiStageCounts,
    pub baseline: Option<StageBaselineSnapshot>,
}

impl FrontendStageStats {
    pub fn record_syntax(&mut self, syntax: &syntax_trees::SyntaxTrees) {
        self.syntax = SyntaxStageCounts::from_syntax_trees(syntax);
    }

    pub fn record_resolved_table(
        &mut self,
        symbols: &source_symbol_table::source_symbols::SymbolTable,
    ) {
        self.resolved = ResolvedStageCounts::from_symbol_table(symbols);
    }

    pub fn record_resolved_side_table(
        &mut self,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    ) {
        self.resolved = ResolvedStageCounts::from_side_table(resolved);
    }

    pub fn record_typed(&mut self, typed: &typed_trees::TypedTrees) {
        self.typed = TypedStageCounts::from_typed_trees(typed);
    }

    pub fn record_typed_side_table(&mut self, typed: &typed_trees::side_table::TypedSideTable) {
        self.typed = TypedStageCounts::from_side_table(typed);
    }

    pub fn record_prepared(&mut self, prepared: &prepared_source::PreparedTypedTrees) {
        self.prepared = PreparedStageCounts::from_prepared_trees(prepared);
    }

    pub fn record_prepared_side_table(
        &mut self,
        prepared: &prepared_source::side_table::PreparedSideTable,
    ) {
        self.prepared = PreparedStageCounts::from_side_table(prepared);
    }

    pub fn record_lowered_elaboration(
        &mut self,
        elaboration: &terminal_check_tables::program::Elaboration,
    ) {
        self.lowered_psi = LoweredPsiStageCounts::from_elaboration(elaboration);
    }

    pub fn record_baseline(&mut self, elapsed: Duration) {
        self.baseline = Some(StageBaselineSnapshot::capture(elapsed));
    }

    /// Populate post-judgment stage counts from a completed product compilation.
    pub(crate) fn record_completed_product(
        &mut self,
        checked: &CompletedProductSource,
        elapsed: Option<Duration>,
    ) {
        self.record_resolved_table(&checked.program.symbols);
        self.record_typed(&checked.program);
        if let Ok(accepted) = checked.terminal_publication.accepted() {
            self.record_prepared(accepted.prepared());
            self.record_lowered_elaboration(accepted.closure().elaboration());
        }
        if let Some(duration) = elapsed {
            self.record_baseline(duration);
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.syntax.merge(&other.syntax);
        self.resolved.merge(&other.resolved);
        self.typed.merge(&other.typed);
        self.prepared.merge(&other.prepared);
        self.lowered_psi.merge(&other.lowered_psi);
        self.baseline = match (self.baseline, other.baseline) {
            (Some(current), Some(incoming)) => Some(StageBaselineSnapshot {
                wall_microseconds: current
                    .wall_microseconds
                    .saturating_add(incoming.wall_microseconds),
                rss_kib: match (current.rss_kib, incoming.rss_kib) {
                    (Some(left), Some(right)) => Some(left.max(right)),
                    (left, right) => left.or(right),
                },
                peak_rss_kib: match (current.peak_rss_kib, incoming.peak_rss_kib) {
                    (Some(left), Some(right)) => Some(left.max(right)),
                    (left, right) => left.or(right),
                },
            }),
            (current, incoming) => current.or(incoming),
        };
    }

    /// Single-line baseline summary for diagnostics and benchmark reports.
    #[cfg(test)]
    pub fn summary_line(&self) -> String {
        let mut summary = format!(
            "syntax_nodes={} resolved_symbols={} typed_nodes={} typed_types={} prepared_machines={} prepared_specializations={} prepared_consts={} psi_machines={} psi_blocks={} psi_ops={} psi_obligations={}",
            self.syntax.total_node_count,
            self.resolved.symbol_count,
            self.typed.total_node_count,
            self.typed.type_reference_count,
            self.prepared.machine_count,
            self.prepared.specialization_count,
            self.prepared.constant_count,
            self.lowered_psi.machine_count,
            self.lowered_psi.block_count,
            self.lowered_psi.operation_count,
            self.lowered_psi.obligation_count,
        );
        if let Some(baseline) = self.baseline {
            summary.push_str(&format!(" wall_us={}", baseline.wall_microseconds));
            if let Some(rss_kib) = baseline.rss_kib {
                summary.push_str(&format!(" rss_kib={rss_kib}"));
            }
            if let Some(peak_rss_kib) = baseline.peak_rss_kib {
                summary.push_str(&format!(" peak_rss_kib={peak_rss_kib}"));
            }
        }
        summary
    }
}

fn current_process_memory_kib() -> (Option<u64>, Option<u64>) {
    if !cfg!(target_os = "linux") {
        return (None, None);
    }
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return (None, None);
    };
    (
        parse_proc_status_kib(&status, "VmRSS:"),
        parse_proc_status_kib(&status, "VmHWM:"),
    )
}

fn parse_proc_status_kib(status: &str, field: &str) -> Option<u64> {
    status
        .lines()
        .find_map(|line| line.strip_prefix(field))
        .and_then(|rest| rest.split_whitespace().next()?.parse::<u64>().ok())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::frontend_fixture::Lexer;
    use std::sync::Arc;

    #[test]
    fn parse_proc_status_kib_extracts_rss_and_hwm() {
        let sample = "Name:\tomega\nVmHWM:\t   65432 kB\nVmRSS:\t   12345 kB\n";
        assert_eq!(parse_proc_status_kib(sample, "VmRSS:"), Some(12345));
        assert_eq!(parse_proc_status_kib(sample, "VmHWM:"), Some(65432));
        assert_eq!(parse_proc_status_kib(sample, "VmPeak:"), None);
    }

    #[test]
    fn merge_accumulates_counts_and_retains_peak_memory() {
        let mut left = FrontendStageStats {
            syntax: SyntaxStageCounts {
                root_item_count: 2,
                item_count: 4,
                expression_count: 10,
                statement_count: 6,
                type_reference_count: 5,
                total_node_count: 25,
            },
            resolved: ResolvedStageCounts { symbol_count: 12 },
            typed: TypedStageCounts {
                machine_count: 2,
                expression_count: 10,
                statement_count: 6,
                type_reference_count: 5,
                total_node_count: 21,
            },
            prepared: PreparedStageCounts {
                machine_count: 2,
                specialization_count: 1,
                constant_count: 3,
                domain_schema_count: 1,
            },
            lowered_psi: LoweredPsiStageCounts {
                machine_count: 2,
                block_count: 4,
                operation_count: 18,
                obligation_count: 5,
            },
            baseline: Some(StageBaselineSnapshot {
                wall_microseconds: 120,
                rss_kib: Some(1024),
                peak_rss_kib: Some(2048),
            }),
        };
        let right = FrontendStageStats {
            syntax: SyntaxStageCounts {
                root_item_count: 1,
                item_count: 2,
                expression_count: 3,
                statement_count: 2,
                type_reference_count: 1,
                total_node_count: 8,
            },
            resolved: ResolvedStageCounts { symbol_count: 5 },
            typed: TypedStageCounts {
                machine_count: 1,
                expression_count: 3,
                statement_count: 2,
                type_reference_count: 1,
                total_node_count: 6,
            },
            prepared: PreparedStageCounts {
                machine_count: 1,
                specialization_count: 2,
                constant_count: 1,
                domain_schema_count: 0,
            },
            lowered_psi: LoweredPsiStageCounts {
                machine_count: 1,
                block_count: 2,
                operation_count: 9,
                obligation_count: 3,
            },
            baseline: Some(StageBaselineSnapshot {
                wall_microseconds: 80,
                rss_kib: Some(1536),
                peak_rss_kib: Some(1900),
            }),
        };

        left.merge(&right);

        assert_eq!(left.syntax.total_node_count, 33);
        assert_eq!(left.resolved.symbol_count, 17);
        assert_eq!(left.typed.total_node_count, 27);
        assert_eq!(left.prepared.specialization_count, 3);
        assert_eq!(left.prepared.constant_count, 4);
        assert_eq!(left.lowered_psi.block_count, 6);
        assert_eq!(left.lowered_psi.operation_count, 27);
        assert_eq!(left.lowered_psi.obligation_count, 8);
        assert_eq!(
            left.baseline,
            Some(StageBaselineSnapshot {
                wall_microseconds: 200,
                rss_kib: Some(1536),
                peak_rss_kib: Some(2048),
            })
        );
        let summary = left.summary_line();
        assert!(summary.contains("syntax_nodes=33"));
        assert!(summary.contains("resolved_symbols=17"));
        assert!(summary.contains("typed_nodes=27"));
        assert!(summary.contains("prepared_specializations=3"));
        assert!(summary.contains("psi_blocks=6"));
        assert!(summary.contains("psi_ops=27"));
        assert!(summary.contains("wall_us=200"));
        assert!(summary.contains("rss_kib=1536"));
        assert!(summary.contains("peak_rss_kib=2048"));
    }

    #[test]
    fn captures_per_stage_counts_from_compiled_omega_source() {
        let source_text = "\
machine add(left: u64, right: u64) -> u64 {
    left + right
}

machine main() -> u64 {
    add(2, 3)
}
";
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                "frontend_stats/main.omg".into(),
                source_text,
                "frontend_stats".into(),
                Some(
                    semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32])
                        .expect("fixture package identity"),
                ),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let sources = Arc::new(sources);
        let tokens = Lexer::new(source_text).tokenize().expect("lex sample");
        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            None,
            &tokens,
        )
        .expect("parse sample");

        let mut stats = FrontendStageStats::default();
        stats.record_syntax(&syntax);
        assert_eq!(stats.syntax.root_item_count, 2);
        assert!(stats.syntax.expression_count > 0);
        assert!(stats.syntax.statement_count > 0);
        assert!(stats.syntax.type_reference_count > 0);
        assert_eq!(
            stats.syntax.total_node_count,
            stats.syntax.item_count
                + stats.syntax.expression_count
                + stats.syntax.statement_count
                + stats.syntax.type_reference_count
        );

        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        request.sources = Some(sources);
        let resolved =
            syntax_trees_to_symbol_resolved_trees::test_support::resolve_complete(request)
                .expect("resolve sample");
        stats.record_resolved_table(&resolved.symbols);
        assert!(stats.resolved.symbol_count >= 2);

        let typed = symbol_resolved_trees_to_typed_trees::lower_symbol_resolved_trees(&resolved)
            .expect("type sample");
        stats.record_typed(&typed);
        assert_eq!(stats.typed.machine_count, 2);
        assert!(stats.typed.expression_count > 0);
        assert!(stats.typed.statement_count > 0);
        assert!(stats.typed.type_reference_count > 0);

        let prepared = typed_trees_to_prepared_typed_trees::prepare_typed_trees(typed, &[], &[])
            .expect("prepare sample");
        stats.record_prepared(&prepared);
        assert_eq!(stats.prepared.machine_count, 2);

        let entry = prepared
            .trees()
            .realized_machine_named("main")
            .expect("main entry")
            .symbol;
        let lowered = prepared_typed_trees_to_lowered_program::lower(
            prepared_typed_trees_to_lowered_program::CompilationLowering {
                owner: prepared,
                compilation: prepared_typed_trees_to_lowered_program::Compilation {
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    calling: None,
                    providers: None,
                    supplies: &[],
                },
                publication: terminal_codec::TerminalPublication::default(),
            },
        )
        .expect("lower sample");
        let terminal_check_tables::TerminalCompilation::Prepared(prepared_compilation) =
            lowered.program()
        else {
            panic!("expected prepared compilation");
        };
        let elaboration = prepared_compilation
            .closure
            .as_ref()
            .expect("lowered closure");
        stats.record_lowered_elaboration(elaboration);
        assert!(stats.lowered_psi.machine_count >= 1);
        assert!(stats.lowered_psi.block_count >= 1);
        assert!(stats.lowered_psi.operation_count >= 1);
    }
}

// Deterministic dry-run decision diagnostic formatter for target-adaptive loop
// optimization.
//
// `LoopOptimizationDecision` renders the loop header, trip-count kind, target
// feature provenance, Stage-03 independence verdict, memory topology, candidate
// register-pressure/spill/cycle table, and final selection in a stable human-
// and test-readable format.

use std::fmt;

use selected_instructions::SelectedBlockId;

use super::cost::LoopCandidateEvaluation;
use super::dependence::DependenceRefusalReason;
use super::probe_diagnostics::LoopFeatureProbeDiagnostic;

/// Iteration count classification for a counted loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopIterationKind {
    Runtime,
    Fixed(u64),
}

impl fmt::Display for LoopIterationKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Runtime => formatter.write_str("runtime"),
            Self::Fixed(count) => write!(formatter, "fixed ({count})"),
        }
    }
}

/// Target ISA feature availability summary for a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeatureRequirementStatus {
    NoneRequired,
    Guaranteed {
        feature: &'static str,
    },
    EstablishedByBlock {
        feature: &'static str,
        block: SelectedBlockId,
    },
    Unavailable {
        feature: &'static str,
    },
}

impl fmt::Display for FeatureRequirementStatus {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NoneRequired => formatter.write_str("baseline"),
            Self::Guaranteed { feature } => write!(formatter, "{feature}, guaranteed by target"),
            Self::EstablishedByBlock { feature, block } => {
                write!(formatter, "{feature}, established by block #{}", block.0)
            }
            Self::Unavailable { feature } => write!(formatter, "{feature}, unavailable"),
        }
    }
}

/// Loop-carried memory independence verdict for dry-run reporting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopIndependenceSummary {
    ExclusiveDestinationDistinctSources,
    ReadOnlyReduction,
    Refused(DependenceRefusalReason),
}

impl fmt::Display for LoopIndependenceSummary {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ExclusiveDestinationDistinctSources => {
                formatter.write_str("exclusive dst, distinct src")
            }
            Self::ReadOnlyReduction => formatter.write_str("read-only reduction"),
            Self::Refused(DependenceRefusalReason::EmptySources) => {
                formatter.write_str("refused (no source accesses)")
            }
            Self::Refused(DependenceRefusalReason::DestinationAliasesSource { place }) => {
                write!(
                    formatter,
                    "refused (dst aliases src place #{})",
                    place.get()
                )
            }
            Self::Refused(DependenceRefusalReason::MissingStructuralContract) => {
                formatter.write_str("refused (missing Stage-03 structural contract)")
            }
            Self::Refused(DependenceRefusalReason::DestinationNotExclusiveParameter { place }) => {
                write!(
                    formatter,
                    "refused (dst place #{} is not exclusive)",
                    place.get()
                )
            }
            Self::Refused(DependenceRefusalReason::UnprovedSourcePlace { place }) => {
                write!(formatter, "refused (unproved src place #{})", place.get())
            }
        }
    }
}

/// Memory access topology classified for 128-bit lane pairing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopMemoryTopology {
    Contiguous128,
    Contiguous256,
    Contiguous512,
    Independent128Rows,
    SharedBroadcast,
}

impl fmt::Display for LoopMemoryTopology {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Contiguous128 => formatter.write_str("contiguous 128-bit stream"),
            Self::Contiguous256 => formatter.write_str("contiguous 256-bit stream"),
            Self::Contiguous512 => formatter.write_str("contiguous 512-bit stream"),
            Self::Independent128Rows => formatter.write_str("independent 128-bit rows"),
            Self::SharedBroadcast => formatter.write_str("shared broadcast"),
        }
    }
}

/// One row in the candidate comparison table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandidateDiagnosticRow {
    pub vector_bits: u32,
    pub interleave: u32,
    pub gpr_pressure: u16,
    pub vector_pressure: u16,
    pub spill_count: u32,
    pub cycles_per_iteration_hundredths: u32,
}

impl CandidateDiagnosticRow {
    pub const fn from_evaluation(evaluation: LoopCandidateEvaluation) -> Self {
        Self {
            vector_bits: evaluation.shape.vector_bits(),
            interleave: evaluation.shape.interleave,
            gpr_pressure: evaluation.gpr_pressure,
            vector_pressure: evaluation.vector_pressure,
            spill_count: evaluation.spill_count,
            cycles_per_iteration_hundredths: evaluation.cycles_per_iteration_hundredths(),
        }
    }
}

/// Final selected candidate or refusal summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectedCandidateSummary {
    Selected { vector_bits: u32, interleave: u32 },
    None { reason: &'static str },
}

impl fmt::Display for SelectedCandidateSummary {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Selected {
                vector_bits,
                interleave,
            } => write!(formatter, "{vector_bits} x {interleave}"),
            Self::None { reason } => write!(formatter, "none ({reason})"),
        }
    }
}

/// Complete dry-run decision report for a single loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopOptimizationDecision {
    pub loop_header: SelectedBlockId,
    pub iterations: LoopIterationKind,
    pub feature: FeatureRequirementStatus,
    pub independence: LoopIndependenceSummary,
    pub topology: LoopMemoryTopology,
    pub candidates: Vec<CandidateDiagnosticRow>,
    pub selected: SelectedCandidateSummary,
}

impl LoopOptimizationDecision {
    /// Build a decision diagnostic directly from evaluated candidates and the
    /// chosen winner (if any).
    pub fn from_evaluations(
        loop_header: SelectedBlockId,
        iterations: LoopIterationKind,
        feature: FeatureRequirementStatus,
        independence: LoopIndependenceSummary,
        topology: LoopMemoryTopology,
        evaluations: &[LoopCandidateEvaluation],
        selected: Option<LoopCandidateEvaluation>,
        refusal_reason: &'static str,
    ) -> Self {
        let candidates = evaluations
            .iter()
            .copied()
            .map(CandidateDiagnosticRow::from_evaluation)
            .collect();
        let selected = match selected {
            Some(winner) => SelectedCandidateSummary::Selected {
                vector_bits: winner.shape.vector_bits(),
                interleave: winner.shape.interleave,
            },
            None => SelectedCandidateSummary::None {
                reason: refusal_reason,
            },
        };
        Self {
            loop_header,
            iterations,
            feature,
            independence,
            topology,
            candidates,
            selected,
        }
    }

    /// Format this decision into a deterministic multi-line diagnostic report.
    pub fn format_diagnostic(&self) -> String {
        self.to_string()
    }
}

impl fmt::Display for LoopOptimizationDecision {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(formatter, "loop #{}", self.loop_header.0)?;
        writeln!(formatter, "  iterations       {}", self.iterations)?;
        writeln!(formatter, "  feature          {}", self.feature)?;
        writeln!(formatter, "  independence     {}", self.independence)?;
        writeln!(formatter, "  topology         {}", self.topology)?;
        if !self.candidates.is_empty() {
            writeln!(formatter)?;
            writeln!(formatter, "  candidate       GPR  VEC  spills  cycles/row")?;
            for row in &self.candidates {
                let label = format!("{} x {}", row.vector_bits, row.interleave);
                let whole = row.cycles_per_iteration_hundredths / 100;
                let frac = row.cycles_per_iteration_hundredths % 100;
                writeln!(
                    formatter,
                    "  {label:<15}{:>4}{:>5}{:>8}{:>9}.{frac:02}",
                    row.gpr_pressure, row.vector_pressure, row.spill_count, whole
                )?;
            }
        }
        writeln!(formatter)?;
        write!(formatter, "  selected         {}", self.selected)
    }
}

impl fmt::Display for LoopFeatureProbeDiagnostic {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "function {:?}: runtime probe {:?} (instruction #{} in block #{}) executes every iteration of loop #{}",
            self.function, self.feature, self.instruction.0, self.block.0, self.loop_header.0
        )
    }
}

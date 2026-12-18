// Defines `OptimizationReportRequest` for optional human-readable optimization
// reporting, kept orthogonal to optimization selections and identity digests.

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum OptimizationReportRequest {
    #[default]
    Suppressed,
    EmitHumanText,
}

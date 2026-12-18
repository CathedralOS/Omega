// Holds the accepted elaboration, discharge verdicts, seals, and optional optimization/fact records for one checked closure.
use crate::Discharge;
use terminal_check_tables::program::Elaboration;
use terminal_codec::ObligationEvidenceSeal;

/// A closure the route accepted.
#[derive(Debug)]
pub struct AcceptedClosure {
    pub(crate) elaboration: Elaboration, // Lowered module and checking tables after Stage 06 acceptance.
    pub(crate) discharge: Discharge,     // Per-machine verdicts and deferred advisory inputs.
    pub(crate) seals: Vec<ObligationEvidenceSeal>, // Emitted operation seals; empty in check-only mode.
    pub(crate) optimization: Option<terminal_codec::PsiOptimizationExecutionRecord>, // Present only when Pass 2 re-verified an optimized closure.
    pub(crate) semantic_facts: Option<checked_program::CheckedSemanticFacts>, // Populated only under opt-in fact accounting; `None` on default builds.
}

impl AcceptedClosure {
    pub fn elaboration(&self) -> &Elaboration {
        &self.elaboration
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn discharge(&self) -> &Discharge {
        &self.discharge
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn optimization(&self) -> Option<&terminal_codec::PsiOptimizationExecutionRecord> {
        self.optimization.as_ref()
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn seals(&self) -> &[ObligationEvidenceSeal] {
        &self.seals
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn semantic_facts(&self) -> Option<&checked_program::CheckedSemanticFacts> {
        self.semantic_facts.as_ref()
    }
}

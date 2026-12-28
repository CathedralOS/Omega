// Emits calls to bodyless boundary requirements, preserving both argument lanes
// and lowering external-completion boundaries to `Terminator::ExternalCompletion`.

use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, InvocationSite};
use terminal_check_tables::Checked;
use terminal_psi::Terminator;

use crate::lower::Lowering;
use crate::lower::calls::{Arguments, EvaluatedCallTarget};
use crate::{Outcome, Signature, SourceOrigin};

impl Lowering<'_> {
    pub(in crate::lower) fn boundary_signature(
        &self,
        boundary: BoundaryMachineId,
    ) -> Checked<Signature> {
        self.boundaries
            .signature(boundary)
            .cloned()
            .ok_or_else(|| self.internal("boundary call has no retained signature"))
    }
    pub(in crate::lower) fn boundary_outcome(
        &self,
        boundary: BoundaryMachineId,
    ) -> Checked<Outcome> {
        self.boundaries
            .outcome(boundary)
            .ok_or_else(|| self.internal("boundary call has no retained completion contract"))
    }
    pub(in crate::lower) fn invoke_boundary_no_normal(
        &mut self,
        boundary: BoundaryMachineId,
        arguments: Arguments,
        acknowledgement: terminal_psi::CallAcknowledgement,
        source: SourceOrigin,
    ) -> Checked<()> {
        let Some(BoundaryCompletion::External(kind)) = self.boundaries.completion(boundary) else {
            return Err(
                self.internal("no-normal boundary call has no external completion contract")
            );
        };
        if !arguments.erased.is_empty() {
            return Err(self.internal("external completion cannot discard erased actuals"));
        }
        let requires_len = self
            .boundaries
            .signature(boundary)
            .ok_or_else(|| self.internal("boundary call has no retained signature"))?
            .requires
            .len();
        if !self.boundary_outcome(boundary)?.crash_routes.is_empty() {
            return Err(self.internal("external completion that declares a crash route"));
        }
        let before = self.here()?;
        let block = self.current()?;
        let loans = self.loans(&arguments.loans, before, source);
        let edge = self.no_successor_edge(
            Self::terminal_loan_dispositions(&loans, terminal_check_tables::edges::Fate::Abandoned),
            source,
        )?;
        let requirements = self.invocation(
            InvocationSite::ExternalCompletion(edge),
            EvaluatedCallTarget::Boundary { boundary },
            None,
            requires_len,
            &arguments.actuals,
            before,
            source,
            acknowledgement,
        )?;
        let structural_arguments = self.structural_arguments(
            arguments.structural,
            terminal_check_tables::obligations::ExecutionSite::Block(block),
            source,
        )?;
        self.terminate(Terminator::ExternalCompletion {
            edge,
            boundary,
            kind,
            arguments: (arguments.scalars).into(),
            structural_arguments: structural_arguments.into(),
            requirement_obligations: (requirements).into(),
            frontier_lower_bound: terminal_psi::ThinList::new(),
        })
    }
}

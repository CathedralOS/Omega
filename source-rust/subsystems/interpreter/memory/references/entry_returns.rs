// Captures entry-point parameter backings when a top-level machine returns a reference.

use super::ReferenceBackingRows;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use build_model::accounting::EvaluationStorageLease;

#[derive(Default)]
pub(crate) struct EntryReferenceBackings {
    pub(crate) rows: ReferenceBackingRows, // Captured input backings aligned with `signature.reference_sources`.
    pub(crate) parameters: Vec<crate::TerminalStructuralValue>, // Snapshot of entry structural parameter values.
    _lease: Option<EvaluationStorageLease>, // Keeps the evaluation storage reservation alive until entry exit.
}

impl TerminalExecution<'_> {
    pub(crate) fn capture_entry_reference_backings(
        &mut self,
    ) -> Result<(), TerminalInterpretError> {
        let machine = self.program.machine(self.current_machine)?;
        let Some(signature) = machine
            .result
            .structural()
            .filter(|signature| !signature.reference_sources.is_empty())
        else {
            return Ok(());
        };
        if self.entry_reference_backings.is_none() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host reference results require an explicit loan carrier interface",
            ));
        }
        let cells = signature
            .reference_sources
            .iter()
            .try_fold(0u64, |cells, source| {
                cells
                    .checked_add(1)?
                    .checked_add(u64::try_from(source.sources.len()).ok()?)
            })
            .ok_or(malformed())?;
        let cells = cells
            .checked_add(
                u64::try_from(machine.structural_parameters.len()).map_err(|_| malformed())?,
            )
            .ok_or(malformed())?;
        let lease = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(cells, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let rows = self.bind_reference_return_backings(
            &machine.structural_parameters,
            signature,
            &self.structural_values,
            &self.aggregate_argument_backings,
            &self.primitive_loan_values,
            &self.element_view_values,
            &self.byte_sequence_values,
            &self.access_view_occurrences,
        )?;
        self.entry_reference_backings = Some(EntryReferenceBackings {
            rows,
            parameters: machine
                .structural_parameters
                .iter()
                .map(|parameter| self.structural_value(parameter.place).cloned())
                .collect::<Result<_, _>>()?,
            _lease: lease,
        });
        Ok(())
    }
}

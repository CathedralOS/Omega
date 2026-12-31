// Resolves the shallowest live owned allocation across the call stack that
// supplies a given opaque structural identity and path.

use crate::{
    boundary::errors::{TerminalInterpretError, malformed},
    boundary::values::TerminalStructuralValue,
    engine::execution::TerminalExecution,
};
use semantic_vocabulary::{MachineId, PlaceId};
use terminal_psi::StructuralAccess;

pub(crate) struct OriginalAllocation {
    pub(crate) depth: usize, // Call-stack depth of the frame owning `place`.
    pub(crate) machine: MachineId,
    pub(crate) place: PlaceId,
    pub(crate) value: TerminalStructuralValue,
}

impl TerminalExecution<'_> {
    pub(crate) fn original_owned_allocation(
        &self,
        source: &TerminalStructuralValue,
    ) -> Result<OriginalAllocation, TerminalInterpretError> {
        self.maybe_original_owned_allocation(source)?.ok_or(
            TerminalInterpretError::UnsupportedSemanticVariant(
                "storage source has no live supplying allocation",
            ),
        )
    }

    pub(crate) fn maybe_original_owned_allocation(
        &self,
        source: &TerminalStructuralValue,
    ) -> Result<Option<OriginalAllocation>, TerminalInterpretError> {
        self.owned_allocation_at(source.opaque_identity, &source.path)
    }

    pub(crate) fn owned_allocation_at(
        &self,
        identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Option<OriginalAllocation>, TerminalInterpretError> {
        let homes = self
            .call_stack
            .stored()
            .map(|(depth, frame)| (depth, frame.current_machine, &frame.structural_values))
            .chain(std::iter::once((
                self.call_stack.current(),
                self.current_machine,
                &self.structural_values,
            )));
        let mut selected: Option<OriginalAllocation> = None;
        let mut competing = false;
        for (depth, machine_id, values) in homes {
            if values.is_empty() {
                continue;
            }
            let mut machine = None;
            for (place, allocation) in values {
                if allocation.opaque_identity != identity || !path.starts_with(&allocation.path) {
                    continue;
                }
                let machine = match machine {
                    Some(machine) => machine,
                    None => {
                        let resolved = self.program.verified_machine_with_body(machine_id)?;
                        machine = Some(resolved);
                        resolved
                    }
                };
                let (machine, body) = machine;
                let owned = body
                    .structural_parameter(machine, *place)
                    .is_some_and(|parameter| {
                        parameter.access == StructuralAccess::Owned
                            && parameter.structural_type == allocation.structural_type
                    })
                    || body
                        .producing_operation(machine, *place)
                        .is_some_and(|(operation, ty)| {
                            operation.result.structural().is_some_and(|result| {
                                result.structural_type == ty && ty == allocation.structural_type
                            })
                        });
                if !owned {
                    continue;
                }
                // Prefer the shallowest path (fewest segments) so we find the
                // outermost owning root; two distinct owners at the same depth
                // mean ambiguous provenance and fail closed below.
                if let Some(previous) = &selected {
                    match allocation.path.len().cmp(&previous.value.path.len()) {
                        std::cmp::Ordering::Greater => continue,
                        std::cmp::Ordering::Equal => {
                            competing = true;
                            continue;
                        }
                        std::cmp::Ordering::Less => {}
                    }
                }
                selected = Some(OriginalAllocation {
                    depth,
                    machine: machine_id,
                    place: *place,
                    value: allocation.clone(),
                });
                competing = false;
            }
        }
        if competing {
            return Err(malformed());
        }
        Ok(selected)
    }
}

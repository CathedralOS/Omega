// Project the guard issued by selection into ordered physical byte spans.
use crate::SelectedInstructionRoster;
use machine_code::foreign_call_plans::InstructionSpanObligation as Span;
use selected_instructions::{SelectedBlock, SelectedNormalizedForeignCall};

pub(super) fn project(
    roster: &SelectedInstructionRoster<'_>,
    block: &SelectedBlock,
    record: &SelectedNormalizedForeignCall,
    spans: &mut Vec<Span>,
) -> Option<()> {
    match (
        record.call.descriptor_input.as_ref(),
        record.transport.descriptor_guard,
    ) {
        (None, None) => Some(()),
        (Some(_), Some([bound, check])) => {
            let bound_position = roster.position_in(block, bound)?;
            let check_position = roster.position_in(block, check)?;
            if bound_position >= check_position
                || check_position >= roster.position_in(block, record.instruction)?
            {
                return None;
            }
            spans.extend([
                Span::Before {
                    first: bound,
                    second: check,
                },
                Span::Before {
                    first: check,
                    second: record.instruction,
                },
            ]);
            Some(())
        }
        (None, Some(_)) | (Some(_), None) => None,
    }
}

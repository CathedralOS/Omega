// We resolve a block's terminator into either `Selection::Fork` (when a
// conditional or structural-case dispatch is not yet narrowed to one arm) or
// `Selection::Ready` with the edge's affine cleanup actions.
//
// `prepare` captures the successor block's incoming scalar and structural
// arguments into `frame.arrival` once, *before* edge cleanup runs. Because
// `advance` invokes owned cleanups one by one and re-enters `prepare` between
// them, returning the cached `frame.arrival` ensures that cleanup writes cannot
// mutate already-captured by-value arguments while borrowed homes still see the
// updated storage.
//
// Unit tests live in `tests.rs` and verify the capture-before-cleanup invariant
// across re-entry.

use super::activation::{Frame, ScalarArguments};
use super::aggregate;
use super::storage::Storage;
use crate::synchronization::Scalar;
use crate::synchronization::progress::ScalarFact;
use semantic_vocabulary::ScalarType;
use std::borrow::Cow;
use terminal_psi::{TerminalAffineCleanupAction, TerminalModule, Terminator};

pub(super) enum Selection<'m> {
    Fork(Cow<'static, [usize]>), // Unresolved branch; caller must fork over these arm indices.
    Ready(&'m [TerminalAffineCleanupAction]), // Successor captured; run these cleanup actions before arriving.
}

pub(super) fn prepare<'m>(
    module: &'m TerminalModule,
    frame: &mut Frame<'m>,
    memory: &mut Storage,
) -> Option<Selection<'m>> {
    if let Some(arrival) = &frame.arrival {
        return Some(Selection::Ready(arrival.cleanup));
    }
    let (edge, target, scalars, places, cleanup) = match &frame.block.terminator {
        Terminator::Jump {
            edge,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => (
            *edge,
            *target,
            ScalarArguments::Values(arguments),
            structural_arguments,
            cleanup_actions,
        ),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            let words = frame.bindings.contents(condition).under(&memory.conditions);
            let answer = match words
                .scalar(ScalarType::Boolean)
                .and_then(ScalarFact::literal)
            {
                Some(Scalar::Boolean(value)) => value,
                _ => match frame.selected_arm {
                    Some(arm) => {
                        let value = arm == 0;
                        if let Some(test) = frame.bindings.predicate(*condition) {
                            memory.assume(test.selected(value));
                        }
                        frame
                            .bindings
                            .bind_fact(*condition, ScalarFact::Literal(Scalar::Boolean(value)));
                        value
                    }
                    None => {
                        return Some(Selection::Fork(Cow::Borrowed(&[0, 1])));
                    }
                },
            };
            words.assume_boolean(answer, memory);
            let edge = if answer { when_true } else { when_false };
            (
                edge.edge,
                edge.target,
                ScalarArguments::Values(&edge.arguments),
                &edge.structural_arguments,
                &edge.cleanup_actions,
            )
        }
        Terminator::StructuralCase {
            source,
            path,
            cases,
        } => {
            let (edge, fields) =
                match aggregate::dispatch(module, frame, memory, *source, path, cases)? {
                    aggregate::Dispatch::Fork(arms) => {
                        return Some(Selection::Fork(arms.into()));
                    }
                    aggregate::Dispatch::Selected(edge, fields) => (edge, fields),
                };
            (
                edge.edge,
                edge.target,
                ScalarArguments::Payload(fields),
                &edge.structural_arguments,
                &edge.cleanup_actions,
            )
        }
        Terminator::ReturnUnit {
            cleanup_actions, ..
        }
        | Terminator::Return {
            cleanup_actions, ..
        }
        | Terminator::ReturnStructural {
            cleanup_actions, ..
        } => return Some(Selection::Ready(cleanup_actions)),
        _ => return None,
    };
    frame.prepare_arrival(edge, target, scalars, places, cleanup, memory)?;
    Some(Selection::Ready(cleanup))
}

#[cfg(test)]
mod tests;

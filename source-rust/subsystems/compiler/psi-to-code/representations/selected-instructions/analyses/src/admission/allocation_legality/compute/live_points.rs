// Sweeps each virtual live-range fragment across architectural-unit, fixed-view,
// and extra-write-unit boundaries, coalescing adjacent points with identical
// candidate view sets into `VirtualLegalitySpan`s.

use std::sync::Arc;

use register_model::{RegisterClass, RegisterOperandAccess, RegisterViewId};
use selected_instructions::SelectedBlockId;

use super::{fixed_views, view_candidates::CandidateViews};
use crate::AllocationLegalityError;
use register_homes::VirtualLegalitySpan;
use selected_instructions::{LiveRangePoint, VirtualFixedConstraintSite, VirtualLiveRange};

pub fn compute(
    function_index: usize,
    register: &VirtualLiveRange,
    class: &RegisterClass,
    available: &[RegisterViewId],
    entry_point: Option<(SelectedBlockId, LiveRangePoint)>,
    views: &mut CandidateViews<'_>,
    after_direct_call: &impl Fn(SelectedBlockId, LiveRangePoint) -> bool,
) -> Result<Vec<VirtualLegalitySpan>, AllocationLegalityError> {
    let physical = views.physical();
    let pinned_owner = fixed_views::pinned_execution_owner(register, available, views.physical());
    let has_extra_write_units = views.has_extra_write_units(class.id);
    let mut write_points: Vec<LiveRangePoint> = Vec::new();
    let mut boundaries = Vec::new();
    if pinned_owner.is_none() && !register.fixed_constraints.is_empty() {
        for constraint in &register.fixed_constraints {
            let point = match constraint.site {
                VirtualFixedConstraintSite::Entry => entry_point.map(|(_, point)| point),
                VirtualFixedConstraintSite::Operand { point, .. } => Some(point),
            };
            if let Some(point) = point {
                boundaries.push(point);
                if let Some(end) = point.0.checked_add(1) {
                    boundaries.push(LiveRangePoint(end));
                }
            }
        }
    }
    if has_extra_write_units {
        for occurrence in &register.occurrences {
            if occurrence.access != RegisterOperandAccess::Use {
                write_points.push(occurrence.point);
                boundaries.push(occurrence.point);
                if let Some(end) = occurrence.point.0.checked_add(1) {
                    boundaries.push(LiveRangePoint(end));
                }
            }
        }
        if write_points.len() > 1 {
            write_points.sort_unstable();
            write_points.dedup();
        }
    }
    if boundaries.len() > 1 {
        boundaries.sort_unstable();
        boundaries.dedup();
    }
    let mut spans: Vec<VirtualLegalitySpan> = Vec::with_capacity(register.fragments.len());
    let mut arch_cursor = 0usize;
    let mut fixed_cursor = 0usize;
    let has_fixed_constraints = pinned_owner.is_none() && !register.fixed_constraints.is_empty();
    for fragment in &register.fragments {
        if fragment.start >= fragment.end {
            continue;
        }
        let fragment_offset = spans.len();
        let mut last_candidates_ptr: Option<(*const RegisterViewId, usize)> = None;
        let mut point = fragment.start;
        let arch_boundaries = views.boundaries_for(class.id);
        // Consecutive fragments usually advance only a few boundaries forward,
        // so we scan up to 4 steps linearly before falling back to binary
        // search (`partition_point`) on larger jumps.
        let mut architectural_index = if arch_cursor > 0 && arch_boundaries[arch_cursor - 1] > point
        {
            arch_boundaries.partition_point(|boundary| *boundary <= point)
        } else {
            let mut idx = arch_cursor;
            let len = arch_boundaries.len();
            let mut steps = 0usize;
            while idx < len && arch_boundaries[idx] <= point {
                idx += 1;
                steps += 1;
                if steps == 4 {
                    idx += arch_boundaries[idx..].partition_point(|boundary| *boundary <= point);
                    break;
                }
            }
            idx
        };
        let mut fixed_index = if boundaries.is_empty() {
            0
        } else if fixed_cursor > 0 && boundaries[fixed_cursor - 1] > point {
            boundaries.partition_point(|boundary| *boundary <= point)
        } else {
            let mut idx = fixed_cursor;
            while idx < boundaries.len() && boundaries[idx] <= point {
                idx += 1;
            }
            idx
        };
        while point < fragment.end {
            let cell = architectural_index;
            let architectural = views
                .boundaries_for(class.id)
                .get(architectural_index)
                .copied();
            let fixed = boundaries.get(fixed_index).copied();
            let end = architectural
                .into_iter()
                .chain(fixed)
                .min()
                .unwrap_or(fragment.end)
                .min(fragment.end);
            if architectural == Some(end) {
                architectural_index += 1;
            }
            if fixed == Some(end) {
                fixed_index += 1;
            }
            let fixed = if pinned_owner.is_some() {
                pinned_owner
            } else if !has_fixed_constraints {
                None
            } else {
                fixed_views::at_live_point(
                    function_index,
                    register,
                    fragment.block,
                    point,
                    entry_point,
                )?
            };
            let is_write = has_extra_write_units && write_points.binary_search(&point).is_ok();
            let candidates = views.candidates_at_cell(
                function_index,
                register,
                class,
                fragment.block,
                point,
                cell,
                fixed,
                is_write,
            )?;
            // Empty is a hard constraint until IPRA replaces it with proven
            // candidates. Without a summary, home assignment must spill.
            if candidates.is_empty()
                && (fixed.is_some()
                    || !available.first().is_some_and(|&view| {
                        use target_x86_64::X86VectorBank::{Ymm, Zmm};
                        Ymm.encoding(physical, view).is_some()
                            || Zmm.encoding(physical, view).is_some()
                    })
                    || end.0 - point.0 != 1
                    || !after_direct_call(fragment.block, point))
            {
                return Err(AllocationLegalityError::NoCandidateViews {
                    function: function_index,
                    register: register.virtual_register.0,
                    block: fragment.block.0,
                    point: point.0,
                });
            }
            // Adjacent cells usually return the same cached `Arc<[RegisterViewId]>`
            // from `CandidateViews`; checking the raw `(ptr, len)` avoids
            // comparing slice contents on the common path.
            let cand_key = (candidates.as_ptr(), candidates.len());
            if !candidates.is_empty()
                && spans.len() > fragment_offset
                && (last_candidates_ptr == Some(cand_key)
                    || spans.last().is_some_and(|span| {
                        Arc::ptr_eq(&span.candidates, candidates)
                            || span.candidates.as_ref() == candidates.as_ref()
                    }))
            {
                spans.last_mut().expect("current fragment has a span").end = end;
            } else {
                spans.push(VirtualLegalitySpan {
                    block: fragment.block,
                    start: point,
                    end,
                    candidates: Arc::clone(candidates),
                });
            }
            last_candidates_ptr = Some(cand_key);
            point = end;
        }
        arch_cursor = architectural_index;
        fixed_cursor = fixed_index;
    }
    Ok(spans)
}

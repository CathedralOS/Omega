// Sweeps each virtual live-range fragment across architectural-unit, fixed-view,
// and extra-write-unit boundaries, coalescing adjacent points with identical
// candidate view sets into `VirtualLegalitySpan`s.

use std::sync::Arc;

use register_model::{RegisterOperandAccess, RegisterViewId};
use selected_instructions::SelectedBlockId;

use super::{fixed_views, view_candidates::CandidateViews};
use crate::AllocationLegalityError;
use register_homes::{FunctionAllocationLegality, LegalitySpanSlice, VirtualLegalitySpan};
use selected_instructions::{
    LiveRangeFragment, LiveRangePoint, VirtualFixedConstraint, VirtualFixedConstraintSite,
    VirtualLiveRange, VirtualOccurrence,
};

pub(super) struct LivePointInputs<'a> {
    pub(super) function_index: usize,
    pub(super) register: &'a VirtualLiveRange,
    pub(super) occurrences: &'a [VirtualOccurrence],
    pub(super) fixed_constraints: &'a [VirtualFixedConstraint],
    pub(super) fragments: &'a [LiveRangeFragment],
    pub(super) available: &'a [RegisterViewId],
    pub(super) entry_point: Option<(SelectedBlockId, LiveRangePoint)>,
}

pub(super) fn compute(
    inputs: LivePointInputs<'_>,
    views: &mut CandidateViews<'_>,
    after_direct_call: &impl Fn(SelectedBlockId, LiveRangePoint) -> bool,
    write_points: &mut Vec<LiveRangePoint>,
    boundaries: &mut Vec<LiveRangePoint>,
    spans_buf: &mut Vec<VirtualLegalitySpan>,
    candidate_sets: &mut Vec<Arc<[RegisterViewId]>>,
) -> Result<LegalitySpanSlice, AllocationLegalityError> {
    let LivePointInputs {
        function_index,
        register,
        occurrences,
        fixed_constraints,
        fragments,
        available,
        entry_point,
    } = inputs;
    let physical = views.physical();
    let pinned_owner =
        fixed_views::pinned_execution_owner(fixed_constraints, available, views.physical());
    let has_extra_write_units = views.has_extra_write_units();
    write_points.clear();
    boundaries.clear();
    if pinned_owner.is_none() && !fixed_constraints.is_empty() {
        for constraint in fixed_constraints {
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
        for occurrence in occurrences {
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
    let spans_start = spans_buf.len();
    let has_fixed_constraints = pinned_owner.is_none() && !fixed_constraints.is_empty();
    // Fast path for registers with no fixed constraints and no pinned owner when
    // pre-merged read runs are available: step only along `read_boundaries` and
    // `write_points`, querying `candidates_at` only at the rare write points.
    if pinned_owner.is_none()
        && !has_fixed_constraints
        && let Some(read_boundaries) = views.read_run_boundaries()
    {
        let read_boundaries_owned_len = read_boundaries.len();
        if read_boundaries_owned_len == 0 && write_points.is_empty() && boundaries.is_empty() {
            if fragments
                .iter()
                .any(|fragment| fragment.start < fragment.end)
            {
                let (views_ref, candidates_id) = views.read_run_views_and_id(0, candidate_sets);
                let is_empty = views_ref.is_empty();
                let allow_empty_after_call = is_empty
                    && available.first().is_some_and(|&view| {
                        use target_x86_64::X86VectorBank::{Ymm, Zmm};
                        Ymm.encoding(physical, view).is_some()
                            || Zmm.encoding(physical, view).is_some()
                    });
                for fragment in fragments {
                    if fragment.start >= fragment.end {
                        continue;
                    }
                    if is_empty
                        && (!allow_empty_after_call
                            || fragment.end.0 - fragment.start.0 != 1
                            || !after_direct_call(fragment.block, fragment.start))
                    {
                        return Err(AllocationLegalityError::NoCandidateViews {
                            function: function_index,
                            register: register.virtual_register.0,
                            block: fragment.block.0,
                            point: fragment.start.0,
                        });
                    }
                    spans_buf.push(VirtualLegalitySpan {
                        block: fragment.block,
                        start: fragment.start,
                        end: fragment.end,
                        candidates_id,
                    });
                }
            }
            return Ok(LegalitySpanSlice::from_parts(
                spans_start,
                spans_buf.len() - spans_start,
            ));
        }
        let mut run_cursor = 0usize;
        let mut write_cursor = 0usize;
        let mut fixed_cursor = 0usize;
        let no_write_boundaries = write_points.is_empty() && boundaries.is_empty();
        for fragment in fragments {
            if fragment.start >= fragment.end {
                continue;
            }
            let fragment_offset = spans_buf.len();
            let mut last_candidates_id: Option<u32> = None;
            let mut point = fragment.start;
            let mut run_index = {
                let read_boundaries = views
                    .read_run_boundaries()
                    .expect("read run boundaries present");
                if run_cursor > 0 && read_boundaries[run_cursor - 1] > point {
                    read_boundaries.partition_point(|boundary| *boundary <= point)
                } else {
                    let mut index = run_cursor;
                    let mut steps = 0usize;
                    while index < read_boundaries_owned_len && read_boundaries[index] <= point {
                        index += 1;
                        steps += 1;
                        if steps == 4 {
                            index += read_boundaries[index..]
                                .partition_point(|boundary| *boundary <= point);
                            break;
                        }
                    }
                    index
                }
            };
            if no_write_boundaries {
                let next_read = views
                    .read_run_boundaries()
                    .expect("read run boundaries present")
                    .get(run_index)
                    .copied();
                if next_read.is_none_or(|boundary| boundary >= fragment.end) {
                    let (candidates, candidates_id) =
                        views.read_run_views_and_id(run_index, candidate_sets);
                    if candidates.is_empty()
                        && (!available.first().is_some_and(|&view| {
                            use target_x86_64::X86VectorBank::{Ymm, Zmm};
                            Ymm.encoding(physical, view).is_some()
                                || Zmm.encoding(physical, view).is_some()
                        }) || fragment.end.0 - point.0 != 1
                            || !after_direct_call(fragment.block, point))
                    {
                        return Err(AllocationLegalityError::NoCandidateViews {
                            function: function_index,
                            register: register.virtual_register.0,
                            block: fragment.block.0,
                            point: point.0,
                        });
                    }
                    spans_buf.push(VirtualLegalitySpan {
                        block: fragment.block,
                        start: point,
                        end: fragment.end,
                        candidates_id,
                    });
                    if next_read == Some(fragment.end) {
                        run_index += 1;
                    }
                    run_cursor = run_index;
                    continue;
                }
            }
            let mut fixed_index = if boundaries.is_empty() {
                0
            } else if fixed_cursor > 0 && boundaries[fixed_cursor - 1] > point {
                boundaries.partition_point(|boundary| *boundary <= point)
            } else {
                let mut index = fixed_cursor;
                while index < boundaries.len() && boundaries[index] <= point {
                    index += 1;
                }
                index
            };
            while point < fragment.end {
                let next_read = views
                    .read_run_boundaries()
                    .expect("read run boundaries present")
                    .get(run_index)
                    .copied();
                let next_fixed = boundaries.get(fixed_index).copied();
                let mut end = fragment.end;
                if let Some(read_end) = next_read
                    && read_end < end
                {
                    end = read_end;
                }
                if let Some(fixed_end) = next_fixed
                    && fixed_end < end
                {
                    end = fixed_end;
                }
                let cur_run = run_index;
                if next_read == Some(end) {
                    run_index += 1;
                }
                if next_fixed == Some(end) {
                    fixed_index += 1;
                }
                let is_write = if write_points.is_empty() {
                    false
                } else {
                    if write_cursor > 0 && write_points[write_cursor - 1] >= point {
                        write_cursor =
                            write_points.partition_point(|&write_point| write_point < point);
                    }
                    while write_cursor < write_points.len() && write_points[write_cursor] < point {
                        write_cursor += 1;
                    }
                    write_cursor < write_points.len() && write_points[write_cursor] == point
                };
                let (candidates, interned_id) = if !is_write {
                    let (views_ref, id) = views.read_run_views_and_id(cur_run, candidate_sets);
                    (views_ref, Some(id))
                } else {
                    let views_ref = views.read_run_or_write_at(
                        function_index,
                        register,
                        fragment.block,
                        point,
                        cur_run,
                        true,
                    )?;
                    (views_ref, None)
                };
                if candidates.is_empty()
                    && (!available.first().is_some_and(|&view| {
                        use target_x86_64::X86VectorBank::{Ymm, Zmm};
                        Ymm.encoding(physical, view).is_some()
                            || Zmm.encoding(physical, view).is_some()
                    }) || end.0 - point.0 != 1
                        || !after_direct_call(fragment.block, point))
                {
                    return Err(AllocationLegalityError::NoCandidateViews {
                        function: function_index,
                        register: register.virtual_register.0,
                        block: fragment.block.0,
                        point: point.0,
                    });
                }
                let matches_prev = !candidates.is_empty()
                    && spans_buf.len() > fragment_offset
                    && match (last_candidates_id, interned_id) {
                        (Some(prev_id), Some(id)) if prev_id == id => true,
                        (Some(prev_id), _) => {
                            Arc::ptr_eq(&candidate_sets[prev_id as usize], candidates)
                                || candidate_sets[prev_id as usize].as_ref() == candidates.as_ref()
                        }
                        (None, _) => false,
                    };
                if matches_prev {
                    spans_buf
                        .last_mut()
                        .expect("current fragment has a span")
                        .end = end;
                } else {
                    let candidates_id = match interned_id {
                        Some(id) => id,
                        None => FunctionAllocationLegality::intern_candidate_set(
                            candidate_sets,
                            candidates,
                        ),
                    };
                    spans_buf.push(VirtualLegalitySpan {
                        block: fragment.block,
                        start: point,
                        end,
                        candidates_id,
                    });
                    last_candidates_id = Some(candidates_id);
                }
                point = end;
            }
            run_cursor = run_index;
            fixed_cursor = fixed_index;
        }
        return Ok(LegalitySpanSlice::from_parts(
            spans_start,
            spans_buf.len() - spans_start,
        ));
    }
    let mut write_cursor = 0usize;
    let mut arch_cursor = 0usize;
    let mut fixed_cursor = 0usize;
    for fragment in fragments {
        if fragment.start >= fragment.end {
            continue;
        }
        let fragment_offset = spans_buf.len();
        let mut last_candidates_pointer: Option<(*const RegisterViewId, usize)> = None;
        let mut point = fragment.start;
        let arch_boundaries = views.boundaries();
        // Consecutive fragments usually advance only a few boundaries forward,
        // so we scan up to 4 steps linearly before falling back to binary
        // search (`partition_point`) on larger jumps.
        let mut architectural_index = if arch_cursor > 0 && arch_boundaries[arch_cursor - 1] > point
        {
            arch_boundaries.partition_point(|boundary| *boundary <= point)
        } else {
            let mut index = arch_cursor;
            let architecture_boundary_count = arch_boundaries.len();
            let mut steps = 0usize;
            while index < architecture_boundary_count && arch_boundaries[index] <= point {
                index += 1;
                steps += 1;
                if steps == 4 {
                    index +=
                        arch_boundaries[index..].partition_point(|boundary| *boundary <= point);
                    break;
                }
            }
            index
        };
        let mut fixed_index = if boundaries.is_empty() {
            0
        } else if fixed_cursor > 0 && boundaries[fixed_cursor - 1] > point {
            boundaries.partition_point(|boundary| *boundary <= point)
        } else {
            let mut index = fixed_cursor;
            while index < boundaries.len() && boundaries[index] <= point {
                index += 1;
            }
            index
        };
        while point < fragment.end {
            let cell = architectural_index;
            let architectural = views.boundaries().get(architectural_index).copied();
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
                    fixed_constraints,
                    fragment.block,
                    point,
                    entry_point,
                )?
            };
            if has_extra_write_units && write_cursor > 0 && write_points[write_cursor - 1] >= point
            {
                write_cursor = write_points.partition_point(|&write_point| write_point < point);
            }
            let is_write = if has_extra_write_units {
                while write_cursor < write_points.len() && write_points[write_cursor] < point {
                    write_cursor += 1;
                }
                write_cursor < write_points.len() && write_points[write_cursor] == point
            } else {
                false
            };
            let candidates = views.candidates_at_cell(
                function_index,
                register,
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
                && spans_buf.len() > fragment_offset
                && (last_candidates_pointer == Some(cand_key)
                    || spans_buf.last().is_some_and(|span| {
                        let existing = &candidate_sets[span.candidates_id as usize];
                        Arc::ptr_eq(existing, candidates)
                            || existing.as_ref() == candidates.as_ref()
                    }))
            {
                spans_buf
                    .last_mut()
                    .expect("current fragment has a span")
                    .end = end;
            } else {
                let candidates_id =
                    FunctionAllocationLegality::intern_candidate_set(candidate_sets, candidates);
                spans_buf.push(VirtualLegalitySpan {
                    block: fragment.block,
                    start: point,
                    end,
                    candidates_id,
                });
            }
            last_candidates_pointer = Some(cand_key);
            point = end;
        }
        arch_cursor = architectural_index;
        fixed_cursor = fixed_index;
    }
    Ok(LegalitySpanSlice::from_parts(
        spans_start,
        spans_buf.len() - spans_start,
    ))
}

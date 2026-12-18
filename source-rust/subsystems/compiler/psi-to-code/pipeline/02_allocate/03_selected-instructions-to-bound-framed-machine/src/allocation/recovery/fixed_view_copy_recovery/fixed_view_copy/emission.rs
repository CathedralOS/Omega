// Groups authenticated fixed-view boundaries into shared predecessor-exit copy emissions (when all group members share one incoming edge connector) or individual per-site emissions.

use selected_instructions::LiveRangeEdgeConnector;

use selected_instructions::VirtualFixedConstraintSite;

use super::evidence::AuthenticatedFixedViewBoundary;

pub(crate) struct CopyEmission<'a> {
    pub(crate) members: Vec<&'a AuthenticatedFixedViewBoundary>,
    pub(crate) exit: Option<LiveRangeEdgeConnector>, // `Some` only when 2+ members share the exact same incoming `(source, terminator)` connector.
}

pub(crate) fn copy_emissions<'a>(
    boundaries: &[&'a AuthenticatedFixedViewBoundary],
) -> Vec<CopyEmission<'a>> {
    if boundaries.is_empty() {
        return Vec::new();
    }
    if boundaries.len() == 1 {
        return vec![CopyEmission {
            members: vec![boundaries[0]],
            exit: None,
        }];
    }
    let mut ordered_indices: Vec<(
        (
            usize,
            selected_instructions::VirtualRegisterId,
            register_homes::FixedPrecoloredSourceSegmentId,
            register_homes::FixedPrecoloredHomeDomainId,
            register_model::RegisterViewId,
            register_model::RegisterViewId,
        ),
        usize,
    )> = Vec::with_capacity(boundaries.len());
    for (boundary_index, &boundary) in boundaries.iter().enumerate() {
        ordered_indices.push((group_key(boundary), boundary_index));
    }
    ordered_indices.sort_by_key(|&(key, _)| key);

    // Collect contiguous equal-key runs and restore original first-appearance order.
    let mut group_runs: Vec<(usize, usize, usize)> = Vec::new();
    let mut run_start = 0usize;
    while run_start < ordered_indices.len() {
        let run_key = ordered_indices[run_start].0;
        let first_boundary_index = ordered_indices[run_start].1;
        let mut run_end = run_start + 1;
        while run_end < ordered_indices.len() && ordered_indices[run_end].0 == run_key {
            run_end += 1;
        }
        group_runs.push((first_boundary_index, run_start, run_end));
        run_start = run_end;
    }
    if group_runs.len() > 1 && !group_runs.is_sorted_by_key(|&(first_index, _, _)| first_index) {
        group_runs.sort_unstable_by_key(|&(first_index, _, _)| first_index);
    }

    let mut emissions = Vec::with_capacity(group_runs.len());
    for (_, run_start, run_end) in group_runs {
        let run_len = run_end - run_start;
        // Only coalesce a multi-member group onto one shared copy if every
        // member arrives from the exact same predecessor block and terminator;
        // otherwise emit each member independently at its own use site.
        let exit = if run_len > 1 {
            let first = boundaries[ordered_indices[run_start].1];
            first.incoming.filter(|first_connector| {
                ordered_indices[run_start + 1..run_end]
                    .iter()
                    .all(|&(_, member_index)| {
                        boundaries[member_index].incoming.is_some_and(|connector| {
                            connector.source == first_connector.source
                                && connector.terminator == first_connector.terminator
                        })
                    })
            })
        } else {
            None
        };
        if let Some(exit) = exit {
            let mut members = Vec::with_capacity(run_len);
            for &(_, member_index) in &ordered_indices[run_start..run_end] {
                members.push(boundaries[member_index]);
            }
            members.sort_unstable_by_key(|member| site_key(member));
            emissions.push(CopyEmission {
                members,
                exit: Some(exit),
            });
        } else {
            for &(_, member_index) in &ordered_indices[run_start..run_end] {
                emissions.push(CopyEmission {
                    members: vec![boundaries[member_index]],
                    exit: None,
                });
            }
        }
    }
    emissions
}

fn group_key(
    boundary: &AuthenticatedFixedViewBoundary,
) -> (
    usize,
    selected_instructions::VirtualRegisterId,
    register_homes::FixedPrecoloredSourceSegmentId,
    register_homes::FixedPrecoloredHomeDomainId,
    register_model::RegisterViewId,
    register_model::RegisterViewId,
) {
    (
        boundary.function,
        boundary.virtual_register,
        boundary.source_segment,
        boundary.source_domain,
        boundary.from_view,
        boundary.to_view,
    )
}

fn site_key(boundary: &AuthenticatedFixedViewBoundary) -> (u32, u16) {
    match boundary.site {
        VirtualFixedConstraintSite::Operand {
            instruction,
            operand,
            ..
        } => (instruction.0, operand),
        VirtualFixedConstraintSite::Entry => (u32::MAX, u16::MAX),
    }
}

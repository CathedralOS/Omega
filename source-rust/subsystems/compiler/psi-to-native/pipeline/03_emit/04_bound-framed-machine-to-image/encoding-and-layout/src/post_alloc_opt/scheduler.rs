//! Local basic-block post-allocation latency list scheduler.
//!
//! Within a straight-line pure region (bounded by calls, branches, barriers,
//! traps, fixups, and unrecognized opcodes), builds the physical-register
//! RAW/WAR/WAW + conservative memory-aliasing dependency DAG and schedules
//! instructions using critical-path height and earliest-ready cycle to separate
//! load->use (4 cyc) and mul/fmla->use (3 cyc) stalls.

use super::aarch64_decode::{DecodedInsn, MemAccess, MemLoc, gpr_or_sp};
use super::aarch64_ldpstp::may_alias_loc;

/// Maximum straight-line region length scheduled in one O(N^2) DAG build.
/// Larger regions are split into consecutive windows to bound compile time.
pub(crate) const MAX_SCHED_REGION: usize = 64;

/// Schedule a straight-line pure region of decoded instructions.
///
/// Returns `Some(order)` (a permutation of `0..insns.len()`) when reordering
/// reduces or hides stalls, or `None` if the schedule equals the original order.
pub(crate) fn schedule_region(insns: &[DecodedInsn]) -> Option<Vec<usize>> {
    let n = insns.len();
    if n < 3 {
        return None;
    }

    // Build adjacency list: `succs[i]` contains `(j, edge_latency)` for `i -> j`.
    let mut succs: Vec<Vec<(usize, u16)>> = vec![Vec::new(); n];
    let mut in_degree: Vec<usize> = vec![0; n];

    // Precompute which base registers are written between pairs for sound aliasing.
    for i in 0..n {
        let a = insns[i];
        let mut modified_between = 0_u128;
        for j in (i + 1)..n {
            let b = insns[j];
            let mut dep_latency: Option<u16> = None;

            // Register RAW: `a` writes a register `b` reads.
            if (a.writes & b.reads) != 0 {
                dep_latency = Some(dep_latency.map_or(a.latency, |cur| cur.max(a.latency)));
            }
            // Register WAW: `a` and `b` write the same register.
            if (a.writes & b.writes) != 0 {
                dep_latency = Some(dep_latency.map_or(1, |cur| cur.max(1)));
            }
            // Register WAR: `a` reads a register `b` writes.
            if (a.reads & b.writes) != 0 {
                dep_latency = Some(dep_latency.unwrap_or(0));
            }

            // Conservative memory dependencies.
            match (a.mem, b.mem) {
                (MemAccess::Store(la), MemAccess::Load(lb))
                    if mem_may_alias_across(la, lb, modified_between) =>
                {
                    dep_latency = Some(dep_latency.map_or(4, |cur| cur.max(4)));
                }
                (MemAccess::Load(la), MemAccess::Store(lb))
                    if mem_may_alias_across(la, lb, modified_between) =>
                {
                    dep_latency = Some(dep_latency.unwrap_or(0));
                }
                (MemAccess::Store(la), MemAccess::Store(lb))
                    if mem_may_alias_across(la, lb, modified_between) =>
                {
                    dep_latency = Some(dep_latency.map_or(1, |cur| cur.max(1)));
                }
                _ => {}
            }

            if let Some(lat) = dep_latency {
                succs[i].push((j, lat));
                in_degree[j] += 1;
            }
            modified_between |= b.writes;
        }
    }

    // Critical-path height from each node to the end of the region.
    let mut height: Vec<u32> = vec![0; n];
    for i in (0..n).rev() {
        let mut h = u32::from(insns[i].latency);
        for &(j, w) in &succs[i] {
            h = h.max(u32::from(w) + height[j]);
        }
        height[i] = h;
    }

    // List scheduler state.
    let mut ready: Vec<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
    let mut earliest: Vec<u32> = vec![0; n];
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut cycle: u32 = 0;

    while !ready.is_empty() {
        // Prefer instructions that are ready at `cycle` (zero stall).
        // Among zero-stall instructions, pick highest critical-path height,
        // tie-breaking by original program order so already-optimal code stays stable.
        // If all ready instructions must stall, pick the earliest-available one
        // first (minimizing stall cycles), then highest critical-path height.
        let best_pos = (0..ready.len())
            .min_by_key(|&pos| {
                let node = ready[pos];
                let stall = earliest[node].saturating_sub(cycle);
                (stall, std::cmp::Reverse(height[node]), node)
            })
            .expect("ready queue is non-empty");

        let chosen = ready.swap_remove(best_pos);
        let issue_cycle = cycle.max(earliest[chosen]);
        order.push(chosen);
        cycle = issue_cycle + 1;

        for &(succ, lat) in &succs[chosen] {
            earliest[succ] = earliest[succ].max(issue_cycle + u32::from(lat));
            in_degree[succ] -= 1;
            if in_degree[succ] == 0 {
                ready.push(succ);
            }
        }
    }

    debug_assert_eq!(order.len(), n);
    if order.iter().enumerate().all(|(idx, &node)| idx == node) {
        None
    } else {
        Some(order)
    }
}

fn mem_may_alias_across(a: MemLoc, b: MemLoc, modified_between: u128) -> bool {
    match (a, b) {
        (MemLoc::BaseOffset { base: b1, .. }, MemLoc::BaseOffset { base: b2, .. }) if b1 == b2 => {
            if (modified_between & gpr_or_sp(u32::from(b1))) != 0 {
                return true;
            }
            may_alias_loc(a, b)
        }
        _ => true,
    }
}

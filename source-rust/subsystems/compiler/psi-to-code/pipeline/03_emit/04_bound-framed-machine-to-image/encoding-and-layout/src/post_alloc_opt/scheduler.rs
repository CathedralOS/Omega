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

/// Schedule a straight-line pure region of up to `MAX_SCHED_REGION` decoded
/// instructions into caller-provided stack storage with zero heap allocations.
///
/// Returns `true` when reordering reduces or hides stalls (writing a
/// permutation of `0..insns.len()` into `order_out[..insns.len()]`), or
/// `false` when the schedule equals the original order.
pub(crate) fn schedule_region_into(
    insns: &[DecodedInsn],
    order_out: &mut [usize; MAX_SCHED_REGION],
) -> bool {
    let n = insns.len();
    debug_assert!(n <= MAX_SCHED_REGION);
    if n < 3 {
        return false;
    }

    // Stack-only 64-bit successor bitmasks and compact u8 edge latency matrix:
    // eliminates 65+ `Vec` heap allocations and halves stack zero-init per window.
    let mut succ_mask = [0_u64; MAX_SCHED_REGION];
    let mut edge_lat = [[0_u8; MAX_SCHED_REGION]; MAX_SCHED_REGION];
    let mut in_degree = [0_u8; MAX_SCHED_REGION];

    let has_barrier = insns.iter().any(|insn| insn.is_barrier);
    for i in 0..n {
        let a = insns[i];
        let a_has_mem = !matches!(a.mem, MemAccess::None);
        if !has_barrier && a.writes == 0 && a.reads == 0 && !a_has_mem {
            continue;
        }
        let mut modified_between = 0_u128;
        for j in (i + 1)..n {
            let b = insns[j];
            let mut dep_latency: Option<u16> = None;

            // Barrier serialization: neither side may reorder across a barrier.
            if a.is_barrier || b.is_barrier {
                dep_latency = Some(1);
            }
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
            if a_has_mem {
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
                modified_between |= b.writes;
            }

            if let Some(lat) = dep_latency {
                succ_mask[i] |= 1_u64 << j;
                edge_lat[i][j] = u8::try_from(lat).unwrap_or(u8::MAX);
                in_degree[j] += 1;
            }
        }
    }

    // Critical-path height from each node to the end of the region.
    let mut height = [0_u32; MAX_SCHED_REGION];
    for i in (0..n).rev() {
        let mut h = u32::from(insns[i].latency);
        let mut mask = succ_mask[i];
        while mask != 0 {
            let j = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            h = h.max(u32::from(edge_lat[i][j]) + height[j]);
        }
        height[i] = h;
    }

    // List scheduler state on the stack.
    let mut ready = [0_u8; MAX_SCHED_REGION];
    let mut ready_len = 0usize;
    for (i, &deg) in in_degree[..n].iter().enumerate() {
        if deg == 0 {
            ready[ready_len] = i as u8;
            ready_len += 1;
        }
    }
    let mut earliest = [0_u32; MAX_SCHED_REGION];
    let mut emitted = 0usize;
    let mut cycle: u32 = 0;

    while ready_len > 0 {
        // Prefer instructions that are ready at `cycle` (zero stall).
        // Among zero-stall instructions, pick highest critical-path height,
        // tie-breaking by original program order so already-optimal code stays stable.
        // If all ready instructions must stall, pick the earliest-available one
        // first (minimizing stall cycles), then highest critical-path height.
        let best_pos = if ready_len == 1 {
            0
        } else {
            let mut best_pos = 0usize;
            let mut best_key = {
                let node = ready[0] as usize;
                (
                    earliest[node].saturating_sub(cycle),
                    std::cmp::Reverse(height[node]),
                    node,
                )
            };
            for (pos, &node_u8) in ready[..ready_len].iter().enumerate().skip(1) {
                let node = node_u8 as usize;
                let key = (
                    earliest[node].saturating_sub(cycle),
                    std::cmp::Reverse(height[node]),
                    node,
                );
                if key < best_key {
                    best_key = key;
                    best_pos = pos;
                }
            }
            best_pos
        };

        let chosen = ready[best_pos] as usize;
        ready_len -= 1;
        ready[best_pos] = ready[ready_len];

        let issue_cycle = cycle.max(earliest[chosen]);
        order_out[emitted] = chosen;
        emitted += 1;
        cycle = issue_cycle + 1;

        let mut mask = succ_mask[chosen];
        while mask != 0 {
            let succ = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            earliest[succ] = earliest[succ].max(issue_cycle + u32::from(edge_lat[chosen][succ]));
            in_degree[succ] -= 1;
            if in_degree[succ] == 0 {
                ready[ready_len] = succ as u8;
                ready_len += 1;
            }
        }
    }

    debug_assert_eq!(emitted, n);
    order_out[..n]
        .iter()
        .enumerate()
        .any(|(idx, &node)| idx != node)
}

/// Schedule a straight-line pure region of decoded instructions.
///
/// Returns `Some(order)` (a permutation of `0..insns.len()`) when reordering
/// reduces or hides stalls, or `None` if the schedule equals the original order.
#[cfg(test)]
pub(crate) fn schedule_region(insns: &[DecodedInsn]) -> Option<Vec<usize>> {
    let n = insns.len();
    if n < 3 {
        return None;
    }
    let mut order = [0usize; MAX_SCHED_REGION];
    schedule_region_into(insns, &mut order).then(|| order[..n].to_vec())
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

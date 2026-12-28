// Local basic-block post-allocation latency and execution-port list scheduler
// over straight-line pure regions (up to `MAX_SCHED_REGION` instructions),
// building a stack-only RAW/WAR/WAW and conservative memory-alias DAG to hide
// load->use and mul/fmla->use stalls while relieving bottleneck execution ports
// from the unified `MicroarchModel`.

use super::aarch64::decode::{DecodedInsn, MemAccess, MemLoc, gpr_or_sp};
use super::aarch64::ldpstp::may_alias_loc;
use selected_instruction_analyses::simd_cost::{MicroarchModel, PortPressure};

/// Maximum straight-line region length scheduled in one O(N^2) DAG build.
/// Larger regions are split into consecutive windows to bound compile time.
pub(crate) const MAX_SCHED_REGION: usize = 64;

/// Recycled 4 KiB edge-latency scratch matrix so scheduling windows avoid
/// zero-initializing 4 KiB on the stack per window (only entries whose bit is
/// set in `succ_mask` are read).
pub(crate) struct SchedulerScratch {
    edge_lat: [[u8; MAX_SCHED_REGION]; MAX_SCHED_REGION],
}

impl Default for SchedulerScratch {
    fn default() -> Self {
        Self {
            edge_lat: [[0_u8; MAX_SCHED_REGION]; MAX_SCHED_REGION],
        }
    }
}

/// Optional microarchitecture model and reusable scratch workspace for
/// [`schedule_region_into`].
pub(crate) struct ScheduleRegionOptions<'a> {
    pub(crate) model: &'a MicroarchModel,
    pub(crate) scratch: Option<&'a mut SchedulerScratch>,
}

impl Default for ScheduleRegionOptions<'static> {
    fn default() -> Self {
        Self {
            model: &MicroarchModel::X86_64_ZEN4,
            scratch: None,
        }
    }
}

/// Schedule a straight-line pure region of up to `MAX_SCHED_REGION` decoded
/// instructions into caller-provided stack storage with zero heap allocations.
///
/// Returns `true` when reordering reduces or hides stalls (writing a
/// permutation of `0..insns.len()` into `order_out[..insns.len()]`), or
/// `false` when the schedule equals the original order.
pub(crate) fn schedule_region_into(
    instructions: &[DecodedInsn],
    order_out: &mut [usize; MAX_SCHED_REGION],
    options: ScheduleRegionOptions<'_>,
) -> bool {
    let model = options.model;
    let mut local_scratch;
    let scratch = match options.scratch {
        Some(scratch) => scratch,
        None => {
            local_scratch = SchedulerScratch::default();
            &mut local_scratch
        }
    };
    let instruction_count = instructions.len();
    debug_assert!(instruction_count <= MAX_SCHED_REGION);
    if instruction_count < 3 {
        return false;
    }

    // Stack-only 64-bit successor bitmasks and recycled u8 edge latency matrix:
    // eliminates 65+ `Vec` heap allocations and per-window 4 KiB stack zero-init.
    let mut succ_mask = [0_u64; MAX_SCHED_REGION];
    let edge_lat = &mut scratch.edge_lat;
    let mut in_degree = [0_u8; MAX_SCHED_REGION];

    let has_barrier = instructions.iter().any(|insn| insn.is_barrier);
    for first_index in 0..instruction_count {
        let first_insn = instructions[first_index];
        let first_has_mem = !matches!(first_insn.mem, MemAccess::None);
        if !has_barrier && first_insn.writes == 0 && first_insn.reads == 0 && !first_has_mem {
            continue;
        }
        let mut modified_between = 0_u128;
        for second_index in (first_index + 1)..instruction_count {
            let second_insn = instructions[second_index];
            let mut dep_latency: Option<u16> = None;

            // Barrier serialization: neither side may reorder across a barrier.
            if first_insn.is_barrier || second_insn.is_barrier {
                dep_latency = Some(1);
            }
            // Register RAW: `first_insn` writes a register `second_insn` reads.
            if (first_insn.writes & second_insn.reads) != 0 {
                dep_latency = Some(dep_latency.map_or(first_insn.latency, |current| {
                    current.max(first_insn.latency)
                }));
            }
            // Register WAW: `first_insn` and `second_insn` write the same register.
            if (first_insn.writes & second_insn.writes) != 0 {
                dep_latency = Some(dep_latency.map_or(1, |current| current.max(1)));
            }
            // Register WAR: `first_insn` reads a register `second_insn` writes.
            if (first_insn.reads & second_insn.writes) != 0 {
                dep_latency = Some(dep_latency.unwrap_or(0));
            }

            // Conservative memory dependencies.
            if first_has_mem {
                match (first_insn.mem, second_insn.mem) {
                    (MemAccess::Store(first_loc), MemAccess::Load(second_loc))
                        if mem_may_alias_across(first_loc, second_loc, modified_between) =>
                    {
                        dep_latency = Some(dep_latency.map_or(4, |current| current.max(4)));
                    }
                    (MemAccess::Load(first_loc), MemAccess::Store(second_loc))
                        if mem_may_alias_across(first_loc, second_loc, modified_between) =>
                    {
                        dep_latency = Some(dep_latency.unwrap_or(0));
                    }
                    (MemAccess::Store(first_loc), MemAccess::Store(second_loc))
                        if mem_may_alias_across(first_loc, second_loc, modified_between) =>
                    {
                        dep_latency = Some(dep_latency.map_or(1, |current| current.max(1)));
                    }
                    (MemAccess::None, _)
                    | (_, MemAccess::None)
                    | (MemAccess::Load(_), MemAccess::Load(_))
                    | (MemAccess::Load(_), MemAccess::Store(_))
                    | (MemAccess::Store(_), MemAccess::Load(_) | MemAccess::Store(_)) => {}
                }
                modified_between |= second_insn.writes;
            }

            if let Some(lat) = dep_latency {
                succ_mask[first_index] |= 1_u64 << second_index;
                edge_lat[first_index][second_index] = u8::try_from(lat).unwrap_or(u8::MAX);
                in_degree[second_index] += 1;
            }
        }
    }

    // Critical-path height from each node to the end of the region.
    let mut height = [0_u32; MAX_SCHED_REGION];
    for node_index in (0..instruction_count).rev() {
        let mut node_height = u32::from(instructions[node_index].latency);
        let mut mask = succ_mask[node_index];
        while mask != 0 {
            let succ_index = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            node_height =
                node_height.max(u32::from(edge_lat[node_index][succ_index]) + height[succ_index]);
        }
        height[node_index] = node_height;
    }

    // List scheduler state on the stack, including cumulative and remaining
    // per-port execution pressure for equal-slack port-bottleneck tie-breaking.
    let mut ready = [0_u8; MAX_SCHED_REGION];
    let mut ready_len = 0usize;
    let mut remaining_pressure = PortPressure::new();
    for (node_index, (&deg, insn)) in in_degree[..instruction_count]
        .iter()
        .zip(instructions)
        .enumerate()
    {
        remaining_pressure.add_entry(model.entry(insn.scheduling_class));
        if deg == 0 {
            ready[ready_len] = node_index as u8;
            ready_len += 1;
        }
    }
    let mut issued_pressure = PortPressure::new();
    let mut earliest = [0_u32; MAX_SCHED_REGION];
    let mut emitted = 0usize;
    let mut cycle: u32 = 0;

    while ready_len > 0 {
        // Primary: minimize stall cycles (`earliest[node] - cycle`).
        // Secondary: maximize critical-path height.
        // Tertiary (equal slack): prefer the candidate whose eligible ports have
        // the lowest accumulated pressure, then the one that drains the region's
        // most heavily demanded remaining execution port (relieving the bottleneck).
        // Final tie-breaker: original program order for determinism and stability.
        let best_pos = if ready_len == 1 {
            0
        } else {
            let mut best_pos = 0usize;
            let candidate_key = |node: usize| {
                let execution_port_mask = model
                    .entry(instructions[node].scheduling_class)
                    .execution_port_mask;
                (
                    earliest[node].saturating_sub(cycle),
                    std::cmp::Reverse(height[node]),
                    issued_pressure.min_port_for_mask_twelfth_cycles(execution_port_mask),
                    std::cmp::Reverse(
                        remaining_pressure.max_port_for_mask_twelfth_cycles(execution_port_mask),
                    ),
                    node,
                )
            };
            let mut best_key = candidate_key(ready[0] as usize);
            for (position, &node_u8) in ready[..ready_len].iter().enumerate().skip(1) {
                let key = candidate_key(node_u8 as usize);
                if key < best_key {
                    best_key = key;
                    best_pos = position;
                }
            }
            best_pos
        };

        let chosen = ready[best_pos] as usize;
        ready_len -= 1;
        ready[best_pos] = ready[ready_len];

        let chosen_entry = model.entry(instructions[chosen].scheduling_class);
        issued_pressure.add_entry(chosen_entry);
        remaining_pressure.sub_entry(chosen_entry);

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

    debug_assert_eq!(emitted, instruction_count);
    order_out[..instruction_count]
        .iter()
        .enumerate()
        .any(|(index, &node)| index != node)
}

/// Schedule a straight-line pure region of decoded instructions.
///
/// Returns `Some(order)` (a permutation of `0..insns.len()`) when reordering
/// reduces or hides stalls, or `None` if the schedule equals the original order.
#[cfg(test)]
pub(crate) fn schedule_region(instructions: &[DecodedInsn]) -> Option<Vec<usize>> {
    let instruction_count = instructions.len();
    if instruction_count < 3 {
        return None;
    }
    let mut order = [0usize; MAX_SCHED_REGION];
    schedule_region_into(instructions, &mut order, ScheduleRegionOptions::default())
        .then(|| order[..instruction_count].to_vec())
}

fn mem_may_alias_across(first: MemLoc, second: MemLoc, modified_between: u128) -> bool {
    match (first, second) {
        (MemLoc::BaseOffset { base: base_one, .. }, MemLoc::BaseOffset { base: base_two, .. }) => {
            if base_one != base_two || (modified_between & gpr_or_sp(u32::from(base_one))) != 0 {
                return true;
            }
            may_alias_loc(first, second)
        }
        (MemLoc::Unknown, _) | (_, MemLoc::Unknown) => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::InstructionSchedulingClass;

    #[test]
    fn port_tie_breaker_relieves_bottleneck_port_and_is_deterministic() {
        let skylake = MicroarchModel::X86_64_SKYLAKE;
        // Four independent ready vector instructions with identical 1-cycle latency:
        // two Port-5 in-lane shuffles followed by two P0|P1 saturating ALUs.
        // Without port awareness, original order [0, 1, 2, 3] would bunch both Port-5
        // shuffles back-to-back. With port tie-breaking, the scheduler interleaves a
        // P0|P1 op right after the first Port-5 shuffle.
        let instructions = [
            DecodedInsn::pure_classed(
                1 << 32,
                1 << 33,
                InstructionSchedulingClass::VecShuffleInLane,
                &skylake,
            ),
            DecodedInsn::pure_classed(
                1 << 34,
                1 << 35,
                InstructionSchedulingClass::VecShuffleInLane,
                &skylake,
            ),
            DecodedInsn::pure_classed(
                1 << 36,
                1 << 37,
                InstructionSchedulingClass::VecSatAlu,
                &skylake,
            ),
            DecodedInsn::pure_classed(
                1 << 38,
                1 << 39,
                InstructionSchedulingClass::VecSatAlu,
                &skylake,
            ),
        ];

        let mut first_order = [0usize; MAX_SCHED_REGION];
        let changed = schedule_region_into(
            &instructions,
            &mut first_order,
            ScheduleRegionOptions {
                model: &skylake,
                scratch: None,
            },
        );
        assert!(
            changed,
            "equal-slack Port-5 shuffles should be interleaved with P0|P1 ops"
        );
        assert_eq!(
            first_order[0], 0,
            "first cycle drains bottleneck Port-5 shuffle"
        );
        assert_eq!(
            first_order[1], 2,
            "second issue relieves Port-5 contention with an independent P0|P1 op"
        );

        // Determinism: repeated invocations produce the exact same schedule.
        let mut second_order = [0usize; MAX_SCHED_REGION];
        assert_eq!(
            schedule_region_into(
                &instructions,
                &mut second_order,
                ScheduleRegionOptions {
                    model: &skylake,
                    scratch: None,
                },
            ),
            changed
        );
        assert_eq!(
            first_order[..instructions.len()],
            second_order[..instructions.len()]
        );

        // Uniform port masks remain in original program order (no spurious reordering).
        let uniform = [
            DecodedInsn::pure_classed(
                1 << 32,
                1 << 33,
                InstructionSchedulingClass::VecIntAlu,
                &skylake,
            ),
            DecodedInsn::pure_classed(
                1 << 34,
                1 << 35,
                InstructionSchedulingClass::VecIntAlu,
                &skylake,
            ),
            DecodedInsn::pure_classed(
                1 << 36,
                1 << 37,
                InstructionSchedulingClass::VecIntAlu,
                &skylake,
            ),
        ];
        let mut uniform_order = [0usize; MAX_SCHED_REGION];
        assert!(!schedule_region_into(
            &uniform,
            &mut uniform_order,
            ScheduleRegionOptions {
                model: &skylake,
                scratch: None,
            },
        ));
    }
}

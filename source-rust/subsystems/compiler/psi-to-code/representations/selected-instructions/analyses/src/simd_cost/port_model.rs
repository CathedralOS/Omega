// Data-oriented execution-port bitmask, schedule-table entry, and Q12 port-pressure
// accumulator shared by SIMD loop costing, AEGraph DP extraction, and post-allocation
// latency/port scheduling.
//
// Representing per-port pressure in Q12 (twelfths of a cycle) makes 1-, 2-, 3-, 4-,
// and 6-port issue rates exact without floating-point arithmetic, and converts cleanly
// to quarter-cycles (`div_ceil(3)`) for `bottleneck_issue_quarter_cycles`.

use super::OpCost;

/// Maximum number of hardware execution pipes modeled per microarchitecture.
pub const PORT_COUNT: usize = 12;

/// Bitmask of hardware execution ports eligible to issue a micro-operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Hash)]
pub struct ExecutionPortMask(pub u16);

impl ExecutionPortMask {
    pub const EMPTY: Self = Self(0);

    #[inline]
    pub const fn single(port_index: u8) -> Self {
        debug_assert!((port_index as usize) < PORT_COUNT);
        Self(1u16 << port_index)
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn port_count(self) -> u32 {
        self.0.count_ones()
    }

    #[inline]
    pub const fn contains(self, port_index: usize) -> bool {
        port_index < PORT_COUNT && (self.0 & (1u16 << port_index)) != 0
    }
}

/// Unified microarchitectural timing and port-usage record for one `InstructionSchedulingClass`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScheduleEntry {
    /// Issue-to-use latency in whole cycles.
    pub latency_cycles: u16,
    /// Reciprocal issue throughput in quarter-cycles (Q4: 4 = 1.0 cyc/op, 2 = 0.5, 1 = 0.25).
    pub cycles_per_issue_quarter_cycles: u16,
    /// Decoded micro-ops consumed by the front-end and backend schedulers.
    pub uops: u8,
    /// Bitmask of hardware execution ports eligible to execute this instruction.
    pub execution_port_mask: ExecutionPortMask,
}

impl ScheduleEntry {
    pub const ZERO: Self = Self {
        latency_cycles: 0,
        cycles_per_issue_quarter_cycles: 0,
        uops: 0,
        execution_port_mask: ExecutionPortMask::EMPTY,
    };

    #[inline]
    pub const fn new(
        latency_cycles: u16,
        cycles_per_issue_quarter_cycles: u16,
        uops: u8,
        execution_port_mask: ExecutionPortMask,
    ) -> Self {
        Self {
            latency_cycles,
            cycles_per_issue_quarter_cycles,
            uops,
            execution_port_mask,
        }
    }

    #[inline]
    pub const fn op_cost(self) -> OpCost {
        OpCost::new(
            self.latency_cycles as u32,
            self.cycles_per_issue_quarter_cycles,
        )
    }

    /// Per-port pressure contribution in Q12 (twelfths of a cycle) for each port in `execution_port_mask`.
    ///
    /// For 3-port and 6-port masks (e.g., 3 load AGUs), computes exact `uops * 12 / port_count`;
    /// for power-of-two port counts (1, 2, 4), derives from `cycles_per_issue_quarter_cycles * 3` so synthetic
    /// throughput overrides remain faithfully reflected.
    #[inline]
    pub const fn per_port_twelfth_cycles(self) -> u32 {
        let eligible_ports = self.execution_port_mask.port_count();
        if eligible_ports == 0 || (self.uops == 0 && self.cycles_per_issue_quarter_cycles == 0) {
            return 0;
        }
        if eligible_ports == 3 || eligible_ports == 6 {
            (self.uops as u32).saturating_mul(12) / eligible_ports
        } else {
            (self.cycles_per_issue_quarter_cycles as u32).saturating_mul(3)
        }
    }
}

/// Accumulated per-port execution pressure in Q12 (twelfths of a cycle) plus total decoded uops.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PortPressure {
    port_twelfth_cycles: [u32; PORT_COUNT],
    total_uops: u32,
}

impl PortPressure {
    #[inline]
    pub const fn new() -> Self {
        Self {
            port_twelfth_cycles: [0; PORT_COUNT],
            total_uops: 0,
        }
    }

    #[inline]
    pub fn add_entry(&mut self, entry: ScheduleEntry) {
        self.add_entry_repeated(entry, 1);
    }

    #[inline]
    pub fn add_entry_repeated(&mut self, entry: ScheduleEntry, count: u32) {
        if count == 0 {
            return;
        }
        self.total_uops = self
            .total_uops
            .saturating_add(u32::from(entry.uops).saturating_mul(count));
        let delta_twelfth_cycles = entry.per_port_twelfth_cycles().saturating_mul(count);
        if delta_twelfth_cycles == 0 {
            return;
        }
        let mut mask = entry.execution_port_mask.0;
        while mask != 0 {
            let port_index = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if port_index < PORT_COUNT {
                self.port_twelfth_cycles[port_index] =
                    self.port_twelfth_cycles[port_index].saturating_add(delta_twelfth_cycles);
            }
        }
    }

    /// Accumulate a `ScheduleEntry` while respecting a caller-supplied `cycles_per_issue_quarter_cycles`
    /// override (e.g. when a cost-model fixture overrides a single operation's throughput).
    #[inline]
    pub fn add_entry_with_throughput(
        &mut self,
        entry: ScheduleEntry,
        cycles_per_issue_quarter_cycles: u16,
    ) {
        let adjusted = ScheduleEntry {
            cycles_per_issue_quarter_cycles,
            ..entry
        };
        self.add_entry(adjusted);
    }

    /// Subtract a previously accumulated `ScheduleEntry` (saturating at zero).
    #[inline]
    pub fn sub_entry(&mut self, entry: ScheduleEntry) {
        self.total_uops = self.total_uops.saturating_sub(u32::from(entry.uops));
        let delta_twelfth_cycles = entry.per_port_twelfth_cycles();
        if delta_twelfth_cycles == 0 {
            return;
        }
        let mut mask = entry.execution_port_mask.0;
        while mask != 0 {
            let port_index = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if port_index < PORT_COUNT {
                self.port_twelfth_cycles[port_index] =
                    self.port_twelfth_cycles[port_index].saturating_sub(delta_twelfth_cycles);
            }
        }
    }

    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.total_uops = self.total_uops.saturating_add(other.total_uops);
        for (slot, addition) in self
            .port_twelfth_cycles
            .iter_mut()
            .zip(other.port_twelfth_cycles)
        {
            *slot = slot.saturating_add(addition);
        }
    }

    #[inline]
    pub const fn port_twelfth_cycles(&self, port_index: usize) -> u32 {
        if port_index < PORT_COUNT {
            self.port_twelfth_cycles[port_index]
        } else {
            0
        }
    }

    #[inline]
    pub const fn total_uops(&self) -> u32 {
        self.total_uops
    }

    /// Peak Q12 pressure across all hardware execution ports.
    #[inline]
    pub fn max_port_twelfth_cycles(&self) -> u32 {
        self.port_twelfth_cycles.iter().copied().max().unwrap_or(0)
    }

    /// Highest pressure among ports in `mask` (used to measure bottleneck-port relief).
    #[inline]
    pub fn max_port_for_mask_twelfth_cycles(&self, mask: ExecutionPortMask) -> u32 {
        let mut bits = mask.0;
        let mut best = 0u32;
        while bits != 0 {
            let port_index = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if port_index < PORT_COUNT {
                best = best.max(self.port_twelfth_cycles[port_index]);
            }
        }
        best
    }

    /// Lowest pressure among ports in `mask` (measures least-contended eligible pipe).
    #[inline]
    pub fn min_port_for_mask_twelfth_cycles(&self, mask: ExecutionPortMask) -> u32 {
        let mut bits = mask.0;
        if bits == 0 {
            return 0;
        }
        let mut best = u32::MAX;
        while bits != 0 {
            let port_index = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if port_index < PORT_COUNT {
                best = best.min(self.port_twelfth_cycles[port_index]);
            }
        }
        if best == u32::MAX { 0 } else { best }
    }

    /// Bottleneck issue time in quarter-cycles:
    /// `max(total_uops / issue_width, max_over_ports(port_pressure[p]))`.
    #[inline]
    pub fn bottleneck_issue_quarter_cycles(&self, issue_width: u32) -> u32 {
        let width = if issue_width == 0 { 1 } else { issue_width };
        let port_quarter_cycles = self.max_port_twelfth_cycles().div_ceil(3);
        let frontend_quarter_cycles = self.total_uops.saturating_mul(4).div_ceil(width);
        port_quarter_cycles.max(frontend_quarter_cycles)
    }
}

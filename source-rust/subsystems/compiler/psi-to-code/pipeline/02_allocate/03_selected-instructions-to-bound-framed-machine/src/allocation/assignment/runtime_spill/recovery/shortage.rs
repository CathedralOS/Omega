// Decides when one recovery round has rewritten enough values. Values that are
// live at the same point need distinct homes. If more of them are confined to a
// register set than the set holds, no placement can succeed, so another victim
// is needed before reanalysis can help. This only prolongs the victim search:
// fresh analysis and placement still establish every home.
use super::next_use::range_for;
use super::*;
use crate::allocation::RegisterHomeError;
use crate::register_mask::RegisterMask;
use arena::{Arena, HandleSpan};
use selected_instructions::LiveRangeFragment;

/// How many values confined to `confined_to` are live at each program point.
#[derive(Default)]
struct ConfinedPressure {
    confined_to: RegisterMask,
    live_counts: HandleSpan<u32>,
}

/// The failures that opened a round and the victims chosen since. Counts come
/// from the round's own live ranges, so every query must pass those ranges.
#[derive(Default)]
pub(super) struct RoundShortage {
    failures: Arena<u32>, // Virtual register numbers, first failure first.
    next_failure: usize,  // Failures before this position are no longer short.
    victims: Arena<u32>,  // Virtual register numbers already accounted for.
    pressures: Arena<ConfinedPressure>, // One row per distinct failed register set.
    live_counts: Arena<u32>,
    lone_failure: Option<VirtualRegisterId>, // Set while one failure is the only one left.
    lone_rematerializations: usize,          // Values rematerialized for it over all of its rounds.
    round_quota: usize, // Rematerializations this round before analyzing again.
    held_open: bool,    // The round continued past its last pending failure.
    changes: Vec<i32>,  // Reused difference-array scratch for pressure counting.
}

fn point_span(fragment: &LiveRangeFragment) -> std::ops::Range<usize> {
    fragment.start.0 as usize..fragment.end.0 as usize
}

fn is_confined(index: &BatchFunctionIndex, value: VirtualRegisterId, set: RegisterMask) -> bool {
    index.component_unit_mask(value) & !set == RegisterMask::EMPTY
}

impl RoundShortage {
    /// Record the failures of a fresh placement probe, first failure first.
    pub(super) fn begin(&mut self, first: &RegisterHomeError, pending: &[RegisterHomeError]) {
        self.end();
        self.held_open = false;
        let lone_failure = frontier::failed(first).filter(|_| pending.is_empty());
        if lone_failure.is_none() || lone_failure != self.lone_failure {
            self.lone_rematerializations = 0;
        }
        self.lone_failure = lone_failure;
        self.round_quota = self.lone_rematerializations;
        self.victims.reset_retain_capacity();
        self.pressures.reset_retain_capacity();
        self.live_counts.reset_retain_capacity();
        self.failures.insert_many(
            std::iter::once(first)
                .chain(pending.iter().rev())
                .filter_map(frontier::failed)
                .map(|register| register.0),
        );
    }

    /// The program changed in a way the round's live ranges cannot describe.
    pub(super) fn end(&mut self) {
        self.failures.reset_retain_capacity();
        self.next_failure = 0;
        self.round_quota = 0;
    }

    /// Many short neighbors can hold every register somewhere along one long
    /// value without crowding any single point. Freeing one of them rarely
    /// helps, so each further round on the same lone failure rematerializes as
    /// many values as all of its earlier rounds together. Rounds then grow with
    /// the logarithm of the victim count. Spills and splits never repeat.
    pub(super) fn repeats_lone_failure(&self) -> bool {
        self.victims.len() + 1 < self.round_quota
    }

    pub(super) fn is_held_open(&self) -> bool {
        self.held_open
    }

    /// `victim` no longer occupies a home across its former range.
    pub(super) fn retire(
        &mut self,
        ranges: &FunctionLiveRanges,
        index: &BatchFunctionIndex,
        victim: VirtualRegisterId,
        transformation: PostAllocationSelectedTransformation,
    ) {
        if self
            .victims
            .iter()
            .any(|(_, &previous)| previous == victim.0)
        {
            return;
        }
        self.victims.insert(victim.0);
        if transformation == PostAllocationSelectedTransformation::RuntimeRematerialization {
            self.lone_rematerializations += usize::from(self.lone_failure.is_some());
        } else {
            self.round_quota = 0;
        }
        let Some(range) = range_for(ranges, victim) else {
            return;
        };
        for (_, pressure) in self.pressures.iter() {
            if !is_confined(index, victim, pressure.confined_to) {
                continue;
            }
            let live_counts = self.live_counts.span_mut_or_empty(pressure.live_counts);
            for fragment in ranges.fragments(range) {
                for count in &mut live_counts[point_span(fragment)] {
                    *count -= 1;
                }
            }
        }
    }

    /// How many more values than registers compete with `failed` at its worst
    /// point, after the victims chosen so far.
    pub(super) fn excess(
        &mut self,
        ranges: &FunctionLiveRanges,
        index: &BatchFunctionIndex,
        failed: VirtualRegisterId,
    ) -> u32 {
        let confined_to = index.component_unit_mask(failed);
        let Some(range) = range_for(ranges, failed) else {
            return 0;
        };
        if confined_to == RegisterMask::ALL {
            return 0;
        }
        let known = self
            .pressures
            .iter()
            .find(|(_, pressure)| pressure.confined_to == confined_to)
            .map(|(_, pressure)| pressure.live_counts);
        let live_counts = known.unwrap_or_else(|| self.count(ranges, index, confined_to));
        let live_counts = self.live_counts.span_or_empty(live_counts);
        ranges
            .fragments(range)
            .iter()
            .flat_map(|fragment| &live_counts[point_span(fragment)])
            .copied()
            .max()
            .unwrap_or(0)
            .saturating_sub(confined_to.count_ones())
    }

    /// The next failure to relieve before this round's facts are replaced.
    pub(super) fn next(
        &mut self,
        ranges: &FunctionLiveRanges,
        index: &BatchFunctionIndex,
        function: usize,
    ) -> Option<RegisterHomeError> {
        while let Some(&register) = self.failures.storage_slice().get(self.next_failure) {
            if self.excess(ranges, index, VirtualRegisterId(register)) > 0
                || self.victims.len() < self.round_quota
            {
                self.held_open = true;
                return Some(RegisterHomeError::NoCompatibleHome { function, register });
            }
            // Later victims only lower the counts.
            self.next_failure += 1;
        }
        None
    }

    fn count(
        &mut self,
        ranges: &FunctionLiveRanges,
        index: &BatchFunctionIndex,
        confined_to: RegisterMask,
    ) -> HandleSpan<u32> {
        let point_count = ranges
            .virtual_fragments
            .iter()
            .map(|fragment| fragment.end.0 as usize)
            .max()
            .unwrap_or(0);
        self.changes.clear();
        self.changes.resize(point_count + 1, 0);
        for range in &ranges.virtual_registers {
            let register = range.virtual_register;
            if !is_confined(index, register, confined_to)
                || self.victims.iter().any(|(_, &victim)| victim == register.0)
            {
                continue;
            }
            for fragment in ranges.fragments(range) {
                self.changes[fragment.start.0 as usize] += 1;
                self.changes[fragment.end.0 as usize] -= 1;
            }
        }
        let live_counts = self
            .live_counts
            .insert_many(
                self.changes[..point_count]
                    .iter()
                    .scan(0i32, |live, change| {
                        *live += change;
                        Some(live.unsigned_abs())
                    }),
            );
        self.pressures.insert(ConfinedPressure {
            confined_to,
            live_counts,
        });
        live_counts
    }
}

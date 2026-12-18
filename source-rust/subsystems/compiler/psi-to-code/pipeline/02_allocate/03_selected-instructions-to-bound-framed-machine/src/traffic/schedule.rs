// We compute the offline one-register write-back lower bound for a straight-line
// window of direct integer spill accesses between calls and block boundaries.

#[derive(Debug, Clone, Copy)]
pub(super) struct Request {
    pub slot: u32,    // Virtual-register spill slot ID.
    pub writes: bool, // True for a spill store, false for a reload.
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Traffic {
    pub stores: usize,
    pub reloads: usize,
}

impl Traffic {
    pub fn add(&mut self, other: Self) {
        self.stores += other.stores;
        self.reloads += other.reloads;
    }

    fn cost(self) -> (usize, usize) {
        (self.stores + self.reloads, self.stores)
    }

    fn offer(self, best: &mut Option<Self>) {
        if best.is_none_or(|current| self.cost() < current.cost()) {
            *best = Some(self);
        }
    }
}

// Reusable DP buffers so `traffic::measure` avoids per-window allocations.
#[derive(Default)]
pub(super) struct ScheduleScratch {
    slots: Vec<u32>,               // Deduplicated sorted slot IDs in the current window.
    current: Vec<Option<Traffic>>, // Best prefix cost per DP state at the previous request.
    next: Vec<Option<Traffic>>, // Scratch frontier for the current request, swapped into `current`.
}

// State 0 is empty. Each slot gets two more states, clean then dirty.
// Costs for equal states have identical continuations. Keep the cheaper prefix.
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn minimum(requests: &[Request]) -> Option<Traffic> {
    let mut scratch = ScheduleScratch::default();
    minimum_with_scratch(requests, &mut scratch)
}

pub(super) fn minimum_with_scratch(
    requests: &[Request],
    scratch: &mut ScheduleScratch,
) -> Option<Traffic> {
    // Cap window length so the O(|requests| * |slots|) DP stays bounded on
    // pathological blocks; callers count `None` under `unsupported_windows`.
    if requests.len() > 256 {
        return None;
    }
    scratch.slots.clear();
    scratch
        .slots
        .extend(requests.iter().map(|request| request.slot));
    if !scratch.slots.is_sorted() {
        scratch.slots.sort_unstable();
    }
    scratch.slots.dedup();
    let state_count = 1 + 2 * scratch.slots.len();
    scratch.current.clear();
    scratch.current.resize(state_count, None);
    scratch.next.clear();
    scratch.next.resize(state_count, None);
    scratch.current[0] = Some(Traffic::default());
    for request in requests {
        let clean = 1 + 2 * scratch.slots.binary_search(&request.slot).ok()?;
        scratch.next.fill(None);
        for (state, &prefix) in scratch.current.iter().enumerate() {
            let Some(mut cost) = prefix else { continue };
            let hit = state == clean || state == clean + 1;
            if hit {
                // Overwriting a dirty word kills its previous version. On a
                // read the old word remains dirty until eviction or overwrite.
                let retained = if request.writes { clean + 1 } else { state };
                cost.offer(&mut scratch.next[retained]);
                continue;
            }
            cost.reloads += usize::from(!request.writes);
            // Bypass the carry register. A write then goes straight to memory.
            let mut bypass = cost;
            bypass.stores += usize::from(request.writes);
            bypass.offer(&mut scratch.next[state]);
            // Or replace its contents, writing back any dirty predecessor.
            cost.stores += usize::from(state != 0 && state.is_multiple_of(2));
            cost.offer(&mut scratch.next[clean + usize::from(request.writes)]);
        }
        std::mem::swap(&mut scratch.current, &mut scratch.next);
    }
    scratch
        .current
        .iter()
        .enumerate()
        .filter_map(|(state, &prefix)| {
            let mut cost = prefix?;
            cost.stores += usize::from(state != 0 && state.is_multiple_of(2));
            Some(cost)
        })
        .min_by_key(|cost| cost.cost())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_dirty_bypass_and_writeback_gaps() {
        let archive =
            include_str!("../../tests/fixtures/allocation_traffic/positive/dirty_bypass/gaps.csv");
        assert!(archive.lines().count() > 1);
        for row in archive.lines().skip(1) {
            let columns: Vec<_> = row.split(',').collect();
            assert_eq!(columns.len(), 8);
            let requests: Vec<_> = columns[7]
                .split_whitespace()
                .map(|word| {
                    let (kind, slot) = word.split_at(1);
                    assert!(matches!(kind, "W" | "R"));
                    Request {
                        slot: slot.parse().unwrap(),
                        writes: kind == "W",
                    }
                })
                .collect();
            let costs = |index: usize| Traffic {
                stores: columns[index].parse().unwrap(),
                reloads: columns[index + 1].parse().unwrap(),
            };
            let measured = costs(3);
            assert_eq!(
                requests.iter().filter(|request| request.writes).count(),
                measured.stores
            );
            assert_eq!(requests.len(), measured.stores + measured.reloads);
            assert_eq!(minimum(&requests), Some(costs(5)), "{row}");
            assert!(costs(5).cost() < measured.cost());
        }
    }

    #[test]
    fn oversized_window_has_no_minimum_reported() {
        let read = Request {
            slot: 0,
            writes: false,
        };
        assert!(minimum(&[read; 256]).is_some());
        assert_eq!(minimum(&[read; 257]), None);
    }

    // Enumerate all ways to keep the former word, take the operand or
    // clear the register after each request. This also permits early flushes.
    fn exhaustive(requests: &[Request], carried: Option<Request>) -> Traffic {
        let dirty = usize::from(carried.is_some_and(|word| word.writes));
        let Some((&request, rest)) = requests.split_first() else {
            return Traffic {
                stores: dirty,
                reloads: 0,
            };
        };
        let hit = carried.is_some_and(|word| word.slot == request.slot);
        let read = usize::from(!request.writes && !hit);
        let operand = Request {
            slot: request.slot,
            writes: request.writes || hit && dirty != 0,
        };
        let mut retain = exhaustive(rest, Some(operand));
        retain.reloads += read;
        retain.stores += usize::from(!hit) * dirty;
        let mut flush = exhaustive(rest, None);
        flush.reloads += read;
        flush.stores += usize::from(!hit) * dirty + usize::from(operand.writes);
        let mut bypass = exhaustive(rest, if hit { None } else { carried });
        bypass.reloads += read;
        bypass.stores += usize::from(operand.writes);
        [retain, flush, bypass]
            .into_iter()
            .min_by_key(|cost| cost.cost())
            .unwrap()
    }

    #[test]
    fn all_five_request_traces_on_two_slots_match_enumeration() {
        for pattern in 0..1024_u32 {
            let requests: [_; 5] = std::array::from_fn(|index| Request {
                slot: (pattern >> (index * 2)) & 1,
                writes: (pattern >> (index * 2)) & 2 != 0,
            });
            assert_eq!(
                minimum(&requests),
                Some(exhaustive(&requests, None)),
                "{requests:?}"
            );
        }
    }
}

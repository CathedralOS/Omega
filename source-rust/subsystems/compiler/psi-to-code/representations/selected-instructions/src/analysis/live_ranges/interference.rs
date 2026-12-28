// Run-compressed CSR storage for `(lower, higher)` virtual-register interference pairs.

use std::cmp::Ordering;
use std::fmt;

use super::VirtualInterference;
use crate::VirtualRegisterId;

#[derive(Clone, Default)]
pub struct VirtualInterferences {
    lower_ids: Vec<VirtualRegisterId>, // One entry per contiguous run of a `lower` register ID.
    run_ends: Vec<usize>, // Parallel to `lower_ids`; `run_ends[r]` is the exclusive end index into `higher_ids`.
    higher_ids: Vec<VirtualRegisterId>, // Flattened `higher` register IDs across all runs; `len() == run_ends.last().copied().unwrap_or(0)`.
}

impl VirtualInterferences {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.higher_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.higher_ids.is_empty()
    }

    pub fn clear(&mut self) {
        self.lower_ids.clear();
        self.run_ends.clear();
        self.higher_ids.clear();
    }

    #[inline]
    pub fn push(&mut self, pair: VirtualInterference) {
        self.higher_ids.push(pair.higher);
        let end = self.len();
        if self.lower_ids.last() == Some(&pair.lower) {
            *self.run_ends.last_mut().expect("lower run has an end") = end;
        } else {
            self.lower_ids.push(pair.lower);
            self.run_ends.push(end);
        }
    }

    #[inline]
    pub fn extend_lower_run_from_slice(
        &mut self,
        lower: VirtualRegisterId,
        highers: &[VirtualRegisterId],
    ) {
        if highers.is_empty() {
            return;
        }
        self.higher_ids.extend_from_slice(highers);
        let end = self.higher_ids.len();
        if self.lower_ids.last() == Some(&lower) {
            *self.run_ends.last_mut().expect("lower run has an end") = end;
        } else {
            self.lower_ids.push(lower);
            self.run_ends.push(end);
        }
    }

    /// Filter the graph in place. Each kept run ends at or before its
    /// original end, so no unread endpoint or register can be overwritten.
    pub fn retain(&mut self, mut keep: impl FnMut(VirtualInterference) -> bool) {
        let mut first = 0;
        let mut kept_pairs = 0;
        let mut kept_runs = 0;
        for run in 0..self.lower_ids.len() {
            let lower = self.lower_ids[run];
            let end = self.run_ends[run];
            let start = kept_pairs;
            for position in first..end {
                let higher = self.higher_ids[position];
                if keep(VirtualInterference { lower, higher }) {
                    if kept_pairs != position {
                        self.higher_ids[kept_pairs] = higher;
                    }
                    kept_pairs += 1;
                }
            }
            if kept_pairs != start {
                if kept_runs == 0 || self.lower_ids[kept_runs - 1] != lower {
                    self.lower_ids[kept_runs] = lower;
                    kept_runs += 1;
                }
                self.run_ends[kept_runs - 1] = kept_pairs;
            }
            first = end;
        }
        self.lower_ids.truncate(kept_runs);
        self.run_ends.truncate(kept_runs);
        self.higher_ids.truncate(kept_pairs);
    }

    pub fn get(&self, index: usize) -> Option<VirtualInterference> {
        let higher = *self.higher_ids.get(index)?;
        let run = self.run_ends.partition_point(|end| *end <= index);
        Some(VirtualInterference {
            lower: self.lower_ids[run],
            higher,
        })
    }

    /// Nonempty contiguous runs in stored order. A lower register can occur
    /// in multiple runs until the producer canonicalizes the graph.
    #[inline]
    pub fn runs(&self) -> impl ExactSizeIterator<Item = (VirtualRegisterId, &[VirtualRegisterId])> {
        let mut start = 0;
        self.lower_ids
            .iter()
            .copied()
            .zip(&self.run_ends)
            .map(move |(lower, &end)| {
                let higher = &self.higher_ids[start..end];
                start = end;
                (lower, higher)
            })
    }

    pub fn iter(&self) -> Interferences<'_> {
        Interferences {
            rows: self,
            index: 0,
            run: 0,
        }
    }

    pub fn binary_search(&self, pair: &VirtualInterference) -> Result<usize, usize> {
        let mut size = self.len();
        if size == 0 {
            return Err(0);
        }
        let mut base = 0;
        while size > 1 {
            let half = size / 2;
            let mid = base + half;
            let cmp = self
                .get(mid)
                .expect("search position is in range")
                .cmp(pair);
            base = if cmp == Ordering::Greater { base } else { mid };
            size -= half;
        }
        let cmp = self
            .get(base)
            .expect("search position is in range")
            .cmp(pair);
        if cmp == Ordering::Equal {
            Ok(base)
        } else {
            Err(base + usize::from(cmp == Ordering::Less))
        }
    }

    /// O(1)/O(log R) + O(log K) membership test when pairs are sorted and run-coalesced.
    pub fn contains_sorted(&self, pair: VirtualInterference) -> bool {
        // Dense interference graphs often have `lower_ids[k] == k`, so probe
        // directly before falling back to binary search.
        let probe = pair.lower.0 as usize;
        let run = if self.lower_ids.get(probe) == Some(&pair.lower) {
            probe
        } else {
            let Ok(run) = self.lower_ids.binary_search(&pair.lower) else {
                return false;
            };
            run
        };
        let start = if run == 0 { 0 } else { self.run_ends[run - 1] };
        let end = self.run_ends[run];
        self.higher_ids[start..end]
            .binary_search(&pair.higher)
            .is_ok()
    }

    pub fn sort_lower_tail(&mut self, start: usize) {
        assert!(start <= self.len());
        if start == self.len() {
            return;
        }
        let run = self.run_ends.partition_point(|end| *end <= start);
        assert_eq!(run + 1, self.lower_ids.len(), "tail must have one lower ID");
        if self.len() - start > 1 && !self.higher_ids[start..].is_sorted() {
            self.higher_ids[start..].sort_unstable();
        }
    }

    fn is_strictly_sorted(&self) -> bool {
        let mut prev_end = 0;
        for (run, &end) in self.run_ends.iter().enumerate() {
            if run > 0 && self.lower_ids[run - 1] >= self.lower_ids[run] {
                return false;
            }
            if prev_end >= end || end > self.higher_ids.len() {
                return false;
            }
            if self.higher_ids[prev_end..end]
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
            {
                return false;
            }
            prev_end = end;
        }
        prev_end == self.higher_ids.len()
    }

    pub fn sort_unstable_and_dedup(&mut self) {
        if self.len() <= 1 || self.is_strictly_sorted() {
            return;
        }
        // Fast path: when lower runs are already strictly increasing and valid,
        // sort and deduplicate each run's `higher_ids` in place with zero heap allocations.
        if self.lower_ids.windows(2).all(|pair| pair[0] < pair[1])
            && self.run_ends.iter().try_fold(0usize, |prev, &end| {
                (prev < end && end <= self.higher_ids.len()).then_some(end)
            }) == Some(self.higher_ids.len())
        {
            let mut write = 0usize;
            let mut prev_end = 0usize;
            for run in 0..self.lower_ids.len() {
                let end = self.run_ends[run];
                let run_len = end - prev_end;
                let strictly_sorted = run_len <= 1
                    || self.higher_ids[prev_end..end]
                        .windows(2)
                        .all(|pair| pair[0] < pair[1]);
                if strictly_sorted {
                    if write == prev_end {
                        write = end;
                    } else {
                        self.higher_ids.copy_within(prev_end..end, write);
                        write += run_len;
                    }
                    self.run_ends[run] = write;
                    prev_end = end;
                    continue;
                }
                if !self.higher_ids[prev_end..end].is_sorted() {
                    self.higher_ids[prev_end..end].sort_unstable();
                }
                let mut last: Option<VirtualRegisterId> = None;
                for entry_index in prev_end..end {
                    let higher = self.higher_ids[entry_index];
                    if last != Some(higher) {
                        self.higher_ids[write] = higher;
                        write += 1;
                        last = Some(higher);
                    }
                }
                self.run_ends[run] = write;
                prev_end = end;
            }
            self.higher_ids.truncate(write);
            return;
        }
        let mut pairs: Vec<_> = self.iter().collect();
        if !pairs.is_sorted() {
            pairs.sort_unstable();
        }
        pairs.dedup();
        self.clear();
        for pair in pairs {
            self.push(pair);
        }
    }
}

impl FromIterator<VirtualInterference> for VirtualInterferences {
    fn from_iter<T: IntoIterator<Item = VirtualInterference>>(rows: T) -> Self {
        let iter = rows.into_iter();
        let mut result = Self {
            lower_ids: Vec::new(),
            run_ends: Vec::new(),
            higher_ids: Vec::with_capacity(iter.size_hint().0),
        };
        for row in iter {
            result.push(row);
        }
        result
    }
}

impl From<Vec<VirtualInterference>> for VirtualInterferences {
    fn from(rows: Vec<VirtualInterference>) -> Self {
        rows.into_iter().collect()
    }
}

impl PartialEq for VirtualInterferences {
    fn eq(&self, other: &Self) -> bool {
        if self.higher_ids != other.higher_ids {
            return false;
        }
        if self.lower_ids == other.lower_ids && self.run_ends == other.run_ends {
            return true;
        }
        self.iter().eq(other.iter())
    }
}

impl Eq for VirtualInterferences {}

impl fmt::Debug for VirtualInterferences {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}

pub struct Interferences<'a> {
    rows: &'a VirtualInterferences,
    index: usize,
    run: usize,
}

impl Iterator for Interferences<'_> {
    type Item = VirtualInterference;

    fn next(&mut self) -> Option<Self::Item> {
        let higher = *self.rows.higher_ids.get(self.index)?;
        while self.index >= self.rows.run_ends[self.run] {
            self.run += 1;
        }
        let lower = self.rows.lower_ids[self.run];
        self.index += 1;
        Some(VirtualInterference { lower, higher })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.rows.len() - self.index;
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for Interferences<'_> {}
impl std::iter::FusedIterator for Interferences<'_> {}

impl<'a> IntoIterator for &'a VirtualInterferences {
    type Item = VirtualInterference;
    type IntoIter = Interferences<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests;

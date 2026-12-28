//! Deterministic parallel wave scheduler (`PackageJobQueue`) for package DAGs.
//!
//! Uses a single contiguous flat `dep_words: Vec<u64>` matrix (`package_count * dep_row_words`,
//! matching `package_job_queue.omg`):
//! - For `<= 64` packages (`dep_row_words == 1`): single-word `(dep_mask & !completed_mask) == 0`
//!   readiness tests with zero enum dispatch.
//! - For `> 64` packages: transparently repacks the flat `dep_words` matrix across 64-package
//!   word boundaries and uses flat intrusive `u32` reverse-dependent lists + remaining in-degree
//!   counters with zero per-package heap allocations, zero hard caps, and zero `HashMap`/`BTreeMap`.

// Support module for `planning`: flat-matrix topological wave scheduler kept in
// lockstep with `package_job_queue.omg`.

const INLINE_CAPACITY: usize = 64;

/// Dense 0-based package identifier within a [`PackageJobQueue`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PackageId(pub u32);

impl PackageId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Errors reported when constructing or scheduling a package dependency DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WaveScheduleError {
    InvalidPackageId(PackageId),
    SelfDependency(PackageId),
    DependencyCycle { remaining_packages: Vec<PackageId> },
}

/// Topological waves stored in dispatch order with one boundary per wave.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageWaves {
    packages: Vec<PackageId>,
    offsets: Vec<usize>,
}

impl PackageWaves {
    pub fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.packages.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[PackageId]> {
        self.offsets
            .windows(2)
            .map(|bounds| &self.packages[bounds[0]..bounds[1]])
    }
}

const EMPTY_DEPENDENT: u32 = u32::MAX; // Sentinel head/next index terminating intrusive reverse-dependent chains.

/// Deterministic topological wave scheduler for package compilation jobs.
///
/// - For `package_count <= 64`: tracks dependencies in flat `dep_words[pkg]`
///   (`dep_row_words == 1`) and completion/scheduling in single `u64` masks.
/// - For `package_count > 64`: stores dependencies in a single contiguous
///   `dep_words[pkg * dep_row_words + w]` matrix and uses flat intrusive `u32`
///   reverse-dependent lists + remaining in-degree counters so wave extraction
///   uses no per-package heap allocations. Each wave scans unscheduled bits.
#[derive(Debug, Clone)]
pub struct PackageJobQueue {
    // Graph topology (persisted across `reset_progress`).
    package_count: usize,
    dep_row_words: usize,     // Always `max(1, ceil(package_count / 64))`.
    dep_words: Vec<u64>,      // Row-major bitset: `dep_words[pkg * dep_row_words + (dep >> 6)]`.
    dependent_head: Vec<u32>, // Spilled only (> 64 pkgs): head index into `dependent_nodes` per dependency.
    dependent_nodes: Vec<(u32, u32)>, // Spilled only: `(dependent_pkg_id, next_node_index)` singly linked pool.
    initial_indegree: Vec<u32>, // Immutable edge count per package; copied into `remaining_indegree` on reset.

    // Per-run progress state (cleared by `reset_progress`).
    remaining_indegree: Vec<u32>, // Decremented on `mark_completed`; drives readiness on the spilled path.
    completed_inline: u64,        // Active when `package_count <= 64`.
    scheduled_inline: u64, // Active when `package_count <= 64`; superset of `completed_inline`.
    completed_spilled: Vec<u64>, // Active when `package_count > 64`.
    scheduled_spilled: Vec<u64>, // Active when `package_count > 64`; superset of `completed_spilled`.
    completed_count: usize,
    scheduled_count: usize, // Invariant: `completed_count <= scheduled_count <= package_count`.
}

impl Default for PackageJobQueue {
    fn default() -> Self {
        Self::new(0)
    }
}

impl PackageJobQueue {
    /// Creates a new queue pre-sized for `package_count` packages (`PackageId(0)`
    /// through `PackageId(package_count - 1)`).
    pub fn new(package_count: usize) -> Self {
        let dep_row_words = bitset_word_count(package_count);
        let is_spilled = package_count > INLINE_CAPACITY;
        let counter_count = if is_spilled { package_count } else { 0 };
        Self {
            package_count,
            dep_row_words,
            dep_words: vec![0u64; package_count * dep_row_words],
            dependent_head: if is_spilled {
                vec![EMPTY_DEPENDENT; package_count]
            } else {
                Vec::new()
            },
            dependent_nodes: Vec::new(),
            initial_indegree: vec![0; counter_count],
            remaining_indegree: vec![0; counter_count],
            completed_inline: 0,
            scheduled_inline: 0,
            completed_spilled: if is_spilled {
                vec![0; dep_row_words]
            } else {
                Vec::new()
            },
            scheduled_spilled: if is_spilled {
                vec![0; dep_row_words]
            } else {
                Vec::new()
            },
            completed_count: 0,
            scheduled_count: 0,
        }
    }

    #[inline]
    fn push_dependent(&mut self, dependency_index: usize, dependent_raw: u32) {
        let node_index = u32::try_from(self.dependent_nodes.len())
            .expect("wave scheduler dependent edge count fits in u32");
        assert!(
            node_index != EMPTY_DEPENDENT,
            "wave scheduler dependent edge sentinel overflow"
        );
        let prev = self.dependent_head[dependency_index];
        self.dependent_nodes.push((dependent_raw, prev));
        self.dependent_head[dependency_index] = node_index;
    }

    #[inline]
    pub fn package_count(&self) -> usize {
        self.package_count
    }

    #[inline]
    pub fn is_inline_fast_path(&self) -> bool {
        self.package_count <= INLINE_CAPACITY
    }

    #[inline]
    pub fn completed_count(&self) -> usize {
        self.completed_count
    }

    #[inline]
    pub fn is_finished(&self) -> bool {
        self.completed_count == self.package_count
    }

    /// Appends a new package to the DAG, transparently repacking the flat
    /// `dep_words` matrix across 64-package word boundaries and migrating from
    /// the inline fast path when crossing 64 packages.
    pub fn add_package(&mut self) -> PackageId {
        let new_id = PackageId(u32::try_from(self.package_count).expect("package id overflow"));
        let was_inline = self.is_inline_fast_path();
        let old_count = self.package_count;
        self.package_count += 1;
        let new_row_words = bitset_word_count(self.package_count);

        if new_row_words > self.dep_row_words {
            let old_row_words = self.dep_row_words;
            let mut repacked = vec![0u64; self.package_count * new_row_words];
            for package in 0..old_count {
                let source_offset = package * old_row_words;
                let destination_offset = package * new_row_words;
                repacked[destination_offset..destination_offset + old_row_words]
                    .copy_from_slice(&self.dep_words[source_offset..source_offset + old_row_words]);
            }
            self.dep_words = repacked;
            self.dep_row_words = new_row_words;
        } else {
            self.dep_words
                .resize(self.package_count * self.dep_row_words, 0);
        }

        if was_inline && !self.is_inline_fast_path() {
            self.migrate_to_spilled(new_row_words);
        } else if !self.is_inline_fast_path() {
            self.initial_indegree.push(0);
            self.remaining_indegree.push(0);
            self.dependent_head.push(EMPTY_DEPENDENT);
            if self.completed_spilled.len() < new_row_words {
                self.completed_spilled.resize(new_row_words, 0);
                self.scheduled_spilled.resize(new_row_words, 0);
            }
        }
        new_id
    }

    /// Records that `dependent` requires `dependency` to complete first.
    /// Duplicate edges are idempotently ignored.
    pub fn add_dependency(
        &mut self,
        dependent: PackageId,
        dependency: PackageId,
    ) -> Result<(), WaveScheduleError> {
        let dependent_index = dependent.index();
        let dependency_index = dependency.index();
        if dependent_index >= self.package_count {
            return Err(WaveScheduleError::InvalidPackageId(dependent));
        }
        if dependency_index >= self.package_count {
            return Err(WaveScheduleError::InvalidPackageId(dependency));
        }
        if dependent == dependency {
            return Err(WaveScheduleError::SelfDependency(dependent));
        }

        let cell = dependent_index * self.dep_row_words + (dependency_index >> 6);
        let bit = 1u64 << (dependency_index & 63);
        if (self.dep_words[cell] & bit) == 0 {
            self.dep_words[cell] |= bit;
            if !self.is_inline_fast_path() {
                self.initial_indegree[dependent_index] += 1;
                if !self.is_completed(dependency) {
                    self.remaining_indegree[dependent_index] += 1;
                }
                self.push_dependent(dependency_index, dependent.0);
            }
        }
        Ok(())
    }

    /// Returns whether `dependent` directly depends on `dependency`.
    #[inline]
    pub fn has_dependency(&self, dependent: PackageId, dependency: PackageId) -> bool {
        let dependent_index = dependent.index();
        let dependency_index = dependency.index();
        if dependent_index >= self.package_count || dependency_index >= self.package_count {
            return false;
        }
        let cell = dependent_index * self.dep_row_words + (dependency_index >> 6);
        (self.dep_words[cell] & (1u64 << (dependency_index & 63))) != 0
    }

    /// Returns whether `package` has been marked completed.
    #[inline]
    pub fn is_completed(&self, package: PackageId) -> bool {
        let index = package.index();
        if index >= self.package_count {
            return false;
        }
        if self.is_inline_fast_path() {
            (self.completed_inline & (1u64 << index)) != 0
        } else {
            let word = index >> 6;
            let mask = 1u64 << (index & 63);
            (self.completed_spilled[word] & mask) != 0
        }
    }

    /// Returns whether `package` has been dispatched into a wave.
    #[inline]
    pub fn is_scheduled(&self, package: PackageId) -> bool {
        let index = package.index();
        if index >= self.package_count {
            return false;
        }
        if self.is_inline_fast_path() {
            (self.scheduled_inline & (1u64 << index)) != 0
        } else {
            let word = index >> 6;
            let mask = 1u64 << (index & 63);
            (self.scheduled_spilled[word] & mask) != 0
        }
    }

    /// Populates `wave_out` with all unscheduled packages whose dependencies are
    /// completely satisfied, in strict ascending [`PackageId`] order.
    ///
    /// Returns:
    /// - `Ok(true)` if one or more packages were scheduled into `wave_out`.
    /// - `Ok(false)` if all packages are already completed (or all remaining
    ///   packages are currently in flight awaiting [`Self::mark_completed`]).
    /// - `Err(WaveScheduleError::DependencyCycle { .. })` if no packages are in
    ///   flight, unscheduled packages remain, and none are ready.
    pub fn next_ready_wave(
        &mut self,
        wave_out: &mut Vec<PackageId>,
    ) -> Result<bool, WaveScheduleError> {
        wave_out.clear();
        self.append_ready_wave(wave_out)
    }

    fn append_ready_wave(
        &mut self,
        wave_out: &mut Vec<PackageId>,
    ) -> Result<bool, WaveScheduleError> {
        let start = wave_out.len();
        if self.completed_count == self.package_count {
            return Ok(false);
        }

        if self.is_inline_fast_path() {
            let uncompleted_mask = !self.completed_inline;
            let valid_mask = if self.package_count == 64 {
                u64::MAX
            } else {
                (1u64 << self.package_count) - 1
            };
            let mut unscheduled = valid_mask & !self.scheduled_inline;
            while unscheduled != 0 {
                let index = unscheduled.trailing_zeros() as usize;
                let bit = 1u64 << index;
                unscheduled &= unscheduled - 1;
                if (self.dep_words[index] & uncompleted_mask) == 0 {
                    self.scheduled_inline |= bit;
                    self.scheduled_count += 1;
                    wave_out.push(PackageId(index as u32));
                }
            }
        } else {
            for word in 0..self.scheduled_spilled.len() {
                let base = word << 6;
                if base >= self.package_count {
                    break;
                }
                let remaining = self.package_count - base;
                let valid_mask = if remaining >= 64 {
                    u64::MAX
                } else {
                    (1u64 << remaining) - 1
                };
                let mut unscheduled = valid_mask & !self.scheduled_spilled[word];
                while unscheduled != 0 {
                    let bit_index = unscheduled.trailing_zeros() as usize;
                    let bit = 1u64 << bit_index;
                    unscheduled &= unscheduled - 1;
                    let index = base + bit_index;
                    if self.remaining_indegree[index] == 0 {
                        self.scheduled_spilled[word] |= bit;
                        self.scheduled_count += 1;
                        wave_out.push(PackageId(index as u32));
                    }
                }
            }
        }

        if wave_out.len() > start {
            return Ok(true);
        }

        let in_flight = self.scheduled_count - self.completed_count;
        if in_flight == 0 && self.completed_count < self.package_count {
            let remaining_packages = (0..self.package_count)
                .filter_map(|index| {
                    let id = PackageId(index as u32);
                    (!self.is_completed(id)).then_some(id)
                })
                .collect();
            return Err(WaveScheduleError::DependencyCycle { remaining_packages });
        }

        Ok(false)
    }

    /// Marks `package` completed, unlocking any dependents whose final
    /// dependency was `package`.
    pub fn mark_completed(&mut self, package: PackageId) -> Result<(), WaveScheduleError> {
        let index = package.index();
        if index >= self.package_count {
            return Err(WaveScheduleError::InvalidPackageId(package));
        }
        if self.is_completed(package) {
            return Ok(());
        }
        if !self.is_scheduled(package) {
            self.scheduled_count += 1;
        }
        if self.is_inline_fast_path() {
            let bit = 1u64 << index;
            self.completed_inline |= bit;
            self.scheduled_inline |= bit;
        } else {
            let word = index >> 6;
            let bit = 1u64 << (index & 63);
            self.completed_spilled[word] |= bit;
            self.scheduled_spilled[word] |= bit;
            let mut node = self.dependent_head[index];
            while node != EMPTY_DEPENDENT {
                let (dependent_raw, next) = self.dependent_nodes[node as usize];
                let dep_slot = dependent_raw as usize;
                self.remaining_indegree[dep_slot] =
                    self.remaining_indegree[dep_slot].saturating_sub(1);
                node = next;
            }
        }
        self.completed_count += 1;
        Ok(())
    }

    /// Extracts all parallel execution waves in deterministic topological order,
    /// failing closed with [`WaveScheduleError::DependencyCycle`] if any cycle exists.
    pub fn extract_all_waves(&mut self) -> Result<PackageWaves, WaveScheduleError> {
        let mut waves = PackageWaves {
            packages: Vec::with_capacity(self.package_count - self.scheduled_count),
            offsets: vec![0],
        };
        let mut start = 0;
        while self.append_ready_wave(&mut waves.packages)? {
            for &package in &waves.packages[start..] {
                self.mark_completed(package)?;
            }
            start = waves.packages.len();
            waves.offsets.push(start);
        }
        Ok(waves)
    }

    /// Resets completion and scheduling state in place without freeing any
    /// allocated dependency or adjacency buffers.
    pub fn reset_progress(&mut self) {
        self.completed_inline = 0;
        self.scheduled_inline = 0;
        self.completed_spilled.fill(0);
        self.scheduled_spilled.fill(0);
        self.completed_count = 0;
        self.scheduled_count = 0;
        self.remaining_indegree
            .copy_from_slice(&self.initial_indegree);
    }

    fn migrate_to_spilled(&mut self, word_count: usize) {
        self.completed_spilled = vec![0u64; word_count];
        self.scheduled_spilled = vec![0u64; word_count];
        self.completed_spilled[0] = self.completed_inline;
        self.scheduled_spilled[0] = self.scheduled_inline;

        self.dependent_head = vec![EMPTY_DEPENDENT; self.package_count];
        // All preexisting dependencies fit in word zero. Reconstruct both
        // counts so reset can replay the graph even after a mid-wave spill.
        self.initial_indegree.reserve(self.package_count);
        self.remaining_indegree.reserve(self.package_count);
        for dependent_index in 0..self.package_count {
            let mut mask = self.dep_words[dependent_index * self.dep_row_words];
            self.initial_indegree.push(mask.count_ones());
            self.remaining_indegree
                .push((mask & !self.completed_inline).count_ones());
            while mask != 0 {
                let dep_index = mask.trailing_zeros() as usize;
                self.push_dependent(dep_index, dependent_index as u32);
                mask &= mask - 1;
            }
        }
    }
}

#[inline]
const fn bitset_word_count(package_count: usize) -> usize {
    if package_count == 0 {
        1
    } else {
        package_count.div_ceil(64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn inline_fast_path_schedules_diamond_waves_deterministically() {
        let mut queue = PackageJobQueue::new(4);
        assert!(queue.is_inline_fast_path());
        // 0 -> {1, 2} -> 3
        queue.add_dependency(PackageId(1), PackageId(0)).unwrap();
        queue.add_dependency(PackageId(2), PackageId(0)).unwrap();
        queue.add_dependency(PackageId(3), PackageId(1)).unwrap();
        queue.add_dependency(PackageId(3), PackageId(2)).unwrap();
        // Duplicate edge must be idempotent.
        queue.add_dependency(PackageId(3), PackageId(2)).unwrap();

        let waves = queue.extract_all_waves().expect("acyclic diamond");
        assert_eq!(
            waves.iter().collect::<Vec<_>>(),
            vec![
                vec![PackageId(0)],
                vec![PackageId(1), PackageId(2)],
                vec![PackageId(3)],
            ]
        );
        assert!(queue.is_finished());

        // Resetting progress reproduces the exact same waves without reallocation.
        queue.reset_progress();
        assert!(!queue.is_finished());
        let waves_again = queue.extract_all_waves().expect("re-scheduled diamond");
        assert_eq!(waves, waves_again);
    }

    #[test]
    fn transparently_spills_past_sixty_four_packages_without_hard_cap() {
        let mut queue = PackageJobQueue::new(0);
        for _ in 0..64 {
            let _ = queue.add_package();
        }
        assert!(queue.is_inline_fast_path());
        // Chain 0 -> 1 -> ... -> 63
        for index in 1..64u32 {
            queue
                .add_dependency(PackageId(index), PackageId(index - 1))
                .unwrap();
        }
        // Adding package 64 crosses the 64-package boundary and spills cleanly.
        let pkg64 = queue.add_package();
        assert_eq!(pkg64, PackageId(64));
        assert!(!queue.is_inline_fast_path());
        queue.add_dependency(pkg64, PackageId(63)).unwrap();
        assert!(queue.has_dependency(PackageId(63), PackageId(62)));
        assert!(queue.has_dependency(pkg64, PackageId(63)));

        let waves = queue.extract_all_waves().expect("65-package chain");
        assert_eq!(waves.len(), 65);
        for (step, wave) in waves.iter().enumerate() {
            assert_eq!(wave, &[PackageId(step as u32)]);
        }
    }

    #[test]
    fn direct_completion_does_not_hide_other_in_flight_work() {
        for count in [4, 65] {
            let mut queue = PackageJobQueue::new(count);
            queue.add_dependency(PackageId(1), PackageId(0)).unwrap();
            let mut wave = Vec::new();
            assert!(queue.next_ready_wave(&mut wave).unwrap());
            queue.mark_completed(PackageId(1)).unwrap();
            for &package in &wave[1..] {
                queue.mark_completed(package).unwrap();
            }
            assert!(queue.extract_all_waves().unwrap().is_empty());
            queue.mark_completed(PackageId(0)).unwrap();
            assert!(queue.is_finished());
        }
    }

    #[test]
    fn spill_preserves_completed_and_in_flight_dependencies() {
        let mut queue = PackageJobQueue::new(64);
        for dependency in [0, 63, 63] {
            queue
                .add_dependency(PackageId(1), PackageId(dependency))
                .unwrap();
        }
        let mut wave = Vec::new();
        assert!(queue.next_ready_wave(&mut wave).unwrap());
        for &package in &wave {
            if package != PackageId(0) {
                queue.mark_completed(package).unwrap();
            }
        }
        let last = queue.add_package();
        queue.add_dependency(last, PackageId(1)).unwrap();
        assert!(!queue.next_ready_wave(&mut wave).unwrap());
        queue.mark_completed(PackageId(0)).unwrap();
        assert_eq!(
            queue
                .extract_all_waves()
                .unwrap()
                .iter()
                .collect::<Vec<_>>(),
            [vec![PackageId(1)], vec![last]]
        );
        queue.reset_progress();
        let waves = queue.extract_all_waves().unwrap();
        let mut rows = waves.iter();
        assert_eq!(rows.next().unwrap().len(), 63);
        assert_eq!(rows.collect::<Vec<_>>(), [vec![PackageId(1)], vec![last]]);
    }

    #[test]
    fn detects_self_inline_and_spilled_cycles_fail_closed() {
        let mut self_loop = PackageJobQueue::new(2);
        assert_eq!(
            self_loop.add_dependency(PackageId(0), PackageId(0)),
            Err(WaveScheduleError::SelfDependency(PackageId(0)))
        );

        let mut inline_cycle = PackageJobQueue::new(3);
        inline_cycle
            .add_dependency(PackageId(1), PackageId(0))
            .unwrap();
        inline_cycle
            .add_dependency(PackageId(2), PackageId(1))
            .unwrap();
        inline_cycle
            .add_dependency(PackageId(1), PackageId(2))
            .unwrap();
        let error = inline_cycle.extract_all_waves().unwrap_err();
        assert_eq!(
            error,
            WaveScheduleError::DependencyCycle {
                remaining_packages: vec![PackageId(1), PackageId(2)],
            }
        );

        let mut spilled_cycle = PackageJobQueue::new(80);
        spilled_cycle
            .add_dependency(PackageId(70), PackageId(71))
            .unwrap();
        spilled_cycle
            .add_dependency(PackageId(71), PackageId(70))
            .unwrap();
        let error = spilled_cycle.extract_all_waves().unwrap_err();
        assert_eq!(
            error,
            WaveScheduleError::DependencyCycle {
                remaining_packages: vec![PackageId(70), PackageId(71)],
            }
        );
    }

    #[test]
    fn benchmark_wave_scheduler_inline_32_and_spilled_512() {
        // 32-package inline DAG (4 layers x 8 packages, each depending on 2 from prior layer)
        let mut small = PackageJobQueue::new(32);
        for layer in 1..4u32 {
            for slot in 0..8u32 {
                let pkg = PackageId(layer * 8 + slot);
                let dep_a = PackageId((layer - 1) * 8 + slot);
                let dep_b = PackageId((layer - 1) * 8 + ((slot + 1) % 8));
                small.add_dependency(pkg, dep_a).unwrap();
                small.add_dependency(pkg, dep_b).unwrap();
            }
        }
        let mut scratch = Vec::with_capacity(32);
        let small_iters = 1_000u32;
        let small_started = Instant::now();
        let mut small_waves_total = 0usize;
        for _ in 0..small_iters {
            small.reset_progress();
            while small.next_ready_wave(&mut scratch).unwrap() {
                for &pkg in &scratch {
                    small.mark_completed(pkg).unwrap();
                }
                small_waves_total += 1;
            }
        }
        let small_elapsed = small_started.elapsed();
        assert_eq!(small_waves_total, (small_iters as usize) * 4);

        // 512-package spilled DAG (8 layers x 64 packages, each depending on 3 from prior layer)
        let mut large = PackageJobQueue::new(512);
        for layer in 1..8u32 {
            for slot in 0..64u32 {
                let pkg = PackageId(layer * 64 + slot);
                for delta in 0..3u32 {
                    let dep = PackageId((layer - 1) * 64 + ((slot + delta) % 64));
                    large.add_dependency(pkg, dep).unwrap();
                }
            }
        }
        assert!(!large.is_inline_fast_path());
        let mut large_scratch = Vec::with_capacity(64);
        let large_iters = 100u32;
        let large_started = Instant::now();
        let mut large_waves_total = 0usize;
        for _ in 0..large_iters {
            large.reset_progress();
            while large.next_ready_wave(&mut large_scratch).unwrap() {
                for &pkg in &large_scratch {
                    large.mark_completed(pkg).unwrap();
                }
                large_waves_total += 1;
            }
        }
        let large_elapsed = large_started.elapsed();
        assert_eq!(large_waves_total, (large_iters as usize) * 8);

        eprintln!(
            "WAVE_SCHEDULER_BENCH: inline_32_pkg_avg={:.2}us ({small_iters} runs = {}us) | spilled_512_pkg_avg={:.2}us ({large_iters} runs = {}us)",
            small_elapsed.as_micros() as f64 / f64::from(small_iters),
            small_elapsed.as_micros(),
            large_elapsed.as_micros() as f64 / f64::from(large_iters),
            large_elapsed.as_micros(),
        );
    }

    #[test]
    fn dynamic_add_package_repacks_flat_dep_words_across_128_boundary() {
        let mut queue = PackageJobQueue::new(0);
        for index in 0..140u32 {
            assert_eq!(queue.add_package(), PackageId(index));
            if index > 0 {
                queue
                    .add_dependency(PackageId(index), PackageId(index - 1))
                    .unwrap();
            }
            if index >= 65 {
                // Cross-word edge from word 1/2 back to word 0.
                queue
                    .add_dependency(PackageId(index), PackageId(index - 65))
                    .unwrap();
            }
        }
        assert!(!queue.is_inline_fast_path());
        assert_eq!(queue.dep_row_words, 3);
        assert_eq!(queue.dep_words.len(), 140 * 3);
        assert!(queue.has_dependency(PackageId(139), PackageId(138)));
        assert!(queue.has_dependency(PackageId(139), PackageId(74)));
        assert!(queue.has_dependency(PackageId(65), PackageId(0)));
        assert!(!queue.has_dependency(PackageId(0), PackageId(139)));

        let waves = queue.extract_all_waves().expect("140-package chain");
        assert_eq!(waves.len(), 140);
        for (step, wave) in waves.iter().enumerate() {
            assert_eq!(wave, &[PackageId(step as u32)]);
        }

        queue.reset_progress();
        let waves_again = queue
            .extract_all_waves()
            .expect("re-scheduled 140-package chain");
        assert_eq!(waves, waves_again);
    }
}

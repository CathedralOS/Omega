// Open-addressed table retaining independent `RetainedSourceParse` units across package openings within one build invocation.

use super::{RetainedSourceParse, SourceInput};
use arena::{Arena, BuildIndexHasher, InlineProbeTable};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_files::{LoadedSource, LoadedSources, SourceOrigin};
use source_text::SourceId;
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::path::Path;
use std::sync::Arc;

const INITIAL_UNIT_BUCKETS: usize = 32;

struct RetainedUnitEntry {
    key: RetainedUnitKey,
    path: Arc<Path>,
    unit: Arc<RetainedSourceParse>,
}

// Source ID and dependency scope are assigned when the parse is adopted.
// Origin controls which compiler-known syntax the parser accepts.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RetainedUnitKey {
    hash: u64,
    byte_length: usize,
    origin: Option<SourceOrigin>,
}

#[inline]
fn hash_unit_key(path: &std::path::Path, byte_length: usize, origin: Option<SourceOrigin>) -> u64 {
    // Fibonacci multiply + xorshift spreads entropy into the low bits used by
    // power-of-two bucket masking.
    let raw = BuildIndexHasher.hash_one((path, byte_length, origin));
    let mixed = raw.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    mixed ^ (mixed >> 32)
}

#[inline]
fn same_source(left: &source_files::SlabStr, right: &source_files::SlabStr) -> bool {
    source_files::SlabStr::ptr_eq(left, right) || left == right
}

#[inline]
fn paths_equal(left: &std::path::Path, right: &std::path::Path) -> bool {
    left.as_os_str() == right.as_os_str() || left == right
}

// One immutable path index per worker batch. Releasing a batch removes one
// handle, even when the parser has failed part way through its input.
type ParseClaims = InlineProbeTable<(RetainedUnitKey, Arc<Path>)>;

#[derive(Default)]
struct InFlightParses {
    active: std::sync::Mutex<Vec<Arc<ParseClaims>>>,
    ready: std::sync::Condvar,
}

impl InFlightParses {
    fn contains(active: &[Arc<ParseClaims>], key: RetainedUnitKey, path: &Path) -> bool {
        active.iter().any(|batch| {
            batch.contains(key.hash, |(candidate, claimed)| {
                *candidate == key && paths_equal(claimed, path)
            })
        })
    }

    fn release(&self, claimed: &Arc<ParseClaims>) {
        let mut guard = self
            .active
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        let position = guard
            .iter()
            .position(|batch| Arc::ptr_eq(batch, claimed))
            .expect("each parse batch releases its own claim once");
        guard.swap_remove(position);
        drop(guard);
        self.ready.notify_all();
    }
}

struct InFlightClaimGuard<'a> {
    in_flight: &'a InFlightParses,
    batch: Arc<ParseClaims>,
    claimed: Vec<usize>, // Input slots in the batch index's insertion order.
}

impl Drop for InFlightClaimGuard<'_> {
    fn drop(&mut self) {
        self.in_flight.release(&self.batch);
    }
}

#[derive(Default)]
pub(super) struct ParsedUnitTable {
    entries: Vec<RetainedUnitEntry>,
    // One-based handles let a zeroed bucket directory represent an empty table.
    buckets: Arc<[Option<NonZeroU32>]>, // Power-of-two open-addressed directory kept at <= 50% load.
    in_flight: Arc<InFlightParses>, // Coordinates concurrent misses without holding the table lock.
}

fn entry_handle(index: usize) -> NonZeroU32 {
    u32::try_from(index + 1)
        .ok()
        .and_then(NonZeroU32::new)
        .expect("one retained entry per independent source page")
}

impl ParsedUnitTable {
    pub(super) fn clear(&mut self) {
        let entries = std::mem::take(&mut self.entries);
        self.buckets = Arc::from([]);
        drop(entries);
    }

    pub(super) fn cached_parse(&self, file: &LoadedSource) -> Option<Arc<RetainedSourceParse>> {
        if self.entries.is_empty() {
            return None;
        }
        self.lookup(file).ok()
    }

    // Both lookup and insertion stop at the exact `(key, path, source)` match
    // or the first empty bucket, so distinct contents with the same path and
    // length coexist in the probe chain without hashing every file's bytes.
    fn find_slot(&self, file: &LoadedSource, key: &RetainedUnitKey) -> usize {
        let mask = self.buckets.len() - 1;
        let mut bucket = (key.hash as usize) & mask;
        while let Some(handle) = self.buckets[bucket] {
            let entry = &self.entries[handle.get() as usize - 1];
            if entry.key == *key
                && paths_equal(&entry.path, &file.path)
                && same_source(entry.unit.source(), &file.source)
            {
                break;
            }
            bucket = (bucket + 1) & mask;
        }
        bucket
    }

    fn lookup(&self, file: &LoadedSource) -> Result<Arc<RetainedSourceParse>, RetainedUnitKey> {
        let byte_length = file.source.len();
        let key = RetainedUnitKey {
            hash: hash_unit_key(&file.path, byte_length, file.origin),
            byte_length,
            origin: file.origin,
        };
        self.lookup_key(file, key)
    }

    fn lookup_key(
        &self,
        file: &LoadedSource,
        key: RetainedUnitKey,
    ) -> Result<Arc<RetainedSourceParse>, RetainedUnitKey> {
        if !self.entries.is_empty()
            && let Some(handle) = self.buckets[self.find_slot(file, &key)]
        {
            return Ok(Arc::clone(&self.entries[handle.get() as usize - 1].unit));
        }
        Err(key)
    }

    // Retain every admitted parse until the compilation owner clears the table.
    fn prepare_batch(&mut self, misses: usize) {
        self.entries.reserve(misses);
        let required = (self.entries.len() + misses) * 2;
        if required <= self.buckets.len() {
            return;
        }
        let capacity = required.next_power_of_two().max(INITIAL_UNIT_BUCKETS);
        self.buckets = std::iter::repeat_n(None, capacity).collect();
        let buckets = Arc::get_mut(&mut self.buckets).expect("fresh bucket directory");
        let mask = capacity - 1;
        for (index, entry) in self.entries.iter().enumerate() {
            let mut bucket = (entry.key.hash as usize) & mask;
            while buckets[bucket].is_some() {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = Some(entry_handle(index));
        }
    }

    fn insert_retained(
        &mut self,
        file: &LoadedSource,
        key: RetainedUnitKey,
        unit: Arc<RetainedSourceParse>,
        path: Arc<Path>,
    ) -> Arc<RetainedSourceParse> {
        let bucket = self.find_slot(file, &key);
        if let Some(handle) = self.buckets[bucket] {
            Arc::clone(&self.entries[handle.get() as usize - 1].unit)
        } else {
            let handle = entry_handle(self.entries.len());
            self.entries.push(RetainedUnitEntry {
                path,
                key,
                unit: Arc::clone(&unit),
            });
            Arc::get_mut(&mut self.buckets).expect("unique ParsedUnitTable buckets")[bucket] =
                Some(handle);
            unit
        }
    }

    #[cfg(test)]
    pub(super) fn parse(
        &mut self,
        files: &[&LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<Arc<RetainedSourceParse>>, Vec<Diagnostic>> {
        let lookups: Vec<_> = files.iter().map(|file| self.lookup(file)).collect();
        let misses = lookups.iter().filter(|lookup| lookup.is_err()).count();
        if misses == 0 {
            return Ok(lookups.into_iter().filter_map(Result::ok).collect());
        }

        // Private IDs stay inside the parse and are remapped on adoption.
        let mut sources = Arena::with_capacity(misses);
        let batch = sources.insert_many(
            lookups
                .iter()
                .enumerate()
                .filter(|(_, lookup)| lookup.is_err())
                .map(|(index, _)| LoadedSource {
                    source_id: SourceId(usize::MAX - index),
                    ..(*files[index]).clone()
                }),
        );
        let mut fresh = SourceInput(LoadedSources { sources, batch })
            .into_parsed_units(timings)?
            .into_iter();
        self.prepare_batch(misses);
        Ok(lookups
            .into_iter()
            .enumerate()
            .map(|(file_index, lookup)| match lookup {
                Ok(unit) => unit,
                Err(key) => {
                    let unit = Arc::new(fresh.next().expect("one parse per missing source"));
                    self.insert_retained(
                        files[file_index],
                        key,
                        unit,
                        Arc::from(files[file_index].path.as_ref()),
                    )
                }
            })
            .collect())
    }

    /// Look up retained parses under a shared read lock and insert misses under
    /// a brief write lock while deduplicating concurrent in-flight parses of the
    /// same file across parallel handoff workers.
    pub(super) fn parse_shared(
        table: &std::sync::RwLock<Self>,
        files: &[&LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<Arc<RetainedSourceParse>>, Vec<Diagnostic>> {
        // Keep the dense result slots separate from the shrinking worklist.
        // A peer publication only requires rechecking outstanding misses.
        let mut results = Vec::with_capacity(files.len());
        let mut pending = Vec::new();
        let in_flight = {
            let guard = table.read().unwrap_or_else(|error| error.into_inner());
            for (index, file) in files.iter().enumerate() {
                match guard.lookup(file) {
                    Ok(unit) => results.push(Some(unit)),
                    Err(key) => {
                        pending.push((index, key));
                        results.push(None);
                    }
                }
            }
            Arc::clone(&guard.in_flight)
        };

        while !pending.is_empty() {
            let mut claimed_indices = Vec::with_capacity(pending.len());
            let mut batch = ParseClaims::with_capacity(pending.len());
            let claimed_keys = {
                let mut active = in_flight
                    .active
                    .lock()
                    .unwrap_or_else(|error| error.into_inner());
                pending.retain(|&(index, key)| {
                    let path = &files[index].path;
                    if InFlightParses::contains(&active, key, path)
                        || !batch
                            .insert_or_get_index(
                                key.hash,
                                |(candidate, claimed)| {
                                    *candidate == key && paths_equal(claimed, path)
                                },
                                || (key, Arc::from(path.as_ref())),
                            )
                            .1
                    {
                        true
                    } else {
                        claimed_indices.push(index);
                        false
                    }
                });
                let claimed = Arc::new(batch);
                if !claimed.is_empty() {
                    active.push(Arc::clone(&claimed));
                }
                claimed
            };

            // Phase 1: Parse and publish every file this worker claimed BEFORE
            // waiting on any peer-claimed file, guaranteeing a cycle-free wait graph.
            if !claimed_indices.is_empty() {
                let claim_guard = InFlightClaimGuard {
                    in_flight: &in_flight,
                    batch: claimed_keys,
                    claimed: claimed_indices,
                };
                // Re-check once under read lock in case a peer published between our initial lookup and claim.
                let mut to_parse = Vec::with_capacity(claim_guard.claimed.len());
                {
                    let guard = table.read().unwrap_or_else(|error| error.into_inner());
                    for (index, (key, path)) in claim_guard
                        .claimed
                        .iter()
                        .copied()
                        .zip(claim_guard.batch.iter())
                    {
                        match guard.lookup_key(files[index], *key) {
                            Ok(unit) => results[index] = Some(unit),
                            Err(key) => to_parse.push((index, key, path)),
                        }
                    }
                }
                if !to_parse.is_empty() {
                    let mut sources = Arena::with_capacity(to_parse.len());
                    let batch = sources.insert_many(to_parse.iter().enumerate().map(
                        |(offset, &(file_index, _, _))| LoadedSource {
                            source_id: SourceId(usize::MAX - offset),
                            ..(*files[file_index]).clone()
                        },
                    ));
                    let fresh =
                        SourceInput(LoadedSources { sources, batch }).into_parsed_units(timings)?;
                    let mut guard = table.write().unwrap_or_else(|error| error.into_inner());
                    guard.prepare_batch(to_parse.len());
                    for ((file_index, key, path), parsed) in to_parse.into_iter().zip(fresh) {
                        let unit = guard.insert_retained(
                            files[file_index],
                            key,
                            Arc::new(parsed),
                            Arc::clone(path),
                        );
                        results[file_index] = Some(unit);
                    }
                }
                drop(claim_guard);
            }

            if pending.is_empty() {
                break;
            }

            // Phase 2: Wait (holding zero claims) for at least one peer-claimed file to finish.
            {
                let mut active = in_flight
                    .active
                    .lock()
                    .unwrap_or_else(|error| error.into_inner());
                while pending
                    .iter()
                    .all(|&(index, key)| InFlightParses::contains(&active, key, &files[index].path))
                {
                    active = in_flight
                        .ready
                        .wait(active)
                        .unwrap_or_else(|error| error.into_inner());
                }
            }
            let guard = table.read().unwrap_or_else(|error| error.into_inner());
            pending.retain(|&(index, key)| {
                if let Ok(unit) = guard.lookup_key(files[index], key) {
                    results[index] = Some(unit);
                    false
                } else {
                    true
                }
            });
        }

        Ok(results
            .into_iter()
            .map(|slot| slot.expect("every requested source resolved to a retained parse"))
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn file(index: usize) -> LoadedSource {
        LoadedSource {
            source_id: SourceId(index),
            path: PathBuf::from(format!("file-{index}.omg")).into_boxed_path(),
            source: source_files::SlabStr::from("data Item {}"),
            ..Default::default()
        }
    }

    #[test]
    fn unit_table_rehashes_once_for_the_batch_and_preserves_mixed_hits() {
        let mut table = ParsedUnitTable::default();
        let files = std::array::from_fn::<_, 33, _>(file);
        let mut timings = CompileTimings::default();
        let original = table.parse(&[&files[0]], &mut timings).unwrap();
        assert_eq!(table.buckets.len(), INITIAL_UNIT_BUCKETS);
        let batch = files.each_ref();
        let units = table.parse(&batch, &mut timings).unwrap();
        assert_eq!(table.buckets.len(), 128);
        assert!(Arc::ptr_eq(&original[0], &units[0]));
        for (file, unit) in files.iter().zip(&units) {
            assert!(Arc::ptr_eq(&table.cached_parse(file).unwrap(), unit));
        }
        let before = table.entries.len();
        let mut changed = files[0].clone();
        changed.origin = Some(SourceOrigin::Toolchain);
        assert!(table.cached_parse(&changed).is_none());
        let mut invalid = file(34);
        invalid.source = source_files::SlabStr::from("machine");
        assert!(table.parse(&[&invalid], &mut timings).is_err());
        assert_eq!(table.entries.len(), before);
        assert!(Arc::ptr_eq(
            &table.cached_parse(&files[0]).unwrap(),
            &original[0]
        ));
        table.clear();
        assert!(table.buckets.is_empty());
        assert!(table.cached_parse(&files[0]).is_none());
    }

    #[test]
    fn unit_table_wraps_collisions_and_checks_source_before_reuse() {
        let mut table = ParsedUnitTable::default();
        let file = file(1);
        let Err(key) = table.lookup(&file) else {
            panic!("empty table returned a retained parse");
        };
        let unit = table
            .parse(&[&file], &mut CompileTimings::default())
            .unwrap()
            .pop()
            .unwrap();
        let mut other = file.clone();
        other.source = source_files::SlabStr::from("data Else {}");
        assert_eq!(file.source.len(), other.source.len());
        let replacement = table
            .parse(&[&other], &mut CompileTimings::default())
            .unwrap()
            .pop()
            .unwrap();
        // Distinct contents with the same path, length, and origin coexist cleanly.
        assert!(Arc::ptr_eq(&table.cached_parse(&file).unwrap(), &unit));
        assert!(Arc::ptr_eq(
            &table.cached_parse(&other).unwrap(),
            &replacement
        ));
        let mut distinct_arc = file.clone();
        distinct_arc.source = source_files::SlabStr::from("data Item {}");
        assert!(!source_files::SlabStr::ptr_eq(
            &file.source,
            &distinct_arc.source
        ));
        assert!(Arc::ptr_eq(
            &table.cached_parse(&distinct_arc).unwrap(),
            &unit
        ));

        table.clear();
        table.prepare_batch(2);
        assert!(table.buckets.iter().all(Option::is_none));
        let colliding = RetainedUnitKey { hash: 31, ..key };
        table.insert_retained(
            &file,
            colliding,
            Arc::clone(&unit),
            Arc::from(file.path.as_ref()),
        );
        table.insert_retained(
            &other,
            colliding,
            Arc::clone(&replacement),
            Arc::from(other.path.as_ref()),
        );
        assert_eq!(table.find_slot(&file, &colliding), 31);
        assert_eq!(table.find_slot(&other, &colliding), 0);
        assert_eq!(table.buckets[31], NonZeroU32::new(1));
        assert_eq!(table.buckets[0], NonZeroU32::new(2));

        table.prepare_batch(16_385);
        assert_eq!(table.entries.len(), 2);
        assert_ne!(
            table.find_slot(&file, &colliding),
            table.find_slot(&other, &colliding)
        );
        table.clear();
        table.prepare_batch(1);

        // Reinserting the same source replaces that entry without consuming another handle.
        table.insert_retained(&file, key, Arc::clone(&unit), Arc::from(file.path.as_ref()));
        assert_eq!(table.entries.len(), 1);
        assert!(table.cached_parse(&other).is_none());
        table.insert_retained(&file, key, Arc::clone(&unit), Arc::from(file.path.as_ref()));
        assert_eq!(table.entries.len(), 1);
        assert!(Arc::ptr_eq(&table.cached_parse(&file).unwrap(), &unit));
    }

    #[test]
    fn forked_compilation_sources_isolate_admission_and_share_parsed_units() {
        let mut base = super::super::CompilationSources::default();
        let mut base_selection = base.admission.begin_selection();
        let base_file = base
            .admission
            .admit_checked_instance(
                &mut base_selection,
                PathBuf::from("pkg/base.omg"),
                "data Base {}",
                PathBuf::from("pkg"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .unwrap()
            .source_id;

        let mut left = base.fork();
        let mut right = base.fork();
        let mut left_selection = base_selection.clone();
        let mut right_selection = base_selection;
        let left_id = left
            .admission
            .admit_checked_instance(
                &mut left_selection,
                PathBuf::from("pkg/left.omg"),
                "data Left {}",
                PathBuf::from("pkg"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        let right_id = right
            .admission
            .admit_checked_instance(
                &mut right_selection,
                PathBuf::from("pkg/right.omg"),
                "data Right {}",
                PathBuf::from("pkg"),
                None,
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .unwrap()
            .source_id;
        // Both forks keep the base prefix while admitting independent sibling coordinates.
        assert_ne!(left_id, base_file);
        assert_eq!(left_id, right_id);
        assert_eq!(base.admission.len(), 1);

        // Positive/negative twin for shared parsed-unit reuse across forks.
        let shared_file = file(7);
        let mut changed_file = shared_file.clone();
        changed_file.source = source_files::SlabStr::from("data Other {}");
        let left_unit = left
            .parsed_units(
                std::slice::from_ref(&shared_file),
                &mut CompileTimings::default(),
            )
            .unwrap()
            .pop()
            .unwrap();
        let right_unit = right
            .parsed_units(
                std::slice::from_ref(&shared_file),
                &mut CompileTimings::default(),
            )
            .unwrap()
            .pop()
            .unwrap();
        let changed_unit = right
            .parsed_units(
                std::slice::from_ref(&changed_file),
                &mut CompileTimings::default(),
            )
            .unwrap()
            .pop()
            .unwrap();
        assert!(Arc::ptr_eq(&left_unit, &right_unit));
        assert!(!Arc::ptr_eq(&left_unit, &changed_unit));
    }

    #[test]
    fn shared_batch_reuses_duplicates_and_releases_failed_claims() {
        let table = std::sync::RwLock::new(ParsedUnitTable::default());
        let mut timings = CompileTimings::default();
        let original = file(1);
        let mut changed = original.clone();
        changed.source = source_files::SlabStr::from("data Else {}");
        let mut invalid = file(2);
        invalid.source = source_files::SlabStr::from("machine");
        assert!(
            ParsedUnitTable::parse_shared(&table, &[&original, &invalid], &mut timings).is_err()
        );
        assert!(
            table
                .read()
                .unwrap()
                .in_flight
                .active
                .lock()
                .unwrap()
                .is_empty()
        );
        let units =
            ParsedUnitTable::parse_shared(&table, &[&original, &changed, &original], &mut timings)
                .unwrap();
        assert!(Arc::ptr_eq(&units[0], &units[2]));
        assert!(!Arc::ptr_eq(&units[0], &units[1]));
        assert_eq!(units[1].source(), &changed.source);
    }

    #[test]
    fn parse_shared_deduplicates_concurrent_overlapping_batches_without_deadlock() {
        let table = Arc::new(std::sync::RwLock::new(ParsedUnitTable::default()));
        let files: Arc<[LoadedSource]> = Arc::from((0..8).map(file).collect::<Vec<_>>());
        let barrier = Arc::new(std::sync::Barrier::new(4));
        let handles: Vec<_> = (0..4)
            .map(|worker_index| {
                let table = Arc::clone(&table);
                let files = Arc::clone(&files);
                let barrier = Arc::clone(&barrier);
                std::thread::spawn(move || {
                    // Request overlapping files in opposite orders across workers to
                    // verify two-phase claim/parse/wait cannot deadlock.
                    let mut ordered: Vec<&LoadedSource> = files.iter().collect();
                    if worker_index % 2 == 1 {
                        ordered.reverse();
                    }
                    barrier.wait();
                    let parsed = ParsedUnitTable::parse_shared(
                        &table,
                        &ordered,
                        &mut CompileTimings::default(),
                    )
                    .unwrap();
                    if worker_index % 2 == 1 {
                        parsed.into_iter().rev().collect::<Vec<_>>()
                    } else {
                        parsed
                    }
                })
            })
            .collect();
        let results: Vec<Vec<Arc<RetainedSourceParse>>> = handles
            .into_iter()
            .map(|handle| handle.join().unwrap())
            .collect();
        for worker_units in &results[1..] {
            assert_eq!(worker_units.len(), results[0].len());
            for (left_unit, right_unit) in results[0].iter().zip(worker_units.iter()) {
                assert!(Arc::ptr_eq(left_unit, right_unit));
            }
        }
    }
}

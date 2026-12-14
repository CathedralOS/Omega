//! Retain independent syntax parses for the packages of one build invocation.

use super::{RetainedSourceParse, SourceInput};
use arena::{Arena, BuildIndexHasher};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_files::{LoadedSource, LoadedSources, SourceOrigin};
use source_text::SourceId;
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::Arc;
use worker_budget::prelude::*;

// Bound the retained syntax kept alive by large builds.
const MAX_RETAINED_UNITS: usize = 16_384;
const INITIAL_UNIT_BUCKETS: usize = 32;

struct RetainedUnitEntry {
    key: RetainedUnitKey,
    path: PathBuf,
    unit: Arc<RetainedSourceParse>,
}

// Source ID and dependency scope are assigned when the parse is adopted.
// Origin controls which compiler-known syntax the parser accepts.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RetainedUnitKey {
    hash: u64,
    byte_length: usize,
    digest: [u8; 32],
    origin: Option<SourceOrigin>,
}

#[inline]
fn hash_unit_key(
    path: &std::path::Path,
    byte_length: usize,
    digest: &[u8; 32],
    origin: Option<SourceOrigin>,
) -> u64 {
    let raw = BuildIndexHasher.hash_one((path, byte_length, digest, origin));
    let mixed = raw.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    mixed ^ (mixed >> 32)
}

#[derive(Default)]
pub(super) struct ParsedUnitTable {
    entries: Vec<RetainedUnitEntry>,
    // One-based handles let a zeroed bucket directory represent an empty table.
    buckets: Box<[Option<NonZeroU32>]>,
}

fn entry_handle(index: usize) -> NonZeroU32 {
    u32::try_from(index + 1)
        .ok()
        .and_then(NonZeroU32::new)
        .expect("one retained entry per independent source page")
}

impl ParsedUnitTable {
    pub(super) fn clear(&mut self) {
        *self = Self::default();
    }

    pub(super) fn cached_parse(&self, file: &LoadedSource) -> Option<Arc<RetainedSourceParse>> {
        if self.entries.is_empty() {
            return None;
        }
        self.lookup(file).ok()
    }

    // Both lookup and insertion stop at the exact key or the first empty bucket.
    fn find_slot(&self, file: &LoadedSource, key: &RetainedUnitKey) -> usize {
        let mask = self.buckets.len() - 1;
        let mut bucket = (key.hash as usize) & mask;
        while let Some(handle) = self.buckets[bucket] {
            let entry = &self.entries[handle.get() as usize - 1];
            if entry.key == *key && entry.path == file.path {
                break;
            }
            bucket = (bucket + 1) & mask;
        }
        bucket
    }

    fn lookup(&self, file: &LoadedSource) -> Result<Arc<RetainedSourceParse>, RetainedUnitKey> {
        let bytes = file.source.as_bytes();
        let digest = *wire::crypto::blake3::hash(bytes).as_bytes();
        let key = RetainedUnitKey {
            hash: hash_unit_key(&file.path, bytes.len(), &digest, file.origin),
            byte_length: bytes.len(),
            digest,
            origin: file.origin,
        };
        if !self.entries.is_empty()
            && let Some(handle) = self.buckets[self.find_slot(file, &key)]
        {
            let unit = &self.entries[handle.get() as usize - 1].unit;
            if unit.source() == &file.source {
                return Ok(Arc::clone(unit));
            }
        }
        Err(key)
    }

    // Reserve once after successful parsing. The reset threshold applies to
    // the whole incoming batch, including duplicate misses, before any insert.
    fn prepare_batch(&mut self, misses: usize) {
        let reset = self.entries.len() + misses > MAX_RETAINED_UNITS;
        if reset {
            self.entries.clear();
        }
        self.entries.reserve(misses);
        let required = (self.entries.len() + misses) * 2;
        if required <= self.buckets.len() {
            if reset {
                self.buckets.fill(None);
            }
            return;
        }
        let capacity = required.next_power_of_two().max(INITIAL_UNIT_BUCKETS);
        let mut buckets = vec![None; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (index, entry) in self.entries.iter().enumerate() {
            let mut bucket = (entry.key.hash as usize) & mask;
            while buckets[bucket].is_some() {
                bucket = (bucket + 1) & mask;
            }
            buckets[bucket] = Some(entry_handle(index));
        }
        self.buckets = buckets;
    }

    fn insert_retained(
        &mut self,
        file: &LoadedSource,
        key: RetainedUnitKey,
        unit: Arc<RetainedSourceParse>,
    ) {
        let bucket = self.find_slot(file, &key);
        if let Some(handle) = self.buckets[bucket] {
            self.entries[handle.get() as usize - 1].unit = unit;
        } else {
            let handle = entry_handle(self.entries.len());
            self.entries.push(RetainedUnitEntry {
                path: file.path.clone(),
                key,
                unit,
            });
            self.buckets[bucket] = Some(handle);
        }
    }

    pub(super) fn parse(
        &mut self,
        files: &[&LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<Arc<RetainedSourceParse>>, Vec<Diagnostic>> {
        let lookups: Vec<_> = if files.len() >= 16 && worker_budget::current_workers() > 1 {
            files.par_iter().map(|file| self.lookup(file)).collect()
        } else {
            files.iter().map(|file| self.lookup(file)).collect()
        };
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
                    self.insert_retained(files[file_index], key, Arc::clone(&unit));
                    unit
                }
            })
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(index: usize) -> LoadedSource {
        LoadedSource {
            source_id: SourceId(index),
            path: format!("file-{index}.omg").into(),
            source: Arc::from("data Item {}"),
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
        invalid.source = Arc::from("machine");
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
    fn unit_table_wraps_collisions_and_checks_digest_and_source_before_reuse() {
        let mut table = ParsedUnitTable::default();
        let file = file(1);
        let Err(key) = table.lookup(&file) else {
            panic!("empty table returned a cached parse");
        };
        let unit = table
            .parse(&[&file], &mut CompileTimings::default())
            .unwrap()
            .pop()
            .unwrap();
        let mut other = file.clone();
        other.source = Arc::from("data Else {}");
        let replacement = table
            .parse(&[&other], &mut CompileTimings::default())
            .unwrap()
            .pop()
            .unwrap();
        table.clear();
        table.prepare_batch(2);
        assert!(table.buckets.iter().all(Option::is_none));
        let first = RetainedUnitKey { hash: 31, ..key };
        let mut second = first;
        second.digest[31] ^= 1;
        table.insert_retained(&file, first, Arc::clone(&unit));
        table.insert_retained(&file, second, Arc::clone(&replacement));
        assert_eq!(table.find_slot(&file, &first), 31);
        assert_eq!(table.find_slot(&file, &second), 0);
        assert_eq!(table.buckets[31], NonZeroU32::new(1));
        assert_eq!(table.buckets[0], NonZeroU32::new(2));

        table.prepare_batch(MAX_RETAINED_UNITS - 2);
        assert_eq!(table.entries.len(), 2);
        table.prepare_batch(MAX_RETAINED_UNITS - 1);
        assert!(table.entries.is_empty());
        assert!(table.buckets.iter().all(Option::is_none));
        // A key hit still requires exact source bytes. Reinsertion replaces
        // that entry without consuming another handle.
        table.insert_retained(&file, key, replacement);
        assert!(table.cached_parse(&file).is_none());
        table.insert_retained(&file, key, Arc::clone(&unit));
        assert_eq!(table.entries.len(), 1);
        assert!(Arc::ptr_eq(&table.cached_parse(&file).unwrap(), &unit));
    }
}

//! Retain independent syntax parses for the packages of one build invocation.

use super::{RetainedSourceParse, SourceInput};
use arena::BuildIndexHasher;
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_files::{LoadedSource, LoadedSources, SourceOrigin};
use source_text::SourceId;
use std::hash::BuildHasher;
use std::path::PathBuf;
use std::sync::Arc;
use worker_budget::prelude::*;

// Bound the retained syntax kept alive by large builds.
const MAX_RETAINED_UNITS: usize = 16_384;
const INITIAL_UNIT_BUCKETS: usize = 32;
const EMPTY_UNIT_BUCKET: u32 = u32::MAX;

struct RetainedUnitEntry {
    hash: u64,
    path: PathBuf,
    byte_length: usize,
    digest: [u8; 32],
    // The parser uses origin to admit compiler-known syntax. Source IDs and
    // Build/Product scope are supplied by the receiving batch during adoption.
    origin: Option<SourceOrigin>,
    unit: Arc<RetainedSourceParse>,
}

struct MissingUnitKey {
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
    buckets: Vec<u32>,
}

impl ParsedUnitTable {
    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.entries.shrink_to_fit();
        self.buckets.clear();
        self.buckets.shrink_to_fit();
    }

    pub(super) fn cached_parse(&self, file: &LoadedSource) -> Option<Arc<RetainedSourceParse>> {
        if self.entries.is_empty() {
            return None;
        }
        self.lookup(file).ok()
    }

    fn find_slot(
        &self,
        hash: u64,
        file: &LoadedSource,
        byte_length: usize,
        digest: &[u8; 32],
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_UNIT_BUCKET {
                return None;
            }
            let entry_index = slot as usize;
            let entry = &self.entries[entry_index];
            if entry.hash == hash
                && entry.byte_length == byte_length
                && entry.origin == file.origin
                && entry.digest == *digest
                && entry.path == file.path
            {
                return Some(entry_index);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn lookup(&self, file: &LoadedSource) -> Result<Arc<RetainedSourceParse>, MissingUnitKey> {
        let bytes = file.source.as_bytes();
        let byte_length = bytes.len();
        let digest = *wire::crypto::blake3::hash(bytes).as_bytes();
        let hash = hash_unit_key(&file.path, byte_length, &digest, file.origin);
        if let Some(entry_index) = self.find_slot(hash, file, byte_length, &digest) {
            let unit = &self.entries[entry_index].unit;
            if unit.source() == &file.source {
                return Ok(Arc::clone(unit));
            }
        }
        Err(MissingUnitKey {
            hash,
            byte_length,
            digest,
            origin: file.origin,
        })
    }

    fn grow_buckets(&mut self, new_capacity: usize) {
        debug_assert!(new_capacity.is_power_of_two());
        let mut next = vec![EMPTY_UNIT_BUCKET; new_capacity];
        let mask = new_capacity - 1;
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let mut bucket_index = (entry.hash as usize) & mask;
            while next[bucket_index] != EMPTY_UNIT_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            next[bucket_index] = entry_index as u32;
        }
        self.buckets = next;
    }

    fn insert_retained(
        &mut self,
        file: &LoadedSource,
        key: MissingUnitKey,
        unit: Arc<RetainedSourceParse>,
    ) {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_capacity = (self.buckets.len() * 2).max(INITIAL_UNIT_BUCKETS);
            self.grow_buckets(new_capacity);
        }
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (key.hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_UNIT_BUCKET {
                let entry_index = self.entries.len();
                self.entries.push(RetainedUnitEntry {
                    hash: key.hash,
                    path: file.path.clone(),
                    byte_length: key.byte_length,
                    digest: key.digest,
                    origin: key.origin,
                    unit,
                });
                self.buckets[bucket_index] = entry_index as u32;
                return;
            }
            let entry_index = slot as usize;
            let entry = &mut self.entries[entry_index];
            if entry.hash == key.hash
                && entry.byte_length == key.byte_length
                && entry.origin == key.origin
                && entry.digest == key.digest
                && entry.path == file.path
            {
                entry.unit = unit;
                return;
            }
            bucket_index = (bucket_index + 1) & mask;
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
        let misses: Vec<_> = lookups
            .iter()
            .enumerate()
            .filter_map(|(index, lookup)| lookup.is_err().then_some(index))
            .collect();
        if misses.is_empty() {
            return Ok(lookups.into_iter().filter_map(Result::ok).collect());
        }

        // Private IDs stay inside the parse and are remapped on adoption.
        let inputs: LoadedSources = misses
            .iter()
            .map(|&index| LoadedSource {
                source_id: SourceId(usize::MAX - index),
                ..(*files[index]).clone()
            })
            .collect();
        let mut fresh = SourceInput(inputs).into_parsed_units(timings)?.into_iter();
        if self.entries.len() + misses.len() > MAX_RETAINED_UNITS {
            self.entries.clear();
            self.buckets.fill(EMPTY_UNIT_BUCKET);
        }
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

//! Retain independent syntax parses for the packages of one build invocation.

use super::{RetainedSourceParse, SourceInput};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_files::{LoadedSource, LoadedSources, SourceOrigin};
use source_text::SourceId;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;
use worker_budget::prelude::*;

// Bound the retained syntax kept alive by large builds.
const MAX_RETAINED_UNITS: usize = 16_384;

#[derive(PartialEq, Eq, Hash)]
struct ParsedUnitKey {
    path: PathBuf,
    byte_len: usize,
    digest: [u8; 32],
    // The parser uses origin to admit compiler-known syntax. Source IDs and
    // Build/Product scope are supplied by the receiving batch during adoption.
    origin: Option<SourceOrigin>,
}

impl ParsedUnitKey {
    fn for_source(file: &LoadedSource) -> Self {
        let bytes = file.source.as_bytes();
        Self {
            path: file.path.clone(),
            byte_len: bytes.len(),
            digest: *wire::crypto::blake3::hash(bytes).as_bytes(),
            origin: file.origin,
        }
    }
}

#[derive(Default)]
pub(super) struct ParsedUnitTable {
    entries: HashMap<ParsedUnitKey, Arc<RetainedSourceParse>>,
}

impl ParsedUnitTable {
    pub(super) fn cached_parse(&self, file: &LoadedSource) -> Option<Arc<RetainedSourceParse>> {
        self.lookup(file).ok()
    }

    fn lookup(&self, file: &LoadedSource) -> Result<Arc<RetainedSourceParse>, ParsedUnitKey> {
        let key = ParsedUnitKey::for_source(file);
        match self.entries.get(&key) {
            Some(unit) if unit.source() == &file.source => Ok(Arc::clone(unit)),
            _ => Err(key),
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
        }
        Ok(lookups
            .into_iter()
            .map(|lookup| match lookup {
                Ok(unit) => unit,
                Err(key) => {
                    let unit = Arc::new(fresh.next().expect("one parse per missing source"));
                    self.entries.insert(key, Arc::clone(&unit));
                    unit
                }
            })
            .collect())
    }
}

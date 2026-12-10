//! Process-local content-addressed table of retained syntax parses shared
//! across packages in one cold build.
//!
//! Multiple packages in the same compilation (and multiple stages of one
//! package) frequently assemble overlapping dependencies such as `system` or
//! shared workspace libraries, as well as the compiler's Build prelude. Keying
//! each retained parse by `(path, byte_len, blake3(bytes))` lets later stages
//! and downstream packages reuse the immutable `Arc<RetainedSourceParse>`
//! without re-lexing or re-parsing while remaining exact across any byte or
//! path change.

use source_compiler::RetainedSourceParse;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock, RwLock};
use worker_budget::prelude::*;

/// Soft ceiling on retained entries so long-lived test processes stay bounded.
const MAX_RETAINED_UNITS: usize = 16_384;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ParsedUnitKey {
    path: PathBuf,
    byte_len: usize,
    digest: [u8; 32],
}

impl ParsedUnitKey {
    fn for_source(path: &Path, source: &str) -> Self {
        let bytes = source.as_bytes();
        Self {
            path: path.to_path_buf(),
            byte_len: bytes.len(),
            digest: *wire::crypto::blake3::hash(bytes).as_bytes(),
        }
    }
}

fn parsed_units() -> &'static RwLock<HashMap<ParsedUnitKey, Arc<RetainedSourceParse>>> {
    static TABLE: OnceLock<RwLock<HashMap<ParsedUnitKey, Arc<RetainedSourceParse>>>> =
        OnceLock::new();
    TABLE.get_or_init(|| RwLock::new(HashMap::new()))
}

pub(crate) fn lookup_parsed_unit(path: &Path, source: &str) -> Option<Arc<RetainedSourceParse>> {
    let key = ParsedUnitKey::for_source(path, source);
    let guard = parsed_units()
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    guard.get(&key).cloned()
}

pub(crate) fn lookup_parsed_units(
    files: &[(PathBuf, Arc<str>)],
) -> Vec<Option<Arc<RetainedSourceParse>>> {
    if files.is_empty() {
        return Vec::new();
    }
    let keys: Vec<ParsedUnitKey> =
        if files.len() >= 16 && worker_budget::current_workers() > 1 {
            files
                .par_iter()
                .map(|(path, source)| ParsedUnitKey::for_source(path, source))
                .collect()
        } else {
            files
                .iter()
                .map(|(path, source)| ParsedUnitKey::for_source(path, source))
                .collect()
        };
    let guard = parsed_units()
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    keys.iter().map(|key| guard.get(key).cloned()).collect()
}

pub(crate) fn retain_parsed_units(entries: Vec<(PathBuf, Arc<str>, Arc<RetainedSourceParse>)>) {
    if entries.is_empty() {
        return;
    }
    let keyed: Vec<(ParsedUnitKey, Arc<RetainedSourceParse>)> =
        if entries.len() >= 16 && worker_budget::current_workers() > 1 {
            entries
                .into_par_iter()
                .map(|(path, source, unit)| (ParsedUnitKey::for_source(&path, &source), unit))
                .collect()
        } else {
            entries
                .into_iter()
                .map(|(path, source, unit)| (ParsedUnitKey::for_source(&path, &source), unit))
                .collect()
        };
    let mut guard = parsed_units()
        .write()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if guard.len() + keyed.len() > MAX_RETAINED_UNITS {
        guard.clear();
    }
    for (key, unit) in keyed {
        guard.insert(key, unit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_admission::LoadedSource;
    use source_compiler::{CompileTimings, SourceInput};
    use source_provenance::DependencyScope;
    use source_text::SourceId;

    fn parse_one(path: &Path, text: &str) -> Arc<RetainedSourceParse> {
        let unit = LoadedSource {
            source_id: SourceId(usize::MAX),
            path: path.to_path_buf(),
            source: Arc::from(text),
            origin: None,
            scope: DependencyScope::Product,
        };
        let mut units = SourceInput([unit].into_iter().collect())
            .into_parsed_units(&mut CompileTimings::default())
            .unwrap();
        Arc::new(units.pop().unwrap())
    }

    #[test]
    fn identical_path_and_bytes_hits_while_byte_or_path_change_misses() {
        let path_a = PathBuf::from("/virtual/parsed-unit-table-test/a.omg");
        let path_b = PathBuf::from("/virtual/parsed-unit-table-test/b.omg");
        let text_v1 = "public machine answer() -> u64 { 42u64 }\n";
        let text_v2 = "public machine answer() -> u64 { 43u64 }\n";

        let unit = parse_one(&path_a, text_v1);
        retain_parsed_units(vec![(
            path_a.clone(),
            Arc::from(text_v1),
            Arc::clone(&unit),
        )]);

        // Positive: exact same path and bytes returns the retained Arc.
        let hit = lookup_parsed_unit(&path_a, text_v1).expect("identical path and bytes must hit");
        assert!(Arc::ptr_eq(&hit, &unit));

        // Negative: 1-byte source change at the same path must miss.
        assert!(
            lookup_parsed_unit(&path_a, text_v2).is_none(),
            "modified source bytes must not reuse prior parse"
        );

        // Negative: identical bytes at a different path must miss.
        assert!(
            lookup_parsed_unit(&path_b, text_v1).is_none(),
            "different path must not alias retained parse"
        );
    }
}

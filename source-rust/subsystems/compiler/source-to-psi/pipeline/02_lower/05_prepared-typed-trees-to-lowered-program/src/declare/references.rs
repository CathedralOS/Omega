//! Which declarations of a typed program refer to each symbol.
//!
//! A private helper may take its callers' guarantees as its input contract
//! only when no declaration outside the module's lowered machines refers to
//! it (`Program::private_input_contracts`). The closure and each conformance
//! witness ask that question of the same typed program, so the whole-program
//! reference walk runs once per program (`SharedProgram::declaration_references`)
//! and each module checks the recorded rows against its own lowered machines.

use crate::source_state::TypedTrees;
use crate::source_state::references::{
    MachineSidecarIndex, TypedReferences, visit_program, visit_program_with_sidecars,
};
use symbols::SymbolHandle;

/// Every symbol the reference walk reaches, with the declaration whose visit
/// reached it.
///
/// `visit_program` asks `TypedReferences::declaration` before it visits each
/// declaration's references, and no reference is reached outside such a
/// visit. Recording the latest declaration it asked about therefore names
/// the declaration behind every reference. A module's own walk skips the
/// declarations it lowered, so a symbol is referenced from outside that
/// module exactly when one of its rows names a declaration the module did not
/// lower.
pub(crate) struct DeclarationReferences {
    /// (referenced symbol, declaring symbol), sorted by `key` of the
    /// referenced symbol and deduplicated. The declaring symbol is `None` for
    /// a reference reached before the walk asked about any declaration.
    #[cfg(test)]
    rows: Vec<(SymbolHandle, Option<SymbolHandle>)>,
}

/// A handle as a sort key; handles have no order of their own. Generation
/// comes first so equal slots of independently loaded pages never alias.
fn key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.generation(), symbol.arena_index())
}

impl DeclarationReferences {
    #[cfg(test)]
    fn from_rows(mut rows: Vec<(SymbolHandle, Option<SymbolHandle>)>) -> Self {
        rows.sort_unstable_by_key(|(symbol, declaration)| (key(*symbol), declaration.map(key)));
        rows.dedup_by_key(|(symbol, declaration)| (key(*symbol), declaration.map(key)));
        rows.shrink_to_fit();
        Self { rows }
    }

    /// Whether a declaration that is not among `lowered` refers to `symbol`.
    #[cfg(test)]
    pub(crate) fn referenced_outside(
        &self,
        symbol: SymbolHandle,
        lowered: &LoweredSymbols,
    ) -> bool {
        let symbol = key(symbol);
        let start = self.rows.partition_point(|(row, _)| key(*row) < symbol);
        self.rows[start..]
            .iter()
            .take_while(|(row, _)| key(*row) == symbol)
            .any(|(_, declaration)| {
                declaration.is_none_or(|declaration| !lowered.contains(declaration))
            })
    }

    /// Returns the sorted `(generation, arena_index)` keys of every target in
    /// `targets` that is referenced by any declaration outside `lowered` (or
    /// outside any declaration). Avoids building a whole-program reference table
    /// when only a handful of private helper symbols are queried.
    pub(crate) fn targets_referenced_outside(
        typed: &TypedTrees,
        targets: &[SymbolHandle],
        lowered: &LoweredSymbols,
    ) -> Vec<(u32, u32)> {
        if targets.is_empty() {
            return Vec::new();
        }
        let mut target_keys: Vec<(u32, u32)> = targets
            .iter()
            .copied()
            .filter(|symbol| symbol.is_valid())
            .map(key)
            .collect();
        if target_keys.len() > 1 {
            if !target_keys.is_sorted() {
                target_keys.sort_unstable();
            }
            target_keys.dedup();
        }
        if target_keys.is_empty() {
            return Vec::new();
        }
        let mut target_mask = 0u64;
        for &(_, index) in &target_keys {
            target_mask |= 1u64 << (index & 63);
        }

        struct TargetScanner<'a> {
            target_keys: &'a [(u32, u32)],
            target_mask: u64,
            lowered: &'a LoweredSymbols,
            found: Vec<bool>,
            remaining: usize,
            unit_range: Option<std::ops::Range<usize>>,
            next_unit: usize,
        }

        impl Extend<SymbolHandle> for TargetScanner<'_> {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
                if self.remaining == 0 {
                    return;
                }
                for symbol in symbols {
                    if !symbol.is_valid() {
                        continue;
                    }
                    let bit = 1u64 << (symbol.arena_index() & 63);
                    if (self.target_mask & bit) != 0
                        && let Ok(pos) = self.target_keys.binary_search(&key(symbol))
                        && !self.found[pos]
                    {
                        self.found[pos] = true;
                        self.remaining -= 1;
                        if self.remaining == 0 {
                            return;
                        }
                    }
                }
            }
        }

        impl TypedReferences for TargetScanner<'_> {
            fn specialization_origin(&mut self, _: SymbolHandle) {}

            fn declaration(&mut self, symbol: SymbolHandle) -> bool {
                if let Some(range) = &self.unit_range {
                    let unit = self.next_unit;
                    self.next_unit += 1;
                    if !range.contains(&unit) {
                        return false;
                    }
                }
                self.remaining > 0 && !self.lowered.contains(symbol)
            }
        }

        let workers = worker_budget::current_workers();
        let found = if workers > 1 {
            use worker_budget::prelude::*;
            let sidecars = MachineSidecarIndex::default();
            let mut counter = TargetScanner {
                target_keys: &target_keys,
                target_mask,
                lowered,
                found: vec![false; target_keys.len()],
                remaining: target_keys.len(),
                unit_range: Some(0..0),
                next_unit: 0,
            };
            visit_program_with_sidecars(typed, &mut counter, &sidecars);
            let units = counter.next_unit;
            let runs = (workers * 2).min(32).min(units).max(1);
            let mut merged = counter.found;
            if counter.remaining > 0 {
                let chunks: Vec<Vec<bool>> = (0..runs)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|run| {
                        let start = units * run / runs;
                        let end = units * (run + 1) / runs;
                        let mut scanner = TargetScanner {
                            target_keys: &target_keys,
                            target_mask,
                            lowered,
                            found: vec![false; target_keys.len()],
                            remaining: target_keys.len(),
                            unit_range: Some(start..end),
                            next_unit: 0,
                        };
                        visit_program_with_sidecars(typed, &mut scanner, &sidecars);
                        scanner.found
                    })
                    .collect();
                for chunk in chunks {
                    for (slot, hit) in merged.iter_mut().zip(chunk) {
                        *slot |= hit;
                    }
                }
            }
            merged
        } else {
            let mut scanner = TargetScanner {
                target_keys: &target_keys,
                target_mask,
                lowered,
                found: vec![false; target_keys.len()],
                remaining: target_keys.len(),
                unit_range: None,
                next_unit: 0,
            };
            visit_program(typed, &mut scanner);
            scanner.found
        };

        target_keys
            .into_iter()
            .zip(found)
            .filter_map(|(k, hit)| hit.then_some(k))
            .collect()
    }
}

/// The machines one module lowered, the declarations its own walk would skip.
pub(crate) struct LoweredSymbols {
    keys: Vec<(u32, u32)>,
    index_mask: u64,
}

impl LoweredSymbols {
    /// `None` when a lowered symbol is not a valid handle.
    pub(crate) fn new(symbols: impl IntoIterator<Item = SymbolHandle>) -> Option<Self> {
        let mut keys = Vec::new();
        let mut index_mask = 0u64;
        for symbol in symbols {
            if !symbol.is_valid() {
                return None;
            }
            let entry = key(symbol);
            index_mask |= 1u64 << (entry.1 & 63);
            keys.push(entry);
        }
        if keys.len() > 1 {
            if !keys.is_sorted() {
                keys.sort_unstable();
            }
            keys.dedup();
        }
        Some(Self { keys, index_mask })
    }

    fn contains(&self, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() {
            return false;
        }
        let bit = 1u64 << (symbol.arena_index() & 63);
        (self.index_mask & bit) != 0 && self.keys.binary_search(&key(symbol)).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reference_counts_as_outside_only_from_a_declaration_the_module_did_not_lower() {
        let helper = SymbolHandle::from_parts(7, 1);
        let caller = SymbolHandle::from_parts(8, 1);
        let other = SymbolHandle::from_parts(9, 1);
        let references = DeclarationReferences::from_rows(vec![
            (helper, Some(caller)),
            (helper, Some(caller)),
            (other, None),
        ]);
        let with_caller = LoweredSymbols::new([helper, caller]).unwrap();
        let without_caller = LoweredSymbols::new([helper]).unwrap();
        assert!(!references.referenced_outside(helper, &with_caller));
        assert!(references.referenced_outside(helper, &without_caller));
        // A reference reached outside any declaration is always outside.
        assert!(references.referenced_outside(other, &with_caller));
        assert!(!references.referenced_outside(caller, &without_caller));
    }

    #[test]
    fn a_foreign_page_with_the_same_slot_cannot_hide_an_outside_caller() {
        let helper = SymbolHandle::from_parts(7, 1);
        let lowered_caller = SymbolHandle::from_parts(8, 1);
        let foreign_caller = SymbolHandle::from_parts(8, 2);
        let references = DeclarationReferences::from_rows(vec![(helper, Some(foreign_caller))]);
        let lowered = LoweredSymbols::new([helper, lowered_caller]).unwrap();
        assert!(references.referenced_outside(helper, &lowered));
        let foreign_helper = SymbolHandle::from_parts(7, 2);
        assert!(!references.referenced_outside(foreign_helper, &lowered));
    }

    #[test]
    fn an_invalid_lowered_symbol_is_refused() {
        assert!(LoweredSymbols::new([SymbolHandle::from_parts(0, 1)]).is_none());
    }

    #[test]
    fn lowered_symbols_index_mask_preserves_exact_membership_across_mod_64_slots() {
        let a = SymbolHandle::from_parts(7, 1);
        let b = SymbolHandle::from_parts(7 + 64, 1);
        let c = SymbolHandle::from_parts(7 + 128, 1);
        let lowered = LoweredSymbols::new([b, a, a]).unwrap();
        assert!(lowered.contains(a));
        assert!(lowered.contains(b));
        assert!(!lowered.contains(c));
        assert!(!lowered.contains(SymbolHandle::from_parts(7, 2)));
        assert!(!lowered.contains(SymbolHandle::from_parts(8, 1)));
    }
}

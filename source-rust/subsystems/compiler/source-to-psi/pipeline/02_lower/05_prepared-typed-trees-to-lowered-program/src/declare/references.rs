//! Which declarations of a typed program refer to each symbol.
//!
//! A private helper may take its callers' guarantees as its input contract
//! only when no declaration outside the module's lowered machines refers to
//! it (`Program::private_input_contracts`). Generic forms and closures ask
//! that question of the same typed program, so `PrivateTargetReferences`
//! scans the typed program once, retaining only references to private
//! non-conformance machines and their state symbols, and each module queries
//! that compact table against its own lowered machines.

use crate::source_state::TypedTrees;
use crate::source_state::references::{
    MachineSidecarIndex, TypedReferences, visit_program_with_sidecars,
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
    pub(crate) fn targets_referenced_outside_with_sidecars(
        typed: &TypedTrees,
        targets: &[SymbolHandle],
        lowered: &LoweredSymbols,
        sidecars: &MachineSidecarIndex,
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
            let mut counter = TargetScanner {
                target_keys: &target_keys,
                target_mask,
                lowered,
                found: vec![false; target_keys.len()],
                remaining: target_keys.len(),
                unit_range: Some(0..0),
                next_unit: 0,
            };
            visit_program_with_sidecars(typed, &mut counter, sidecars);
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
                        visit_program_with_sidecars(typed, &mut scanner, sidecars);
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
            visit_program_with_sidecars(typed, &mut scanner, sidecars);
            scanner.found
        };

        target_keys
            .into_iter()
            .zip(found)
            .filter_map(|(k, hit)| hit.then_some(k))
            .collect()
    }
}

/// Compact whole-program reference table filtered to private non-conformance
/// machine declarations and their state symbols. Built once per `TypedTrees`
/// in `SharedProgram` so `prepare_generic_forms` and closures never repeat the
/// full-program AST walk.
pub(crate) struct PrivateTargetReferences {
    /// Sorted, deduplicated `(generation, arena_index)` keys of every target
    /// symbol covered by `rows`.
    indexed_targets: Vec<(u32, u32)>,
    /// Sorted, deduplicated `(target_key, declaring_symbol_key)` pairs.
    /// `None` denotes a reference emitted outside any declaration.
    rows: Vec<((u32, u32), Option<(u32, u32)>)>,
}

impl PrivateTargetReferences {
    #[cfg(test)]
    pub(crate) fn build(typed: &TypedTrees) -> Self {
        Self::build_with_sidecars(typed, &MachineSidecarIndex::default(), false)
    }

    pub(crate) fn build_with_sidecars(
        typed: &TypedTrees,
        sidecars: &MachineSidecarIndex,
        parallel: bool,
    ) -> Self {
        let mut indexed_targets = Vec::new();
        for machine in typed.machines() {
            if !machine.is_public
                && typed
                    .owned_conformance_realization(typed.lifetime_declaration_owner(machine.symbol))
                    .is_none()
                && machine.satisfies.is_empty()
            {
                if machine.symbol.is_valid() {
                    indexed_targets.push(key(machine.symbol));
                }
                if let Some(states) = typed.machine_states.span(machine.states) {
                    for state in states {
                        if state.symbol.is_valid() {
                            indexed_targets.push(key(state.symbol));
                        }
                    }
                }
            }
        }
        if indexed_targets.len() > 1 {
            if !indexed_targets.is_sorted() {
                indexed_targets.sort_unstable();
            }
            indexed_targets.dedup();
        }
        if indexed_targets.is_empty() {
            return Self {
                indexed_targets,
                rows: Vec::new(),
            };
        }

        // Exact bitset over target `arena_index` eliminates false positives from
        // unrelated symbols while still verifying full `(generation, arena_index)`
        // equality on every hit.
        let max_index = indexed_targets
            .iter()
            .map(|&(_, index)| index as usize)
            .max()
            .unwrap_or(0);
        let mut index_bits = vec![0u64; (max_index >> 6) + 1];
        for &(_, index) in &indexed_targets {
            let slot = index as usize;
            index_bits[slot >> 6] |= 1u64 << (slot & 63);
        }

        struct Collector<'a> {
            indexed_targets: &'a [(u32, u32)],
            index_bits: &'a [u64],
            rows: Vec<((u32, u32), Option<(u32, u32)>)>,
            current: Option<(u32, u32)>,
            unit_range: Option<std::ops::Range<usize>>,
            next_unit: usize,
        }

        impl Extend<SymbolHandle> for Collector<'_> {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
                for symbol in symbols {
                    if !symbol.is_valid() {
                        continue;
                    }
                    let slot = symbol.arena_index() as usize;
                    if let Some(&word) = self.index_bits.get(slot >> 6)
                        && (word & (1u64 << (slot & 63))) != 0
                    {
                        let target = key(symbol);
                        if self.indexed_targets.binary_search(&target).is_ok() {
                            let entry = (target, self.current);
                            if self.rows.last() != Some(&entry) {
                                self.rows.push(entry);
                            }
                        }
                    }
                }
            }
        }

        impl TypedReferences for Collector<'_> {
            fn specialization_origin(&mut self, _: SymbolHandle) {}

            fn declaration(&mut self, symbol: SymbolHandle) -> bool {
                if let Some(range) = &self.unit_range {
                    let unit = self.next_unit;
                    self.next_unit += 1;
                    if !range.contains(&unit) {
                        return false;
                    }
                }
                self.current = symbol.is_valid().then(|| key(symbol));
                true
            }
        }

        // Only fan out across `worker_budget` when called outside `OnceLock`
        // (`parallel == true`). Inside `OnceLock::get_or_init`, cooperative
        // helping could steal a sibling task onto the initializing thread and
        // re-enter the same `OnceLock`.
        let workers = if parallel {
            worker_budget::current_workers()
        } else {
            1
        };
        let mut rows = if workers > 1 && typed.machines().len() >= 32 {
            use worker_budget::prelude::*;
            let mut counter = Collector {
                indexed_targets: &indexed_targets,
                index_bits: &index_bits,
                rows: Vec::new(),
                current: None,
                unit_range: Some(0..0),
                next_unit: 0,
            };
            visit_program_with_sidecars(typed, &mut counter, sidecars);
            let units = counter.next_unit;
            let runs = (workers * 2).min(32).min(units).max(1);
            let shards: Vec<Vec<((u32, u32), Option<(u32, u32)>)>> = (0..runs)
                .into_par_iter()
                .with_max_len(1)
                .map(|run| {
                    let start = units * run / runs;
                    let end = units * (run + 1) / runs;
                    let mut collector = Collector {
                        indexed_targets: &indexed_targets,
                        index_bits: &index_bits,
                        rows: Vec::new(),
                        current: None,
                        unit_range: Some(start..end),
                        next_unit: 0,
                    };
                    visit_program_with_sidecars(typed, &mut collector, sidecars);
                    collector.rows
                })
                .collect();
            let total: usize = counter.rows.len() + shards.iter().map(Vec::len).sum::<usize>();
            let mut merged = counter.rows;
            merged.reserve(total.saturating_sub(merged.len()));
            for shard in shards {
                merged.extend(shard);
            }
            merged
        } else {
            let mut collector = Collector {
                indexed_targets: &indexed_targets,
                index_bits: &index_bits,
                rows: Vec::new(),
                current: None,
                unit_range: None,
                next_unit: 0,
            };
            visit_program_with_sidecars(typed, &mut collector, sidecars);
            collector.rows
        };
        if rows.len() > 1 {
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
        }
        Self {
            indexed_targets,
            rows,
        }
    }

    #[cfg(test)]
    fn from_indexed_and_rows(
        mut indexed_targets: Vec<(u32, u32)>,
        mut rows: Vec<((u32, u32), Option<(u32, u32)>)>,
    ) -> Self {
        indexed_targets.sort_unstable();
        indexed_targets.dedup();
        rows.sort_unstable();
        rows.dedup();
        Self {
            indexed_targets,
            rows,
        }
    }

    fn targets_referenced_outside_indexed(
        &self,
        targets: &[SymbolHandle],
        lowered: &LoweredSymbols,
    ) -> Option<Vec<(u32, u32)>> {
        if targets.is_empty() {
            return Some(Vec::new());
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
            return Some(Vec::new());
        }
        if !target_keys
            .iter()
            .all(|target| self.indexed_targets.binary_search(target).is_ok())
        {
            return None;
        }
        let mut outside = Vec::new();
        for target in target_keys {
            let start = self.rows.partition_point(|(row, _)| *row < target);
            let has_outside = self.rows[start..]
                .iter()
                .take_while(|(row, _)| *row == target)
                .any(|(_, declarer)| {
                    declarer.is_none_or(|declarer| !lowered.contains_key(declarer))
                });
            if has_outside {
                outside.push(target);
            }
        }
        Some(outside)
    }

    pub(crate) fn targets_referenced_outside_with_sidecars(
        &self,
        typed: &TypedTrees,
        targets: &[SymbolHandle],
        lowered: &LoweredSymbols,
        sidecars: &MachineSidecarIndex,
    ) -> Vec<(u32, u32)> {
        self.targets_referenced_outside_indexed(targets, lowered)
            .unwrap_or_else(|| {
                DeclarationReferences::targets_referenced_outside_with_sidecars(
                    typed, targets, lowered, sidecars,
                )
            })
    }

    #[cfg(test)]
    pub(crate) fn targets_referenced_outside(
        &self,
        typed: &TypedTrees,
        targets: &[SymbolHandle],
        lowered: &LoweredSymbols,
    ) -> Vec<(u32, u32)> {
        self.targets_referenced_outside_with_sidecars(
            typed,
            targets,
            lowered,
            &MachineSidecarIndex::default(),
        )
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

    pub(crate) fn len(&self) -> usize {
        self.keys.len()
    }

    fn contains(&self, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() {
            return false;
        }
        self.contains_key(key(symbol))
    }

    fn contains_key(&self, target: (u32, u32)) -> bool {
        let bit = 1u64 << (target.1 & 63);
        (self.index_mask & bit) != 0 && self.keys.binary_search(&target).is_ok()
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

    #[test]
    fn private_target_references_match_outside_queries_across_lowered_sets() {
        let helper = SymbolHandle::from_parts(7, 1);
        let helper_state = SymbolHandle::from_parts(7 + 4096, 1);
        let caller = SymbolHandle::from_parts(8, 1);
        let foreign_caller = SymbolHandle::from_parts(8, 2);
        let unowned = SymbolHandle::from_parts(9, 1);

        let table = PrivateTargetReferences::from_indexed_and_rows(
            vec![key(helper), key(helper_state), key(unowned)],
            vec![
                (key(helper), Some(key(caller))),
                (key(helper_state), Some(key(foreign_caller))),
                (key(unowned), None),
            ],
        );
        let lowered_with_caller = LoweredSymbols::new([helper, helper_state, caller]).unwrap();
        let lowered_without_caller = LoweredSymbols::new([helper, helper_state]).unwrap();

        assert_eq!(
            table.targets_referenced_outside_indexed(
                &[helper, helper_state, unowned],
                &lowered_with_caller
            ),
            Some(vec![key(unowned), key(helper_state)])
        );
        assert_eq!(
            table.targets_referenced_outside_indexed(&[helper], &lowered_with_caller),
            Some(Vec::new())
        );
        assert_eq!(
            table.targets_referenced_outside_indexed(&[helper], &lowered_without_caller),
            Some(vec![key(helper)])
        );
        assert_eq!(
            table.targets_referenced_outside_indexed(&[caller], &lowered_with_caller),
            None
        );
    }

    #[test]
    fn private_target_references_once_lock_completes_under_parallel_budget() {
        use crate::source_state::machine::Machine;
        use crate::source_symbols::SymbolTableBuilder;
        use std::sync::OnceLock;
        use symbols::{SymbolKind, SymbolNameRef};
        use worker_budget::prelude::*;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_symbols = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("helper_0")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_1")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_2")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_3")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_4")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_5")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_6")),
                (SymbolKind::Machine, SymbolNameRef::Static("helper_7")),
            ],
        );
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut private_handles = Vec::with_capacity(8);
        for index in 0..8 {
            let symbol = machine_symbols.handle_at(index);
            private_handles.push(symbol);
            let machine = Machine {
                symbol,
                ..Default::default()
            };
            typed
                .tables
                .machines
                .append_to_span(&mut typed.roots.machines, machine);
        }
        let target = private_handles[0];
        let lowered = LoweredSymbols::new([target]).unwrap();

        let budget = worker_budget::ExecutionBudget::with_workers(4)
            .expect("4-worker execution budget should spawn");
        budget.run(|| {
            for _ in 0..8 {
                let shared_index: OnceLock<PrivateTargetReferences> = OnceLock::new();
                let results: Vec<Vec<(u32, u32)>> = (0..32usize)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|_| {
                        shared_index
                            .get_or_init(|| PrivateTargetReferences::build(&typed))
                            .targets_referenced_outside(&typed, &[target], &lowered)
                    })
                    .collect();
                assert_eq!(results.len(), 32);
                for outside in results {
                    assert!(outside.is_empty());
                }
            }
        });
    }

    #[test]
    fn private_target_references_parallel_shards_match_sequential_and_direct_walk() {
        use crate::source_state::expression::NamePath;
        use crate::source_state::machine::Machine;
        use crate::source_state::name::Identifier;
        use crate::source_state::references::MachineSidecarIndex;
        use crate::source_state::state::State;
        use crate::source_state::statement::StatementNode;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_symbols = symbols.insert_children(
            root,
            (0..36).map(|_| (SymbolKind::Machine, SymbolNameRef::Static("m"))),
        );
        let mut state_symbols = Vec::with_capacity(36);
        for index in 0..36 {
            let machine = machine_symbols.handle_at(index);
            let state = symbols
                .insert_children(
                    machine,
                    [(SymbolKind::State, SymbolNameRef::Static("entry"))],
                )
                .handle_at(0);
            state_symbols.push(state);
        }
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let internal_helper = machine_symbols.handle_at(0);
        let leaked_helper = machine_symbols.handle_at(1);
        let internal_caller = machine_symbols.handle_at(2);
        let external_caller = machine_symbols.handle_at(35);

        for index in 0..36u32 {
            let symbol = machine_symbols.handle_at(index);
            let state_symbol = state_symbols[index as usize];
            let statement_nodes = if symbol == internal_caller {
                let expr = typed.expression_table.insert_name_path(&NamePath::resolved(
                    vec![Identifier::generated("internal_helper")],
                    internal_helper,
                    internal_helper,
                ));
                typed
                    .statement_table
                    .insert_statements([StatementNode::Expression(expr)])
            } else if symbol == external_caller {
                let expr = typed.expression_table.insert_name_path(&NamePath::resolved(
                    vec![Identifier::generated("leaked_helper")],
                    leaked_helper,
                    leaked_helper,
                ));
                typed
                    .statement_table
                    .insert_statements([StatementNode::Expression(expr)])
            } else {
                Default::default()
            };
            let states = typed.machine_states.insert_many([State {
                symbol: state_symbol,
                statement_nodes,
                ..Default::default()
            }]);
            typed.push_machine(Machine {
                symbol,
                is_public: index >= 2,
                states,
                ..Default::default()
            });
        }

        let sidecars = MachineSidecarIndex::default();
        let targets = [internal_helper, leaked_helper];
        let lowered = LoweredSymbols::new([internal_helper, leaked_helper, internal_caller])
            .expect("lowered symbols should be valid");

        let direct = DeclarationReferences::targets_referenced_outside_with_sidecars(
            &typed, &targets, &lowered, &sidecars,
        );
        let sequential = PrivateTargetReferences::build_with_sidecars(&typed, &sidecars, false)
            .targets_referenced_outside_with_sidecars(&typed, &targets, &lowered, &sidecars);
        let budget = worker_budget::ExecutionBudget::with_workers(4)
            .expect("4-worker execution budget should spawn");
        let parallel = budget.run(|| {
            PrivateTargetReferences::build_with_sidecars(&typed, &sidecars, true)
                .targets_referenced_outside_with_sidecars(&typed, &targets, &lowered, &sidecars)
        });

        assert_eq!(direct, vec![key(leaked_helper)]);
        assert_eq!(sequential, direct);
        assert_eq!(parallel, direct);
    }
}

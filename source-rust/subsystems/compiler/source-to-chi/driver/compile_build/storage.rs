//! Stage 05 requires contiguous slices. Lend one set of dense columns
//! to an activation, retaining the original prefix as the reference for
//! concurrent appends and for checking the returned storage. Only the
//! installed rows and zeroes may survive the translation boundary.
use std::mem::take;
use std::sync::Mutex;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::DenseSentinelTable;
use typed_trees::side_table::{DenseU32Table, TypedSideTable};

#[derive(Clone)]
struct Columns {
    bindings: [DenseSentinelTable; 5],
    types: [DenseU32Table; 5],
    flags: [Vec<u8>; 3],
}

impl Columns {
    fn extract(resolved: &mut ResolvedSideTable, typed: &mut TypedSideTable) -> Self {
        Self {
            bindings: [
                take(&mut resolved.expr_syms),
                take(&mut resolved.type_syms),
                take(&mut resolved.item_syms),
                take(&mut resolved.local_syms),
                take(&mut resolved.symbol_root_items),
            ],
            types: [
                take(&mut typed.expr_types),
                take(&mut typed.type_ref_types),
                take(&mut typed.item_types),
                take(&mut typed.local_types),
                take(&mut typed.symbol_types),
            ],
            flags: [
                take(&mut typed.expr_meaning_kinds),
                take(&mut typed.expr_result_routes),
                take(&mut typed.sym_storage_usage),
            ],
        }
    }

    fn reset(&mut self, prefix: &Self) -> bool {
        for (column, installed) in self.bindings.iter_mut().zip(&prefix.bindings) {
            if !column.as_slice().starts_with(installed.as_slice()) {
                return false;
            }
            column.as_mut_slice()[installed.len()..].fill(0);
        }
        for (column, installed) in self.types.iter_mut().zip(&prefix.types) {
            if !column.as_slice().starts_with(installed.as_slice()) {
                return false;
            }
            for slot in installed.len()..column.len() {
                if !column.set_raw(slot as u32, 0) {
                    return false;
                }
            }
        }
        for (column, installed) in self.flags.iter_mut().zip(&prefix.flags) {
            if !column.starts_with(installed) {
                return false;
            }
            column.truncate(installed.len());
        }
        true
    }
}

pub(super) struct BuildTables {
    resolved: ResolvedSideTable,
    typed: TypedSideTable,
    installed: Columns,
    spare: Mutex<Vec<Columns>>,
}

impl BuildTables {
    pub(super) fn new(mut resolved: ResolvedSideTable, mut typed: TypedSideTable) -> Self {
        let installed = Columns::extract(&mut resolved, &mut typed);
        Self {
            resolved,
            typed,
            installed,
            spare: Mutex::default(),
        }
    }

    pub(super) fn checkout(&self) -> (ResolvedSideTable, TypedSideTable) {
        let mut resolved = self.resolved.clone();
        let mut typed = self.typed.clone();
        let spare = self.spare.lock().ok().and_then(|mut pool| pool.pop());
        let columns = spare.unwrap_or_else(|| self.installed.clone());
        [
            resolved.expr_syms,
            resolved.type_syms,
            resolved.item_syms,
            resolved.local_syms,
            resolved.symbol_root_items,
        ] = columns.bindings;
        [
            typed.expr_types,
            typed.type_ref_types,
            typed.item_types,
            typed.local_types,
            typed.symbol_types,
        ] = columns.types;
        [
            typed.expr_meaning_kinds,
            typed.expr_result_routes,
            typed.sym_storage_usage,
        ] = columns.flags;
        (resolved, typed)
    }

    pub(super) fn recycle(&self, program: &mut TypedSyntaxProgram) {
        let mut columns = Columns::extract(&mut program.resolved, &mut program.typed);
        let limit = worker_budget::current_workers().max(4);
        if columns.reset(&self.installed)
            && let Ok(mut pool) = self.spare.lock()
            && pool.len() < limit
        {
            pool.push(columns);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn returned_columns_erase_the_script_and_reject_changed_installed_slots() {
        let mut resolved = ResolvedSideTable::from_counts(syntax_trees::SyntaxTableCounts {
            expression_count: 1,
            ..Default::default()
        });
        let mut typed =
            TypedSideTable::from_counts(typed_trees::side_table::TypedSideTableCounts {
                expression_count: 1,
                ..Default::default()
            });
        resolved.expr_syms.as_mut_slice()[0] = 7;
        assert!(typed.expr_types.set_raw(0, 9));
        typed.expr_meaning_kinds[0] = 1;
        let installed = Columns::extract(&mut resolved, &mut typed);
        let mut active = installed.clone();
        active.bindings[0] = DenseSentinelTable::new(2);
        active.bindings[0].as_mut_slice().copy_from_slice(&[7, 8]);
        active.types[0].ensure_slot_capacity(2);
        assert!(active.types[0].set_raw(1, 10));
        active.flags[0].push(2);
        assert!(active.reset(&installed));
        assert_eq!(active.bindings[0].as_slice(), &[7, 0]);
        assert_eq!(active.types[0].as_slice(), &[9, 0]);
        assert_eq!(active.flags[0], &[1]);
        active.bindings[0].as_mut_slice()[0] = 11;
        assert!(!active.reset(&installed));
        assert_eq!(installed.bindings[0].as_slice(), &[7]);
    }
}

/*
We represent typed value expressions (`values::expression`), constant integers
(`const_integer`), subtree visitors (`subtrees`), and cross-table expression
copying in `TypedTrees`.
*/

pub(crate) mod captures;
pub mod const_integer;
pub mod expression;
mod pattern_components;
pub mod subtrees;

// Both tables yield active handles in slot order. Merge their streams rather
// than searching a page directory again for each retained row. New rows may
// appear between old ones, but every retained generation and value must match.
fn retains_input_rows<T: Default>(
    current: &arena::RetainedArena<T>,
    source: &arena::RetainedArena<T>,
    mut equivalent: impl FnMut(arena::Handle<T>, &T, &T) -> bool,
) -> bool {
    let mut current = current.iter().peekable();
    for (handle, original) in source.iter() {
        while current
            .peek()
            .is_some_and(|(candidate, _)| candidate.arena_index() < handle.arena_index())
        {
            current.next();
        }
        let Some((candidate, value)) = current.next() else {
            return false;
        };
        if candidate != handle || !equivalent(handle, value, original) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod build_selection_input_tests;

#[cfg(test)]
mod storage_ownership_tests;

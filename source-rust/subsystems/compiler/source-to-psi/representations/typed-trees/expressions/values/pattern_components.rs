//! A case view keeps its decomposition contract when a reference aliases it.
//!
//! Carrier geometry does not turn that view into an owned copy of the whole
//! data. Locals retain the component established by their initializer, and
//! receiving checks enforce it on later writes. This is a binding contract,
//! not a claim that the initializer's contents or old referents remain live.
//! Ordinary loan and storage-version checks still authenticate each use.

use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use language_core::PatternComponent;

impl crate::source_state::TypedTrees {
    pub fn pattern_component(&self, expression: ExpressionHandle) -> Option<PatternComponent> {
        Query {
            program: self,
            visited: VisitedComponentTable::default(),
        }
        .read(expression)
    }
}

#[inline]
fn coordinate_slot_hash(arena_index: u32, generation: u32) -> u64 {
    let low = arena_index as u64;
    let generation_part = generation as u64;
    let mixed_a = low ^ (low << 17) ^ (low >> 7) ^ (generation_part << 29) ^ (generation_part >> 3);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

/// Request-local open-addressed power-of-two linear-probing table tracking
/// transparent pattern-component dependencies by full `(arena_index, generation)`
/// coordinate. Inserting returns a stable `entry_index` so completing a node
/// updates its resolved component in O(1) without a second lookup or shifts.
#[derive(Default)]
struct VisitedComponentTable {
    entries: Vec<((u32, u32), Option<PatternComponent>)>,
    slots: Vec<Option<usize>>,
}

impl VisitedComponentTable {
    fn begin_visit(&mut self, coordinate: (u32, u32)) -> Result<Option<PatternComponent>, usize> {
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut slot_index = (coordinate_slot_hash(coordinate.0, coordinate.1) as usize) & mask;
            loop {
                match self.slots[slot_index] {
                    None => break,
                    Some(entry_index) => {
                        let (existing_coordinate, component) = self.entries[entry_index];
                        if existing_coordinate == coordinate {
                            return Ok(component);
                        }
                        slot_index = (slot_index + 1) & mask;
                    }
                }
            }
        }
        let entry_index = self.entries.len();
        self.entries.push((coordinate, None));
        if self.slots.is_empty() {
            self.rehash(8);
        } else if self.entries.len() * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (coordinate_slot_hash(coordinate.0, coordinate.1) as usize) & mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some(entry_index);
        Err(entry_index)
    }

    fn finish_visit(&mut self, entry_index: usize, component: Option<PatternComponent>) {
        self.entries[entry_index].1 = component;
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry_index in self.slots.drain(..).flatten() {
            let (coordinate, _) = self.entries[entry_index];
            let mut slot_index = (coordinate_slot_hash(coordinate.0, coordinate.1) as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }
}

struct Query<'a> {
    program: &'a crate::source_state::TypedTrees,
    visited: VisitedComponentTable,
}

impl Query<'_> {
    fn read(&mut self, expression: ExpressionHandle) -> Option<PatternComponent> {
        let program = self.program;
        let table = &program.expression_table;
        if !table.expression_is_valid(expression) {
            return None;
        }
        let node = table.expression(expression);
        let direct = table.direct_pattern_component(expression)?;
        if let ExpressionNode::SavedSubject(saved) = node {
            self.program.saved_value_source(saved)?;
            return Some(if direct == PatternComponent::Case {
                direct
            } else {
                saved.component
            });
        }
        if direct == PatternComponent::Case {
            return Some(direct);
        }
        let source = match node {
            ExpressionNode::Name(name) => {
                if table.names_reserved_result(expression) {
                    return Some(PatternComponent::Fields);
                }
                let symbol = name.resolved_symbol()?;
                if self.program.symbols.get(symbol).kind != symbols::SymbolKind::Local {
                    return Some(PatternComponent::Fields);
                }
                let local = self.program.unique_local_data_for_symbol(symbol)?;
                if !local.role.is_runtime_binding() {
                    return None;
                }
                if !local.initial_value.is_valid() {
                    return Some(PatternComponent::Fields);
                }
                Some(local.initial_value)
            }
            ExpressionNode::Borrow(borrow) => Some(borrow.target),
            ExpressionNode::Cast(cast) => Some(cast.value),
            ExpressionNode::Match(_) => None,
            _ => return Some(PatternComponent::Fields),
        };
        if let Some(source) = source {
            if !table.expression_is_valid(source) {
                return None;
            }
            let leaf = match table.expression(source) {
                ExpressionNode::Borrow(_) | ExpressionNode::Cast(_) | ExpressionNode::Match(_) => {
                    false
                }
                ExpressionNode::Name(name) => {
                    name.resolved_symbol().is_none_or(|symbol| {
                        self.program.symbols.get(symbol).kind != symbols::SymbolKind::Local
                    }) || table.direct_pattern_component(source) == Some(PatternComponent::Case)
                }
                _ => true,
            };
            if leaf {
                return self.read(source);
            }
        }
        let coordinate = (expression.arena_index(), expression.generation());
        let entry_index = match self.visited.begin_visit(coordinate) {
            Ok(component) => return component,
            Err(entry_index) => entry_index,
        };
        let result = if let Some(source) = source {
            self.read(source)
        } else {
            let ExpressionNode::Match(dispatch) = node else {
                return None;
            };
            let mut selected = None;
            for arm in table.match_arms(dispatch.arms) {
                let component = self.read(arm.value)?;
                if selected.is_some_and(|prior| prior != component) {
                    return None;
                }
                selected = Some(component);
            }
            selected
        };
        self.visited.finish_visit(entry_index, result);
        result
    }
}

#[cfg(test)]
mod visited_component_table_tests {
    use super::{PatternComponent, VisitedComponentTable};

    #[test]
    fn visited_component_table_detects_cycles_updates_by_index_and_rehashes() {
        let mut table = VisitedComponentTable::default();
        let e0 = table.begin_visit((5, 1)).unwrap_err();
        // Re-visiting before completion yields None (cycle guard).
        assert_eq!(table.begin_visit((5, 1)), Ok(None));
        table.finish_visit(e0, Some(PatternComponent::Case));
        assert_eq!(table.begin_visit((5, 1)), Ok(Some(PatternComponent::Case)));

        for i in 1..30u32 {
            let idx = table.begin_visit((100 + i, 2)).unwrap_err();
            let comp = if i % 2 == 0 {
                Some(PatternComponent::Fields)
            } else {
                Some(PatternComponent::Case)
            };
            table.finish_visit(idx, comp);
            assert_eq!(table.begin_visit((100 + i, 2)), Ok(comp));
        }
        assert!(table.slots.len() >= 64);
        assert_eq!(table.begin_visit((5, 1)), Ok(Some(PatternComponent::Case)));
    }
}

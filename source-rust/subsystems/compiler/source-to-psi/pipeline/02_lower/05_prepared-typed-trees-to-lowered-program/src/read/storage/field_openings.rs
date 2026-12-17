//! Witnesses carried by a field use in its authored machine. Folding a body
//! retains that member and expression in SourceOrigin. The lowering that
//! materializes the operation supplies its actual structural place.
use crate::SourceOrigin;
use crate::body::{Regions, ValueType};
use crate::source_state::SourceNode;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::package_openings::PackageOpeningHandle;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FieldOpening {
    pub opening: PackageOpeningHandle,
    pub witnesses: Vec<StructuralTypeId>,
}

type FieldOpeningKey = (MachineId, u32, u32);

#[derive(Debug, Clone, Default)]
pub(crate) struct FieldOpenings {
    entries: Vec<(FieldOpeningKey, FieldOpening)>,
    slots: Vec<Option<usize>>,
}

impl FieldOpenings {
    const INLINE_LIMIT: usize = 16;

    fn key(member: MachineId, expression: ExpressionHandle) -> FieldOpeningKey {
        (member, expression.arena_index(), expression.generation())
    }

    fn key_hash(key: FieldOpeningKey) -> usize {
        let member_bits = key.0.get();
        let arena_bits = u64::from(key.1);
        let generation_bits = u64::from(key.2);
        let mut mixed =
            member_bits ^ (arena_bits << 17) ^ (generation_bits << 29) ^ (member_bits >> 13);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(*entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn find_entry_index(&self, key: FieldOpeningKey) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    // Frozen syntax keeps the authored range instead of a typed expression
    // handle. Each lowering uses just one key space, scoped to its machine.
    pub(crate) fn record_projection(
        &mut self,
        machine: MachineId,
        source: SourceOrigin,
        opening: FieldOpening,
    ) -> bool {
        let SourceOrigin::Authored(span) = source else {
            return false;
        };
        let (Ok(start), Ok(end)) = (u32::try_from(span.span.start), u32::try_from(span.span.end))
        else {
            return false;
        };
        self.record_key((machine, start, end), opening)
    }

    pub(crate) fn get(&self, machine: MachineId, source: SourceOrigin) -> Option<&FieldOpening> {
        if let SourceOrigin::Authored(span) = source {
            return self.get_key((
                machine,
                span.span.start.try_into().ok()?,
                span.span.end.try_into().ok()?,
            ));
        }
        let (_, SourceNode::Expression(expression)) = source.node()? else {
            return None;
        };
        self.get_key(Self::key(source.source_member()?, expression))
    }

    fn get_key(&self, key: FieldOpeningKey) -> Option<&FieldOpening> {
        self.find_entry_index(key)
            .map(|entry_index| &self.entries[entry_index].1)
    }

    fn record_consistent(
        &mut self,
        member: MachineId,
        expression: ExpressionHandle,
        opening: FieldOpening,
    ) -> bool {
        self.record_key(Self::key(member, expression), opening)
    }

    fn record_key(&mut self, key: FieldOpeningKey, opening: FieldOpening) -> bool {
        if self.slots.is_empty() {
            if let Some(entry_index) = self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key)
            {
                return self.entries[entry_index].1 == opening;
            }
            self.entries.push((key, opening));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index].0 == key {
                        return self.entries[entry_index].1 == opening;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((key, opening));
                    self.slots[slot_index] = Some(entry_index);
                    return true;
                }
            }
        }
    }
}

impl crate::read::Program<'_> {
    pub(in crate::read) fn opened_field_type(
        &mut self,
        id: MachineId,
        field: SymbolHandle,
        record: StructuralTypeId,
        regions: Regions,
        source: SourceOrigin,
    ) -> Checked<Option<ValueType>> {
        let Some((_, SourceNode::Expression(expression))) = source.node() else {
            return Ok(None);
        };
        let Some(projection) = self.typed.package_projection(expression).copied() else {
            return Ok(None);
        };
        if projection.field != field {
            return Err(crate::reject(
                id,
                source,
                "package projection changed its selected field",
            ));
        }
        let witness_entries = &self.typed.package_opening(projection.opening).witnesses;
        let mut witnesses = Vec::with_capacity(witness_entries.len());
        let mut rigid_parameters = Vec::with_capacity(witness_entries.len());
        for (_, witness) in witness_entries {
            let ValueType::Record(record, ..) = self.value_type(id, *witness)? else {
                return Err(crate::publication::identity(
                    id,
                    "opened witness lost its structural carrier",
                ));
            };
            let symbol = self
                .typed
                .type_reference_table
                .type_reference(*witness)
                .as_named_symbol()
                .ok_or_else(|| {
                    crate::reject(id, source, "opened witness lost its nominal binder")
                })?;
            rigid_parameters.push(symbol);
            witnesses.push(record);
        }
        let prepared = FieldOpening {
            opening: projection.opening,
            witnesses,
        };
        let member = source.source_member().ok_or_else(|| {
            crate::reject(id, source, "package projection lost its machine occurrence")
        })?;
        if !self
            .field_openings
            .record_consistent(member, expression, prepared)
        {
            return Err(crate::reject(
                id,
                source,
                "one projection has two opened field types",
            ));
        }
        // A projected Owner<S> carries this subject's fresh S, which is in
        // scope for the selected field just as a declaration binder is in
        // scope while reading its schema.
        let scope = std::sync::Arc::new(crate::source_state::SourceTypeScope {
            parent: Some(self.source_scope.clone()),
            substitutions: Vec::new(),
            rigid_parameters,
        });
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let value_type = self.value_type(id, projection.result_type);
        self.source_scope = outer;
        let value_type = value_type?;
        let substitution = self.field_regions(id, record, regions)?;
        Ok(Some(self.substitute(value_type, &substitution)))
    }
}

#[cfg(test)]
mod tests {
    use super::{FieldOpening, FieldOpenings};
    use crate::source_state::expression::ExpressionHandle;
    use crate::source_state::package_openings::PackageOpeningHandle;
    use semantic_vocabulary::{MachineId, StructuralTypeId};

    fn sample_opening(handle_index: u32, witness_id: u64) -> FieldOpening {
        FieldOpening {
            opening: PackageOpeningHandle::from_parts(handle_index, 1),
            witnesses: vec![StructuralTypeId::new(witness_id).unwrap()],
        }
    }

    #[test]
    fn field_openings_inline_spill_consistency_and_lookup() {
        let mut openings = FieldOpenings::default();
        assert!(openings.is_empty());

        let member_one = MachineId::new(1).unwrap();
        let member_two = MachineId::new(2).unwrap();
        let expr_five = ExpressionHandle::from_parts(5, 1);
        let first_opening = sample_opening(5, 105);

        assert!(openings.record_consistent(member_one, expr_five, first_opening.clone()));
        assert!(!openings.is_empty());
        assert!(openings.slots.is_empty());
        // Identical recording stays consistent; conflicting witness is rejected.
        assert!(openings.record_consistent(member_one, expr_five, first_opening.clone()));
        assert!(!openings.record_consistent(member_one, expr_five, sample_opening(5, 999)));

        // Spill past the 16-entry inline threshold in reverse order and trigger growth.
        for expr_index in (10u32..=90u32).rev() {
            let expr = ExpressionHandle::from_parts(expr_index, 1);
            assert!(openings.record_consistent(
                member_one,
                expr,
                sample_opening(expr_index, u64::from(expr_index) + 100),
            ));
        }
        assert!(!openings.slots.is_empty());

        // Consistency and conflict detection after spilling.
        let expr_forty = ExpressionHandle::from_parts(40, 1);
        assert!(openings.record_consistent(member_one, expr_forty, sample_opening(40, 140)));
        assert!(!openings.record_consistent(member_one, expr_forty, sample_opening(40, 999)));

        // Distinct member and distinct generation remain independent keys.
        assert!(openings.record_consistent(member_two, expr_forty, sample_opening(400, 240)));
        let expr_forty_gen2 = ExpressionHandle::from_parts(40, 2);
        assert!(openings.record_consistent(member_one, expr_forty_gen2, sample_opening(401, 340),));

        let cloned = openings.clone();
        assert_eq!(
            cloned.get_key(FieldOpenings::key(member_one, expr_five)),
            Some(&first_opening)
        );
        assert_eq!(
            cloned.get_key(FieldOpenings::key(member_one, expr_forty)),
            Some(&sample_opening(40, 140))
        );
        assert_eq!(
            cloned.get_key(FieldOpenings::key(member_two, expr_forty)),
            Some(&sample_opening(400, 240))
        );
        assert_eq!(
            cloned.get_key(FieldOpenings::key(member_one, expr_forty_gen2)),
            Some(&sample_opening(401, 340))
        );
        assert_eq!(
            cloned.get_key(FieldOpenings::key(
                member_one,
                ExpressionHandle::from_parts(999, 1)
            )),
            None
        );
    }
}

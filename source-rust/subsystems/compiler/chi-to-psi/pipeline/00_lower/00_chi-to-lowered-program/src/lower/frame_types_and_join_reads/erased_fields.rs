// Stage 05 erased fields keep the latest scalar term at each (place, field).
// Updating a term leaves the original row and its probe slot intact.
use semantic_vocabulary::{PlaceId, ScalarTerm, StructuralFieldId};

use crate::lower::index_slots::{IndexSlots, Probe};
use crate::lower::mix_lower_key_u64;

type FieldKey = (PlaceId, StructuralFieldId);

#[derive(Default)]
pub(in crate::lower) struct ErasedFieldIndexTable {
    entries: Vec<(FieldKey, ScalarTerm)>,
    slots: IndexSlots,
}

fn key_hash((place, field): FieldKey) -> usize {
    let field_bits = field.get();
    mix_lower_key_u64(place.get() ^ ((field_bits & 0xFFFF_FFFF) << 17) ^ (field_bits >> 11))
}

impl ErasedFieldIndexTable {
    fn find(&self, key: FieldKey) -> Probe {
        self.slots
            .find(&self.entries, || key_hash(key), |row| row.0 == key)
    }

    pub(in crate::lower) fn get(&self, key: &FieldKey) -> Option<&ScalarTerm> {
        match self.find(*key) {
            Probe::Found(row) => Some(&self.entries[row].1),
            Probe::Vacant(_) | Probe::Missing => None,
        }
    }

    pub(in crate::lower) fn insert(&mut self, key: FieldKey, term: ScalarTerm) {
        let location = self.find(key);
        if let Probe::Found(row) = location {
            self.entries[row].1 = term;
            return;
        }
        self.entries.push((key, term));
        self.slots
            .index_append(&self.entries, location, |row| key_hash(row.0));
    }
}

#[cfg(test)]
mod tests {
    use super::ErasedFieldIndexTable;
    use semantic_vocabulary::{PlaceId, ScalarTerm, ScalarType, StructuralFieldId, ValueId};

    fn term_for(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }

    #[test]
    fn overwriting_an_erased_field_keeps_its_row_across_growth() {
        let mut table = ErasedFieldIndexTable::default();
        let first_place = PlaceId::new(2).unwrap();
        let second_place = PlaceId::new(4).unwrap();
        let third_place = PlaceId::new(1).unwrap();
        let first_field = StructuralFieldId::new(1).unwrap();
        let second_field = StructuralFieldId::new(2).unwrap();

        table.insert((first_place, first_field), term_for(100));
        table.insert((second_place, second_field), term_for(200));
        table.insert((second_place, second_field), term_for(250));
        table.insert((third_place, first_field), term_for(50));
        table.insert((first_place, first_field), term_for(150));
        assert_eq!(table.slots.len(), 0);
        assert_eq!(table.get(&(third_place, first_field)), Some(&term_for(50)));
        assert_eq!(table.get(&(first_place, first_field)), Some(&term_for(150)));
        assert_eq!(
            table.get(&(second_place, second_field)),
            Some(&term_for(250))
        );

        // Spill past 16 entries in descending order and trigger growth.
        for place_number in (10u64..=90u64).rev() {
            table.insert(
                (PlaceId::new(place_number).unwrap(), first_field),
                term_for(place_number * 10),
            );
        }
        assert!(!table.slots.is_empty());
        let updated_place = PlaceId::new(42).unwrap();
        table.insert((updated_place, first_field), term_for(999));
        table.insert((updated_place, second_field), term_for(888));

        assert_eq!(table.get(&(first_place, first_field)), Some(&term_for(150)));
        assert_eq!(
            table.get(&(updated_place, first_field)),
            Some(&term_for(999))
        );
        assert_eq!(
            table.get(&(updated_place, second_field)),
            Some(&term_for(888))
        );
        assert_eq!(
            table.get(&(PlaceId::new(77).unwrap(), first_field)),
            Some(&term_for(770))
        );
        assert_eq!(table.get(&(PlaceId::new(999).unwrap(), first_field)), None);
    }

    #[test]
    fn replacing_the_last_row_before_growth_keeps_the_same_slots() {
        let mut table = ErasedFieldIndexTable::default();
        let field = StructuralFieldId::new(1).unwrap();
        for place in 1..=44 {
            table.insert((PlaceId::new(place).unwrap(), field), term_for(place));
        }
        let key = (PlaceId::new(44).unwrap(), field);
        let capacity = table.slots.len();
        table.insert(key, term_for(100));
        assert_eq!(table.slots.len(), capacity);
        table.insert((PlaceId::new(45).unwrap(), field), term_for(45));
        assert!(table.slots.len() > capacity);
        assert_eq!(table.get(&key), Some(&term_for(100)));
    }
}

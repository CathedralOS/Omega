//! Block-local value numbers for total scalar expressions. These keys never
//! denote memory, implicit state, exact arithmetic, or a trapping operation.
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedInstruction, SelectedInstructionKind as Kind, VirtualRegisterId,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    IndexedAddress,
    AddressOffset,
    Immediate,
    Add,
    Multiply,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Key {
    form: Form,
    payload: u64,
}

fn pair(left: u32, right: u32) -> u64 {
    u64::from(left) << 32 | u64::from(right)
}

impl Key {
    pub(crate) fn address(left: VirtualRegisterId, right: VirtualRegisterId) -> Self {
        Self {
            form: Form::IndexedAddress,
            payload: pair(left.0.min(right.0), left.0.max(right.0)),
        }
    }

    pub(crate) fn scalar(instruction: &SelectedInstruction) -> Option<Self> {
        let operands = instruction.operands.as_slice();
        let (destination, inputs) = operands.split_last()?;
        if destination.access != RegisterOperandAccess::Def
            || inputs
                .iter()
                .any(|operand| operand.access != RegisterOperandAccess::Use)
        {
            return None;
        }
        if let Kind::MaterializeI64 { value } = instruction.kind
            && inputs.is_empty()
        {
            return Some(Self {
                form: Form::Immediate,
                payload: super::emit_rows::integer_value_to_u64(value)?,
            });
        }
        if let Kind::AddressOffset { byte_offset } = instruction.kind
            && let [base] = inputs
        {
            return Some(Self {
                form: Form::AddressOffset,
                payload: pair(base.virtual_register.0, byte_offset),
            });
        }
        let [left, right] = inputs else {
            return None;
        };
        if !super::pure::always_total(instruction.kind) {
            return None;
        }
        let form = if instruction.kind == Kind::WrappingAddI64 {
            Form::Add
        } else if instruction.kind == Kind::WrappingMultiplyI64 {
            Form::Multiply
        } else if instruction.kind == Kind::BitwiseAndI64 {
            Form::And
        } else if instruction.kind == Kind::BitwiseOrI64 {
            Form::Or
        } else if instruction.kind == Kind::BitwiseXorI64 {
            Form::Xor
        } else {
            return None;
        };
        let left = left.virtual_register.0;
        let right = right.virtual_register.0;
        Some(Self {
            form,
            payload: pair(left.min(right), left.max(right)),
        })
    }

    fn hash(self) -> usize {
        let mixed = self.payload ^ (self.form as u64).wrapping_mul(0x9e3779b97f4a7c15);
        let product = (mixed ^ (mixed >> 32)).wrapping_mul(0xbf58476d1ce4e5b9);
        (product ^ (product >> 32)) as usize
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    key: Key,
    pub(crate) register: VirtualRegisterId,
    epoch: u32,
    pub(crate) position: usize,
}

const _: () = assert!(std::mem::size_of::<Entry>() <= 32);

/// The initial open-addressed table occupies 16 KiB. Grow for larger blocks
/// without evicting a live value. Only the epoch changes at a new region.
pub(crate) struct Numbers<'a> {
    slots: &'a mut Vec<Entry>,
    epoch: &'a mut u32,
    used: usize,
}

impl<'a> Numbers<'a> {
    const EMPTY: Entry = Entry {
        key: Key {
            form: Form::Immediate,
            payload: 0,
        },
        register: VirtualRegisterId(0),
        epoch: 0,
        position: 0,
    };
    pub(crate) fn new(slots: &'a mut Vec<Entry>, epoch: &'a mut u32) -> Self {
        let mut table = Self {
            slots,
            epoch,
            used: 0,
        };
        table.clear();
        table
    }
    pub(crate) fn clear(&mut self) {
        *self.epoch = self.epoch.wrapping_add(1);
        if *self.epoch == 0 {
            self.slots.fill(Self::EMPTY);
            *self.epoch = 1;
        }
        self.used = 0;
    }
    fn probe(&self, key: Key) -> usize {
        let mask = self.slots.len() - 1;
        let mut index = key.hash() & mask;
        while self.slots[index].epoch == *self.epoch && self.slots[index].key != key {
            index = (index + 1) & mask;
        }
        index
    }
    pub(crate) fn get(&self, key: Key) -> Option<Entry> {
        if self.used == 0 {
            return None;
        }
        let entry = self.slots[self.probe(key)];
        (entry.epoch == *self.epoch).then_some(entry)
    }
    pub(crate) fn record(&mut self, key: Key, register: VirtualRegisterId, position: usize) {
        if self.slots.is_empty() {
            self.slots.resize(512, Self::EMPTY);
        } else if self.used * 2 >= self.slots.len() {
            let new_len = self.slots.len() * 2;
            let old = std::mem::replace(self.slots, vec![Self::EMPTY; new_len]);
            for entry in old {
                if entry.epoch == *self.epoch {
                    let index = self.probe(entry.key);
                    self.slots[index] = entry;
                }
            }
        }
        let index = self.probe(key);
        if self.slots[index].epoch != *self.epoch {
            self.used += 1;
            self.slots[index] = Entry {
                key,
                register,
                position,
                epoch: *self.epoch,
            };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn numbers_preserve_collisions_and_reset_at_boundaries() {
        let mut storage = Vec::new();
        let mut epoch = 0;
        let mut numbers = Numbers::new(&mut storage, &mut epoch);
        for index in 0..1300 {
            numbers.record(
                Key::address(VirtualRegisterId(index), VirtualRegisterId(0)),
                VirtualRegisterId(index + 1),
                index as usize,
            );
        }
        for index in 0..1300 {
            let key = Key::address(VirtualRegisterId(0), VirtualRegisterId(index));
            assert_eq!(
                numbers.get(key).unwrap().register,
                VirtualRegisterId(index + 1)
            );
        }
        numbers.clear();
        assert!(
            numbers
                .get(Key::address(VirtualRegisterId(0), VirtualRegisterId(1)))
                .is_none()
        );
    }
}

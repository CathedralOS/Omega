// Per-invocation POSIX descriptor table. Each guest number is an index plus
// FIRST_GUEST_DESCRIPTOR. A failed close permanently retires that slot because
// the OS may already have reused the native descriptor.
use super::{TerminalEffectRejection, rejection};

const FIRST_GUEST_DESCRIPTOR: i32 = 3;

pub(super) enum NativeDescriptor {
    Open(i32),
    Uncertain, // Failed close may have retired the OS number; never let reuse revive a guest handle.
}

#[derive(Default)]
pub(super) struct GuestDescriptorTable {
    entries: Vec<Option<NativeDescriptor>>, // Indexed by `guest_fd - 3`; `None` is free, `Uncertain` stays tombstoned.
    first_free_slot: usize,                 // Lower bound for the lowest reusable slot index.
}

impl GuestDescriptorTable {
    fn slot_index(guest: i32) -> Option<usize> {
        guest
            .checked_sub(FIRST_GUEST_DESCRIPTOR)
            .and_then(|offset| usize::try_from(offset).ok())
    }

    pub(super) fn get(&self, guest: i32) -> Option<&NativeDescriptor> {
        Self::slot_index(guest)
            .and_then(|index| self.entries.get(index))
            .and_then(Option::as_ref)
    }

    pub(super) fn acquire(&mut self, native: i32) -> Result<i32, TerminalEffectRejection> {
        if native < 0 {
            return Err(rejection("cannot acquire a failed native descriptor"));
        }
        let index = self
            .entries
            .iter()
            .enumerate()
            .skip(self.first_free_slot)
            .find_map(|(index, slot)| slot.is_none().then_some(index))
            .unwrap_or(self.entries.len());
        let guest = i32::try_from(index)
            .ok()
            .and_then(|offset| offset.checked_add(FIRST_GUEST_DESCRIPTOR))
            .ok_or_else(|| rejection("guest filesystem descriptor namespace is exhausted"))?;
        let open = Some(NativeDescriptor::Open(native));
        if let Some(slot) = self.entries.get_mut(index) {
            *slot = open;
        } else {
            self.entries.push(open);
        }
        self.first_free_slot = index + 1;
        Ok(guest)
    }

    pub(super) fn close_succeeded(&mut self, guest: i32) {
        if let Some(slot_index) = Self::slot_index(guest)
            && let Some(slot @ Some(NativeDescriptor::Open(_))) = self.entries.get_mut(slot_index)
        {
            *slot = None;
            self.first_free_slot = self.first_free_slot.min(slot_index);
        }
    }

    pub(super) fn mark_uncertain(&mut self, guest: i32) {
        if let Some(slot @ Some(_)) =
            Self::slot_index(guest).and_then(|index| self.entries.get_mut(index))
        {
            *slot = Some(NativeDescriptor::Uncertain);
        }
    }

    #[cfg(test)]
    pub(super) fn insert_for_test(&mut self, guest: i32, state: NativeDescriptor) {
        let slot_index = Self::slot_index(guest).expect("test guest descriptor must be >= 3");
        let previous_length = self.entries.len();
        if slot_index >= previous_length {
            self.entries.resize_with(slot_index + 1, || None);
            if slot_index > previous_length {
                self.first_free_slot = self.first_free_slot.min(previous_length);
            }
        }
        self.entries[slot_index] = Some(state);
    }
}

#[cfg(test)]
mod tests {
    use super::{GuestDescriptorTable, NativeDescriptor};

    #[test]
    fn guest_descriptor_table_reuses_lowest_free_slot_and_skips_uncertain() {
        let mut table = GuestDescriptorTable::default();
        assert_eq!(table.acquire(40).unwrap(), 3);
        assert_eq!(table.acquire(41).unwrap(), 4);
        assert_eq!(table.acquire(42).unwrap(), 5);
        table.mark_uncertain(4);
        // A later close result cannot establish that this guest number is safe to reuse.
        table.close_succeeded(4);
        table.close_succeeded(3);
        assert_eq!(table.acquire(55).unwrap(), 3);
        assert_eq!(table.acquire(56).unwrap(), 6);
        assert!(matches!(table.get(4), Some(NativeDescriptor::Uncertain)));
        assert!(matches!(table.get(3), Some(NativeDescriptor::Open(55))));
    }

    #[test]
    fn failed_acquisition_preserves_the_first_available_number() {
        let mut table = GuestDescriptorTable::default();
        assert!(table.acquire(-1).is_err());
        assert_eq!(table.acquire(0).unwrap(), 3);
        assert!(matches!(table.get(3), Some(NativeDescriptor::Open(0))));
        assert!(table.get(i32::MIN).is_none());
        assert!(table.get(2).is_none());
        assert!(table.get(i32::MAX).is_none());
    }
}

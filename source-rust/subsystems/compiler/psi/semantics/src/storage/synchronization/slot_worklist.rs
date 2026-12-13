//! Visit each slot in a machine or type catalog once per synchronization query.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralTypeDeclaration;

// One bit per catalog row. Only words with pending work are linked, so a
// long chain never has to scan the catalog to find the next declaration.
#[derive(Clone, Copy, Default)]
struct WorklistWord {
    seen: u64,
    pending: u64,
    next: usize,
}

#[derive(Default)]
pub(super) struct SlotWorklist {
    inline: [WorklistWord; 4],
    overflow: Vec<WorklistWord>,
    // One-based word handle. Zero ends the list.
    head: usize,
}

impl SlotWorklist {
    fn word(&mut self, index: usize) -> &mut WorklistWord {
        if index < self.inline.len() {
            return &mut self.inline[index];
        }
        let offset = index - self.inline.len();
        if offset >= self.overflow.len() {
            self.overflow.resize(offset + 1, WorklistWord::default());
        }
        &mut self.overflow[offset]
    }

    /// Returns false only when the type is missing. A repeated edge is valid.
    pub(super) fn enqueue_type(
        &mut self,
        catalog: &[StructuralTypeDeclaration],
        identity: StructuralTypeId,
    ) -> bool {
        let Some(slot) = terminal_psi::types::structural_type_position(catalog, identity) else {
            return false;
        };
        self.enqueue_slot(slot);
        true
    }

    pub(super) fn enqueue_slot(&mut self, slot: usize) {
        let index = slot / 64;
        let bit = 1u64 << (slot % 64);
        let head = self.head;
        let word = self.word(index);
        if word.seen & bit != 0 {
            return;
        }
        word.seen |= bit;
        let was_empty = word.pending == 0;
        word.pending |= bit;
        if was_empty {
            word.next = head;
            self.head = index + 1;
        }
    }

    pub(super) fn pop(&mut self) -> Option<usize> {
        let index = self.head.checked_sub(1)?;
        let word = self.word(index);
        let slot = index * 64 + word.pending.trailing_zeros() as usize;
        word.pending &= word.pending - 1;
        if word.pending == 0 {
            self.head = word.next;
        }
        Some(slot)
    }
}

#[test]
fn worklist_relinks_drained_words_and_suppresses_duplicates() {
    let mut worklist = SlotWorklist::default();
    for slot in [0, 63, 64, 255, 256, 512, 64, 0] {
        worklist.enqueue_slot(slot);
    }
    assert_eq!(worklist.pop(), Some(512));
    worklist.enqueue_slot(512);
    worklist.enqueue_slot(513);
    assert_eq!(worklist.pop(), Some(513));
    assert_eq!(worklist.pop(), Some(256));
    assert_eq!(worklist.pop(), Some(255));
    assert_eq!(worklist.pop(), Some(64));
    assert_eq!(worklist.pop(), Some(0));
    assert_eq!(worklist.pop(), Some(63));
    assert_eq!(worklist.pop(), None);
}

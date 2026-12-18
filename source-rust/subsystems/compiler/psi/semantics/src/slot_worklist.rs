// Intrusive bitset worklist that visits each dense machine, type, or control-flow slot at most once per query without scanning empty words.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralTypeDeclaration;

// One bit per catalog row. Only words with pending work are linked, so a
// long chain never has to scan the catalog to find the next declaration.
#[derive(Clone, Copy, Default)]
struct WorklistWord {
    seen: u64, // Sticky visited bits; never cleared on pop so `contains_slot` survives draining.
    pending: u64, // Unpopped bits; word is linked into the intrusive list iff `pending != 0`.
    next: usize, // One-based index of the next pending word, or 0 for end-of-list.
}

#[derive(Default)]
pub(crate) struct SlotWorklist {
    inline: [WorklistWord; 4], // Covers slots 0..256 without heap allocation.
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
    pub(crate) fn enqueue_type(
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

    pub(crate) fn enqueue_slot(&mut self, slot: usize) {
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

    /// Membership survives popping. A query outside the allocated words
    /// must not grow the worklist.
    pub(crate) fn contains_slot(&self, slot: usize) -> bool {
        let index = slot / 64;
        let word = if index < self.inline.len() {
            &self.inline[index]
        } else if let Some(word) = self.overflow.get(index - self.inline.len()) {
            word
        } else {
            return false;
        };
        word.seen & (1u64 << (slot % 64)) != 0
    }

    pub(crate) fn pop(&mut self) -> Option<usize> {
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
    assert!(worklist.contains_slot(63));
    assert!(worklist.contains_slot(513));
    assert!(!worklist.contains_slot(1));
    assert!(!worklist.contains_slot(511));
    assert!(!worklist.contains_slot(usize::MAX));
}

//! Dense membership flags with an O(1) reset.
//!
//! `marks[id] == epoch` means `id` is marked. `clear` advances the epoch, so
//! every older stamp stops matching without touching the array. Stamp zero is
//! never a live epoch: fresh slots hold zero, and when the counter wraps the
//! array is zeroed and the epoch restarts at one. A stamp written 2^32 clears
//! ago therefore cannot read as marked.

/// Reusable set of dense `u32` IDs in `0..len()`.
#[derive(Debug, Clone)]
pub struct EpochMarks {
    marks: Vec<u32>,
    epoch: u32, // Never zero.
}

impl EpochMarks {
    pub fn new(slot_count: usize) -> Self {
        Self {
            marks: vec![0; slot_count],
            epoch: 1,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.marks.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.marks.is_empty()
    }

    /// Unmarks every ID.
    #[inline]
    pub fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.marks.fill(0);
            self.epoch = 1;
        }
    }

    /// Clears the set and makes `0..len` addressable, so one scratch set can
    /// serve machines of different sizes. Storage never shrinks.
    pub fn clear_and_resize(&mut self, slot_count: usize) {
        self.clear();
        if slot_count > self.marks.len() {
            self.marks.resize(slot_count, 0);
        }
    }

    /// Marks `id` and reports whether it was unmarked before.
    ///
    /// Panics when `id` is outside the set: dropping the mark would make a
    /// later `is_marked` answer wrong.
    #[inline]
    pub fn mark(&mut self, id: u32) -> bool {
        let slot = &mut self.marks[id as usize];
        let newly_marked = *slot != self.epoch;
        *slot = self.epoch;
        newly_marked
    }

    /// Whether `id` is marked. An ID outside the set is not.
    #[inline]
    pub fn is_marked(&self, id: u32) -> bool {
        self.marks
            .get(id as usize)
            .is_some_and(|&stamp| stamp == self.epoch)
    }
}

#[cfg(test)]
mod tests {
    use super::EpochMarks;

    #[test]
    fn marks_once_per_epoch_and_clears_without_writing_the_array() {
        let mut marks = EpochMarks::new(4);
        assert!((0..4).all(|id| !marks.is_marked(id)));
        assert!(marks.mark(2));
        assert!(!marks.mark(2));
        assert!(marks.is_marked(2) && !marks.is_marked(1));
        let stamps = marks.marks.clone();
        marks.clear();
        assert_eq!(marks.marks, stamps);
        assert!(!marks.is_marked(2));
        assert!(marks.mark(2));
    }

    #[test]
    fn wrapping_epoch_never_revives_an_old_stamp() {
        let mut marks = EpochMarks::new(3);
        assert!(marks.mark(0)); // Stamped with epoch 1, the value reused after the wrap.
        marks.epoch = u32::MAX;
        assert!(marks.mark(1));
        marks.clear();
        assert_eq!(marks.epoch, 1);
        assert!((0..3).all(|id| !marks.is_marked(id)));
        assert!(marks.mark(0) && marks.mark(1));
    }

    #[test]
    fn resizing_keeps_new_and_old_slots_unmarked() {
        let mut marks = EpochMarks::new(1);
        marks.mark(0);
        marks.clear_and_resize(3);
        assert_eq!(marks.len(), 3);
        assert!((0..3).all(|id| !marks.is_marked(id)));
        marks.mark(2);
        marks.clear_and_resize(1);
        assert_eq!(marks.len(), 3);
        assert!(!marks.is_marked(2));
    }

    #[test]
    fn reading_outside_the_set_is_unmarked() {
        assert!(!EpochMarks::new(2).is_marked(2));
        assert!(!EpochMarks::new(0).is_marked(u32::MAX));
        assert!(EpochMarks::new(0).is_empty());
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn marking_outside_the_set_panics() {
        EpochMarks::new(2).mark(2);
    }
}

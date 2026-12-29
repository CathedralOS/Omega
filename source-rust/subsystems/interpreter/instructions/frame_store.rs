// Intrusive `u32`-indexed call-frame arena shared by the active stack and
// parked caller-owned activations.
//
// A reference into an interpreted frame records its slot index ("home") and
// keeps that slot while a caller-owned activation is parked. Active and parked
// frames live in the same `Vec<Slot<T>>` with compact `u32` parent links:
// `push` saves the active frame into `slots[current]` and links a fresh or
// recycled slot as the new `current`; `pop` returns the finished slot to an
// intrusive free list threaded through `Slot::caller` (terminated by
// `NO_SLOT`). `park(root, leaf)` detaches the chain from `root` to `current`
// by saving `leaf` into `slots[current]`, clearing `slots[root].caller` to
// `NO_SLOT`, and restoring `root`'s caller in O(1) without relocating any
// frame or copying a continuation. `enter_parked` splices that chain back onto
// the current frame by updating a single `caller` link.

// Scope boundary: this arena owns only frame-slot identity, parent links, and
// free-list recycling. Frame contents (`SuspendedCall`) and storage accounting
// leases are owned by `instructions/execution/state.rs` and
// `instructions/calls/frames.rs`.

const NO_SLOT: u32 = u32::MAX; // Sentinel for "no caller" (root of an active or parked chain) and end of free list.

#[inline]
fn slot_index(index: usize) -> u32 {
    let slot = u32::try_from(index).expect("frame slot index fits in u32");
    assert_ne!(
        slot, NO_SLOT,
        "frame slot index collides with NO_SLOT sentinel"
    );
    slot
}

#[derive(Debug)]
pub(crate) struct ParkedFrames {
    root: u32, // Outermost slot of the detached chain; its `caller` is `NO_SLOT` while parked.
    leaf: u32, // Innermost slot of the detached chain; its `saved` holds the suspended leaf frame.
}

impl ParkedFrames {
    pub(crate) fn root(&self) -> usize {
        self.root as usize
    }
}

struct Slot<T> {
    caller: u32, // Parent slot index while live, `NO_SLOT` at chain roots, or next free slot when vacant.
    next_changed: u32, // Independent of the free list so pending homes survive reuse.
    saved: Option<T>, // `None` for the currently executing frame (held in `TerminalExecution`) and for vacant slots.
}

/// The currently executing frame lives in the interpreter's registers. Its
/// slot already names its storage when an operation first takes a reference.
/// Vacant slots link to the next vacancy using their otherwise unused caller.
pub(crate) struct Frames<T> {
    slots: Vec<Slot<T>>, // Arena of active, parked, and vacant slots; never shrunk so slot indices stay stable.
    current: u32,        // Slot reserved for the active frame (`0` before the first `push`).
    changed_head: u32,
    changed_tail: u32,
    vacant: u32, // Head of the intrusive free list threaded through `Slot::caller`, or `NO_SLOT`.
}

impl<T> Frames<T> {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            current: 0,
            changed_head: NO_SLOT,
            changed_tail: NO_SLOT,
            vacant: NO_SLOT,
        }
    }

    #[inline(always)]
    pub(crate) fn has_changed_slots(&self) -> bool {
        self.changed_head != NO_SLOT
    }

    // Loan sets stay attached to suspended and parked frames. Only a
    // changed slot needs to publish new bindings at the next transfer.
    pub(crate) fn take_changed_slot(&mut self) -> Option<usize> {
        let home = self.changed_head;
        if home == NO_SLOT {
            return None;
        }
        self.changed_head = std::mem::replace(&mut self.slots[home as usize].next_changed, NO_SLOT);
        if self.changed_head == NO_SLOT {
            self.changed_tail = NO_SLOT;
        }
        Some(home as usize)
    }

    // Storage transfer observes the final bindings at each home. Keep only
    // its first pending notification, including across pop/push and parking.
    #[inline]
    fn mark_changed(&mut self, home: u32) {
        if self.changed_tail == home || self.slots[home as usize].next_changed != NO_SLOT {
            return;
        }
        if self.changed_tail == NO_SLOT {
            self.changed_head = home;
        } else {
            self.slots[self.changed_tail as usize].next_changed = home;
        }
        self.changed_tail = home;
    }

    pub(crate) fn current(&self) -> usize {
        self.current as usize
    }

    fn caller_slot(&self) -> Option<u32> {
        let caller = self.slots.get(self.current as usize)?.caller;
        (caller != NO_SLOT).then_some(caller)
    }

    fn caller(&self) -> Option<usize> {
        self.caller_slot().map(|slot| slot as usize)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.caller_slot().is_none()
    }

    pub(crate) fn last(&self) -> Option<&T> {
        self.get(self.caller()?)
    }

    pub(crate) fn last_mut(&mut self) -> Option<&mut T> {
        self.get_mut(self.caller()?)
    }

    pub(crate) fn get(&self, home: usize) -> Option<&T> {
        self.slots.get(home)?.saved.as_ref()
    }

    pub(crate) fn get_mut(&mut self, home: usize) -> Option<&mut T> {
        self.get(home)?;
        self.mark_changed(slot_index(home));
        self.slots[home].saved.as_mut()
    }

    pub(crate) fn stored(&self) -> impl Iterator<Item = (usize, &T)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(id, slot)| Some((id, slot.saved.as_ref()?)))
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &T> {
        self.stored().map(|(_, frame)| frame)
    }

    /// From the immediate caller to the current activation's outermost caller.
    pub(crate) fn callers(&self) -> impl Iterator<Item = &T> {
        std::iter::successors(self.caller_slot(), |&id| {
            let caller = self.slots[id as usize].caller;
            (caller != NO_SLOT).then_some(caller)
        })
        .map(|id| {
            self.slots[id as usize]
                .saved
                .as_ref()
                .expect("an active caller has a saved frame")
        })
    }

    #[inline]
    fn push_inner(&mut self, caller: T, mark_caller_changed: bool) {
        if self.slots.is_empty() {
            self.slots.push(Slot {
                caller: NO_SLOT,
                next_changed: NO_SLOT,
                saved: None,
            });
        }
        if mark_caller_changed {
            self.mark_changed(self.current);
        }
        self.slots[self.current as usize].saved = Some(caller);
        self.current = if self.vacant != NO_SLOT {
            let free = self.vacant;
            self.vacant = self.slots[free as usize].caller;
            self.slots[free as usize].caller = self.current;
            free
        } else {
            let index = slot_index(self.slots.len());
            self.slots.push(Slot {
                caller: self.current,
                next_changed: NO_SLOT,
                saved: None,
            });
            index
        };
    }

    pub(crate) fn push(&mut self, caller: T) {
        self.push_inner(caller, true);
    }

    /// Push a caller frame whose published `StorageLifetimes` loan set is
    /// already synchronized and unchanged by the call boundary.
    #[inline]
    pub(crate) fn push_unchanged(&mut self, caller: T) {
        self.push_inner(caller, false);
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        let caller = self.caller_slot()?;
        self.mark_changed(self.current);
        let finished = self.current;
        self.current = caller;
        self.slots[finished as usize].caller = std::mem::replace(&mut self.vacant, finished);
        self.slots[caller as usize].saved.take()
    }

    /// Pop a finished callee slot that was never registered in
    /// `StorageLifetimes::frames` and performed no allocation transfers.
    #[inline]
    pub(crate) fn pop_unchanged(&mut self) -> Option<T> {
        let caller = self.caller_slot()?;
        let finished = self.current;
        self.current = caller;
        self.slots[finished as usize].caller = std::mem::replace(&mut self.vacant, finished);
        self.slots[caller as usize].saved.take()
    }

    pub(crate) fn park(&mut self, root: usize, leaf: T) -> Option<(T, ParkedFrames)> {
        let root_slot = u32::try_from(root).ok().filter(|&slot| slot != NO_SLOT)?;
        let caller = self
            .slots
            .get(root)
            .and_then(|slot| (slot.caller != NO_SLOT).then_some(slot.caller))?;
        if !std::iter::successors(Some(self.current), |&id| {
            let next = self.slots[id as usize].caller;
            (next != NO_SLOT).then_some(next)
        })
        .any(|id| id == root_slot)
        {
            return None;
        }
        let outer = self.slots[caller as usize].saved.take()?;
        let parked = ParkedFrames {
            root: root_slot,
            leaf: self.current,
        };
        self.mark_changed(self.current);
        self.slots[self.current as usize].saved = Some(leaf);
        self.slots[root].caller = NO_SLOT;
        self.current = caller;
        Some((outer, parked))
    }

    pub(crate) fn parked_homes(&self, parked: &ParkedFrames) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(Some(parked.leaf), |&home| {
            let caller = self.slots[home as usize].caller;
            (caller != NO_SLOT).then_some(caller)
        })
        .map(|home| home as usize)
    }

    pub(crate) fn enter_parked(&mut self, caller: T, parked: ParkedFrames) -> Option<T> {
        if self.slots.get(parked.root as usize)?.caller != NO_SLOT {
            return None;
        }
        let worker = self.slots.get_mut(parked.leaf as usize)?.saved.take()?;
        self.mark_changed(self.current);
        self.slots[self.current as usize].saved = Some(caller);
        self.slots[parked.root as usize].caller = self.current;
        self.current = parked.leaf;
        Some(worker)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_store_links_stay_compact_u32() {
        assert_eq!(std::mem::size_of::<ParkedFrames>(), 8);
        assert_eq!(std::mem::size_of::<Slot<u32>>(), 16);
    }

    #[test]
    fn changed_homes_are_queued_once_until_consumed() {
        let mut frames = Frames::new();
        for value in 0..100 {
            frames.push(value);
            frames.push(value + 1);
            *frames.get_mut(0).unwrap() += 1;
            assert_eq!(frames.pop(), Some(value + 1));
            assert_eq!(frames.pop(), Some(value + 1));
        }
        assert_eq!(frames.take_changed_slot(), Some(0));
        frames.push(42);
        assert_eq!(frames.take_changed_slot(), Some(1));
        assert_eq!(frames.take_changed_slot(), Some(2));
        assert_eq!(frames.take_changed_slot(), Some(0));
        assert_eq!(frames.take_changed_slot(), None);
        frames.pop();
        assert_eq!(frames.take_changed_slot(), Some(1));
        assert!(!frames.has_changed_slots());
    }

    #[test]
    fn parked_frames_keep_their_homes_when_other_workers_reuse_the_call_depth() {
        let mut frames = Frames::new();
        let parent = frames.current();
        frames.push("parent");
        let first = frames.current();
        frames.push("first worker");
        let nested = frames.current();
        let (restored, parked) = frames.park(first, "nested call").unwrap();
        assert_eq!(restored, "parent");
        assert_eq!(frames.current(), parent);
        frames.push("parent");
        assert_ne!(frames.current(), first);
        assert_ne!(frames.current(), nested);
        assert_eq!(frames.get(first), Some(&"first worker"));
        assert_eq!(frames.get(nested), Some(&"nested call"));
        assert_eq!(frames.pop(), Some("parent"));
        frames.push("parent");
        assert_eq!(
            frames.enter_parked("new caller", parked),
            Some("nested call")
        );
        assert_eq!(frames.current(), nested);
        assert_eq!(
            frames.callers().copied().collect::<Vec<_>>(),
            ["first worker", "new caller", "parent"]
        );
        assert_eq!(frames.pop(), Some("first worker"));
        assert_eq!(frames.current(), first);
        assert_eq!(frames.pop(), Some("new caller"));
        assert_eq!(frames.pop(), Some("parent"));
    }
}

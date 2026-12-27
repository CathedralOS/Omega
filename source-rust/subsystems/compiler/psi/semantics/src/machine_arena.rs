// Reusable thread-local flat POD arenas (`MachineSemanticArena`) shared across
// per-machine semantic passes (`plain_affine`, `descriptors::dataflow`,
// `synchronization::linear`, `proofs::membership_facts`, and
// `control_graph::dominance`).
//
// Each pass leases a warm arena via `ArenaLease<T>` (popping from a small
// thread-local stack of pre-allocated arenas, resetting every slab to
// `offset = 0` while preserving capacity, and returning it on drop after
// trimming extreme outlier capacities). Popping from a stack rather than
// holding a `RefMut` across the pass makes nested or re-entrant semantic calls
// safe with zero locks, zero atomics, zero `unsafe`, and zero steady-state
// page faults.

use std::cell::RefCell;
use std::ops::{Deref, DerefMut};
use std::thread::LocalKey;

/// Maximum number of warm arenas retained per worker thread for a given pass.
/// Non-recursive passes keep 1; recursive passes (such as descriptor dataflow
/// across call depth) keep up to 8 warm frames without leaking outliers.
const MAX_POOLED_ARENAS: usize = 8;

/// Contract implemented by every per-machine flat POD arena managed by
/// `MachineSemanticArena`.
pub(crate) trait ReusableArena: Default + 'static {
    /// Reset all logical cursors and lengths to zero while retaining warm
    /// backing allocations (`offset = 0`).
    fn reset(&mut self);

    /// Release only extreme outlier allocations after an unusually large
    /// machine finishes so worker threads keep a bounded L2/L3 footprint.
    fn trim_oversized(&mut self);
}

/// RAII lease of a thread-local `ReusableArena`. Returns the arena to its pool
/// on drop (including unwinds) after trimming extreme outlier buffers.
pub(crate) struct ArenaLease<T: ReusableArena> {
    pool: &'static LocalKey<RefCell<Vec<T>>>,
    arena: Option<T>,
}

impl<T: ReusableArena> ArenaLease<T> {
    pub(crate) fn acquire(pool: &'static LocalKey<RefCell<Vec<T>>>) -> Self {
        let mut arena = pool
            .try_with(|stack| stack.borrow_mut().pop())
            .ok()
            .flatten()
            .unwrap_or_default();
        arena.reset();
        Self {
            pool,
            arena: Some(arena),
        }
    }
}

impl<T: ReusableArena> Deref for ArenaLease<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.arena.as_ref().expect("active arena lease")
    }
}

impl<T: ReusableArena> DerefMut for ArenaLease<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.arena.as_mut().expect("active arena lease")
    }
}

impl<T: ReusableArena> Drop for ArenaLease<T> {
    fn drop(&mut self) {
        let Some(mut arena) = self.arena.take() else {
            return;
        };
        arena.trim_oversized();
        let _ = self.pool.try_with(|stack| {
            let mut stack = stack.borrow_mut();
            if stack.len() < MAX_POOLED_ARENAS {
                stack.push(arena);
            }
        });
    }
}

/// Reusable flat POD scratch buffers for Cooper-Harvey-Kennedy immediate
/// dominators and dominance-interval forest construction.
#[derive(Default)]
pub(crate) struct DominanceScratch {
    pub(crate) positions: Vec<u32>,
    pub(crate) immediate: Vec<u32>,
    pub(crate) first_child: Vec<u32>,
    pub(crate) next_sibling: Vec<u32>,
    pub(crate) pending: Vec<(u32, u32)>,
}

const DOMINANCE_RETENTION_LIMIT: usize = 16_384;

impl ReusableArena for DominanceScratch {
    fn reset(&mut self) {
        self.positions.clear();
        self.immediate.clear();
        self.first_child.clear();
        self.next_sibling.clear();
        self.pending.clear();
    }

    fn trim_oversized(&mut self) {
        self.reset();
        if self.positions.capacity() > DOMINANCE_RETENTION_LIMIT {
            self.positions = Vec::new();
        }
        if self.immediate.capacity() > DOMINANCE_RETENTION_LIMIT {
            self.immediate = Vec::new();
        }
        if self.first_child.capacity() > DOMINANCE_RETENTION_LIMIT {
            self.first_child = Vec::new();
        }
        if self.next_sibling.capacity() > DOMINANCE_RETENTION_LIMIT {
            self.next_sibling = Vec::new();
        }
        if self.pending.capacity() > DOMINANCE_RETENTION_LIMIT {
            self.pending = Vec::new();
        }
    }
}

thread_local! {
    static DOMINANCE_POOL: RefCell<Vec<DominanceScratch>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = DOMINANCE_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

/// Entry point for leasing thread-local flat POD arenas across per-machine
/// semantic passes.
pub(crate) struct MachineSemanticArena;

impl MachineSemanticArena {
    #[inline]
    pub(crate) fn acquire_dominance() -> ArenaLease<DominanceScratch> {
        ArenaLease::acquire(&DOMINANCE_POOL)
    }

    #[inline]
    pub(crate) fn acquire<T: ReusableArena>(
        pool: &'static LocalKey<RefCell<Vec<T>>>,
    ) -> ArenaLease<T> {
        ArenaLease::acquire(pool)
    }
}

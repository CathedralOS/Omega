use std::hash::BuildHasher;

use symbols::SymbolHandle;

type SymbolPairs = [(SymbolHandle, SymbolHandle)];

#[derive(Debug, Default)]
struct IndexedPairs {
    pairs: Vec<(SymbolHandle, SymbolHandle)>,
    /// Open-addressed linear-probing buckets storing `pair_index as u32` or `u32::MAX` for empty.
    buckets: Vec<u32>,
}

impl IndexedPairs {
    const EMPTY: u32 = u32::MAX;
    const LINEAR_SCAN_THRESHOLD: usize = 8;

    #[inline]
    fn hash_symbol(symbol: SymbolHandle) -> usize {
        arena::BuildIndexHasher.hash_one(symbol) as usize
    }

    fn get(&self, source: SymbolHandle) -> Option<SymbolHandle> {
        if self.buckets.is_empty() {
            return self
                .pairs
                .iter()
                .find_map(|&(existing, target)| (existing == source).then_some(target));
        }
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_symbol(source) & mask;
        loop {
            let pair_index = self.buckets[bucket_index];
            if pair_index == Self::EMPTY {
                return None;
            }
            let (existing, target) = self.pairs[pair_index as usize];
            if existing == source {
                return Some(target);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn insert(&mut self, source: SymbolHandle, target: SymbolHandle) -> Option<SymbolHandle> {
        if self.buckets.is_empty() {
            if let Some(existing_target) =
                self.pairs.iter().find_map(|&(existing, existing_target)| {
                    (existing == source).then_some(existing_target)
                })
            {
                return Some(existing_target);
            }
            if self.pairs.len() < Self::LINEAR_SCAN_THRESHOLD {
                self.pairs.push((source, target));
                return None;
            }
            self.grow();
        } else if (self.pairs.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_symbol(source) & mask;
        loop {
            let pair_index = self.buckets[bucket_index];
            if pair_index == Self::EMPTY {
                let pair_index =
                    u32::try_from(self.pairs.len()).expect("symbol rebinding overflow");
                self.pairs.push((source, target));
                self.buckets[bucket_index] = pair_index;
                return None;
            }
            let (existing, existing_target) = self.pairs[pair_index as usize];
            if existing == source {
                return Some(existing_target);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let new_capacity = (self.buckets.len() * 2).max(16);
        let mut new_buckets = vec![Self::EMPTY; new_capacity];
        let mask = new_capacity - 1;
        for (pair_index, &(source, _)) in self.pairs.iter().enumerate() {
            let mut bucket_index = Self::hash_symbol(source) & mask;
            while new_buckets[bucket_index] != Self::EMPTY {
                bucket_index = (bucket_index + 1) & mask;
            }
            new_buckets[bucket_index] = pair_index as u32;
        }
        self.buckets = new_buckets;
    }
}

/// Prepared lookup for the same structural execution/authored association.
/// Copied symbols are a sparse subset of the retained program: index only
/// those pairs, without allocating from its full symbol-number range.
/// Pair order remains explicit; hashing never chooses declaration order.
#[derive(Debug, Default)]
pub struct PreparedSymbolRebinding {
    execution: IndexedPairs,
    authored: IndexedPairs,
}

impl PreparedSymbolRebinding {
    pub fn insert_execution(
        &mut self,
        source: SymbolHandle,
        target: SymbolHandle,
    ) -> Option<SymbolHandle> {
        self.execution.insert(source, target)
    }

    pub fn insert_authored(
        &mut self,
        source: SymbolHandle,
        target: SymbolHandle,
    ) -> Option<SymbolHandle> {
        self.authored.insert(source, target)
    }

    pub fn execution_symbol(&self, source: SymbolHandle) -> Option<SymbolHandle> {
        self.execution.get(source)
    }

    pub fn rebinding(&self) -> SymbolRebinding<'_> {
        SymbolRebinding {
            execution: Pairs::Indexed(&self.execution),
            authored: Pairs::Indexed(&self.authored),
        }
    }
}

#[derive(Clone, Copy)]
enum Pairs<'scope> {
    Borrowed(&'scope SymbolPairs),
    Indexed(&'scope IndexedPairs),
}

impl<'scope> Pairs<'scope> {
    fn lookup(self, source: SymbolHandle) -> Option<SymbolHandle> {
        match self {
            Self::Borrowed(pairs) => pairs
                .iter()
                .find_map(|(old, new)| (*old == source).then_some(*new)),
            Self::Indexed(pairs) => pairs.get(source),
        }
    }

    fn ordered(self) -> &'scope SymbolPairs {
        match self {
            Self::Borrowed(pairs) => pairs,
            Self::Indexed(pairs) => &pairs.pairs,
        }
    }
}

#[derive(Clone, Copy)]
pub struct SymbolRebinding<'scope> {
    execution: Pairs<'scope>,
    authored: Pairs<'scope>,
}

impl<'scope> SymbolRebinding<'scope> {
    pub fn new(execution: &'scope SymbolPairs, authored: &'scope SymbolPairs) -> Self {
        Self {
            execution: Pairs::Borrowed(execution),
            authored: Pairs::Borrowed(authored),
        }
    }

    pub fn lookup(self, source: SymbolHandle) -> Option<SymbolHandle> {
        self.execution.lookup(source)
    }

    pub(crate) fn execution(self) -> Self {
        Self {
            execution: self.execution,
            authored: self.execution,
        }
    }

    pub fn authored(self) -> Self {
        Self {
            execution: self.authored,
            authored: self.authored,
        }
    }
}

impl<'scope> From<&'scope SymbolPairs> for SymbolRebinding<'scope> {
    fn from(symbols: &'scope SymbolPairs) -> Self {
        Self::new(symbols, symbols)
    }
}

impl<'scope> From<&'scope Vec<(SymbolHandle, SymbolHandle)>> for SymbolRebinding<'scope> {
    fn from(symbols: &'scope Vec<(SymbolHandle, SymbolHandle)>) -> Self {
        Self::from(symbols.as_slice())
    }
}

impl<'scope, const N: usize> From<&'scope [(SymbolHandle, SymbolHandle); N]>
    for SymbolRebinding<'scope>
{
    fn from(symbols: &'scope [(SymbolHandle, SymbolHandle); N]) -> Self {
        Self::from(symbols.as_slice())
    }
}

impl std::ops::Deref for SymbolRebinding<'_> {
    type Target = SymbolPairs;
    fn deref(&self) -> &Self::Target {
        self.execution.ordered()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prepared_rebinding_preserves_scope_order_and_first_match() {
        let declaration = SymbolHandle::from_arena_index(7);
        let formal = SymbolHandle::from_arena_index(9);
        let copied_declaration = SymbolHandle::from_arena_index(17);
        let copied_formal = SymbolHandle::from_arena_index(19);
        let mut prepared = PreparedSymbolRebinding::default();
        assert!(
            prepared
                .insert_execution(declaration, copied_declaration)
                .is_none()
        );
        assert!(prepared.insert_execution(formal, copied_formal).is_none());
        assert!(prepared.insert_authored(formal, copied_formal).is_none());
        assert_eq!(
            prepared.insert_execution(declaration, copied_formal),
            Some(copied_declaration)
        );
        let view = prepared.rebinding();
        assert_eq!(
            crate::source_state::remapped(declaration, view),
            copied_declaration
        );
        assert_eq!(
            crate::source_state::remapped(declaration, view.authored()),
            declaration
        );
        assert_eq!(
            crate::source_state::remapped(formal, view.authored()),
            copied_formal
        );
        let external = SymbolHandle::from_arena_index(1_000_000);
        assert_eq!(crate::source_state::remapped(external, view), external);
        assert_eq!(
            view.iter().copied().collect::<Vec<_>>(),
            [(declaration, copied_declaration), (formal, copied_formal)]
        );
    }

    #[test]
    fn prepared_rebinding_delays_bucket_allocation_until_threshold_and_rehashes() {
        let mut prepared = PreparedSymbolRebinding::default();
        for idx in 1..=IndexedPairs::LINEAR_SCAN_THRESHOLD as u32 {
            let src = SymbolHandle::from_arena_index(idx);
            let dst = SymbolHandle::from_arena_index(idx + 100);
            assert!(prepared.insert_execution(src, dst).is_none());
            assert!(prepared.execution.buckets.is_empty());
            assert_eq!(prepared.execution_symbol(src), Some(dst));
        }
        // Duplicate insert below threshold preserves first match without allocating buckets.
        assert_eq!(
            prepared.insert_execution(
                SymbolHandle::from_arena_index(3),
                SymbolHandle::from_arena_index(999),
            ),
            Some(SymbolHandle::from_arena_index(103))
        );
        assert!(prepared.execution.buckets.is_empty());

        // Inserting past threshold promotes to indexed buckets and preserves all entries.
        for idx in (IndexedPairs::LINEAR_SCAN_THRESHOLD as u32 + 1)..=16 {
            let src = SymbolHandle::from_arena_index(idx);
            let dst = SymbolHandle::from_arena_index(idx + 100);
            assert!(prepared.insert_execution(src, dst).is_none());
        }
        assert!(!prepared.execution.buckets.is_empty());
        for idx in 1..=16u32 {
            assert_eq!(
                prepared.execution_symbol(SymbolHandle::from_arena_index(idx)),
                Some(SymbolHandle::from_arena_index(idx + 100))
            );
        }
        assert_eq!(
            prepared.insert_execution(
                SymbolHandle::from_arena_index(1),
                SymbolHandle::from_arena_index(999),
            ),
            Some(SymbolHandle::from_arena_index(101))
        );
        assert_eq!(
            prepared.execution_symbol(SymbolHandle::from_arena_index(99)),
            None
        );
    }
}

use super::{FLAT_SMALL_SET_INLINE, FlatKey, FlatSmallSet, Term, TermArena, TermHandle};

impl TermArena {
    #[inline]
    pub(super) fn raw_binding_summary(&self, term: TermHandle) -> Option<(u32, bool, bool)> {
        let entry_index = term.arena_index() as usize;
        let base_len = self.base_len as usize;
        let entry = if entry_index <= base_len {
            *self.base.as_ref()?.binding_requirements.get(entry_index)?
        } else {
            *self.binding_requirements.get(entry_index - base_len)?
        };
        entry.for_generation(term.generation())
    }

    #[inline]
    fn binding_summary(&self, term: TermHandle) -> Option<(u32, bool, bool)> {
        // `TermArena` never frees slots, and `binding_requirements[0]` is `NONE`,
        // so `entry.valid && entry.generation == term.generation()` already
        // authenticates the complete handle without touching `terms`.
        let summary = self.raw_binding_summary(term)?;
        debug_assert!(self.try_node(term).is_some());
        Some(summary)
    }

    #[inline]
    pub(crate) fn required_bindings(&self, term: TermHandle) -> Option<u32> {
        self.binding_summary(term).map(|(required, _, _)| required)
    }

    #[inline]
    pub(crate) fn has_level_params(&self, term: TermHandle) -> Option<bool> {
        self.binding_summary(term)
            .map(|(_, has_params, _)| has_params)
    }

    #[inline]
    pub(crate) fn has_constants(&self, term: TermHandle) -> Option<bool> {
        self.binding_summary(term)
            .map(|(_, _, has_constants)| has_constants)
    }

    /// Skip the tree walk when the constructor's recorded bound rules out this
    /// variable. Terms without a usable bound need the full scan.
    pub fn contains_free_variable(&self, term: TermHandle, index: u32) -> bool {
        if self
            .required_bindings(term)
            .is_some_and(|required| required <= index)
        {
            return false;
        }
        let mut inline_stack = [(TermHandle::invalid(), 0u32); 16];
        inline_stack[0] = (term, index);
        let mut inline_len = 1usize;
        let mut overflow = Vec::new();
        while let Some((term, index)) = if !overflow.is_empty() {
            overflow.pop()
        } else if inline_len > 0 {
            inline_len -= 1;
            Some(inline_stack[inline_len])
        } else {
            None
        } {
            let node = self.node(term);
            if let Term::Variable(position) = node {
                if *position == index {
                    return true;
                }
                continue;
            }
            for (child, binders) in node.subterms().iter().rev() {
                if let Some(nested) = index.checked_add(binders)
                    && !self
                        .required_bindings(child)
                        .is_some_and(|required| required <= nested)
                {
                    if inline_len < inline_stack.len() && overflow.is_empty() {
                        inline_stack[inline_len] = (child, nested);
                        inline_len += 1;
                    } else {
                        overflow.push((child, nested));
                    }
                }
            }
        }
        false
    }

    pub fn get(&self, handle: TermHandle) -> Term {
        self.node(handle).clone()
    }

    #[inline]
    pub fn get_ref(&self, handle: TermHandle) -> &Term {
        self.node(handle)
    }

    #[cold]
    #[inline(never)]
    fn stale_prefix_handle(handle: TermHandle) -> ! {
        panic!(
            "stale TermHandle in frozen prefix: index={}, generation={}",
            handle.arena_index(),
            handle.generation()
        );
    }

    #[inline]
    pub(crate) fn node(&self, handle: TermHandle) -> &Term {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        let offset = entry_index.wrapping_sub(1);
        if offset < base_len {
            if handle.generation() == 1
                && let Some(base) = &self.base
            {
                return &base.terms[offset as usize];
            }
            Self::stale_prefix_handle(handle);
        }
        if self.all_valid_and_interned && entry_index > base_len && handle.generation() == 1 {
            let local_index = (entry_index - base_len - 1) as usize;
            if let Some(term) = self.terms.storage_slice().get(local_index) {
                return term;
            }
        }
        self.node_slow(handle)
    }

    #[cold]
    #[inline(never)]
    fn node_slow(&self, handle: TermHandle) -> &Term {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        if base_len > 0 && entry_index > base_len {
            self.terms.get(TermHandle::from_parts(
                entry_index - base_len,
                handle.generation(),
            ))
        } else {
            self.terms.get(handle)
        }
    }

    #[inline]
    pub(crate) fn try_node(&self, handle: TermHandle) -> Option<&Term> {
        let entry_index = handle.arena_index();
        if entry_index == 0 {
            return None;
        }
        let base_len = self.base_len;
        if entry_index <= base_len {
            if handle.generation() == 1
                && let Some(base) = &self.base
            {
                return Some(&base.terms[(entry_index - 1) as usize]);
            }
            return None;
        }
        if self.all_valid_and_interned {
            return (handle.generation() == 1)
                .then(|| {
                    self.terms
                        .storage_slice()
                        .get((entry_index - base_len - 1) as usize)
                })
                .flatten();
        }
        self.try_node_slow(handle)
    }

    #[cold]
    #[inline(never)]
    fn try_node_slow(&self, handle: TermHandle) -> Option<&Term> {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        if base_len > 0 {
            self.terms.try_get(TermHandle::from_parts(
                entry_index - base_len,
                handle.generation(),
            ))
        } else {
            self.terms.try_get(handle)
        }
    }

    pub fn len(&self) -> usize {
        self.base_len() + self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn structurally_equal(&self, left: TermHandle, right: TermHandle) -> bool {
        if self.all_valid_and_interned && self.try_node(left).is_some() {
            if left == right {
                return true;
            }
            if self.try_node(right).is_some() {
                return false;
            }
        }
        self.structurally_equal_shifted(left, right, 0)
    }

    /// Structural equality for well-formed acyclic DAG terms (checked by the kernel),
    /// short-circuiting identical handles in O(1) to avoid re-traversing shared subtrees.
    #[inline]
    pub(crate) fn structurally_equal_dag(&self, left: TermHandle, right: TermHandle) -> bool {
        if left == right {
            return true;
        }
        if self.all_valid_and_interned {
            return false;
        }
        self.structurally_equal_dag_slow(left, right)
    }

    #[cold]
    #[inline(never)]
    fn structurally_equal_dag_slow(&self, left: TermHandle, right: TermHandle) -> bool {
        let mut pending = vec![(left, right)];
        let mut complete = FlatSmallSet::<(TermHandle, TermHandle)>::new();
        while let Some((current_left, current_right)) = pending.pop() {
            if current_left == current_right || !complete.insert((current_left, current_right)) {
                continue;
            }
            let left_node = self.node(current_left);
            let right_node = self.node(current_right);
            if !left_node.payloads_equal(right_node) {
                return false;
            }
            for ((lc, _), (rc, _)) in left_node
                .subterms()
                .iter()
                .zip(right_node.subterms().iter())
                .rev()
            {
                if lc != rc {
                    pending.push((lc, rc));
                }
            }
        }
        true
    }

    /// Compare a term with the same value carried under additional binders.
    /// Locally bound variables keep their indices; only free variables cross
    /// the inserted telescope. This is structural correspondence, not a new
    /// conversion or equality rule, and allocates no shifted term tree.
    pub fn structurally_equal_shifted(
        &self,
        source: TermHandle,
        shifted: TermHandle,
        inserted_binders: u32,
    ) -> bool {
        if self.all_valid_and_interned
            && (inserted_binders == 0 || self.required_bindings(source) == Some(0))
            && self.try_node(source).is_some()
            && self.try_node(shifted).is_some()
        {
            return source == shifted;
        }
        let mut pending = vec![(false, (source, shifted, 0u32))];
        let mut active = FlatSmallSet::<(TermHandle, TermHandle)>::new();
        let mut complete = FlatSmallSet::<(TermHandle, TermHandle, u32)>::new();
        while let Some((finish, pair)) = pending.pop() {
            if finish {
                active.pop_expected((pair.0, pair.1));
                complete.insert(pair);
                continue;
            }
            if complete.contains(pair) {
                continue;
            }
            // The local depth belongs to the key: a shared node may occur
            // both under its own binder and in the surrounding telescope.
            if !active.insert((pair.0, pair.1)) {
                return false;
            }
            let left = self.node(pair.0);
            let right = self.node(pair.1);
            let payloads_equal = match (left, right) {
                (Term::Variable(left), Term::Variable(right)) if *left >= pair.2 => {
                    left.checked_add(inserted_binders) == Some(*right)
                }
                _ => left.payloads_equal(right),
            };
            if !payloads_equal {
                return false;
            }
            pending.push((true, pair));
            for ((left, binders), (right, _)) in
                left.subterms().iter().zip(right.subterms().iter()).rev()
            {
                let depth = if inserted_binders == 0 {
                    0
                } else {
                    let Some(depth) = pair.2.checked_add(binders) else {
                        return false;
                    };
                    depth
                };
                pending.push((false, (left, right, depth)));
            }
        }
        true
    }
}

impl FlatKey for (TermHandle, TermHandle) {
    const SENTINEL: Self = (TermHandle::invalid(), TermHandle::invalid());

    #[inline]
    fn hash_slot(self) -> usize {
        let first_bits = (self.0.arena_index() as u64) | ((self.0.generation() as u64) << 32);
        let second_bits = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let mixed = first_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ second_bits.wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }
}

impl FlatKey for (TermHandle, TermHandle, u32) {
    const SENTINEL: Self = (TermHandle::invalid(), TermHandle::invalid(), 0);

    #[inline]
    fn hash_slot(self) -> usize {
        let first_bits = (self.0.arena_index() as u64) | ((self.0.generation() as u64) << 32);
        let second_bits = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let third_bits = self.2 as u64;
        let mixed = first_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ second_bits.wrapping_mul(0x517c_c1b7_2722_0a95)
            ^ third_bits.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 32)) as usize
    }
}

impl<K: FlatKey> FlatSmallSet<K> {
    #[inline]
    const fn new() -> Self {
        Self::Inline {
            items: [K::SENTINEL; FLAT_SMALL_SET_INLINE],
            len: 0,
        }
    }

    #[inline]
    fn contains(&self, key: K) -> bool {
        match self {
            Self::Inline { items, len } => items[..*len as usize].contains(&key),
            Self::Spilled { items, buckets } => {
                let mask = buckets.len() - 1;
                let mut slot = key.hash_slot() & mask;
                loop {
                    let entry = buckets[slot];
                    if entry == 0 {
                        return false;
                    }
                    if items[(entry - 1) as usize] == key {
                        return true;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    #[inline]
    fn insert(&mut self, key: K) -> bool {
        match self {
            Self::Inline { items, len } => {
                let count = *len as usize;
                if items[..count].contains(&key) {
                    return false;
                }
                if count < FLAT_SMALL_SET_INLINE {
                    items[count] = key;
                    *len += 1;
                    return true;
                }
                let mut spilled = Vec::with_capacity(FLAT_SMALL_SET_INLINE * 2);
                spilled.extend_from_slice(&items[..]);
                let mut buckets = vec![0u32; 64];
                Self::rehash_into(&spilled, &mut buckets);
                *self = Self::Spilled {
                    items: spilled,
                    buckets,
                };
            }
            Self::Spilled { .. } => {}
        }
        let Self::Spilled { items, buckets } = self else {
            unreachable!()
        };
        if (items.len() + 1) * 2 > buckets.len() {
            let new_len = (buckets.len() * 2).max(64);
            buckets.clear();
            buckets.resize(new_len, 0);
            Self::rehash_into(items, buckets);
        }
        let mask = buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = buckets[slot];
            if entry == 0 {
                items.push(key);
                debug_assert!(items.len() <= u32::MAX as usize);
                buckets[slot] = items.len() as u32;
                return true;
            }
            if items[(entry - 1) as usize] == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn pop_expected(&mut self, key: K) {
        match self {
            Self::Inline { items, len } => {
                debug_assert!(*len > 0);
                *len -= 1;
                debug_assert_eq!(items[*len as usize], key);
            }
            Self::Spilled { items, buckets } => {
                let popped = items.pop();
                debug_assert_eq!(popped, Some(key));
                let expected_entry = (items.len() + 1) as u32;
                let mask = buckets.len() - 1;
                let mut slot = key.hash_slot() & mask;
                loop {
                    let entry = buckets[slot];
                    debug_assert_ne!(entry, 0);
                    if entry == expected_entry {
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
                let mut hole = slot;
                let mut probe = (slot + 1) & mask;
                loop {
                    let entry = buckets[probe];
                    if entry == 0 {
                        buckets[hole] = 0;
                        break;
                    }
                    let ideal = items[(entry - 1) as usize].hash_slot() & mask;
                    if (hole.wrapping_sub(ideal) & mask) < (probe.wrapping_sub(ideal) & mask) {
                        buckets[hole] = entry;
                        hole = probe;
                    }
                    probe = (probe + 1) & mask;
                }
            }
        }
    }

    fn rehash_into(items: &[K], buckets: &mut [u32]) {
        let mask = buckets.len() - 1;
        for (index, &item) in items.iter().enumerate() {
            let mut slot = item.hash_slot() & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (index + 1) as u32;
        }
    }
}

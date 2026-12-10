/*
  Arena-backed acyclic e-graph (`AeGraph`) for pure basic-block expression DAGs.

  Design:
  - Dense `Vec`-indexed storage (`EClassId(u32)`, `ENodeId(u32)`) with zero
    `HashMap`/`BTreeMap` usage so everything stays flat in L1 cache and respects
    the dense-ID map ratchet.
  - Hash-consing uses a small open-addressed `Vec<u32>` table keyed by canonical
    `ENode` (commutative operands sorted by canonical `EClassId`).
  - Union-find (`parent: Vec<u32>`) merges equivalent e-classes while keeping the
    e-class DAG strictly acyclic: `union_acyclic` checks reachability before
    merging and always points the higher-rank / newer class to the canonical
    representative, never introducing a cycle into child edges.
  - Each e-class carries optional known constant (`Option<u64>`) and Stage-03
    `ProvedValueRanges` interval (`Option<ValueRange>`), narrowed via interval
    intersection on merge.
*/

use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{ShiftDirection, ShiftedAluOp, VirtualRegisterId};

/// Identifier for an equivalence class in [`AeGraph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct EClassId(pub(crate) u32);

/// Identifier for an e-node in [`AeGraph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ENodeId(pub(crate) u32);

/// Pure, side-effect-free, non-trapping 64-bit scalar expression node.
///
/// Every variant maps 1:1 to an already-encodable `SelectedInstructionKind` on
/// AArch64 and/or x86-64 (target legality is gated during rewrites and cost
/// evaluation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ENode {
    /// Leaf value defined outside the current pure DAG (entry parameter, load,
    /// call result, block parameter, or multi-def virtual register).
    External(VirtualRegisterId),
    /// Materialized 64-bit integer constant.
    Const(u64),
    /// 64-bit wrapping/exact addition (commutative).
    Add(EClassId, EClassId),
    /// 64-bit wrapping/exact subtraction (`lhs - rhs`).
    Sub(EClassId, EClassId),
    /// 64-bit wrapping/exact multiplication (commutative).
    Mul(EClassId, EClassId),
    /// x86-64 `WrappingAddI64Immediate { offset }` (`lea dst, [src + offset]`).
    AddImm(EClassId, i32),
    /// `WrappingSubtractI64Immediate { immediate }` (`sub dst, src, #imm`, `0..=4095`).
    SubImm(EClassId, u16),
    /// `AddShiftedLeftI64 { shift }`: `base + (index << shift)`.
    /// AArch64: `shift in 1..=63`; x86-64: `shift in 1..=3`.
    AddShiftedLeft {
        base: EClassId,
        index: EClassId,
        shift: u8,
    },
    /// AArch64 `ShiftedAluI64`: `op(lhs, shift(rhs, shift))` for `1 <= shift <= 63`.
    ShiftedAlu {
        op: ShiftedAluOp,
        dir: ShiftDirection,
        lhs: EClassId,
        rhs: EClassId,
        shift: u8,
    },
    /// AArch64 `MultiplyAddI64`: `addend + (lhs * rhs)` (commutative in `lhs`, `rhs`).
    Madd {
        lhs: EClassId,
        rhs: EClassId,
        addend: EClassId,
    },
    /// Logical shift left by immediate `1..=63`.
    ShlImm(EClassId, u8),
    /// Logical shift right by immediate `1..=63`.
    ShrUImm(EClassId, u8),
    /// Arithmetic shift right by immediate `1..=63`.
    ShrSImm(EClassId, u8),
    /// Bitwise AND (commutative).
    And(EClassId, EClassId),
    /// Bitwise OR (commutative).
    Or(EClassId, EClassId),
    /// Bitwise XOR (commutative).
    Xor(EClassId, EClassId),
    /// Bitwise NOT (`!x`).
    Not(EClassId),
    /// `BitwiseAndI64Mask { width }`: `x & ((1 << width) - 1)` for `1..=63`.
    AndMask(EClassId, u8),
    /// Zero-extend low `bits` (`8`, `16`, or `32`) to 64 bits.
    Zext(EClassId, u8),
    /// Sign-extend low `bits` (`8`, `16`, or `32`) to 64 bits.
    Sext(EClassId, u8),
}

impl ENode {
    /// Returns up to 3 child e-classes of this node in operand order.
    #[inline]
    pub(crate) fn children(&self) -> ([EClassId; 3], usize) {
        let z = EClassId(0);
        match *self {
            Self::External(_) | Self::Const(_) => ([z, z, z], 0),
            Self::AddImm(a, _)
            | Self::SubImm(a, _)
            | Self::ShlImm(a, _)
            | Self::ShrUImm(a, _)
            | Self::ShrSImm(a, _)
            | Self::Not(a)
            | Self::AndMask(a, _)
            | Self::Zext(a, _)
            | Self::Sext(a, _) => ([a, z, z], 1),
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::And(a, b)
            | Self::Or(a, b)
            | Self::Xor(a, b) => ([a, b, z], 2),
            Self::AddShiftedLeft { base, index, .. } => ([base, index, z], 2),
            Self::ShiftedAlu { lhs, rhs, .. } => ([lhs, rhs, z], 2),
            Self::Madd { lhs, rhs, addend } => ([lhs, rhs, addend], 3),
        }
    }

    /// Canonicalizes child IDs through `find` and orders commutative operand pairs.
    #[inline]
    pub(crate) fn canonicalize(self, mut find: impl FnMut(EClassId) -> EClassId) -> Self {
        let mut ord_pair = |a: EClassId, b: EClassId| {
            let ca = find(a);
            let cb = find(b);
            if ca <= cb { (ca, cb) } else { (cb, ca) }
        };
        match self {
            Self::External(v) => Self::External(v),
            Self::Const(c) => Self::Const(c),
            Self::Add(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Add(x, y)
            }
            Self::Sub(a, b) => Self::Sub(find(a), find(b)),
            Self::Mul(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Mul(x, y)
            }
            Self::AddImm(a, off) => Self::AddImm(find(a), off),
            Self::SubImm(a, imm) => Self::SubImm(find(a), imm),
            Self::AddShiftedLeft { base, index, shift } => Self::AddShiftedLeft {
                base: find(base),
                index: find(index),
                shift,
            },
            Self::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => Self::ShiftedAlu {
                op,
                dir,
                lhs: find(lhs),
                rhs: find(rhs),
                shift,
            },
            Self::Madd { lhs, rhs, addend } => {
                let (x, y) = ord_pair(lhs, rhs);
                Self::Madd {
                    lhs: x,
                    rhs: y,
                    addend: find(addend),
                }
            }
            Self::ShlImm(a, s) => Self::ShlImm(find(a), s),
            Self::ShrUImm(a, s) => Self::ShrUImm(find(a), s),
            Self::ShrSImm(a, s) => Self::ShrSImm(find(a), s),
            Self::And(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::And(x, y)
            }
            Self::Or(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Or(x, y)
            }
            Self::Xor(a, b) => {
                let (x, y) = ord_pair(a, b);
                Self::Xor(x, y)
            }
            Self::Not(a) => Self::Not(find(a)),
            Self::AndMask(a, w) => Self::AndMask(find(a), w),
            Self::Zext(a, b) => Self::Zext(find(a), b),
            Self::Sext(a, b) => Self::Sext(find(a), b),
        }
    }

    /// Fast deterministic 64-bit hash for open-addressed hash-consing.
    #[inline]
    fn fast_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        };
        match *self {
            Self::External(v) => {
                mix(1);
                mix(u64::from(v.0));
            }
            Self::Const(c) => {
                mix(2);
                mix(c);
            }
            Self::Add(a, b) => {
                mix(3);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Sub(a, b) => {
                mix(4);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Mul(a, b) => {
                mix(5);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::AddImm(a, off) => {
                mix(6);
                mix(u64::from(a.0));
                mix(off as u32 as u64);
            }
            Self::SubImm(a, imm) => {
                mix(7);
                mix(u64::from(a.0));
                mix(u64::from(imm));
            }
            Self::AddShiftedLeft { base, index, shift } => {
                mix(8);
                mix(u64::from(base.0));
                mix(u64::from(index.0));
                mix(u64::from(shift));
            }
            Self::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => {
                mix(9);
                mix(op as u64);
                mix(dir as u64);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(shift));
            }
            Self::Madd { lhs, rhs, addend } => {
                mix(10);
                mix(u64::from(lhs.0));
                mix(u64::from(rhs.0));
                mix(u64::from(addend.0));
            }
            Self::ShlImm(a, s) => {
                mix(11);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::ShrUImm(a, s) => {
                mix(12);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::ShrSImm(a, s) => {
                mix(13);
                mix(u64::from(a.0));
                mix(u64::from(s));
            }
            Self::And(a, b) => {
                mix(14);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Or(a, b) => {
                mix(15);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Xor(a, b) => {
                mix(16);
                mix(u64::from(a.0));
                mix(u64::from(b.0));
            }
            Self::Not(a) => {
                mix(17);
                mix(u64::from(a.0));
            }
            Self::AndMask(a, w) => {
                mix(18);
                mix(u64::from(a.0));
                mix(u64::from(w));
            }
            Self::Zext(a, b) => {
                mix(19);
                mix(u64::from(a.0));
                mix(u64::from(b));
            }
            Self::Sext(a, b) => {
                mix(20);
                mix(u64::from(a.0));
                mix(u64::from(b));
            }
        }
        h
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

/// Flat open-addressed hash-cons table mapping `ENode -> (ENodeId, EClassId)`.
///
/// Uses power-of-two linear probing over a single `Vec<u32>` of `ENodeId` indices.
#[derive(Debug, Default)]
struct FlatHashCons {
    /// Each slot stores `ENodeId.0` or `EMPTY_SLOT`.
    slots: Vec<u32>,
    count: usize,
}

impl FlatHashCons {
    fn with_capacity(min_entries: usize) -> Self {
        let cap = (min_entries.saturating_mul(2)).next_power_of_two().max(16);
        Self {
            slots: vec![EMPTY_SLOT; cap],
            count: 0,
        }
    }

    fn clear(&mut self) {
        self.slots.fill(EMPTY_SLOT);
        self.count = 0;
    }

    #[inline]
    fn lookup(&self, node: &ENode, nodes: &[ENode]) -> Option<ENodeId> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut idx = (node.fast_hash() as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot == EMPTY_SLOT {
                return None;
            }
            if nodes[slot as usize] == *node {
                return Some(ENodeId(slot));
            }
            idx = (idx + 1) & mask;
        }
    }

    fn insert(&mut self, node_id: ENodeId, nodes: &[ENode]) {
        if (self.count + 1) * 10 >= self.slots.len() * 7 {
            self.grow(nodes);
        }
        let mask = self.slots.len() - 1;
        let mut idx = (nodes[node_id.0 as usize].fast_hash() as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot == EMPTY_SLOT {
                self.slots[idx] = node_id.0;
                self.count += 1;
                return;
            }
            if nodes[slot as usize] == nodes[node_id.0 as usize] {
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn grow(&mut self, nodes: &[ENode]) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut new_slots = vec![EMPTY_SLOT; new_cap];
        let mask = new_cap - 1;
        for &slot in &self.slots {
            if slot == EMPTY_SLOT {
                continue;
            }
            let mut idx = (nodes[slot as usize].fast_hash() as usize) & mask;
            while new_slots[idx] != EMPTY_SLOT {
                idx = (idx + 1) & mask;
            }
            new_slots[idx] = slot;
        }
        self.slots = new_slots;
    }
}

/// Arena-backed acyclic e-graph over pure basic-block scalar expressions.
#[derive(Debug)]
pub(crate) struct AeGraph {
    /// All allocated e-nodes indexed by `ENodeId.0`.
    nodes: Vec<ENode>,
    /// E-class owning each e-node (`node_class[node_id]`).
    node_class: Vec<EClassId>,
    /// Union-find parent pointer (`parent[c] == c` for canonical representatives).
    parent: Vec<u32>,
    /// Member e-nodes for each canonical e-class.
    class_nodes: Vec<Vec<ENodeId>>,
    /// Known constant value for each canonical e-class, if any.
    const_val: Vec<Option<u64>>,
    /// Stage-03 proved integer range for each canonical e-class, if any.
    value_range: Vec<Option<ValueRange>>,
    /// Open-addressed hash-cons table from canonical `ENode` to `ENodeId`.
    hashcons: FlatHashCons,
}

impl AeGraph {
    pub(crate) fn with_capacity(estimated_nodes: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(estimated_nodes),
            node_class: Vec::with_capacity(estimated_nodes),
            parent: Vec::with_capacity(estimated_nodes),
            class_nodes: Vec::with_capacity(estimated_nodes),
            const_val: Vec::with_capacity(estimated_nodes),
            value_range: Vec::with_capacity(estimated_nodes),
            hashcons: FlatHashCons::with_capacity(estimated_nodes),
        }
    }

    /// Number of allocated e-classes (including merged aliases).
    #[inline]
    pub(crate) fn class_count(&self) -> usize {
        self.parent.len()
    }

    /// Canonical representative of `id` with path compression.
    #[inline]
    pub(crate) fn find(&mut self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        let root = cur;
        let mut walk = id.0;
        while self.parent[walk as usize] != root {
            let next = self.parent[walk as usize];
            self.parent[walk as usize] = root;
            walk = next;
        }
        EClassId(root)
    }

    /// Read-only canonical representative lookup (without path compression).
    #[inline]
    pub(crate) fn find_const(&self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        EClassId(cur)
    }

    #[inline]
    pub(crate) fn is_canonical(&self, id: EClassId) -> bool {
        self.parent[id.0 as usize] == id.0
    }

    #[inline]
    pub(crate) fn node(&self, id: ENodeId) -> ENode {
        self.nodes[id.0 as usize]
    }

    #[inline]
    pub(crate) fn class_nodes(&self, id: EClassId) -> &[ENodeId] {
        let root = self.find_const(id);
        &self.class_nodes[root.0 as usize]
    }

    #[inline]
    pub(crate) fn const_val(&self, id: EClassId) -> Option<u64> {
        let root = self.find_const(id);
        self.const_val[root.0 as usize]
    }

    #[inline]
    pub(crate) fn value_range(&self, id: EClassId) -> Option<ValueRange> {
        let root = self.find_const(id);
        self.value_range[root.0 as usize]
    }

    /// Refines the proved `ValueRange` of `id` by intersecting with `range`.
    pub(crate) fn refine_value_range(&mut self, id: EClassId, range: ValueRange) {
        let root = self.find(id).0 as usize;
        self.value_range[root] = match self.value_range[root] {
            Some(existing) => existing.intersect(range).or(Some(existing)),
            None => Some(range),
        };
    }

    /// Inserts `node` into the e-graph (hash-consed) and returns its canonical `EClassId`.
    pub(crate) fn add(&mut self, node: ENode) -> EClassId {
        let canon = node.canonicalize(|c| self.find(c));
        if let Some(existing_node) = self.hashcons.lookup(&canon, &self.nodes) {
            return self.find(self.node_class[existing_node.0 as usize]);
        }
        let class_id = EClassId(self.parent.len() as u32);
        let node_id = ENodeId(self.nodes.len() as u32);
        let const_val = if let ENode::Const(c) = canon {
            Some(c)
        } else {
            None
        };
        let derived_range = self.derive_node_range(&canon);

        self.nodes.push(canon);
        self.node_class.push(class_id);
        self.parent.push(class_id.0);
        self.class_nodes.push(vec![node_id]);
        self.const_val.push(const_val);
        self.value_range.push(derived_range);
        self.hashcons.insert(node_id, &self.nodes);
        class_id
    }

    /// Adds an equivalent alternative `node` directly into `target_class` if it
    /// does not introduce a cycle (`target_class` must not be reachable from
    /// any child of `node`).
    ///
    /// Returns `true` if a new node was added or a merge occurred.
    pub(crate) fn add_equivalent(&mut self, target_class: EClassId, node: ENode) -> bool {
        let target = self.find(target_class);
        let canon = node.canonicalize(|c| self.find(c));

        // Guard acyclicity: no child of `canon` may reach `target`.
        let (children, arity) = canon.children();
        for &child in &children[..arity] {
            if self.reaches(child, target) {
                return false;
            }
        }

        if let Some(existing_node) = self.hashcons.lookup(&canon, &self.nodes) {
            let existing_class = self.find(self.node_class[existing_node.0 as usize]);
            if existing_class == target {
                return false;
            }
            return self.union_acyclic(target, existing_class);
        }

        let node_id = ENodeId(self.nodes.len() as u32);
        self.nodes.push(canon);
        self.node_class.push(target);
        self.class_nodes[target.0 as usize].push(node_id);
        if let ENode::Const(c) = canon {
            self.const_val[target.0 as usize] = Some(c);
        }
        if let Some(r) = self.derive_node_range(&canon) {
            self.refine_value_range(target, r);
        }
        self.hashcons.insert(node_id, &self.nodes);
        true
    }

    /// Merges `a` and `b` while preserving strict acyclicity.
    ///
    /// When `a` reaches `b` (for example `Add(x, 0) -> x`, `Zext(x, 8) -> x`,
    /// or `Not(Not(x)) -> x`), `a` collapses into the simpler ancestor `b` and
    /// any wrapper nodes in `a` that depend on `b` (or `a`) are dropped so no
    /// self-cycle can ever enter the e-class DAG.
    pub(crate) fn union_acyclic(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let a_reaches_b = self.reaches(ra, rb);
        let b_reaches_a = self.reaches(rb, ra);
        if a_reaches_b && b_reaches_a {
            return false;
        }
        let (keep, drop, filter_cyclic) = if a_reaches_b {
            (rb, ra, true)
        } else if b_reaches_a {
            (ra, rb, true)
        } else if ra.0 < rb.0 {
            (ra, rb, false)
        } else {
            (rb, ra, false)
        };

        let dropped_nodes = std::mem::take(&mut self.class_nodes[drop.0 as usize]);
        let mut kept_from_drop = Vec::with_capacity(dropped_nodes.len());
        for nid in dropped_nodes {
            if filter_cyclic {
                let (children, arity) = self.nodes[nid.0 as usize].children();
                let would_cycle = children[..arity]
                    .iter()
                    .any(|&ch| self.reaches(ch, keep) || self.reaches(ch, drop));
                if would_cycle {
                    continue;
                }
            }
            self.node_class[nid.0 as usize] = keep;
            kept_from_drop.push(nid);
        }

        self.parent[drop.0 as usize] = keep.0;
        self.class_nodes[keep.0 as usize].extend(kept_from_drop);
        if self.const_val[keep.0 as usize].is_none() {
            self.const_val[keep.0 as usize] = self.const_val[drop.0 as usize];
        }
        if let Some(r) = self.value_range[drop.0 as usize] {
            self.refine_value_range(keep, r);
        }
        true
    }

    /// Canonicalizes all stored e-nodes after union-find merges and rebuilds
    /// the hash-cons table. Also prunes any duplicate or self-referential nodes
    /// (defensive acyclicity invariant).
    pub(crate) fn rebuild(&mut self) {
        self.hashcons.clear();
        let n_classes = self.parent.len();
        for c in 0..n_classes {
            if self.parent[c] != c as u32 {
                continue;
            }
            let c_id = EClassId(c as u32);
            let mut kept = Vec::with_capacity(self.class_nodes[c].len());
            let old_nodes = std::mem::take(&mut self.class_nodes[c]);
            for nid in old_nodes {
                let canon = self.nodes[nid.0 as usize].canonicalize(|id| self.find_const(id));
                let (children, arity) = canon.children();
                if children[..arity].contains(&c_id) {
                    continue;
                }
                self.nodes[nid.0 as usize] = canon;
                self.node_class[nid.0 as usize] = c_id;
                if self.hashcons.lookup(&canon, &self.nodes).is_none() {
                    self.hashcons.insert(nid, &self.nodes);
                    kept.push(nid);
                }
            }
            self.class_nodes[c] = kept;
        }
    }

    /// Returns `true` if `target` is reachable from `start` through child edges.
    pub(crate) fn reaches(&self, start: EClassId, target: EClassId) -> bool {
        let start = self.find_const(start);
        let target = self.find_const(target);
        if start == target {
            return true;
        }
        let mut visited = vec![false; self.parent.len()];
        let mut stack = Vec::with_capacity(16);
        stack.push(start);
        visited[start.0 as usize] = true;
        while let Some(cur) = stack.pop() {
            for &nid in &self.class_nodes[cur.0 as usize] {
                let (children, arity) = self.nodes[nid.0 as usize].children();
                for &child in &children[..arity] {
                    let c = self.find_const(child);
                    if c == target {
                        return true;
                    }
                    if !visited[c.0 as usize] {
                        visited[c.0 as usize] = true;
                        stack.push(c);
                    }
                }
            }
        }
        false
    }

    /// Computes a bottom-up topological order of all canonical e-classes
    /// (children always appear before parents).
    pub(crate) fn topological_order(&self) -> Vec<EClassId> {
        let n = self.parent.len();
        let mut state = vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = done
        let mut order = Vec::with_capacity(n);
        let mut stack: Vec<(EClassId, usize)> = Vec::with_capacity(n);

        for c in 0..n {
            if self.parent[c] != c as u32 || state[c] != 0 {
                continue;
            }
            state[c] = 1;
            stack.push((EClassId(c as u32), 0));
            while let Some((cur, idx)) = stack.last_mut() {
                let cur_id = *cur;
                let nodes = &self.class_nodes[cur_id.0 as usize];
                if *idx >= nodes.len() {
                    state[cur_id.0 as usize] = 2;
                    order.push(cur_id);
                    stack.pop();
                    continue;
                }
                let nid = nodes[*idx];
                *idx += 1;
                let (children, arity) = self.nodes[nid.0 as usize].children();
                for &child in &children[..arity] {
                    let cc = self.find_const(child);
                    if state[cc.0 as usize] == 0 {
                        state[cc.0 as usize] = 1;
                        stack.push((cc, 0));
                    }
                }
            }
        }
        order
    }

    /// Sound interval transfer for newly constructed nodes.
    fn derive_node_range(&self, node: &ENode) -> Option<ValueRange> {
        match *node {
            ENode::Const(c) => ValueRange::new(i128::from(c), i128::from(c)),
            ENode::AndMask(a, w) if (1..=63).contains(&w) => {
                let mask_max = (1i128 << w) - 1;
                let base = ValueRange::new(0, mask_max)?;
                match self.value_range(a) {
                    Some(r) if r.min >= 0 => r.intersect(base).or(Some(base)),
                    _ => Some(base),
                }
            }
            ENode::Zext(a, bits) if matches!(bits, 8 | 16 | 32) => {
                let mask_max = (1i128 << bits) - 1;
                let base = ValueRange::new(0, mask_max)?;
                match self.value_range(a) {
                    Some(r) if r.min >= 0 => r.intersect(base).or(Some(base)),
                    _ => Some(base),
                }
            }
            ENode::Sext(_, bits) if matches!(bits, 8 | 16 | 32) => {
                let half = 1i128 << (bits - 1);
                ValueRange::new(-half, half - 1)
            }
            ENode::ShrUImm(a, s) if (1..=63).contains(&s) => {
                let max_shifted = i128::from(u64::MAX >> s);
                if let Some(r) = self.value_range(a)
                    && r.min >= 0
                    && r.max <= i128::from(u64::MAX)
                {
                    ValueRange::new(r.min >> s, r.max >> s)
                } else {
                    ValueRange::new(0, max_shifted)
                }
            }
            ENode::ShrSImm(a, s) if (1..=63).contains(&s) => {
                if let Some(r) = self.value_range(a)
                    && r.min >= i128::from(i64::MIN)
                    && r.max <= i128::from(i64::MAX)
                {
                    ValueRange::new(
                        i128::from((r.min as i64) >> s),
                        i128::from((r.max as i64) >> s),
                    )
                } else {
                    None
                }
            }
            ENode::External(_)
            | ENode::Add(..)
            | ENode::Sub(..)
            | ENode::Mul(..)
            | ENode::AddImm(..)
            | ENode::SubImm(..)
            | ENode::AddShiftedLeft { .. }
            | ENode::ShiftedAlu { .. }
            | ENode::Madd { .. }
            | ENode::ShlImm(..)
            | ENode::And(..)
            | ENode::Or(..)
            | ENode::Xor(..)
            | ENode::Not(_)
            | ENode::AndMask(..)
            | ENode::Zext(..)
            | ENode::Sext(..)
            | ENode::ShrUImm(..)
            | ENode::ShrSImm(..) => None,
        }
    }
}

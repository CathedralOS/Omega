//! Worker-persistent and chunk-local abstraction of first-order proof spines (`T_S`).
//!
//! Each canonical `Skeleton` records the exact proof spine, conclusion, and every
//! premise domain (including repeated subject/premise positions). Only opaque
//! integer and boolean assumption subjects vary; prefix-defined constants retain
//! their exact declaration identity so kernel conversion used by a proof is never
//! lost by generalizing a definition.
//!
//! Every persistent schema admitted into a worker's `WorkerSchemaCache` is
//! independently type-checked by `CheckedIntegerPrefix::extend_checked_definitions`
//! (backed by `mathematical_kernel::check_signature_extension_delta_with_scratch`
//! with zero assumptions and zero TCB growth), bounded by `SCHEMA_CACHE_MAX_BYTES`,
//! and owned strictly per worker thread (zero `Mutex`, zero atomics).

use super::denotation::FlatIndexMap;
use super::*;
use mathematical_kernel::arithmetic::{CheckedIntegerPrefix, IntegerTheory, IntegerTheoryTier};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// Per-worker memory ceiling across all integer theory tiers for persistent
/// kernel-checked schema definitions (`T_S`).
pub(super) const SCHEMA_CACHE_MAX_BYTES: usize = 4 * 1024 * 1024;

/// Maximum distinct unpromoted candidate hashes tracked per tier to bound lookup
/// table memory while detecting cross-obligation shape reuse.
const MAX_CANDIDATES_PER_TIER: usize = 4_096;

/// Minimum proof-spine compound node count (`Apply`/`Identity`/`Reflexive`/
/// `Fst`/`Snd`/`Pair` inside `proof` itself, excluding `goal` and `domains`)
/// required for worker-persistent `T_S` promotion so trivial 1-step rule
/// applications stay direct while multi-step spines reuse `T_S`.
const MIN_PERSISTENT_PROOF_WORK_WITH_PREMISES: usize = 5;
const MIN_PERSISTENT_PROOF_WORK_NO_PREMISES: usize = 8;

/// Minimum compound nodes inside a conjunction child's proof before chunk-local
/// or persistent schema fingerprinting is worthwhile (a 1â€“2 node `Apply` is
/// cheaper to check directly than to abstract into a `Pi`/`Lambda` declaration).
const MIN_CHUNK_PROOF_WORK: usize = 3;

/// Number of queued reusable schemas before flushing a batch into the worker's
/// `CheckedIntegerPrefix` (`into_frozen_prefix()` is amortized across batches).
const PROMOTION_BATCH_MIN: usize = 32;

/// Sightings of a single reusable schema that trigger an early flush of all
/// queued schemas for its tier so hot repeating obligations warm up promptly.
const PROMOTION_HOT_THRESHOLD: u8 = 4;

/// Number of distinct static `CheckedIntegerPrefix` buckets (`Bitwise` and
/// `DivBitwise` share one static prefix).
const TIER_SLOTS: usize = 7;

#[inline]
const fn tier_slot(tier: IntegerTheoryTier) -> usize {
    match tier {
        IntegerTheoryTier::Core => 0,
        IntegerTheoryTier::Order => 1,
        IntegerTheoryTier::Standard => 2,
        IntegerTheoryTier::Div => 3,
        IntegerTheoryTier::Bitwise | IntegerTheoryTier::DivBitwise => 4,
        IntegerTheoryTier::IeeeArith => 5,
        IntegerTheoryTier::IeeeDivSqrt => 6,
    }
}

/// Zero-allocation shallow pre-filter checking whether `root` is a first-order
/// proof spine with at least `min_work` compound nodes (`Apply`/`Id`/`Refl`/
/// `Fst`/`Snd`/`Pair`). Rejects unsupported higher-order/inductive nodes and
/// trivial 1â€“2 step applications in O(min_work) before denoting `goal` or
/// populating fingerprint buffers.
/// Fast zero-allocation filter rejecting proposition shapes whose denotation
/// contains `Pi`/`Sigma`/`Empty`/`CaseTwo` binders that first-order `Skeleton`
/// schemas never abstract, avoiding wasted `denote()` + traversal work.
#[inline]
fn proposition_supports_first_order_schema(prop: &Proposition) -> bool {
    matches!(
        prop,
        Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
    )
}

fn proof_meets_min_work(arena: &TermArena, root: TermHandle, min_work: usize) -> bool {
    let mut stack = [root; 32];
    let mut stack_len = 1usize;
    let mut visited = [root; 32];
    let mut visited_len = 0usize;
    let mut work = 0usize;
    while stack_len > 0 {
        stack_len -= 1;
        let term = stack[stack_len];
        if visited[..visited_len].contains(&term) {
            continue;
        }
        if visited_len < visited.len() {
            visited[visited_len] = term;
            visited_len += 1;
        }
        let mut push_child = |child: TermHandle| -> bool {
            if stack_len < stack.len() {
                stack[stack_len] = child;
                stack_len += 1;
                true
            } else {
                false
            }
        };
        match arena.get(term) {
            Term::Constant { .. }
            | Term::Variable(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne => {}
            Term::Apply { function, argument } => {
                work += 1;
                if work >= min_work {
                    return true;
                }
                if !push_child(function) || !push_child(argument) {
                    return true;
                }
            }
            Term::Id { ty, left, right } => {
                work += 1;
                if work >= min_work {
                    return true;
                }
                if !push_child(ty) || !push_child(left) || !push_child(right) {
                    return true;
                }
            }
            Term::Refl { ty, value } => {
                work += 1;
                if work >= min_work {
                    return true;
                }
                if !push_child(ty) || !push_child(value) {
                    return true;
                }
            }
            Term::Fst { pair } | Term::Snd { pair } => {
                work += 1;
                if work >= min_work {
                    return true;
                }
                if !push_child(pair) {
                    return true;
                }
            }
            Term::Pair { first, second } => {
                work += 1;
                if work >= min_work {
                    return true;
                }
                if !push_child(first) || !push_child(second) {
                    return true;
                }
            }
            Term::Dummy
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Sigma { .. }
            | Term::CaseTwo { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. } => return false,
        }
    }
    work >= min_work
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    PrefixConstant(u32),
    LocalFixed(TermHandle),
    Subject(u32),
    BoolSubject(u32),
    Premise(u32),
    Two,
    TwoZero,
    TwoOne,
    Apply(usize, usize),
    Identity(usize, usize, usize),
    Reflexive(usize, usize),
    Fst(usize),
    Snd(usize),
    Pair(usize, usize),
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Skeleton {
    nodes: Vec<Node>,
    proof: usize,
    goal: usize,
    domains: Vec<usize>,
    subject_is_bool: Vec<bool>,
    proof_work_nodes: u16,
}

#[derive(Default)]
struct Site {
    subjects: Vec<TermHandle>,
    premises: Vec<TermHandle>,
}

/// Worker-owned recycled scratch for zero-allocation fingerprinting on hits,
/// misses, and first sightings.
#[derive(Default)]
struct FingerprintScratch {
    nodes: Vec<Node>,
    proof: usize,
    goal: usize,
    domains: Vec<usize>,
    subject_is_bool: Vec<bool>,
    proof_work_nodes: u16,
    subjects: Vec<TermHandle>,
    premises: Vec<TermHandle>,
    slots: FlatIndexMap<TermHandle, usize>,
    stack: Vec<TermHandle>,
}

impl FingerprintScratch {
    fn clear(&mut self) {
        self.nodes.clear();
        self.proof = 0;
        self.goal = 0;
        self.domains.clear();
        self.subject_is_bool.clear();
        self.proof_work_nodes = 0;
        self.subjects.clear();
        self.premises.clear();
        self.slots.clear();
        self.stack.clear();
    }

    #[inline]
    fn is_persistent_worthwhile(&self) -> bool {
        if self.subject_is_bool.is_empty() {
            return false;
        }
        let min_work = if self.domains.is_empty() {
            MIN_PERSISTENT_PROOF_WORK_NO_PREMISES
        } else {
            MIN_PERSISTENT_PROOF_WORK_WITH_PREMISES
        };
        usize::from(self.proof_work_nodes) >= min_work
    }

    fn structural_hash(&self) -> u64 {
        let mut hasher = FnvHasher(0xcbf2_9ce4_8422_2325);
        self.nodes.hash(&mut hasher);
        self.proof.hash(&mut hasher);
        self.goal.hash(&mut hasher);
        self.domains.hash(&mut hasher);
        self.subject_is_bool.hash(&mut hasher);
        self.proof_work_nodes.hash(&mut hasher);
        hasher.finish()
    }

    fn to_skeleton(&self) -> Skeleton {
        Skeleton {
            nodes: self.nodes.clone(),
            proof: self.proof,
            goal: self.goal,
            domains: self.domains.clone(),
            subject_is_bool: self.subject_is_bool.clone(),
            proof_work_nodes: self.proof_work_nodes,
        }
    }

    fn to_site(&self) -> Site {
        Site {
            subjects: self.subjects.clone(),
            premises: self.premises.clone(),
        }
    }

    fn fingerprint(
        &mut self,
        arena: &TermArena,
        declarations: &super::denotation::DeclarationTable,
        integer: TermHandle,
        two: TermHandle,
        persistent_decl_limit: usize,
        context: &[TermHandle],
        proof: TermHandle,
        goal: TermHandle,
    ) -> Option<bool> {
        self.clear();
        let mut persistent_eligible = persistent_decl_limit > 0;

        let encode = |root: TermHandle,
                      collect_premises: bool,
                      scratch: &mut Self,
                      persistent_eligible: &mut bool|
         -> Option<usize> {
            scratch.stack.clear();
            scratch.stack.push(root);
            while let Some(&term) = scratch.stack.last() {
                if scratch.slots.get(&term).is_some() {
                    scratch.stack.pop();
                    continue;
                }
                let node = arena.get(term);
                let step = match node {
                    Term::Constant {
                        declaration,
                        levels,
                    } => {
                        let entry = declarations.get(declaration as usize)?;
                        if entry.is_assumption() && entry.ty == integer {
                            scratch.subjects.push(term);
                            scratch.subject_is_bool.push(false);
                            Node::Subject(u32::try_from(scratch.subjects.len()).ok()?)
                        } else if entry.is_assumption() && entry.ty == two {
                            scratch.subjects.push(term);
                            scratch.subject_is_bool.push(true);
                            Node::BoolSubject(u32::try_from(scratch.subjects.len()).ok()?)
                        } else if !entry.is_assumption() {
                            if levels.is_empty() && (declaration as usize) < persistent_decl_limit {
                                Node::PrefixConstant(declaration)
                            } else {
                                *persistent_eligible = false;
                                Node::LocalFixed(term)
                            }
                        } else {
                            return None;
                        }
                    }
                    Term::Variable(index) => {
                        if index as usize >= context.len() || !collect_premises {
                            return None;
                        }
                        scratch.premises.push(term);
                        Node::Premise(u32::try_from(scratch.premises.len()).ok()?)
                    }
                    Term::Two => Node::Two,
                    Term::TwoZero => Node::TwoZero,
                    Term::TwoOne => Node::TwoOne,
                    Term::Apply { function, argument } => {
                        let Some(&f_slot) = scratch.slots.get(&function) else {
                            scratch.stack.push(function);
                            continue;
                        };
                        let Some(&a_slot) = scratch.slots.get(&argument) else {
                            scratch.stack.push(argument);
                            continue;
                        };
                        Node::Apply(f_slot, a_slot)
                    }
                    Term::Id { ty, left, right } => {
                        let Some(&ty_slot) = scratch.slots.get(&ty) else {
                            scratch.stack.push(ty);
                            continue;
                        };
                        let Some(&l_slot) = scratch.slots.get(&left) else {
                            scratch.stack.push(left);
                            continue;
                        };
                        let Some(&r_slot) = scratch.slots.get(&right) else {
                            scratch.stack.push(right);
                            continue;
                        };
                        Node::Identity(ty_slot, l_slot, r_slot)
                    }
                    Term::Refl { ty, value } => {
                        let Some(&ty_slot) = scratch.slots.get(&ty) else {
                            scratch.stack.push(ty);
                            continue;
                        };
                        let Some(&v_slot) = scratch.slots.get(&value) else {
                            scratch.stack.push(value);
                            continue;
                        };
                        Node::Reflexive(ty_slot, v_slot)
                    }
                    Term::Fst { pair } => {
                        let Some(&p_slot) = scratch.slots.get(&pair) else {
                            scratch.stack.push(pair);
                            continue;
                        };
                        Node::Fst(p_slot)
                    }
                    Term::Snd { pair } => {
                        let Some(&p_slot) = scratch.slots.get(&pair) else {
                            scratch.stack.push(pair);
                            continue;
                        };
                        Node::Snd(p_slot)
                    }
                    Term::Pair { first, second } => {
                        let Some(&f_slot) = scratch.slots.get(&first) else {
                            scratch.stack.push(first);
                            continue;
                        };
                        let Some(&s_slot) = scratch.slots.get(&second) else {
                            scratch.stack.push(second);
                            continue;
                        };
                        Node::Pair(f_slot, s_slot)
                    }
                    Term::Dummy
                    | Term::Sort(_)
                    | Term::Pi { .. }
                    | Term::Lambda { .. }
                    | Term::Sigma { .. }
                    | Term::CaseTwo { .. }
                    | Term::IdEliminate { .. }
                    | Term::Empty
                    | Term::EmptyEliminate { .. }
                    | Term::Squash { .. }
                    | Term::SquashIntro { .. }
                    | Term::SquashEliminate { .. }
                    | Term::Box { .. }
                    | Term::BoxIntro { .. }
                    | Term::BoxEliminate { .. } => return None,
                };
                let slot = scratch.nodes.len();
                scratch.slots.insert(term, slot);
                scratch.nodes.push(step);
                scratch.stack.pop();
            }
            scratch.slots.get(&root).copied()
        };

        self.proof = encode(proof, true, self, &mut persistent_eligible)?;
        self.goal = encode(goal, false, self, &mut persistent_eligible)?;
        let premise_count = self.premises.len();
        for premise_idx in 0..premise_count {
            let term = self.premises[premise_idx];
            let Term::Variable(index) = arena.get(term) else {
                return None;
            };
            let domain = encode(
                context[context.len() - 1 - index as usize],
                false,
                self,
                &mut persistent_eligible,
            )?;
            self.domains.push(domain);
        }
        let mut proof_work_count = 0usize;
        for node in &self.nodes[..=self.proof] {
            if matches!(
                node,
                Node::Apply(..)
                    | Node::Identity(..)
                    | Node::Reflexive(..)
                    | Node::Fst(_)
                    | Node::Snd(_)
                    | Node::Pair(..)
            ) {
                proof_work_count += 1;
            }
        }
        self.proof_work_nodes = u16::try_from(proof_work_count).unwrap_or(u16::MAX);
        if self.subjects.is_empty() {
            return None;
        }
        Some(persistent_eligible)
    }
}

struct FnvHasher(u64);

impl Hasher for FnvHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut state = self.0;
        for &byte in bytes {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.0 = state;
    }
}

impl Skeleton {
    fn matches_scratch(&self, scratch: &FingerprintScratch) -> bool {
        self.proof == scratch.proof
            && self.goal == scratch.goal
            && self.proof_work_nodes == scratch.proof_work_nodes
            && self.nodes == scratch.nodes
            && self.domains == scratch.domains
            && self.subject_is_bool == scratch.subject_is_bool
    }

    fn estimated_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            + self.nodes.len() * std::mem::size_of::<Node>()
            + self.domains.len() * std::mem::size_of::<usize>()
            + self.subject_is_bool.len()
            + 32
    }

    fn build_declaration(
        &self,
        arena: &mut TermArena,
        integer: TermHandle,
        two: TermHandle,
    ) -> Result<Declaration, BoundedDenotationError> {
        let subjects = self.subject_is_bool.len();
        let count = u32::try_from(subjects + self.domains.len())
            .map_err(|_| BoundedDenotationError::DepthLimitExceeded)?;
        let mut terms = Vec::with_capacity(self.nodes.len());
        let two_zero = arena.insert_two_zero();
        let two_one = arena.insert_two_one();
        for &node in &self.nodes {
            let term = match node {
                Node::PrefixConstant(declaration) => arena.insert_constant(declaration),
                Node::LocalFixed(term) => term,
                Node::Subject(slot) | Node::BoolSubject(slot) => {
                    arena.insert_variable(count - slot)
                }
                Node::Premise(slot) => arena.insert_variable(self.domains.len() as u32 - slot),
                Node::Two => two,
                Node::TwoZero => two_zero,
                Node::TwoOne => two_one,
                Node::Apply(function, argument) => {
                    arena.insert_apply(terms[function], terms[argument])
                }
                Node::Identity(ty, left, right) => arena.insert(Term::Id {
                    ty: terms[ty],
                    left: terms[left],
                    right: terms[right],
                }),
                Node::Reflexive(ty, value) => arena.insert_refl(terms[ty], terms[value]),
                Node::Fst(pair) => arena.insert(Term::Fst { pair: terms[pair] }),
                Node::Snd(pair) => arena.insert(Term::Snd { pair: terms[pair] }),
                Node::Pair(first, second) => arena.insert_pair(terms[first], terms[second]),
            };
            terms.push(term);
        }
        let mut body = terms[self.proof];
        let mut ty = terms[self.goal];
        for (index, &slot) in self.domains.iter().enumerate().rev() {
            let mut domain = terms[slot];
            for _ in index..self.domains.len() {
                domain = substitute(arena, domain, integer);
            }
            body = arena.insert_lambda(domain, body);
            ty = arena.insert_pi(domain, ty);
        }
        for &is_bool in self.subject_is_bool.iter().rev() {
            let domain = if is_bool { two } else { integer };
            body = arena.insert_lambda(domain, body);
            ty = arena.insert_pi(domain, ty);
        }
        Ok(Declaration::definition(0, ty, body))
    }

    fn define(
        &self,
        state: &mut Denotation,
        integer: TermHandle,
        two: TermHandle,
    ) -> Result<u32, BoundedDenotationError> {
        let declaration = self.build_declaration(&mut state.arena, integer, two)?;
        let position = state.position()?;
        state.declarations.push(declaration);
        Ok(position)
    }
}

#[derive(Default, Clone, Copy, Debug)]
pub(super) struct SchemaCacheStats {
    pub(super) receipt_only_calls: u64,
    pub(super) online_stream_calls: u64,
    pub(super) conjunction_children_seen: u64,
    pub(super) single_roots_seen: u64,
    pub(super) prefilter_skipped: u64,
    pub(super) fingerprint_rejected: u64,
    pub(super) persistent_hits: u64,
    pub(super) chunk_local_hits: u64,
    pub(super) promoted_schemas: u64,
    pub(super) promotion_flushes: u64,
    pub(super) promotion_kernel_rejected: u64,
    pub(super) budget_capped: u64,
}

struct PersistentEntry {
    skeleton: Skeleton,
    decl_index: u32,
    next: usize,
}

struct TierSchemaLayer {
    base_prefix: &'static CheckedIntegerPrefix,
    extended_prefix: Option<CheckedIntegerPrefix>,
    shared_declarations: Option<Rc<[Declaration]>>,
    entry_heads: FlatIndexMap<u64, usize>,
    entries: Vec<PersistentEntry>,
    seen_hashes: FlatIndexMap<u64, u8>,
    pending: Vec<(u64, Skeleton)>,
    pending_hot: bool,
    skeleton_bytes: usize,
    kernel_delta_bytes: usize,
}

impl TierSchemaLayer {
    fn new(tier: IntegerTheoryTier) -> Self {
        Self {
            base_prefix: CheckedIntegerPrefix::get(tier),
            extended_prefix: None,
            shared_declarations: None,
            entry_heads: FlatIndexMap::default(),
            entries: Vec::new(),
            seen_hashes: FlatIndexMap::default(),
            pending: Vec::new(),
            pending_hot: false,
            skeleton_bytes: 0,
            kernel_delta_bytes: 0,
        }
    }

    #[inline]
    fn current_prefix(&self) -> &CheckedIntegerPrefix {
        self.extended_prefix.as_ref().unwrap_or(self.base_prefix)
    }

    #[inline]
    fn total_bytes(&self) -> usize {
        self.skeleton_bytes + self.kernel_delta_bytes
    }

    fn lookup_scratch(&self, fp_hash: u64, scratch: &FingerprintScratch) -> Option<u32> {
        let mut cursor = *self.entry_heads.get(&fp_hash)?;
        while cursor != usize::MAX {
            let entry = &self.entries[cursor];
            if entry.skeleton.matches_scratch(scratch) {
                return Some(entry.decl_index);
            }
            cursor = entry.next;
        }
        None
    }

    fn contains_skeleton(&self, fp_hash: u64, shape: &Skeleton) -> bool {
        let Some(&head) = self.entry_heads.get(&fp_hash) else {
            return false;
        };
        let mut cursor = head;
        while cursor != usize::MAX {
            let entry = &self.entries[cursor];
            if &entry.skeleton == shape {
                return true;
            }
            cursor = entry.next;
        }
        false
    }

    fn insert_entry(&mut self, fp_hash: u64, skeleton: Skeleton, decl_index: u32) {
        let new_idx = self.entries.len();
        let next = self
            .entry_heads
            .get(&fp_hash)
            .copied()
            .unwrap_or(usize::MAX);
        self.entries.push(PersistentEntry {
            skeleton,
            decl_index,
            next,
        });
        self.entry_heads.insert(fp_hash, new_idx);
    }

    fn note_miss_scratch(
        &mut self,
        fp_hash: u64,
        scratch: &FingerprintScratch,
        distinct_in_chunk: bool,
    ) {
        let increment: u8 = if distinct_in_chunk { 2 } else { 1 };
        if let Some(count) = self.seen_hashes.get_mut(&fp_hash) {
            if *count == u8::MAX {
                return;
            }
            let prev = *count;
            let next = prev.saturating_add(increment).min(u8::MAX - 1);
            *count = next;
            if next >= 2
                && prev < 2
                && !self
                    .pending
                    .iter()
                    .any(|(hash, existing)| *hash == fp_hash && existing.matches_scratch(scratch))
            {
                self.pending.push((fp_hash, scratch.to_skeleton()));
            }
            if next >= PROMOTION_HOT_THRESHOLD && !self.pending.is_empty() {
                self.pending_hot = true;
            }
            return;
        }
        if self.seen_hashes.len() >= MAX_CANDIDATES_PER_TIER {
            return;
        }
        self.seen_hashes.insert(fp_hash, increment);
        if distinct_in_chunk {
            self.pending.push((fp_hash, scratch.to_skeleton()));
        }
    }

    fn note_miss_owned(&mut self, fp_hash: u64, shape: Skeleton, distinct_in_chunk: bool) {
        let increment: u8 = if distinct_in_chunk { 2 } else { 1 };
        if let Some(count) = self.seen_hashes.get_mut(&fp_hash) {
            if *count == u8::MAX {
                return;
            }
            let prev = *count;
            let next = prev.saturating_add(increment).min(u8::MAX - 1);
            *count = next;
            if next >= 2
                && prev < 2
                && !self
                    .pending
                    .iter()
                    .any(|(hash, existing)| *hash == fp_hash && existing == &shape)
            {
                self.pending.push((fp_hash, shape));
            }
            if next >= PROMOTION_HOT_THRESHOLD && !self.pending.is_empty() {
                self.pending_hot = true;
            }
            return;
        }
        if self.seen_hashes.len() >= MAX_CANDIDATES_PER_TIER {
            return;
        }
        self.seen_hashes.insert(fp_hash, increment);
        if distinct_in_chunk {
            self.pending.push((fp_hash, shape));
        }
    }

    fn promote_one(
        &mut self,
        fp_hash: u64,
        shape: Skeleton,
        remaining_budget: usize,
        stats: &mut SchemaCacheStats,
    ) -> usize {
        if self.contains_skeleton(fp_hash, &shape) {
            return 0;
        }
        let shape_bytes = shape.estimated_bytes();
        let estimated_kernel_bytes = shape.nodes.len() * 64 + std::mem::size_of::<Declaration>();
        if shape_bytes + estimated_kernel_bytes > remaining_budget {
            stats.budget_capped += 1;
            return 0;
        }
        let base_bytes = self.base_prefix.estimated_bytes();
        let current = self.current_prefix();
        let Some(core) = current.theory().core() else {
            return 0;
        };
        let mut arena = TermArena::new();
        current.reset_arena(&mut arena);
        let integer = arena.insert_constant(core.int);
        let two = arena.insert_two();
        let Ok(declaration) = shape.build_declaration(&mut arena, integer, two) else {
            stats.promotion_kernel_rejected += 1;
            return 0;
        };
        let decl_position = current.signature_len();
        let Ok(decl_index) = u32::try_from(decl_position) else {
            return 0;
        };
        let mut kernel_budget = Budget::default();
        stats.promotion_flushes += 1;
        match current.extend_checked_definitions(
            arena,
            std::slice::from_ref(&declaration),
            &mut kernel_budget,
        ) {
            Ok(next_prefix) => {
                let next_kernel_delta = next_prefix.estimated_bytes().saturating_sub(base_bytes);
                let prev_total = self.total_bytes();
                let next_total = self.skeleton_bytes + shape_bytes + next_kernel_delta;
                let added_bytes = next_total.saturating_sub(prev_total);
                if added_bytes > remaining_budget {
                    stats.budget_capped += 1;
                    return 0;
                }
                let shared_decls: Rc<[Declaration]> =
                    Rc::from(next_prefix.signature_declarations());
                self.extended_prefix = Some(next_prefix);
                self.shared_declarations = Some(shared_decls);
                self.insert_entry(fp_hash, shape, decl_index);
                self.skeleton_bytes += shape_bytes;
                self.kernel_delta_bytes = next_kernel_delta;
                stats.promoted_schemas += 1;
                added_bytes
            }
            Err(_) => {
                if let Some(status) = self.seen_hashes.get_mut(&fp_hash) {
                    *status = u8::MAX;
                }
                stats.promotion_kernel_rejected += 1;
                0
            }
        }
    }

    fn flush_pending(&mut self, remaining_budget: usize, stats: &mut SchemaCacheStats) -> usize {
        if self.pending.is_empty() {
            return 0;
        }
        if self.pending.len() < PROMOTION_BATCH_MIN && !self.pending_hot {
            return 0;
        }
        self.pending_hot = false;
        let batch = std::mem::take(&mut self.pending);
        let mut unique_batch: Vec<(u64, Skeleton)> = Vec::with_capacity(batch.len());
        let mut batch_shape_bytes = 0usize;
        for (fp_hash, shape) in batch {
            if self.contains_skeleton(fp_hash, &shape)
                || unique_batch.iter().any(|(existing_hash, existing)| {
                    *existing_hash == fp_hash && existing == &shape
                })
            {
                continue;
            }
            let est = shape.estimated_bytes() + shape.nodes.len() * 64;
            if batch_shape_bytes + est > remaining_budget {
                stats.budget_capped += 1;
                continue;
            }
            batch_shape_bytes += shape.estimated_bytes();
            unique_batch.push((fp_hash, shape));
        }
        if unique_batch.is_empty() {
            return 0;
        }
        if unique_batch.len() == 1 {
            let (fp_hash, shape) = unique_batch.pop().expect("single element");
            return self.promote_one(fp_hash, shape, remaining_budget, stats);
        }
        let base_bytes = self.base_prefix.estimated_bytes();
        let current = self.current_prefix();
        let Some(core) = current.theory().core() else {
            return 0;
        };
        let mut arena = TermArena::new();
        current.reset_arena(&mut arena);
        let integer = arena.insert_constant(core.int);
        let two = arena.insert_two();
        let mut declarations = Vec::with_capacity(unique_batch.len());
        let mut all_built = true;
        for (_, shape) in &unique_batch {
            match shape.build_declaration(&mut arena, integer, two) {
                Ok(decl) => declarations.push(decl),
                Err(_) => {
                    all_built = false;
                    break;
                }
            }
        }
        if all_built {
            let start_pos = current.signature_len();
            let mut kernel_budget = Budget::default();
            stats.promotion_flushes += 1;
            if let Ok(next_prefix) =
                current.extend_checked_definitions(arena, &declarations, &mut kernel_budget)
            {
                let next_kernel_delta = next_prefix.estimated_bytes().saturating_sub(base_bytes);
                let prev_total = self.total_bytes();
                let next_total = self.skeleton_bytes + batch_shape_bytes + next_kernel_delta;
                let added_bytes = next_total.saturating_sub(prev_total);
                if added_bytes <= remaining_budget {
                    let shared_decls: Rc<[Declaration]> =
                        Rc::from(next_prefix.signature_declarations());
                    self.extended_prefix = Some(next_prefix);
                    self.shared_declarations = Some(shared_decls);
                    for (offset, (fp_hash, shape)) in unique_batch.into_iter().enumerate() {
                        if let Ok(decl_index) = u32::try_from(start_pos + offset) {
                            self.insert_entry(fp_hash, shape, decl_index);
                            stats.promoted_schemas += 1;
                        }
                    }
                    self.skeleton_bytes += batch_shape_bytes;
                    self.kernel_delta_bytes = next_kernel_delta;
                    return added_bytes;
                }
            }
        }
        let mut total_added = 0usize;
        for (fp_hash, shape) in unique_batch {
            let avail = remaining_budget.saturating_sub(total_added);
            if avail == 0 {
                stats.budget_capped += 1;
                break;
            }
            total_added += self.promote_one(fp_hash, shape, avail, stats);
        }
        total_added
    }
}

/// Worker-local persistent cache of kernel-verified proof schemas (`T_S`),
/// owned directly by `PooledBoundedVerifier`'s `Denotation` (zero `Mutex`, zero
/// atomics, bounded by `SCHEMA_CACHE_MAX_BYTES`).
pub(super) struct WorkerSchemaCache {
    tiers: [Option<TierSchemaLayer>; TIER_SLOTS],
    active_tier: Option<IntegerTheoryTier>,
    max_bytes: usize,
    total_bytes: usize,
    stats: SchemaCacheStats,
    scratch: FingerprintScratch,
    telemetry_enabled: bool,
}

impl WorkerSchemaCache {
    pub(super) fn new() -> Self {
        Self::with_max_bytes(SCHEMA_CACHE_MAX_BYTES)
    }

    pub(super) fn with_max_bytes(max_bytes: usize) -> Self {
        Self {
            tiers: [const { None }; TIER_SLOTS],
            active_tier: None,
            max_bytes,
            total_bytes: 0,
            stats: SchemaCacheStats::default(),
            scratch: FingerprintScratch::default(),
            telemetry_enabled: std::env::var_os("OMEGA_SF1F_TELEMETRY").is_some(),
        }
    }

    #[inline]
    pub(super) fn set_active_tier(&mut self, tier: Option<IntegerTheoryTier>) {
        self.active_tier = tier;
    }

    #[inline]
    pub(super) fn record_receipt_only_call(&mut self) {
        self.stats.receipt_only_calls += 1;
    }

    #[inline]
    pub(super) fn record_online_stream_call(&mut self) {
        self.stats.online_stream_calls += 1;
    }

    #[inline]
    pub(super) fn extended_prefix(&self, tier: IntegerTheoryTier) -> Option<&CheckedIntegerPrefix> {
        self.tiers[tier_slot(tier)]
            .as_ref()
            .and_then(|layer| layer.extended_prefix.as_ref())
    }

    pub(super) fn active_extended_prefix(
        &self,
        tier: IntegerTheoryTier,
    ) -> Option<(usize, IntegerTheory, Rc<[Declaration]>)> {
        let layer = self.tiers[tier_slot(tier)].as_ref()?;
        let extended = layer.extended_prefix.as_ref()?;
        let decls = layer.shared_declarations.as_ref()?;
        Some((
            extended.signature_len(),
            extended.theory(),
            Rc::clone(decls),
        ))
    }

    #[inline]
    fn base_decl_len(&self, tier: IntegerTheoryTier) -> usize {
        self.tiers[tier_slot(tier)].as_ref().map_or_else(
            || CheckedIntegerPrefix::get(tier).signature_len(),
            |layer| layer.current_prefix().signature_len(),
        )
    }

    fn ensure_layer(&mut self, tier: IntegerTheoryTier) -> &mut TierSchemaLayer {
        self.tiers[tier_slot(tier)].get_or_insert_with(|| TierSchemaLayer::new(tier))
    }

    pub(super) fn flush_pending(&mut self, tier: IntegerTheoryTier) {
        let remaining = self.max_bytes.saturating_sub(self.total_bytes);
        if remaining == 0 {
            if let Some(layer) = self.tiers[tier_slot(tier)].as_mut()
                && !layer.pending.is_empty()
            {
                layer.pending.clear();
                layer.pending_hot = false;
                self.stats.budget_capped += 1;
            }
            return;
        }
        let Some(layer) = self.tiers[tier_slot(tier)].as_mut() else {
            return;
        };
        let added = layer.flush_pending(remaining, &mut self.stats);
        self.total_bytes += added;
    }

    #[cfg(test)]
    pub(super) fn stats(&self) -> SchemaCacheStats {
        self.stats
    }

    #[cfg(test)]
    pub(super) fn total_bytes(&self) -> usize {
        self.total_bytes
    }
}

impl Drop for WorkerSchemaCache {
    fn drop(&mut self) {
        if self.telemetry_enabled
            && (self.stats.receipt_only_calls > 0 || self.stats.online_stream_calls > 0)
        {
            eprintln!(
                "[sf1f-schema] receipt_calls={} online_calls={} conj_children={} single_roots={} prefilter_skip={} fp_reject={} persistent_hits={} chunk_hits={} promoted={} flushes={} kernel_reject={} budget_cap={} bytes={}",
                self.stats.receipt_only_calls,
                self.stats.online_stream_calls,
                self.stats.conjunction_children_seen,
                self.stats.single_roots_seen,
                self.stats.prefilter_skipped,
                self.stats.fingerprint_rejected,
                self.stats.persistent_hits,
                self.stats.chunk_local_hits,
                self.stats.promoted_schemas,
                self.stats.promotion_flushes,
                self.stats.promotion_kernel_rejected,
                self.stats.budget_capped,
                self.total_bytes,
            );
        }
    }
}

fn instantiate_children<'a>(
    elaboration: &mut Elaboration<'_>,
    children: impl Iterator<Item = (&'a ProofNode, &'a mut TermHandle)>,
    min_work: usize,
    allow_chunk_local: bool,
) -> Result<(), BoundedDenotationError> {
    let state = &mut elaboration.denotation;
    let Some(core) = state.tables.integer_theory.core() else {
        return Ok(());
    };
    let integer = state.constant(core.int);
    let two = state.two;
    let active_tier = state
        .worker_schemas
        .as_ref()
        .and_then(|cache| cache.active_tier);
    let persistent_decl_limit = match (state.worker_schemas.as_ref(), active_tier) {
        (Some(cache), Some(tier)) => cache.base_decl_len(tier),
        _ => 0,
    };

    let mut groups = FlatIndexMap::<Skeleton, usize>::default();
    let mut entries: Vec<(u64, Vec<TermHandle>, bool, bool, bool, Option<u32>)> = Vec::new();
    let mut sites = Vec::new();
    let mut local_scratch = FingerprintScratch::default();

    for (child, term) in children {
        if !matches!(
            state.arena.node(*term),
            mathematical_kernel::KernelTerm::Apply { .. }
        ) {
            continue;
        }
        if let Some(cache) = state.worker_schemas.as_mut() {
            cache.stats.conjunction_children_seen += 1;
        }
        if !proposition_supports_first_order_schema(&child.conclusion)
            || !proof_meets_min_work(&state.arena, *term, min_work)
        {
            if let Some(cache) = state.worker_schemas.as_mut() {
                cache.stats.prefilter_skipped += 1;
            }
            continue;
        }
        let goal = state.denote(&child.conclusion)?;
        let persistent_eligible = {
            let scratch = match state.worker_schemas.as_mut() {
                Some(cache) => &mut cache.scratch,
                None => &mut local_scratch,
            };
            let Some(eligible) = scratch.fingerprint(
                &state.arena,
                &state.declarations,
                integer,
                two,
                persistent_decl_limit,
                &elaboration.context_bindings,
                *term,
                goal,
            ) else {
                if let Some(cache) = state.worker_schemas.as_mut() {
                    cache.stats.fingerprint_rejected += 1;
                }
                continue;
            };
            eligible
        };

        // Fast path: already kernel-verified in this worker's persistent `T_S` layer
        // (ZERO heap allocations on hit!).
        if persistent_eligible
            && let Some(tier) = active_tier
            && let Some(cache) = state.worker_schemas.as_mut()
        {
            let fp_hash = cache.scratch.structural_hash();
            if let Some(position) = cache.tiers[tier_slot(tier)]
                .as_ref()
                .and_then(|layer| layer.lookup_scratch(fp_hash, &cache.scratch))
            {
                cache.stats.persistent_hits += 1;
                let args_len = cache.scratch.subjects.len();
                let premises_len = cache.scratch.premises.len();
                cache.scratch.subjects.reserve(premises_len);
                for idx in 0..premises_len {
                    let p = cache.scratch.premises[idx];
                    cache.scratch.subjects.push(p);
                }
                let mut result = state.arena.insert_constant(position);
                for &arg in &cache.scratch.subjects {
                    result = state.arena.insert_apply(result, arg);
                }
                cache.scratch.subjects.truncate(args_len);
                *term = result;
                continue;
            }
        }

        if !allow_chunk_local {
            if persistent_eligible
                && let Some(tier) = active_tier
                && let Some(cache) = state.worker_schemas.as_mut()
                && cache.scratch.is_persistent_worthwhile()
            {
                let fp_hash = cache.scratch.structural_hash();
                let scratch = &cache.scratch;
                let slot_idx = tier_slot(tier);
                let layer = cache.tiers[slot_idx].get_or_insert_with(|| TierSchemaLayer::new(tier));
                layer.note_miss_scratch(fp_hash, scratch, false);
            }
            continue;
        }
        let (shape, fp_hash, site, has_premises, worthwhile) = {
            let scratch = match state.worker_schemas.as_ref() {
                Some(cache) => &cache.scratch,
                None => &local_scratch,
            };
            (
                scratch.to_skeleton(),
                scratch.structural_hash(),
                scratch.to_site(),
                !scratch.premises.is_empty(),
                persistent_eligible && scratch.is_persistent_worthwhile(),
            )
        };

        let group = if let Some(&group) = groups.get(&shape) {
            group
        } else {
            let group = entries.len();
            groups.insert(shape, group);
            entries.push((
                fp_hash,
                site.subjects.clone(),
                false,
                has_premises,
                worthwhile,
                None,
            ));
            group
        };
        if entries[group].1 != site.subjects {
            entries[group].2 = true;
        }
        sites.push((group, site, term));
    }

    for (shape, &group) in groups.iter() {
        let (fp_hash, _, distinct, has_premises, worthwhile, position) = &mut entries[group];
        if *distinct && *has_premises {
            *position = Some(shape.define(state, integer, two)?);
            if let Some(cache) = state.worker_schemas.as_mut() {
                cache.stats.chunk_local_hits += 1;
            }
        }
        if *worthwhile
            && let Some(tier) = active_tier
            && let Some(cache) = state.worker_schemas.as_mut()
        {
            cache
                .ensure_layer(tier)
                .note_miss_owned(*fp_hash, shape.clone(), *distinct);
        }
    }
    for (group, mut site, term) in sites {
        if let Some(position) = entries[group].5 {
            site.subjects.extend(site.premises);
            *term = state.app_const(position, &site.subjects);
        }
    }
    Ok(())
}

pub(super) fn instantiate_repeated<'a, 'p: 'a>(
    elaboration: &mut Elaboration<'_>,
    children: impl Iterator<Item = &'a mut (&'p ProofNode, TermHandle)>,
) -> Result<(), BoundedDenotationError> {
    instantiate_children(
        elaboration,
        children.map(|(child, term)| (*child, term)),
        MIN_CHUNK_PROOF_WORK,
        true,
    )
}

pub(super) fn instantiate_repeated_online<'a>(
    elaboration: &mut Elaboration<'_>,
    children: impl Iterator<Item = (&'a ProofNode, &'a mut TermHandle)>,
) -> Result<(), BoundedDenotationError> {
    instantiate_children(
        elaboration,
        children,
        MIN_PERSISTENT_PROOF_WORK_WITH_PREMISES,
        false,
    )
}

/// Checks a single non-conjunction root proof spine against this worker's
/// persistent `T_S` layer, reusing an already-verified schema in O(args) with
/// zero heap allocations or recording repeated cross-obligation shapes for
/// batched promotion after verification.
pub(super) fn instantiate_single(
    elaboration: &mut Elaboration<'_>,
    goal: &Proposition,
    term: &mut TermHandle,
) -> Result<(), BoundedDenotationError> {
    let state = &mut elaboration.denotation;
    let Some(tier) = state
        .worker_schemas
        .as_ref()
        .and_then(|cache| cache.active_tier)
    else {
        return Ok(());
    };
    if !matches!(
        state.arena.node(*term),
        mathematical_kernel::KernelTerm::Apply { .. }
    ) {
        return Ok(());
    }
    let Some(core) = state.tables.integer_theory.core() else {
        return Ok(());
    };
    if let Some(cache) = state.worker_schemas.as_mut() {
        cache.stats.single_roots_seen += 1;
    }
    if !proposition_supports_first_order_schema(goal)
        || !proof_meets_min_work(&state.arena, *term, MIN_PERSISTENT_PROOF_WORK_WITH_PREMISES)
    {
        if let Some(cache) = state.worker_schemas.as_mut() {
            cache.stats.prefilter_skipped += 1;
        }
        return Ok(());
    }
    let integer = state.constant(core.int);
    let two = state.two;
    let persistent_decl_limit = state
        .worker_schemas
        .as_ref()
        .map_or(0, |cache| cache.base_decl_len(tier));
    let goal_term = state.denote(goal)?;
    let Some(cache) = state.worker_schemas.as_mut() else {
        return Ok(());
    };
    let Some(persistent_eligible) = cache.scratch.fingerprint(
        &state.arena,
        &state.declarations,
        integer,
        two,
        persistent_decl_limit,
        &elaboration.context_bindings,
        *term,
        goal_term,
    ) else {
        cache.stats.fingerprint_rejected += 1;
        return Ok(());
    };
    if !persistent_eligible || !cache.scratch.is_persistent_worthwhile() {
        return Ok(());
    }
    let fp_hash = cache.scratch.structural_hash();
    if let Some(position) = cache.tiers[tier_slot(tier)]
        .as_ref()
        .and_then(|layer| layer.lookup_scratch(fp_hash, &cache.scratch))
    {
        cache.stats.persistent_hits += 1;
        let mut result = state.arena.insert_constant(position);
        for &arg in &cache.scratch.subjects {
            result = state.arena.insert_apply(result, arg);
        }
        for &arg in &cache.scratch.premises {
            result = state.arena.insert_apply(result, arg);
        }
        *term = result;
    } else {
        let scratch = &cache.scratch;
        let slot_idx = tier_slot(tier);
        let layer = cache.tiers[slot_idx].get_or_insert_with(|| TierSchemaLayer::new(tier));
        layer.note_miss_scratch(fp_hash, scratch, false);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ProofNode, ProofRule};
    use semantic_vocabulary::{
        EvidenceIdentity, IntegerSign, IntegerType, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use std::sync::Arc;

    fn u64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn val(index: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(index).unwrap(), ScalarType::Integer(u64_ty()))
    }

    fn make_transitivity_conjunction(
        offset: u64,
    ) -> (PropositionContext, Proposition, Vec<Proposition>, ProofNode) {
        let context = PropositionContext::from_value_types((1..=6).map(|idx| {
            (
                ValueId::new(offset + idx).unwrap(),
                ScalarType::Integer(u64_ty()),
            )
        }));
        let a = val(offset + 1);
        let b = val(offset + 2);
        let c = val(offset + 3);
        let d = val(offset + 4);
        let e = val(offset + 5);
        let f = val(offset + 6);
        let assumptions = vec![
            Proposition::Equal(a.clone(), b.clone()),
            Proposition::Equal(b, c.clone()),
            Proposition::Equal(d.clone(), e.clone()),
            Proposition::Equal(e, f.clone()),
        ];
        let g1 = Proposition::Equal(a, c);
        let g2 = Proposition::Equal(d, f);
        let goal = Proposition::Conjunction(vec![g1.clone(), g2.clone()]);
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ConjunctionIntroduction(vec![
                Arc::new(ProofNode {
                    conclusion: g1,
                    rule: ProofRule::EqualityTransitivity {
                        left_equals_middle: Arc::new(ProofNode {
                            conclusion: assumptions[0].clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        middle_equals_right: Arc::new(ProofNode {
                            conclusion: assumptions[1].clone(),
                            rule: ProofRule::Assumption { index: 1 },
                        }),
                    },
                }),
                Arc::new(ProofNode {
                    conclusion: g2,
                    rule: ProofRule::EqualityTransitivity {
                        left_equals_middle: Arc::new(ProofNode {
                            conclusion: assumptions[2].clone(),
                            rule: ProofRule::Assumption { index: 2 },
                        }),
                        middle_equals_right: Arc::new(ProofNode {
                            conclusion: assumptions[3].clone(),
                            rule: ProofRule::Assumption { index: 3 },
                        }),
                    },
                }),
            ]),
        };
        (context.expect("valid context"), goal, assumptions, proof)
    }

    #[test]
    fn worker_persistent_schema_cache_reuses_checked_ts_across_obligations_and_streams() {
        // Obligations 1 & 2 warm up and batch-promote the repeated spine into
        // the worker-persistent kernel-checked `T_S` layer; obligation 3 hits
        // `T_S` directly on both children with zero chunk-local definitions.
        for offset in [0u64, 100, 150, 175] {
            let (ctx, goal, assumptions, proof) = make_transitivity_conjunction(offset);
            let receipt = super::super::verify_bounded_proof_evidence_receipt_only(
                &ctx,
                &goal,
                &assumptions,
                &[],
                &[],
                &proof,
                &mut Budget::default(),
                false,
            )
            .expect("obligation must verify");
            assert_eq!(receipt.assumption_closure, 6);
        }

        // Verify stats on this thread's pooled verifier directly.
        {
            let mut guard = super::super::BoundedVerifierGuard::acquire();
            let cache = guard
                .get_mut()
                .denotation
                .as_ref()
                .unwrap()
                .worker_schemas
                .as_ref()
                .unwrap();
            let stats = cache.stats();
            assert!(
                stats.promoted_schemas >= 1,
                "expected >= 1 promoted T_S schema, got {:?}",
                stats
            );
            assert!(
                stats.persistent_hits >= 2,
                "expected >= 2 persistent T_S hits on third obligation, got {:?}",
                stats
            );
            assert!(cache.total_bytes() <= SCHEMA_CACHE_MAX_BYTES);
        }

        // Negative soundness twin: mutated goal with swapped conclusion must FAIL CLOSED
        // even with warm T_S!
        let (ctx_bad, _, assumptions_bad, proof_bad) = make_transitivity_conjunction(200);
        let bogus_goal = Proposition::Conjunction(vec![
            Proposition::Equal(val(201), val(206)),
            Proposition::Equal(val(204), val(203)),
        ]);
        assert!(
            super::super::verify_bounded_proof_evidence_receipt_only(
                &ctx_bad,
                &bogus_goal,
                &assumptions_bad,
                &[],
                &[],
                &proof_bad,
                &mut Budget::default(),
                false,
            )
            .is_err(),
            "mutated conclusion must fail closed even with warm T_S"
        );

        // Also test online proof stream with warm T_S (both valid and invalid).
        struct PairStream {
            step: usize,
            goals: [Proposition; 2],
            assumptions: [Proposition; 4],
        }
        impl crate::OnlineProofStream for PairStream {
            fn next_root(
                &mut self,
                _goal: &Proposition,
            ) -> Result<(Option<Proposition>, crate::OnlineProofRule), crate::ProofError>
            {
                Ok((
                    Some(Proposition::Conjunction(self.goals.to_vec())),
                    crate::OnlineProofRule::ConjunctionIntroduction { count: 2 },
                ))
            }
            fn next_child(
                &mut self,
                parent_rule: &crate::OnlineProofRule,
                _parent_conclusion: Option<&Proposition>,
                _prior: &[&Proposition],
                position: usize,
            ) -> Result<(Option<Proposition>, crate::OnlineProofRule), crate::ProofError>
            {
                match parent_rule {
                    crate::OnlineProofRule::ConjunctionIntroduction { .. } => {
                        self.step = position;
                        Ok((
                            Some(self.goals[position].clone()),
                            crate::OnlineProofRule::EqualityTransitivity { right_first: false },
                        ))
                    }
                    crate::OnlineProofRule::EqualityTransitivity { .. } => {
                        let idx = self.step * 2 + position;
                        Ok((
                            Some(self.assumptions[idx].clone()),
                            crate::OnlineProofRule::Assumption { index: idx },
                        ))
                    }
                    crate::OnlineProofRule::ValueEqualityTransport { .. }
                    | crate::OnlineProofRule::PredicateDenotation
                    | crate::OnlineProofRule::Primitive(_)
                    | crate::OnlineProofRule::SemanticAxiom { .. }
                    | crate::OnlineProofRule::Assumption { .. }
                    | crate::OnlineProofRule::ConjunctionElimination { .. }
                    | crate::OnlineProofRule::DisjunctionIntroduction { .. }
                    | crate::OnlineProofRule::DisjunctionElimination { .. }
                    | crate::OnlineProofRule::ImplicationIntroduction
                    | crate::OnlineProofRule::ImplicationElimination
                    | crate::OnlineProofRule::EqualitySymmetry
                    | crate::OnlineProofRule::IntegerOrderWeakening
                    | crate::OnlineProofRule::IntegerOrderDiscreteness
                    | crate::OnlineProofRule::IntegerMathOrderTranslation { .. }
                    | crate::OnlineProofRule::IntegerOrderAntisymmetry
                    | crate::OnlineProofRule::IntegerSubtractOrder
                    | crate::OnlineProofRule::IntegerAddOrder
                    | crate::OnlineProofRule::IntegerSubtractAntitone
                    | crate::OnlineProofRule::IntegerLessOrEqualTransitivity { .. }
                    | crate::OnlineProofRule::IntegerStrictOrderTransitivity { .. }
                    | crate::OnlineProofRule::IntegerOrderSubstitution { .. }
                    | crate::OnlineProofRule::IntegerAffineBound { .. }
                    | crate::OnlineProofRule::IntegerExactAddDefinitionBound { .. }
                    | crate::OnlineProofRule::IntegerExactSubtractDefinitionBound { .. }
                    | crate::OnlineProofRule::IntegerCastBound { .. }
                    | crate::OnlineProofRule::IntegerCorrelatedForbiddenRoots { .. }
                    | crate::OnlineProofRule::IntegerPowerOfTwoOrder
                    | crate::OnlineProofRule::IeeeFloatOrderChain { .. }
                    | crate::OnlineProofRule::FloatMeaningNormalization { .. }
                    | crate::OnlineProofRule::FloatIntegerConversion { .. }
                    | crate::OnlineProofRule::IntegerFloatExact
                    | crate::OnlineProofRule::StructuralCaseExhaustion
                    | crate::OnlineProofRule::IntegerMultiplyOrder
                    | crate::OnlineProofRule::IntegerMathRemainderZero { .. } => {
                        Err(crate::ProofError::RulePremiseMismatch("unexpected parent"))
                    }
                }
            }
            fn finish_regular_node(
                &mut self,
                _rule: &crate::OnlineProofRule,
                conclusion: Option<Proposition>,
                _children: &[&Proposition],
            ) -> Result<Proposition, crate::ProofError> {
                Ok(conclusion.expect("explicit conclusion"))
            }
            fn push_local_scope(&mut self, _assumption: Option<Proposition>) {}
            fn pop_local_scope(&mut self) {}
            fn finish(&mut self) -> Result<(), crate::ProofError> {
                Ok(())
            }
        }

        let (ctx3, goal3, assumptions3, _) = make_transitivity_conjunction(300);
        let Proposition::Conjunction(goal_parts) = &goal3 else {
            unreachable!();
        };
        let mut stream = PairStream {
            step: 0,
            goals: [goal_parts[0].clone(), goal_parts[1].clone()],
            assumptions: [
                assumptions3[0].clone(),
                assumptions3[1].clone(),
                assumptions3[2].clone(),
                assumptions3[3].clone(),
            ],
        };
        let online_ok = crate::verify_online_proof_stream(
            &ctx3,
            &goal3,
            &assumptions3,
            &[],
            EvidenceIdentity::new(1).unwrap(),
            crate::ProofSystemMarker::CURRENT,
            &mut stream,
        );
        assert!(online_ok.is_ok(), "online stream failed: {:?}", online_ok);
        {
            let mut guard = super::super::BoundedVerifierGuard::acquire();
            let stats = guard
                .get_mut()
                .denotation
                .as_ref()
                .unwrap()
                .worker_schemas
                .as_ref()
                .unwrap()
                .stats();
            assert!(
                stats.persistent_hits >= 4,
                "expected online stream to hit persistent T_S too, got {:?}",
                stats
            );
        }

        // Online stream negative soundness twin: mismatched assumption indices must fail closed!
        let mut bad_stream = PairStream {
            step: 0,
            goals: [
                Proposition::Equal(val(301), val(306)),
                Proposition::Equal(val(304), val(303)),
            ],
            assumptions: [
                assumptions3[0].clone(),
                assumptions3[1].clone(),
                assumptions3[2].clone(),
                assumptions3[3].clone(),
            ],
        };
        let online_bad = crate::verify_online_proof_stream(
            &ctx3,
            &Proposition::Conjunction(bad_stream.goals.to_vec()),
            &assumptions3,
            &[],
            EvidenceIdentity::new(1).unwrap(),
            crate::ProofSystemMarker::CURRENT,
            &mut bad_stream,
        );
        assert!(
            online_bad.is_err(),
            "online stream with mismatched endpoints must fail closed"
        );
    }

    #[test]
    fn worker_schema_cache_enforces_byte_budget_and_kernel_rejects_assumptions() {
        // 1. Zero-byte cap prevents any persistent promotion while keeping verification sound.
        let mut cache = WorkerSchemaCache::with_max_bytes(0);
        let base = CheckedIntegerPrefix::get(IntegerTheoryTier::Core);
        let mut arena = TermArena::new();
        base.reset_arena(&mut arena);
        let int = arena.insert_constant(base.theory().core().unwrap().int);
        let axiom = Declaration::assumption(0, int);
        assert!(
            base.extend_checked_definitions(arena, &[axiom], &mut Budget::default())
                .is_err(),
            "CheckedIntegerPrefix::extend_checked_definitions must reject assumptions"
        );

        // Confirm budget cap stops promotion without crashing.
        let dummy = Skeleton {
            nodes: vec![Node::Subject(1)],
            proof: 0,
            goal: 0,
            domains: Vec::new(),
            subject_is_bool: vec![false],
            proof_work_nodes: 10,
        };
        cache
            .ensure_layer(IntegerTheoryTier::Core)
            .pending
            .push((1, dummy));
        cache.ensure_layer(IntegerTheoryTier::Core).pending_hot = true;
        cache.flush_pending(IntegerTheoryTier::Core);
        assert_eq!(cache.total_bytes(), 0);
        assert_eq!(cache.stats().promoted_schemas, 0);
        assert!(cache.stats().budget_capped >= 1);
    }
}

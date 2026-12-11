//! Infer, check and compare mathematical terms in the supplied context.

mod compared;
mod comparison;
mod driver;
mod inferred_frames;
mod operations;

use super::{
    Context, CoreError, box_body_type, infer_leaf_type, inferred_sort, inferred_sort_is_strict,
};
use crate::conversion::{Budget, weak_head_normalize};
use crate::substitution::{shift, substitute};
use crate::term::{Sort, Term, TermArena, TermHandle};
use driver::{drive_in_context, drive_in_mut_context};

pub(super) fn infer(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, CoreError> {
    drive(arena, context, Operation::Infer(term), budget).map(JudgmentValue::require_inferred)
}

pub(super) fn check(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    drive(arena, context, Operation::Check { term, expected }, budget)
        .map(JudgmentValue::require_checked)
}

pub(super) fn convert(
    arena: &mut TermArena,
    context: &Context,
    left: TermHandle,
    right: TermHandle,
    shared_type: TermHandle,
    budget: &mut Budget,
    retained: &dyn Fn(u32) -> bool,
) -> Result<bool, CoreError> {
    let query = comparison::Query {
        terms: comparison::Terms { left, right },
        shared_type,
        retained,
    };
    // A public conversion question owns both operand judgments. Internal
    // comparisons already have their premises from typing continuations.
    drive(arena, context, Operation::CheckConversion(query), budget)
        .map(JudgmentValue::require_converted)
}

fn drive<'a>(
    arena: &mut TermArena,
    context: &Context,
    operation: Operation<'a>,
    budget: &mut Budget,
) -> Result<JudgmentValue, CoreError> {
    drive_in_context(
        arena,
        context,
        operation,
        budget,
        &mut InferredTypes::under_arena(arena, context),
    )
}

#[derive(Default)]
pub(crate) struct JudgmentStack(Vec<Pending<'static>>);

impl JudgmentStack {
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }
}

pub(crate) fn infer_sort_cached_in(
    arena: &mut TermArena,
    context: &mut Context,
    stack: &mut JudgmentStack,
    term: TermHandle,
    budget: &mut Budget,
    inferred: &mut InferredTypes,
) -> Result<Sort, CoreError> {
    let ty = drive_in_mut_context(
        arena,
        context,
        &mut stack.0,
        Operation::Infer(term),
        budget,
        inferred,
    )?
    .require_inferred();
    inferred_sort(arena, context, term, ty, budget)
}

pub(crate) fn check_formed_cached_in(
    arena: &mut TermArena,
    context: &mut Context,
    stack: &mut JudgmentStack,
    term: TermHandle,
    expected: TermHandle,
    expected_sort: Sort,
    budget: &mut Budget,
    inferred: &mut InferredTypes,
) -> Result<(), CoreError> {
    drive_in_mut_context(
        arena,
        context,
        &mut stack.0,
        Operation::CheckFormed {
            term,
            expected,
            sort: Some(expected_sort),
        },
        budget,
        inferred,
    )
    .map(JudgmentValue::require_checked)
}

pub(crate) fn check_proof_evidence_context(
    arena: &mut TermArena,
    context: Context,
    bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    let mut inferred = InferredTypes::under_arena(arena, &context);
    check_proof_evidence_context_with_cache(
        arena,
        context,
        bindings,
        term,
        expected,
        budget,
        &mut inferred,
    )
}

pub(crate) fn check_proof_evidence_context_with_cache(
    arena: &mut TermArena,
    mut context: Context,
    bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
    inferred: &mut InferredTypes,
) -> Result<(), CoreError> {
    // Each binding and the final proof use the same checked signature.
    // The scope key distinguishes terms under different binder prefixes.
    let checked_sig = context.signature().is_checked();
    context.set_checked_environment(checked_sig);
    let mut pending = Vec::new();
    for &binding in bindings {
        let ty = drive_in_mut_context(
            arena,
            &mut context,
            &mut pending,
            Operation::Infer(binding),
            budget,
            inferred,
        )?
        .require_inferred();
        inferred_sort(arena, &context, binding, ty, budget)?;
        context.bindings.push(binding);
    }
    drive_in_mut_context(
        arena,
        &mut context,
        &mut pending,
        Operation::Check { term, expected },
        budget,
        inferred,
    )
    .map(JudgmentValue::require_checked)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct InferenceScope(usize);

trait FlatMapKey: Copy + Eq {
    fn hash_slot(self) -> usize;
}

impl FlatMapKey for TermHandle {
    #[inline]
    fn hash_slot(self) -> usize {
        let k = (self.arena_index() as u64) | ((self.generation() as u64) << 32);
        let h = k.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (h ^ (h >> 32)) as usize
    }
}

impl FlatMapKey for (InferenceScope, TermHandle) {
    #[inline]
    fn hash_slot(self) -> usize {
        let a = self.0.0 as u64;
        let b = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let h = a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b.wrapping_mul(0x517c_c1b7_2722_0a95);
        (h ^ (h >> 32)) as usize
    }
}

const FLAT_MAP_LINEAR_LIMIT: usize = 8;

/// Flat open-addressed table staying zero-allocation when empty, scanning
/// linearly up to 8 entries without a bucket table, and spilling to a
/// power-of-two `buckets: Vec<u32>` (`0` = empty, `entry - 1` = index in
/// `entries`) for larger scopes while retaining capacity across `clear()`.
struct FlatOpenMap<K: FlatMapKey, V: Copy> {
    entries: Vec<(K, V)>,
    buckets: Vec<u32>,
}

impl<K: FlatMapKey, V: Copy> Default for FlatOpenMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<K: FlatMapKey, V: Copy> FlatOpenMap<K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.entries.clear();
            if !self.buckets.is_empty() {
                self.buckets.fill(0);
            }
        }
    }

    #[inline]
    fn get(&self, key: K) -> Option<V> {
        if self.buckets.is_empty() {
            for &(k, v) in &self.entries {
                if k == key {
                    return Some(v);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (k, v) = self.entries[(entry - 1) as usize];
            if k == key {
                return Some(v);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) {
        if self.buckets.is_empty() {
            for (k, v) in &mut self.entries {
                if *k == key {
                    *v = value;
                    return;
                }
            }
            if self.entries.len() < FLAT_MAP_LINEAR_LIMIT {
                self.entries.push((key, value));
                return;
            }
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((key, value));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return;
            }
            let idx = (entry - 1) as usize;
            if self.entries[idx].0 == key {
                self.entries[idx].1 = value;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn get_or_insert(&mut self, key: K, default: V) -> V {
        if self.buckets.is_empty() {
            for &(k, v) in &self.entries {
                if k == key {
                    return v;
                }
            }
            if self.entries.len() < FLAT_MAP_LINEAR_LIMIT {
                self.entries.push((key, default));
                return default;
            }
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((key, default));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return default;
            }
            let (k, v) = self.entries[(entry - 1) as usize];
            if k == key {
                return v;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow_buckets(&mut self, new_len: usize) {
        self.buckets.clear();
        self.buckets.resize(new_len, 0);
        let mask = new_len - 1;
        for (index, &(key, _)) in self.entries.iter().enumerate() {
            let mut slot = key.hash_slot() & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }
}

/// One drive keeps its signature, universe scope and initial bindings.
/// Inference and comparison can both extend that context. Distinguish
/// their actual local bindings even at the same depth.
#[derive(Default)]
pub(crate) struct InferredTypes {
    initial_bindings: usize,
    base_len: u32,
    scopes: FlatOpenMap<(InferenceScope, TermHandle), InferenceScope>,
    active_bindings: Vec<(TermHandle, InferenceScope)>,
    prefix_scope_zero: FlatOpenMap<TermHandle, TermHandle>,
    scope_zero: Vec<Option<(u32, TermHandle)>>,
    types: FlatOpenMap<(InferenceScope, TermHandle), TermHandle>,
}

impl InferredTypes {
    pub(crate) fn for_arena(arena: &TermArena) -> Self {
        Self {
            base_len: arena.base_len_u32(),
            ..Self::default()
        }
    }

    pub(crate) fn clear_scoped(&mut self) {
        self.initial_bindings = 0;
        self.scopes.clear();
        self.active_bindings.clear();
        self.types.clear();
    }

    #[cfg(test)]
    fn under(context: &Context) -> Self {
        Self {
            initial_bindings: context.len(),
            ..Self::default()
        }
    }

    fn under_arena(arena: &TermArena, context: &Context) -> Self {
        Self {
            initial_bindings: context.len(),
            base_len: arena.base_len_u32(),
            ..Self::default()
        }
    }

    #[inline]
    fn get(&self, scope: InferenceScope, term: TermHandle) -> Option<TermHandle> {
        if scope.0 == 0 {
            let idx = term.arena_index();
            if idx <= self.base_len {
                return self.prefix_scope_zero.get(term);
            }
            let (generation, ty) = self
                .scope_zero
                .get((idx - self.base_len) as usize)
                .copied()
                .flatten()?;
            (generation == term.generation()).then_some(ty)
        } else {
            self.types.get((scope, term))
        }
    }

    #[inline]
    fn insert(&mut self, scope: InferenceScope, term: TermHandle, ty: TermHandle) {
        if scope.0 == 0 {
            let idx = term.arena_index();
            if idx <= self.base_len {
                self.prefix_scope_zero.insert(term, ty);
                return;
            }
            let slot = (idx - self.base_len) as usize;
            if slot >= self.scope_zero.len() {
                self.scope_zero.resize(slot + 1, None);
            }
            self.scope_zero[slot] = Some((term.generation(), ty));
        } else {
            self.types.insert((scope, term), ty);
        }
    }

    #[inline]
    fn scope(&mut self, context: &Context) -> InferenceScope {
        let bindings = &context.bindings[self.initial_bindings..];
        if bindings.is_empty() {
            if !self.active_bindings.is_empty() {
                self.active_bindings.clear();
            }
            return InferenceScope(0);
        }
        let mut common = 0;
        while common < self.active_bindings.len()
            && common < bindings.len()
            && self.active_bindings[common].0 == bindings[common]
        {
            common += 1;
        }
        self.active_bindings.truncate(common);
        let mut scope = self
            .active_bindings
            .last()
            .map_or(InferenceScope(0), |&(_, scope)| scope);
        for &binding in &bindings[common..] {
            let next = InferenceScope(self.scopes.len() + 1);
            scope = self.scopes.get_or_insert((scope, binding), next);
            self.active_bindings.push((binding, scope));
        }
        scope
    }
}

#[test]
fn only_binders_introduced_during_inference_receive_scope_keys() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let empty = arena.insert(Term::Empty);
    let mut context = Context::empty();
    context.bindings.resize(2_048, two);
    let mut inferred = InferredTypes::under(&context);
    let base = inferred.scope(&context);
    assert!(inferred.scopes.is_empty());

    let first = inferred.scope(&context.extend(two));
    let second = inferred.scope(&context.extend(empty));
    assert_ne!(first, second);
    assert_eq!(inferred.scope(&context.extend(two)), first);
    assert_eq!(inferred.scope(&context), base);
    assert_eq!(inferred.scopes.len(), 2);
}

#[test]
fn flat_inferred_types_spills_buckets_and_preserves_scope_zero_across_clear_scoped() {
    let mut arena = TermArena::new();
    let base_ty = arena.insert(Term::Two);
    let mut context = Context::empty();
    let mut inferred = InferredTypes::for_arena(&arena);
    inferred.insert(InferenceScope(0), base_ty, base_ty);
    assert_eq!(inferred.get(InferenceScope(0), base_ty), Some(base_ty));

    // Create 20 distinct scopes (> FLAT_MAP_LINEAR_LIMIT = 8) so both `scopes`
    // and `types` spill and rehash their open-addressed bucket tables.
    let mut handles = Vec::new();
    let mut scope_ids = Vec::new();
    for i in 0..20u32 {
        let v = arena.insert(Term::Variable(i));
        handles.push(v);
        let sc = inferred.scope(&context.extend(v));
        scope_ids.push(sc);
        inferred.insert(sc, v, base_ty);
    }
    for (idx, (&v, &sc)) in handles.iter().zip(scope_ids.iter()).enumerate() {
        assert_eq!(inferred.scope(&context.extend(v)), sc, "scope {idx}");
        assert_eq!(inferred.get(sc, v), Some(base_ty));
    }
    // `clear_scoped` wipes scoped entries & trie but retains scope-zero cache.
    inferred.clear_scoped();
    assert!(inferred.scopes.is_empty());
    assert_eq!(inferred.get(InferenceScope(0), base_ty), Some(base_ty));
    assert_eq!(inferred.get(scope_ids[0], handles[0]), None);
    // Re-inserting into cleared spilled buckets works cleanly.
    context.bindings.push(handles[0]);
    let reopened = inferred.scope(&context);
    assert_eq!(reopened, InferenceScope(1));
    inferred.insert(reopened, handles[0], handles[1]);
    assert_eq!(inferred.get(reopened, handles[0]), Some(handles[1]));
}

enum Formation {
    Pi,
    Sigma,
}

enum Layer {
    Squash,
    Box,
}

enum IdentityUse {
    Formation { left: TermHandle, right: TermHandle },
    Reflexivity { value: TermHandle },
}

struct IdentityElimination {
    motive: TermHandle,
    base: TermHandle,
    endpoint: TermHandle,
    proof: TermHandle,
    ty: TermHandle,
    fixed: TermHandle,
}

enum MotiveUse {
    Identity(IdentityElimination),
    Two {
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    Box {
        payload: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
}

enum Compared {
    Endpoint {
        elimination: IdentityElimination,
        recorded: TermHandle,
    },
    IdentityMotive {
        elimination: IdentityElimination,
        proof_domain: TermHandle,
        motive_codomain: TermHandle,
        expected_domain: TermHandle,
        prefix: usize,
    },
    Motive {
        motive: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        scrutinee_type: TermHandle,
        use_kind: MotiveUse,
    },
    Argument {
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
        argument_type: TermHandle,
    },
    Annotation {
        domain: TermHandle,
        body: TermHandle,
        expected_domain: TermHandle,
        codomain: TermHandle,
    },
    Check {
        expected: TermHandle,
        actual: TermHandle,
    },
}

enum Pending<'a> {
    RememberInference {
        scope: InferenceScope,
        term: TermHandle,
    },
    Compared(Compared),
    ConversionScope {
        prefix: usize,
    },
    Conversion(comparison::Work<'a>),
    ConversionType(comparison::Query<'a>),
    ConversionLeft {
        query: comparison::Query<'a>,
        sort: Sort,
        shared_sort: TermHandle,
    },
    ConversionRight {
        query: comparison::Query<'a>,
        shared_sort: TermHandle,
    },
    IdentityProof {
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },
    IdentityEndpoint {
        elimination: IdentityElimination,
        recorded: TermHandle,
    },
    IdentityMotiveDomain {
        elimination: IdentityElimination,
        proof_domain: TermHandle,
        motive_codomain: TermHandle,
        expected_domain: TermHandle,
        prefix: usize,
    },
    IdentityBase {
        motive: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },

    MotiveType {
        motive: TermHandle,
        scrutinee_type: TermHandle,
        use_kind: MotiveUse,
    },
    MotiveDomain {
        motive: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        scrutinee_type: TermHandle,
        use_kind: MotiveUse,
    },
    CaseScrutinee {
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    CaseZero {
        motive: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    ReturnApplication {
        function: TermHandle,
        argument: TermHandle,
    },
    BoxScrutinee {
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
    SquashScrutinee {
        proposition: TermHandle,
        function: TermHandle,
        scrutinee: TermHandle,
    },
    SquashTarget {
        proposition: TermHandle,
        function: TermHandle,
        carrier: TermHandle,
    },

    IdentityDomain {
        ty: TermHandle,
        use_kind: IdentityUse,
    },
    IdentityLeft {
        ty: TermHandle,
        right: TermHandle,
        sort: Sort,
    },
    IdentityRight {
        sort: Sort,
    },
    ReflexivityValue {
        ty: TermHandle,
        value: TermHandle,
    },
    LayerDomain {
        layer: Layer,
        ty: TermHandle,
        value: TermHandle,
    },
    LayerIntroduction {
        layer: Layer,
        ty: TermHandle,
    },
    EmptyTarget {
        ty: TermHandle,
        scrutinee: TermHandle,
    },
    ReturnType {
        ty: TermHandle,
    },

    CheckScope {
        prefix: usize,
    },
    CheckExpected {
        term: TermHandle,
        expected: TermHandle,
    },
    CheckActual {
        expected: TermHandle,
        expected_sort: Option<Sort>,
    },
    CheckActualSort {
        expected: TermHandle,
        actual: TermHandle,
    },
    CheckPairSecond {
        first: TermHandle,
        second: TermHandle,
        codomain: TermHandle,
        prefix: usize,
    },
    CheckLambdaDomain {
        domain: TermHandle,
        body: TermHandle,
        expected_domain: TermHandle,
        codomain: TermHandle,
    },
    CheckLambdaAnnotation {
        domain: TermHandle,
        body: TermHandle,
        expected_domain: TermHandle,
        codomain: TermHandle,
        shared_domain: TermHandle,
    },
    ApplyPair {
        argument: TermHandle,
        codomain: TermHandle,
    },

    FormationDomain {
        formation: Formation,
        domain: TermHandle,
        codomain: TermHandle,
    },
    FormationCodomain {
        formation: Formation,
        codomain: TermHandle,
        domain_sort: Sort,
        prefix: usize,
    },
    Layer {
        layer: Layer,
        domain: TermHandle,
    },
    LambdaDomain {
        domain: TermHandle,
        body: TermHandle,
    },
    LambdaBody {
        domain: TermHandle,
        prefix: usize,
    },
    PairFirst {
        second: TermHandle,
    },
    PairSecond {
        first_type: TermHandle,
    },
    ApplyFunction {
        function: TermHandle,
        argument: TermHandle,
    },
    ApplyArgument {
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
    },
    ApplyDomain {
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
        argument_type: TermHandle,
    },
    Projection {
        is_first: bool,
        pair: TermHandle,
    },
}

enum Operation<'a> {
    CheckConversion(comparison::Query<'a>),
    Convert(comparison::Query<'a>),
    Infer(TermHandle),
    Check {
        term: TermHandle,
        expected: TermHandle,
    },
    // Only a completed expected-type check or a checked binder introduction
    // constructs this state. Substitution preserves formation after the first
    // pair component checks; it does not establish that component's type.
    CheckFormed {
        term: TermHandle,
        expected: TermHandle,
        sort: Option<Sort>,
    },
}

enum JudgmentValue {
    Inferred(TermHandle),
    Checked,
    Converted(bool),
}

impl JudgmentValue {
    fn require_inferred(self) -> TermHandle {
        match self {
            Self::Inferred(ty) => ty,
            Self::Checked | Self::Converted(_) => {
                unreachable!("inference continuation consumes an inferred type")
            }
        }
    }

    fn require_converted(self) -> bool {
        match self {
            Self::Converted(equal) => equal,
            Self::Inferred(_) | Self::Checked => {
                unreachable!("conversion continuation consumes a comparison")
            }
        }
    }

    fn require_checked(self) {
        match self {
            Self::Checked => {}
            Self::Inferred(_) | Self::Converted(_) => {
                unreachable!("checking continuation consumes a completed check")
            }
        }
    }
}

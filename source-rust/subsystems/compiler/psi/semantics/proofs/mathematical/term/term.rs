use std::collections::HashSet;

use arena::Arena;

#[derive(record_storage::Record)]
pub enum Level {
    Constant(u32),
    Parameter(u32),
    Successor(Box<Level>),
    Maximum(Box<Level>, Box<Level>),
}

mod levels;
pub(crate) use levels::{instantiate_level, level_leq, levels_equal};

pub fn sorts_equal(left: &Sort, right: &Sort) -> bool {
    match (left, right) {
        (Sort::Type(left), Sort::Type(right)) | (Sort::Strict(left), Sort::Strict(right)) => {
            levels_equal(left, right)
        }
        _ => false,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, record_storage::Record)]
pub enum Sort {
    Type(Level),
    Strict(Level),
}

impl Sort {
    pub fn level(&self) -> Level {
        match self {
            Sort::Type(level) | Sort::Strict(level) => level.clone(),
        }
    }

    pub fn is_strict(&self) -> bool {
        matches!(self, Sort::Strict(_))
    }
}

pub type TermHandle = arena::Handle<Term>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, Default, record_storage::Record)]
pub enum Term {
    #[default]
    Dummy,
    Variable(u32),
    Sort(Sort),
    Pi {
        domain: TermHandle,
        codomain: TermHandle,
    },
    Lambda {
        domain: TermHandle,
        body: TermHandle,
    },
    Apply {
        function: TermHandle,
        argument: TermHandle,
    },
    Sigma {
        domain: TermHandle,
        codomain: TermHandle,
    },
    Pair {
        first: TermHandle,
        second: TermHandle,
    },
    Fst {
        pair: TermHandle,
    },
    Snd {
        pair: TermHandle,
    },
    Two,
    TwoZero,
    TwoOne,
    CaseTwo {
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    Id {
        ty: TermHandle,
        left: TermHandle,
        right: TermHandle,
    },
    Refl {
        ty: TermHandle,
        value: TermHandle,
    },
    IdElim {
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },
    Empty,
    EmptyElim {
        ty: TermHandle,
        scrutinee: TermHandle,
    },
    Squash {
        ty: TermHandle,
    },
    SquashIntro {
        ty: TermHandle,
        value: TermHandle,
    },
    SquashElim {
        proposition: TermHandle,
        function: TermHandle,
        scrutinee: TermHandle,
    },
    Box {
        ty: TermHandle,
    },
    BoxIntro {
        ty: TermHandle,
        value: TermHandle,
    },
    BoxElim {
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
    Constant {
        declaration: u32,
        levels: Vec<Level>,
    },
}

pub(crate) const MAX_SUBTERMS: usize = 4;

pub(crate) struct Subterms {
    slots: [Option<(TermHandle, u32)>; MAX_SUBTERMS],
    count: usize,
}

impl Subterms {
    fn new() -> Self {
        Self {
            slots: [None; MAX_SUBTERMS],
            count: 0,
        }
    }

    fn extend(&mut self, children: impl IntoIterator<Item = (TermHandle, u32)>) {
        for (handle, binders) in children {
            self.slots[self.count] = Some((handle, binders));
            self.count += 1;
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub(crate) fn len(&self) -> usize {
        self.count
    }

    pub(crate) fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (TermHandle, u32)> + ExactSizeIterator + '_ {
        self.slots[..self.count]
            .iter()
            .map(|slot| slot.expect("one initialized term slot"))
    }
}

impl Term {
    /// Visit the immediate subterms in their constructor's order.
    pub fn children(&self) -> impl Iterator<Item = TermHandle> {
        self.subterms()
            .slots
            .into_iter()
            .flatten()
            .map(|(handle, _)| handle)
    }

    /// Each immediate subterm with the number of binders this term puts
    /// around it, in the constructor's order.
    pub fn bound_children(&self) -> impl Iterator<Item = (TermHandle, u32)> {
        self.subterms().slots.into_iter().flatten()
    }

    /// The same term former around other subterms, one per slot in order.
    pub fn rebuilt(&self, children: &[TermHandle]) -> Term {
        self.with_children(children)
    }
}

macro_rules! term_layout {
($($variant:ident { $($field:ident : $binders:expr),* $(,)? })+) => {
    impl Term {
        pub(crate) fn subterms(&self) -> Subterms {
            let mut slots = Subterms::new();
            match self {
                $(Term::$variant { $($field),* } => slots.extend([$((*$field, $binders)),*]),)+
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty
                | Term::Constant { .. } => {}
            }
            slots
        }

        fn payloads_equal(&self, other: &Term) -> bool {
            match (self, other) {
                $((Term::$variant { .. }, Term::$variant { .. }) => true,)+
                (Term::Variable(left), Term::Variable(right)) => left == right,
                (Term::Sort(left), Term::Sort(right)) => left == right,
                (Term::Constant { declaration: left, levels: left_levels },
                 Term::Constant { declaration: right, levels: right_levels }) => {
                    left == right && left_levels == right_levels
                }
                (Term::Two, Term::Two)
                | (Term::TwoZero, Term::TwoZero)
                | (Term::TwoOne, Term::TwoOne)
                | (Term::Empty, Term::Empty) => true,
                _ => false,
            }
        }

        pub(crate) fn with_children(&self, children: &[TermHandle]) -> Term {
            debug_assert_eq!(
                children.len(),
                self.subterms().len(),
                "every slot of a term takes exactly one child"
            );
            let mut next = children.iter().copied();
            match self {
                $(Term::$variant { .. } => Term::$variant {
                    $($field: next.next().expect("one child per term slot")),*
                },)+
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty
                | Term::Constant { .. } => self.clone(),
            }
        }
    }
};
}

term_layout! {
    Pi { domain: 0, codomain: 1 }
    Lambda { domain: 0, body: 1 }
    Apply { function: 0, argument: 0 }
    Sigma { domain: 0, codomain: 1 }
    Pair { first: 0, second: 0 }
    Fst { pair: 0 }
    Snd { pair: 0 }
    CaseTwo { motive: 0, zero_branch: 0, one_branch: 0, scrutinee: 0 }
    Id { ty: 0, left: 0, right: 0 }
    Refl { ty: 0, value: 0 }
    IdElim { motive: 0, base: 0, endpoint: 0, proof: 0 }
    EmptyElim { ty: 0, scrutinee: 0 }
    Squash { ty: 0 }
    SquashIntro { ty: 0, value: 0 }
    SquashElim { proposition: 0, function: 0, scrutinee: 0 }
    Box { ty: 0 }
    BoxIntro { ty: 0, value: 0 }
    BoxElim { motive: 0, body: 0, scrutinee: 0 }
}
#[derive(Clone, record_storage::Record)]
pub struct TermArena {
    terms: Arena<Term>,
    /// Constructor-derived syntax only: `(generation, required_bindings, has_level_params)`.
    /// Missing summaries after decoding, or from unresolved children, retain ordinary remapping traversal.
    #[record(skip)]
    binding_requirements: Vec<Option<(u32, u32, bool)>>,
}

impl std::fmt::Debug for TermArena {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TermArena")
            .field("terms", &self.terms)
            .finish()
    }
}

impl PartialEq for TermArena {
    fn eq(&self, other: &Self) -> bool {
        self.terms == other.terms
    }
}

impl Eq for TermArena {}

impl TermArena {
    pub fn new() -> Self {
        Self {
            terms: Arena::new(),
            binding_requirements: Vec::new(),
        }
    }

    pub fn insert(&mut self, term: Term) -> TermHandle {
        let required = match &term {
            Term::Variable(index) => index.checked_add(1),
            _ => term
                .subterms()
                .iter()
                .try_fold(0u32, |required, (child, binders)| {
                    Some(required.max(self.required_bindings(child)?.saturating_sub(binders)))
                }),
        };
        let has_level_params = match &term {
            Term::Sort(sort) => Some(sort.level().parameter_arity() > 0),
            Term::Constant { levels, .. } => {
                Some(levels.iter().any(|level| level.parameter_arity() > 0))
            }
            _ => term.subterms().iter().try_fold(false, |has, (child, _)| {
                Some(has || self.has_level_params(child)?)
            }),
        };
        let handle = self.terms.insert(term);
        let slot = handle.arena_index() as usize;
        if slot >= self.binding_requirements.len() {
            self.binding_requirements.resize(slot + 1, None);
        }
        self.binding_requirements[slot] = match (required, has_level_params) {
            (Some(required), Some(has_level_params)) => {
                Some((handle.generation(), required, has_level_params))
            }
            _ => None,
        };
        handle
    }

    pub(super) fn required_bindings(&self, term: TermHandle) -> Option<u32> {
        // Authenticate the complete handle before consulting its arena slot.
        self.terms.try_get(term)?;
        let (generation, required, _) = self
            .binding_requirements
            .get(term.arena_index() as usize)
            .copied()
            .flatten()?;
        (generation == term.generation()).then_some(required)
    }

    pub(super) fn has_level_params(&self, term: TermHandle) -> Option<bool> {
        self.terms.try_get(term)?;
        let (generation, _, has_level_params) = self
            .binding_requirements
            .get(term.arena_index() as usize)
            .copied()
            .flatten()?;
        (generation == term.generation()).then_some(has_level_params)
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
        let mut pending = vec![(term, index)];
        while let Some((term, index)) = pending.pop() {
            let node = self.node(term);
            if let Term::Variable(position) = node {
                if *position == index {
                    return true;
                }
                continue;
            }
            for (child, binders) in node.subterms().iter().rev() {
                if let Some(nested) = index.checked_add(binders) {
                    pending.push((child, nested));
                }
            }
        }
        false
    }

    pub fn apply_arguments(
        &mut self,
        function: TermHandle,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let mut spine = function;
        for &argument in arguments {
            spine = self.insert(Term::Apply {
                function: spine,
                argument,
            });
        }
        spine
    }

    /// The type of a tuple of `components`, nested to the right:
    /// `Σ c0 (Σ c1 c2)`. No component depends on another, so each is shifted
    /// past the binders of the components before it. One component is its
    /// own type. None when empty.
    pub fn product_type(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut ty = last;
        for &domain in before.iter().rev() {
            let codomain = crate::substitution::shift(self, ty, 0, 1);
            ty = self.insert(Term::Sigma { domain, codomain });
        }
        Some(ty)
    }

    /// A tuple of `components` in the shape [`Self::product_type`] gives
    /// its type. None when empty.
    pub fn tuple(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut tuple = last;
        for &first in before.iter().rev() {
            tuple = self.insert(Term::Pair {
                first,
                second: tuple,
            });
        }
        Some(tuple)
    }

    /// Component `position` of a tuple of `count` components in the shape
    /// [`Self::product_type`] gives: `position` second projections, then a
    /// first projection unless the component is the last.
    pub fn tuple_component(
        &mut self,
        tuple: TermHandle,
        position: usize,
        count: usize,
    ) -> TermHandle {
        let mut term = tuple;
        for _ in 0..position {
            term = self.insert(Term::Snd { pair: term });
        }
        if position + 1 < count {
            term = self.insert(Term::Fst { pair: term });
        }
        term
    }

    pub fn apply_binary(
        &mut self,
        relation: TermHandle,
        left: TermHandle,
        right: TermHandle,
    ) -> TermHandle {
        self.apply_arguments(relation, &[left, right])
    }

    pub fn get(&self, handle: TermHandle) -> Term {
        self.node(handle).clone()
    }

    pub(crate) fn node(&self, handle: TermHandle) -> &Term {
        self.terms.get(handle)
    }

    pub(crate) fn try_node(&self, handle: TermHandle) -> Option<&Term> {
        self.terms.try_get(handle)
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn structurally_equal(&self, left: TermHandle, right: TermHandle) -> bool {
        self.structurally_equal_shifted(left, right, 0)
    }

    /// Structural equality for well-formed acyclic DAG terms (checked by the kernel),
    /// short-circuiting identical handles in O(1) to avoid re-traversing shared subtrees.
    pub(crate) fn structurally_equal_dag(&self, left: TermHandle, right: TermHandle) -> bool {
        if left == right {
            return true;
        }
        let mut pending = vec![(left, right)];
        let mut complete = HashSet::new();
        while let Some((l, r)) = pending.pop() {
            if l == r || !complete.insert((l, r)) {
                continue;
            }
            let left_node = self.node(l);
            let right_node = self.node(r);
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
        let mut pending = vec![(false, (source, shifted, 0u32))];
        let mut active = HashSet::new();
        let mut complete = HashSet::new();
        while let Some((finish, pair)) = pending.pop() {
            if finish {
                active.remove(&(pair.0, pair.1));
                complete.insert(pair);
                continue;
            }
            if complete.contains(&pair) {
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

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod shifted_correspondence_tests;

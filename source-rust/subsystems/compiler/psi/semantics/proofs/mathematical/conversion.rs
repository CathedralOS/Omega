// Implements budgeted weak-head normalization and delegates typed definitional conversion for the kernel.

use super::signature::Signature;
use super::substitution::{instantiate_levels, substitute};
use super::term::{Level, Term, TermArena, TermHandle};
use super::typing::{Context, CoreError};
use crate::KernelTerm;

const INLINE_LEVELS: usize = 4;

pub(crate) struct InlineLevels {
    inline: [Level; INLINE_LEVELS], // stack-allocated fast path for <= 4 universe levels
    len: usize,                     // valid prefix of `inline` when `spill` is empty
    spill: Vec<Level>,              // non-empty iff the slice exceeded `INLINE_LEVELS`
}

impl InlineLevels {
    #[inline]
    pub(crate) fn from_slice(levels: &[Level]) -> Self {
        if levels.len() <= INLINE_LEVELS {
            let mut inline = [
                Level::Constant(0),
                Level::Constant(0),
                Level::Constant(0),
                Level::Constant(0),
            ];
            for (slot, level) in inline.iter_mut().zip(levels.iter()) {
                *slot = level.clone();
            }
            Self {
                inline,
                len: levels.len(),
                spill: Vec::new(),
            }
        } else {
            Self {
                inline: [
                    Level::Constant(0),
                    Level::Constant(0),
                    Level::Constant(0),
                    Level::Constant(0),
                ],
                len: 0,
                spill: levels.to_vec(),
            }
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[Level] {
        if self.spill.is_empty() {
            &self.inline[..self.len]
        } else {
            &self.spill
        }
    }
}

macro_rules! row {
    (Apply => $function:expr => $argument:expr) => {
        Term::Apply {
            function: $function,
            argument: $argument,
        }
    };
}

// Bounded step ceiling for kernel conversion. Sized to accommodate linear-in-bits
// binary numeral proofs up to Omega's maximum 4096-bit fixed integer width while
// still catching non-terminating reductions deterministically.
pub const DEFAULT_CONVERSION_STEPS: u32 = 262_144;

pub struct Budget {
    remaining_steps: u32, // decremented on every delta, beta, projection, and iota step
}

impl Budget {
    pub fn new(remaining_steps: u32) -> Self {
        Self { remaining_steps }
    }

    pub fn remaining(&self) -> u32 {
        self.remaining_steps
    }

    pub(crate) fn consume(&mut self) -> Result<(), CoreError> {
        self.remaining_steps = self
            .remaining_steps
            .checked_sub(1)
            .ok_or(CoreError::StepCeiling)?;
        Ok(())
    }
}

impl Default for Budget {
    fn default() -> Self {
        Self::new(DEFAULT_CONVERSION_STEPS)
    }
}

pub fn weak_head_normalize(
    arena: &mut TermArena,
    signature: &Signature,
    term: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, CoreError> {
    weak_head_normalize_retaining(arena, signature, term, budget, &|_| false)
}

const INLINE_FRAMES: usize = 16;

// Small-buffer frame stack holding `(eliminator_node, focus_slot)` frames so
// weak-head normalization runs iteratively without growing the Rust call stack.
struct FrameStack {
    inline: [(TermHandle, usize); INLINE_FRAMES], // stack storage for spines up to 16 frames deep
    len: usize,                                   // total pushed frames across `inline` and `spill`
    spill: Vec<(TermHandle, usize)>,              // overflow frames beyond `INLINE_FRAMES`
}

impl Default for FrameStack {
    #[inline]
    fn default() -> Self {
        Self {
            inline: [(TermHandle::invalid(), 0); INLINE_FRAMES],
            len: 0,
            spill: Vec::new(),
        }
    }
}

impl FrameStack {
    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn push(&mut self, frame: (TermHandle, usize)) {
        if self.len < INLINE_FRAMES {
            self.inline[self.len] = frame;
        } else {
            self.spill.push(frame);
        }
        self.len += 1;
    }

    #[inline]
    fn pop(&mut self) -> Option<(TermHandle, usize)> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        if self.len < INLINE_FRAMES {
            Some(self.inline[self.len])
        } else {
            self.spill.pop()
        }
    }

    #[inline]
    fn get(&self, index: usize) -> (TermHandle, usize) {
        if index < INLINE_FRAMES {
            self.inline[index]
        } else {
            self.spill[index - INLINE_FRAMES]
        }
    }
}

pub fn weak_head_normalize_retaining(
    arena: &mut TermArena,
    signature: &Signature,
    term: TermHandle,
    budget: &mut Budget,
    retained: &(impl Fn(u32) -> bool + ?Sized),
) -> Result<TermHandle, CoreError> {
    let first_node = arena.node(term);
    if !matches!(first_node, KernelTerm::Constant { .. }) && weak_head_focus(first_node).is_none() {
        return Ok(term);
    }
    struct PendingMajor {
        frames: FrameStack,
        recursor_term: TermHandle,
        recursor_index: u32,
        needed: usize,
    }
    let mut current = term;
    let mut frames = FrameStack::default();
    let mut pending_majors: Vec<PendingMajor> = Vec::new();
    let mut focus = true;
    'normalize: loop {
        if focus {
            loop {
                match arena.node(current) {
                    KernelTerm::Constant {
                        declaration,
                        levels_start,
                        levels_len,
                    } => {
                        let levels = arena.constant_levels(levels_start, levels_len);
                        let index = declaration;
                        let Some(declaration) = signature.get(index) else {
                            return Err(CoreError::UnknownDeclaration {
                                declaration: index,
                                signature_len: signature.len(),
                            });
                        };
                        if retained(index) {
                            break;
                        }
                        if let Some(body) = declaration.body {
                            budget.consume()?;
                            if levels.is_empty() || arena.has_level_params(body) == Some(false) {
                                current = body;
                            } else {
                                let levels = InlineLevels::from_slice(levels);
                                current = instantiate_levels(arena, body, levels.as_slice())
                                    .map_err(|index| CoreError::UnboundLevelParameter {
                                        index,
                                        arity: declaration.level_arity,
                                    })?;
                            }
                        } else if let Some(recursor) = signature.get_recursor(index) {
                            let needed = recursor.total_args();
                            if frames.len() >= needed
                                && levels.len() == recursor.inductive_level_arity as usize + 1
                                && (frames.len() - needed..frames.len()).all(|frame_index| {
                                    let (parent, slot) = frames.get(frame_index);
                                    slot == 0
                                        && matches!(arena.node(parent), KernelTerm::Apply { .. })
                                })
                            {
                                let KernelTerm::Apply {
                                    argument: major, ..
                                } = arena.node(frames.get(frames.len() - needed).0)
                                else {
                                    unreachable!()
                                };
                                pending_majors.push(PendingMajor {
                                    frames: std::mem::take(&mut frames),
                                    recursor_term: current,
                                    recursor_index: index,
                                    needed,
                                });
                                current = major.handle();
                                continue 'normalize;
                            }
                            break;
                        } else {
                            break;
                        }
                    }
                    node @ (KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Sort(_)
                    | KernelTerm::Pi { .. }
                    | KernelTerm::Lambda { .. }
                    | KernelTerm::Apply { .. }
                    | KernelTerm::Sigma { .. }
                    | KernelTerm::Pair { .. }
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::Refl { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }) => match weak_head_focus(node) {
                        Some((child, slot)) => {
                            frames.push((current, slot));
                            current = child;
                        }
                        None => break,
                    },
                }
            }
        }
        focus = true;
        while let Some((parent, slot)) = frames.pop() {
            match (arena.node(parent), arena.node(current)) {
                (KernelTerm::Apply { argument, .. }, KernelTerm::Lambda { body, .. }) => {
                    budget.consume()?;
                    current = substitute(arena, body.handle(), argument.handle());
                    continue 'normalize;
                }
                (KernelTerm::Fst { .. }, KernelTerm::Pair { first, .. }) => {
                    budget.consume()?;
                    current = first.handle();
                    continue 'normalize;
                }
                (KernelTerm::Snd { .. }, KernelTerm::Pair { second, .. }) => {
                    budget.consume()?;
                    current = second.handle();
                    continue 'normalize;
                }
                (KernelTerm::CaseTwo { zero_branch, .. }, KernelTerm::TwoZero) => {
                    budget.consume()?;
                    current = zero_branch.handle();
                    continue 'normalize;
                }
                (KernelTerm::CaseTwo { one_branch, .. }, KernelTerm::TwoOne) => {
                    budget.consume()?;
                    current = one_branch.handle();
                    continue 'normalize;
                }
                (
                    KernelTerm::IdEliminate {
                        refl_case: base, ..
                    },
                    KernelTerm::Refl { .. },
                ) => {
                    budget.consume()?;
                    current = base.handle();
                    continue 'normalize;
                }
                (
                    KernelTerm::SquashEliminate {
                        value_case: function,
                        ..
                    },
                    KernelTerm::SquashIntro { value, .. },
                ) => {
                    budget.consume()?;
                    current = arena.insert(row!(Apply => function.handle() => value.handle()));
                    continue 'normalize;
                }
                (
                    KernelTerm::BoxEliminate {
                        value_case: body, ..
                    },
                    KernelTerm::BoxIntro { value, .. },
                ) => {
                    budget.consume()?;
                    current = arena.insert(row!(Apply => body.handle() => value.handle()));
                    continue 'normalize;
                }
                (
                    KernelTerm::Dummy
                    | KernelTerm::Variable(..)
                    | KernelTerm::Sort(..)
                    | KernelTerm::Pi { .. }
                    | KernelTerm::Lambda { .. }
                    | KernelTerm::Apply { .. }
                    | KernelTerm::Sigma { .. }
                    | KernelTerm::Pair { .. }
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::Refl { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. },
                    KernelTerm::Dummy
                    | KernelTerm::Variable(..)
                    | KernelTerm::Sort(..)
                    | KernelTerm::Pi { .. }
                    | KernelTerm::Lambda { .. }
                    | KernelTerm::Apply { .. }
                    | KernelTerm::Sigma { .. }
                    | KernelTerm::Pair { .. }
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::Refl { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. },
                ) => {}
            }
            current = replace_head_focus(arena, parent, slot, current);
        }
        if let Some(pending) = pending_majors.pop() {
            let major_whnf = current;
            frames = pending.frames;
            current = pending.recursor_term;
            let index = pending.recursor_index;
            let needed = pending.needed;
            let recursor = signature
                .get_recursor(index)
                .expect("pending recursor exists in signature");
            if let Some((ctor_index, ctor_fields)) =
                super::inductive::match_constructor(arena, signature, recursor, major_whnf)
            {
                budget.consume()?;
                let prefix_len = recursor.num_params + recursor.num_mutual + recursor.num_minors;
                let rec_prefix = if prefix_len == 0 {
                    Some(current)
                } else {
                    let start = frames.len() - prefix_len;
                    let mut expected_fn = current;
                    let mut chain_ok = true;
                    for frame_index in (start..frames.len()).rev() {
                        if let KernelTerm::Apply { function, .. } =
                            arena.node(frames.get(frame_index).0)
                            && function == expected_fn.into()
                        {
                            expected_fn = frames.get(frame_index).0;
                        } else {
                            chain_ok = false;
                            break;
                        }
                    }
                    chain_ok.then_some(frames.get(start).0)
                };
                let KernelTerm::Constant {
                    levels_start,
                    levels_len,
                    ..
                } = arena.node(current)
                else {
                    unreachable!("pending recursor term is a constant");
                };
                let rec_levels =
                    InlineLevels::from_slice(arena.constant_levels(levels_start, levels_len));
                const INLINE_REC_ARGS: usize = 16;
                let mut inline_args = [TermHandle::invalid(); INLINE_REC_ARGS];
                let mut spilled_args = if needed > INLINE_REC_ARGS {
                    Vec::with_capacity(needed)
                } else {
                    Vec::new()
                };
                if needed <= INLINE_REC_ARGS {
                    for slot in &mut inline_args[..needed] {
                        let (parent, _) = frames.pop().unwrap();
                        let KernelTerm::Apply { argument, .. } = arena.node(parent) else {
                            unreachable!()
                        };
                        *slot = argument.handle();
                    }
                } else {
                    for _ in 0..needed {
                        let (parent, _) = frames.pop().unwrap();
                        let KernelTerm::Apply { argument, .. } = arena.node(parent) else {
                            unreachable!()
                        };
                        spilled_args.push(argument.handle());
                    }
                }
                let rec_args = if needed <= INLINE_REC_ARGS {
                    &inline_args[..needed]
                } else {
                    &spilled_args[..]
                };
                current = super::inductive::reduce_recursor(
                    arena,
                    rec_levels.as_slice(),
                    recursor,
                    rec_prefix,
                    rec_args,
                    ctor_index,
                    &ctor_fields,
                )?;
                continue 'normalize;
            }
            focus = false;
            continue 'normalize;
        }
        return Ok(current);
    }
}

fn weak_head_focus(node: KernelTerm) -> Option<(TermHandle, usize)> {
    match node {
        KernelTerm::Apply { function, .. } => Some((function.handle(), 0)),
        KernelTerm::Fst { pair } | KernelTerm::Snd { pair } => Some((pair.handle(), 0)),
        KernelTerm::CaseTwo { scrutinee, .. } => Some((scrutinee.handle(), 3)),
        KernelTerm::IdEliminate { proof, .. } => Some((proof.handle(), 3)),
        KernelTerm::EmptyEliminate {
            proof: scrutinee, ..
        } => Some((scrutinee.handle(), 1)),
        KernelTerm::SquashEliminate {
            proof: scrutinee, ..
        }
        | KernelTerm::BoxEliminate {
            proof: scrutinee, ..
        } => Some((scrutinee.handle(), 2)),
        KernelTerm::Dummy
        | KernelTerm::Variable(_)
        | KernelTerm::Sort(_)
        | KernelTerm::Pi { .. }
        | KernelTerm::Lambda { .. }
        | KernelTerm::Sigma { .. }
        | KernelTerm::Pair { .. }
        | KernelTerm::Two
        | KernelTerm::TwoZero
        | KernelTerm::TwoOne
        | KernelTerm::Id { .. }
        | KernelTerm::Refl { .. }
        | KernelTerm::Empty
        | KernelTerm::Squash { .. }
        | KernelTerm::SquashIntro { .. }
        | KernelTerm::Box { .. }
        | KernelTerm::BoxIntro { .. }
        | KernelTerm::Constant { .. } => None,
    }
}

fn replace_head_focus(
    arena: &mut TermArena,
    parent: TermHandle,
    _slot: usize,
    head: TermHandle,
) -> TermHandle {
    let replacement = match arena.node(parent) {
        KernelTerm::Apply { function, argument } => {
            if function == head.into() {
                return parent;
            }
            Term::Apply {
                function: head,
                argument: argument.handle(),
            }
        }
        KernelTerm::Fst { pair } => {
            if pair == head.into() {
                return parent;
            }
            Term::Fst { pair: head }
        }
        KernelTerm::Snd { pair } => {
            if pair == head.into() {
                return parent;
            }
            Term::Snd { pair: head }
        }
        KernelTerm::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        } => {
            if scrutinee == head.into() {
                return parent;
            }
            Term::CaseTwo {
                motive: motive.handle(),
                zero_branch: zero_branch.handle(),
                one_branch: one_branch.handle(),
                scrutinee: head,
            }
        }
        KernelTerm::IdEliminate {
            motive,
            refl_case: base,
            target: endpoint,
            proof,
        } => {
            if proof == head.into() {
                return parent;
            }
            Term::IdEliminate {
                motive: motive.handle(),
                base: base.handle(),
                endpoint: endpoint.handle(),
                proof: head,
            }
        }
        KernelTerm::EmptyEliminate {
            motive: ty,
            proof: scrutinee,
        } => {
            if scrutinee == head.into() {
                return parent;
            }
            Term::EmptyEliminate {
                ty: ty.handle(),
                scrutinee: head,
            }
        }
        KernelTerm::SquashEliminate {
            motive: proposition,
            value_case: function,
            proof: scrutinee,
        } => {
            if scrutinee == head.into() {
                return parent;
            }
            Term::SquashEliminate {
                proposition: proposition.handle(),
                function: function.handle(),
                scrutinee: head,
            }
        }
        KernelTerm::BoxEliminate {
            motive,
            value_case: body,
            proof: scrutinee,
        } => {
            if scrutinee == head.into() {
                return parent;
            }
            Term::BoxEliminate {
                motive: motive.handle(),
                body: body.handle(),
                scrutinee: head,
            }
        }
        KernelTerm::Dummy
        | KernelTerm::Variable(_)
        | KernelTerm::Sort(_)
        | KernelTerm::Pi { .. }
        | KernelTerm::Lambda { .. }
        | KernelTerm::Sigma { .. }
        | KernelTerm::Pair { .. }
        | KernelTerm::Two
        | KernelTerm::TwoZero
        | KernelTerm::TwoOne
        | KernelTerm::Id { .. }
        | KernelTerm::Refl { .. }
        | KernelTerm::Empty
        | KernelTerm::Squash { .. }
        | KernelTerm::SquashIntro { .. }
        | KernelTerm::Box { .. }
        | KernelTerm::BoxIntro { .. }
        | KernelTerm::Constant { .. } => return parent,
    };
    arena.insert(replacement)
}

/// Checks both operands at `shared_type`, then decides typed conversion.
/// The context has the same well-formed signature and binding premises as
/// `infer_type` and `check_type`. Formation and comparison share `budget`.
pub fn convertible(
    arena: &mut TermArena,
    context: &Context,
    left: TermHandle,
    right: TermHandle,
    shared_type: TermHandle,
    budget: &mut Budget,
) -> Result<bool, CoreError> {
    convertible_retaining(arena, context, left, right, shared_type, budget, &|_| false)
}

/// Checks the operands before comparing with selected definitions opaque.
/// Retention restricts comparison; operand formation uses ordinary typing.
pub fn convertible_retaining(
    arena: &mut TermArena,
    context: &Context,
    left: TermHandle,
    right: TermHandle,
    shared_type: TermHandle,
    budget: &mut Budget,
    retained: &impl Fn(u32) -> bool,
) -> Result<bool, CoreError> {
    super::typing::convert_retaining(arena, context, left, right, shared_type, budget, retained)
}

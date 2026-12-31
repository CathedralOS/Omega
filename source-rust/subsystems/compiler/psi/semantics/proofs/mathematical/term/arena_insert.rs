use super::hashing::{finalize_hash, handle_bits, mix64};
use super::intern_tables::{
    BINARY_KIND_APPLY, BINARY_KIND_LAMBDA, BINARY_KIND_PAIR, BINARY_KIND_PI, BINARY_KIND_REFL,
    BINARY_KIND_SIGMA, BINARY_RESULT_MASK, hash_binary_key,
};
use super::{BindingSummary, Level, MAX_DIRECT_CONSTANTS, Sort, Term, TermArena, TermHandle};

impl TermArena {
    #[inline]
    fn record_summary_raw(&mut self, handle: TermHandle, entry: BindingSummary) {
        let local_slot = (handle.arena_index() as usize) - self.base_len();
        if local_slot == self.binding_requirements.len() {
            self.binding_requirements.push(entry);
        } else {
            self.record_summary_raw_cold(local_slot, entry);
        }
    }

    #[cold]
    fn record_summary_raw_cold(&mut self, local_slot: usize, entry: BindingSummary) {
        if local_slot >= self.binding_requirements.len() {
            self.binding_requirements
                .resize(local_slot + 1, BindingSummary::NONE);
        }
        self.binding_requirements[local_slot] = entry;
    }

    #[inline]
    fn record_summary(&mut self, handle: TermHandle, summary: Option<(u32, u32, bool, bool)>) {
        let entry = match summary {
            Some((generation, required_bindings, has_level_params, has_constants)) => {
                BindingSummary::new(
                    generation,
                    required_bindings,
                    has_level_params,
                    has_constants,
                )
            }
            None => BindingSummary::NONE,
        };
        self.record_summary_raw(handle, entry);
    }

    /// Reads the raw generation-1 [`BindingSummary`] for a non-zero `idx` when
    /// `self.all_valid_and_interned` holds. Returns `None` if `idx` is out of range.
    #[inline]
    fn gen1_summary_raw(
        &self,
        binding_requirement_index: u32,
        local_len: usize,
    ) -> Option<BindingSummary> {
        let base_len = self.base_len;
        if binding_requirement_index <= base_len {
            let base = self.base.as_ref()?;
            return Some(base.binding_requirements[binding_requirement_index as usize]);
        }
        let local_index = (binding_requirement_index - base_len) as usize;
        if local_index > local_len {
            return None;
        }
        Some(
            self.binding_requirements
                .get(local_index)
                .copied()
                .unwrap_or(BindingSummary::NONE),
        )
    }

    #[inline]
    const fn build_binary_term(kind: u32, first: TermHandle, second: TermHandle) -> Term {
        match kind {
            BINARY_KIND_APPLY => Term::Apply {
                function: first,
                argument: second,
            },
            BINARY_KIND_PI => Term::Pi {
                domain: first,
                codomain: second,
            },
            BINARY_KIND_LAMBDA => Term::Lambda {
                domain: first,
                body: second,
            },
            BINARY_KIND_REFL => Term::Refl {
                ty: first,
                value: second,
            },
            BINARY_KIND_SIGMA => Term::Sigma {
                domain: first,
                codomain: second,
            },
            _ => Term::Pair { first, second },
        }
    }

    #[inline(never)]
    fn insert_interned_binary_kind(
        &mut self,
        kind: u32,
        first: TermHandle,
        second: TermHandle,
        second_binders: u32,
    ) -> TermHandle {
        let first_index = first.arena_index();
        let second_index = second.arena_index();
        if self.all_valid_and_interned
            && first_index != 0
            && second_index != 0
            && first.generation() == 1
            && second.generation() == 1
        {
            let hash = hash_binary_key(kind, first_index, second_index);
            let base_len = self.base_len;
            if first_index <= base_len
                && second_index <= base_len
                && let Some(base) = &self.base
                && let Some(existing) =
                    base.binary_intern
                        .find_with_hash(hash, kind, first_index, second_index)
            {
                return existing;
            }
            let empty_slot = match self.binary_intern.find_or_slot_with_hash(
                hash,
                kind,
                first_index,
                second_index,
            ) {
                Ok(existing) => return existing,
                Err(slot) => slot,
            };
            let local_len = self.local_terms.len();
            if let (Some(first_summary), Some(second_summary)) = (
                self.gen1_summary_raw(first_index, local_len),
                self.gen1_summary_raw(second_index, local_len),
            ) {
                let term = Self::build_binary_term(kind, first, second);
                let handle = self.push_term(term);
                let result_index = handle.arena_index();
                if result_index <= BINARY_RESULT_MASK {
                    self.binary_intern.insert_at_or_grow_with_hash(
                        hash,
                        kind,
                        first_index,
                        second_index,
                        result_index,
                        empty_slot,
                    );
                } else {
                    let local_terms = &self.local_terms;
                    let columns = super::arena_prefix::LevelColumns {
                        base: self.base.as_deref(),
                        constants: &self.local_constant_levels,
                        complex: &self.local_complex_levels,
                    };
                    let full_hash =
                        local_terms[(result_index - base_len - 1) as usize].stored_hash(columns);
                    self.intern
                        .insert_unique(full_hash, result_index, |entry_index| {
                            local_terms[(entry_index - base_len - 1) as usize].stored_hash(columns)
                        });
                }
                let combined = first_summary.combine_gen1(second_summary, second_binders);
                self.record_summary_raw(handle, combined);
                return handle;
            }
            let term = Self::build_binary_term(kind, first, second);
            self.all_valid_and_interned = false;
            self.prefix_id = 0;
            let handle = self.push_term(term);
            self.record_summary_raw(handle, BindingSummary::NONE);
            return handle;
        }
        self.insert_non_interned_fallback(Self::build_binary_term(kind, first, second))
    }

    #[cold]
    #[inline(never)]
    fn insert_non_interned_fallback(&mut self, term: Term) -> TermHandle {
        self.all_valid_and_interned = false;
        self.prefix_id = 0;
        self.insert(term)
    }

    #[inline]
    pub fn insert_apply(&mut self, function: TermHandle, argument: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_APPLY, function, argument, 0)
    }

    #[inline]
    pub fn insert_pi(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_PI, domain, codomain, 1)
    }

    #[inline]
    pub fn insert_lambda(&mut self, domain: TermHandle, body: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_LAMBDA, domain, body, 1)
    }

    #[inline]
    pub fn insert_refl(&mut self, type_term: TermHandle, value: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_REFL, type_term, value, 0)
    }

    #[inline]
    pub fn insert_sigma(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_SIGMA, domain, codomain, 1)
    }

    #[inline]
    pub fn insert_pair(&mut self, first: TermHandle, second: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_PAIR, first, second, 0)
    }

    #[inline]
    pub fn insert_variable(&mut self, index: u32) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(&Some(handle)) = self.cached_vars.get(index as usize)
        {
            return handle;
        }
        self.insert(Term::Variable(index))
    }

    #[inline]
    pub fn insert_constant(&mut self, declaration: u32) -> TermHandle {
        if self.all_valid_and_interned {
            let slot = declaration as usize;
            let base_zlc_len = self.base_zero_level_constants_len();
            if slot < base_zlc_len {
                if let Some(base) = &self.base
                    && let Some(handle) = base.zero_level_constants[slot]
                {
                    return handle;
                }
            } else if let Some(&Some(handle)) = self.zero_level_constants.get(slot - base_zlc_len) {
                return handle;
            }
        }
        self.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    #[inline]
    pub fn insert_two(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two
        {
            return handle;
        }
        self.insert(Term::Two)
    }

    #[inline]
    pub fn insert_two_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two_zero
        {
            return handle;
        }
        self.insert(Term::TwoZero)
    }

    #[inline]
    pub fn insert_two_one(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two_one
        {
            return handle;
        }
        self.insert(Term::TwoOne)
    }

    #[inline]
    pub fn insert_type_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_type_zero
        {
            return handle;
        }
        self.insert(Term::Sort(Sort::Type(Level::Constant(0))))
    }

    #[inline]
    pub fn insert_strict_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_strict_zero
        {
            return handle;
        }
        self.insert(Term::Sort(Sort::Strict(Level::Constant(0))))
    }

    pub fn insert(&mut self, term: Term) -> TermHandle {
        let mut precomputed_hash: Option<u64> = None;
        let mut empty_intern_slot: Option<usize> = None;
        if self.all_valid_and_interned {
            match &term {
                &Term::Apply { function, argument } => {
                    return self.insert_interned_binary_kind(
                        BINARY_KIND_APPLY,
                        function,
                        argument,
                        0,
                    );
                }
                &Term::Pi { domain, codomain } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_PI, domain, codomain, 1);
                }
                &Term::Lambda { domain, body } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_LAMBDA, domain, body, 1);
                }
                &Term::Refl { ty, value } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_REFL, ty, value, 0);
                }
                &Term::Sigma { domain, codomain } => {
                    return self.insert_interned_binary_kind(
                        BINARY_KIND_SIGMA,
                        domain,
                        codomain,
                        1,
                    );
                }
                &Term::Pair { first, second } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_PAIR, first, second, 0);
                }
                &Term::Id { ty, left, right } => {
                    let hash = finalize_hash(mix64(
                        mix64(mix64(14, handle_bits(ty)), handle_bits(left)),
                        handle_bits(right),
                    ));
                    let base_len = self.base_len;
                    if ty.arena_index() <= base_len
                        && left.arena_index() <= base_len
                        && right.arena_index() <= base_len
                        && let Some(base) = &self.base
                        && let Some(existing) = base.intern.find(hash, |entry_index| {
                            matches!(
                                base.terms[(entry_index - 1) as usize],
                                super::KernelTerm::Id {
                                    ty: node_ty,
                                    left: node_left,
                                    right: node_right,
                                } if node_ty.handle()==ty && node_left.handle()==left && node_right.handle()==right
                            )
                        })
                    {
                        return existing;
                    }
                    let local_terms = &self.local_terms;
                    let empty_slot = match self.intern.find_or_slot(hash, |entry_index| {
                        matches!(
                            local_terms[(entry_index - base_len - 1) as usize],
                            super::KernelTerm::Id {
                                ty: node_ty,
                                left: node_left,
                                right: node_right,
                            } if node_ty.handle()==ty && node_left.handle()==left && node_right.handle()==right
                        )
                    }) {
                        Ok(existing) => return existing,
                        Err(slot) => slot,
                    };
                    let ty_idx = ty.arena_index();
                    let left_idx = left.arena_index();
                    let right_idx = right.arena_index();
                    if ty_idx != 0
                        && left_idx != 0
                        && right_idx != 0
                        && ty.generation() == 1
                        && left.generation() == 1
                        && right.generation() == 1
                    {
                        let local_len = self.local_terms.len();
                        if let (Some(ts), Some(ls), Some(rs)) = (
                            self.gen1_summary_raw(ty_idx, local_len),
                            self.gen1_summary_raw(left_idx, local_len),
                            self.gen1_summary_raw(right_idx, local_len),
                        ) {
                            let handle = self.push_term(term);
                            let local_terms = &self.local_terms;
                            let columns = super::arena_prefix::LevelColumns {
                                base: self.base.as_deref(),
                                constants: &self.local_constant_levels,
                                complex: &self.local_complex_levels,
                            };
                            self.intern.insert_at_or_grow(
                                hash,
                                handle.arena_index(),
                                empty_slot,
                                |entry_index| {
                                    local_terms[(entry_index - base_len - 1) as usize]
                                        .stored_hash(columns)
                                },
                            );
                            let combined = ts.combine_gen1(ls, 0).combine_gen1(rs, 0);
                            self.record_summary_raw(handle, combined);
                            return handle;
                        }
                    }
                    self.all_valid_and_interned = false;
                    self.prefix_id = 0;
                    let handle = self.push_term(term);
                    self.record_summary_raw(handle, BindingSummary::NONE);
                    return handle;
                }
                Term::Two => {
                    if let Some(handle) = self.cached_two {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two = Some(handle);
                    return handle;
                }
                Term::TwoZero => {
                    if let Some(handle) = self.cached_two_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two_zero = Some(handle);
                    return handle;
                }
                Term::TwoOne => {
                    if let Some(handle) = self.cached_two_one {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two_one = Some(handle);
                    return handle;
                }
                Term::Empty => {
                    if let Some(handle) = self.cached_empty {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_empty = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Type(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_type_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_type_zero = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Strict(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_strict_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_strict_zero = Some(handle);
                    return handle;
                }
                &Term::Variable(index) if (index as usize) < self.cached_vars.len() => {
                    let slot = index as usize;
                    if let Some(handle) = self.cached_vars[slot] {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(
                        handle,
                        Some((handle.generation(), index + 1, false, false)),
                    );
                    self.cached_vars[slot] = Some(handle);
                    return handle;
                }
                Term::Constant {
                    declaration,
                    levels,
                } if levels.is_empty() && (*declaration as usize) < MAX_DIRECT_CONSTANTS => {
                    let slot = *declaration as usize;
                    let base_zlc_len = self.base_zero_level_constants_len();
                    if slot < base_zlc_len {
                        if let Some(base) = &self.base
                            && let Some(handle) = base.zero_level_constants[slot]
                        {
                            return handle;
                        }
                        let hash = term.fast_hash();
                        let base_len = self.base_len;
                        let local_terms = &self.local_terms;
                        match self.intern.find_or_slot(hash, |entry_index| {
                            local_terms[(entry_index - base_len - 1) as usize]
                                .stored_eq(&term, self.columns())
                        }) {
                            Ok(existing) => return existing,
                            Err(empty) => empty_intern_slot = empty,
                        }
                        precomputed_hash = Some(hash);
                    } else {
                        let local_slot = slot - base_zlc_len;
                        if let Some(&Some(handle)) = self.zero_level_constants.get(local_slot) {
                            return handle;
                        }
                        let handle = self.push_term(term);
                        self.record_summary(handle, Some((handle.generation(), 0, false, true)));
                        if local_slot >= self.zero_level_constants.len() {
                            self.zero_level_constants.resize(local_slot + 1, None);
                        }
                        self.zero_level_constants[local_slot] = Some(handle);
                        return handle;
                    }
                }
                Term::Dummy => {
                    self.all_valid_and_interned = false;
                    self.prefix_id = 0;
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    return handle;
                }
                Term::Variable(_)
                | Term::Sort(_)
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::CaseTwo { .. }
                | Term::IdEliminate { .. }
                | Term::EmptyEliminate { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashEliminate { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxEliminate { .. }
                | Term::Constant { .. } => {
                    let hash = term.fast_hash();
                    let base_len = self.base_len;
                    if let Some(base) = &self.base
                        && term.all_children_within(base_len)
                        && let Some(existing) = base.intern.find(hash, |entry_index| {
                            base.terms[(entry_index - 1) as usize].stored_eq(&term, self.columns())
                        })
                    {
                        return existing;
                    }
                    let local_terms = &self.local_terms;
                    match self.intern.find_or_slot(hash, |entry_index| {
                        local_terms[(entry_index - base_len - 1) as usize]
                            .stored_eq(&term, self.columns())
                    }) {
                        Ok(existing) => return existing,
                        Err(empty) => empty_intern_slot = empty,
                    }
                    precomputed_hash = Some(hash);
                }
            }
        } else if matches!(term, Term::Dummy) {
            let handle = self.push_term(term);
            self.record_summary(handle, Some((handle.generation(), 0, false, false)));
            return handle;
        }

        let (all_children_valid, required, has_level_params, has_constants) =
            self.inspect_children_for_insert(&term);
        if !all_children_valid {
            self.all_valid_and_interned = false;
            self.prefix_id = 0;
        }
        let handle = self.push_term(term);
        if self.all_valid_and_interned {
            let base_len = self.base_len;
            let local_terms = &self.local_terms;
            let columns = super::arena_prefix::LevelColumns {
                base: self.base.as_deref(),
                constants: &self.local_constant_levels,
                complex: &self.local_complex_levels,
            };
            let hash = precomputed_hash.unwrap_or_else(|| {
                local_terms[(handle.arena_index() - base_len - 1) as usize].stored_hash(columns)
            });
            self.intern.insert_at_or_grow(
                hash,
                handle.arena_index(),
                empty_intern_slot,
                |entry_index| {
                    local_terms[(entry_index - base_len - 1) as usize].stored_hash(columns)
                },
            );
        }
        let summary = match (required, has_level_params, has_constants) {
            (Some(required), Some(has_level_params), Some(has_constants)) => Some((
                handle.generation(),
                required,
                has_level_params,
                has_constants,
            )),
            _ => None,
        };
        self.record_summary(handle, summary);
        handle
    }

    #[inline]
    fn child_summary_for_insert(&self, child: TermHandle) -> Result<Option<(u32, bool, bool)>, ()> {
        let entry_index = child.arena_index();
        if entry_index == 0 {
            return Err(());
        }
        let base_len = self.base_len;
        if entry_index <= base_len {
            if child.generation() != 1 {
                return Err(());
            }
            let base = self.base.as_ref().ok_or(())?;
            return Ok(base.binding_requirements[entry_index as usize].for_gen1());
        }
        let local_index = (entry_index - base_len) as usize;
        if self.all_valid_and_interned {
            if child.generation() != 1 || local_index > self.local_terms.len() {
                return Err(());
            }
            let entry = self
                .binding_requirements
                .get(local_index)
                .copied()
                .unwrap_or(BindingSummary::NONE);
            return Ok(entry.for_gen1());
        }
        self.child_summary_slow(child)
    }

    #[cold]
    #[inline(never)]
    fn child_summary_slow(&self, child: TermHandle) -> Result<Option<(u32, bool, bool)>, ()> {
        if self.try_node(child).is_none() {
            return Err(());
        }
        Ok(self.raw_binding_summary(child))
    }

    #[inline]
    fn inspect_children_for_insert(
        &self,
        term: &Term,
    ) -> (bool, Option<u32>, Option<bool>, Option<bool>) {
        macro_rules! check_children {
            ($(($child:expr, $binders:expr)),+ $(,)?) => {{
                let mut required = Some(0u32);
                let mut has_level_params = Some(false);
                let mut has_constants = Some(false);
                $(
                    match self.child_summary_for_insert($child) {
                        Err(()) => return (false, None, None, None),
                        Ok(Some((child_required, child_has_levels, child_has_constants))) => {
                            if let Some(accumulator) = required {
                                required = Some(accumulator.max(child_required.saturating_sub($binders)));
                            }
                            if let Some(accumulator) = has_level_params {
                                has_level_params = Some(accumulator || child_has_levels);
                            }
                            if let Some(accumulator) = has_constants {
                                has_constants = Some(accumulator || child_has_constants);
                            }
                        }
                        Ok(None) => {
                            required = None;
                            has_level_params = None;
                            has_constants = None;
                        }
                    }
                )+
                (true, required, has_level_params, has_constants)
            }};
        }
        match term {
            Term::Apply { function, argument } => check_children!((*function, 0), (*argument, 0)),
            Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => {
                check_children!((*domain, 0), (*codomain, 1))
            }
            Term::Lambda { domain, body } => check_children!((*domain, 0), (*body, 1)),
            Term::Pair { first, second } => check_children!((*first, 0), (*second, 0)),
            Term::Fst { pair } | Term::Snd { pair } => check_children!((*pair, 0)),
            Term::Squash { ty } | Term::Box { ty } => check_children!((*ty, 0)),
            Term::Refl { ty, value }
            | Term::SquashIntro { ty, value }
            | Term::BoxIntro { ty, value } => check_children!((*ty, 0), (*value, 0)),
            Term::EmptyEliminate { ty, scrutinee } => check_children!((*ty, 0), (*scrutinee, 0)),
            Term::Id { ty, left, right } => check_children!((*ty, 0), (*left, 0), (*right, 0)),
            Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            } => check_children!((*proposition, 0), (*function, 0), (*scrutinee, 0)),
            Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            } => check_children!((*motive, 0), (*body, 0), (*scrutinee, 0)),
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => check_children!(
                (*motive, 0),
                (*zero_branch, 0),
                (*one_branch, 0),
                (*scrutinee, 0)
            ),
            Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            } => check_children!((*motive, 0), (*base, 0), (*endpoint, 0), (*proof, 0)),
            Term::Variable(index) => (true, index.checked_add(1), Some(false), Some(false)),
            Term::Sort(Sort::Type(level) | Sort::Strict(level)) => (
                true,
                Some(0),
                Some(level.parameter_arity() > 0),
                Some(false),
            ),
            Term::Constant { levels, .. } => (
                true,
                Some(0),
                Some(levels.iter().any(|level| level.parameter_arity() > 0)),
                Some(true),
            ),
            Term::Dummy | Term::Two | Term::TwoZero | Term::TwoOne | Term::Empty => {
                (true, Some(0), Some(false), Some(false))
            }
        }
    }

    pub fn apply_arguments(
        &mut self,
        function: TermHandle,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let mut spine = function;
        for &argument in arguments {
            spine = self.insert_apply(spine, argument);
        }
        spine
    }

    /// The type of a tuple of `components`, nested to the right:
    /// `Σ c0 (Σ c1 c2)`. No component depends on another, so each is shifted
    /// past the binders of the components before it. One component is its
    /// own type. None when empty.
    pub fn product_type(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut type_term = last;
        for &domain in before.iter().rev() {
            let codomain = crate::substitution::shift(self, type_term, 0, 1);
            type_term = self.insert_sigma(domain, codomain);
        }
        Some(type_term)
    }

    /// A tuple of `components` in the shape [`Self::product_type`] gives
    /// its type. None when empty.
    pub fn tuple(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut tuple = last;
        for &first in before.iter().rev() {
            tuple = self.insert_pair(first, tuple);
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
}

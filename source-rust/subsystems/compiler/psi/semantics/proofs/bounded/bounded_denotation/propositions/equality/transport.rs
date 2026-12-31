// Equality transport, context saturation, boolean/integer comparison bridging, and scratch tables for bounded denotation.

use super::*;

const INLINE_LOCAL_WORDS: usize = 16;
const INLINE_PREFIX_CAP: usize = 16;

// Prefix-offset index set over `TermArena` handles: local delta handles
// (`index > base_len`) use an inline bitmask for the first 1024 slots and an
// epoch-stamped `DirectProbeTable` beyond that; frozen-prefix handles
// (`index <= base_len`) stay inline until spilling to `DirectProbeTable`.
// `clear()` and `reset_for_arena()` never `memset` or reallocate spilled tables
// in steady state.
pub(in crate::bounded_denotation) struct DenseIndexSet {
    base_len: u32, // Frozen arena prefix cutoff; indices `> base_len` map into local storage.
    inline_local: [u64; INLINE_LOCAL_WORDS], // Covers the first 1024 local handles without heap allocation.
    inline_local_used: usize, // High-water word count so `clear()` zeroes only touched words.
    local_overflow_touched: bool,
    local_overflow: arena::DirectProbeTable<u32, ()>,
    inline_prefix: [u32; INLINE_PREFIX_CAP],
    inline_prefix_len: usize,
    prefix_touched: bool,
    prefix_table: arena::DirectProbeTable<u32, ()>,
}

impl Default for DenseIndexSet {
    #[inline]
    fn default() -> Self {
        Self {
            base_len: 0,
            inline_local: [0; INLINE_LOCAL_WORDS],
            inline_local_used: 0,
            local_overflow_touched: false,
            local_overflow: arena::DirectProbeTable::new(),
            inline_prefix: [0; INLINE_PREFIX_CAP],
            inline_prefix_len: 0,
            prefix_touched: false,
            prefix_table: arena::DirectProbeTable::new(),
        }
    }
}

impl DenseIndexSet {
    #[inline]
    pub(in crate::bounded_denotation) fn for_arena(arena: &TermArena) -> Self {
        Self {
            base_len: arena.base_len_u32(),
            ..Self::default()
        }
    }

    #[inline]
    pub(super) fn insert(&mut self, index: u32) -> bool {
        if index > self.base_len {
            let slot = (index - self.base_len - 1) as usize;
            let word = slot >> 6;
            if word < INLINE_LOCAL_WORDS {
                let mask = 1u64 << (slot & 63);
                let was_unset = (self.inline_local[word] & mask) == 0;
                self.inline_local[word] |= mask;
                if word + 1 > self.inline_local_used {
                    self.inline_local_used = word + 1;
                }
                return was_unset;
            }
            let overflow_slot = (slot - (INLINE_LOCAL_WORDS * 64)) as u32;
            self.local_overflow_touched = true;
            return self.local_overflow.insert(overflow_slot, ()).is_none();
        }
        if !self.prefix_touched {
            if self.inline_prefix[..self.inline_prefix_len].contains(&index) {
                return false;
            }
            if self.inline_prefix_len < INLINE_PREFIX_CAP {
                self.inline_prefix[self.inline_prefix_len] = index;
                self.inline_prefix_len += 1;
                return true;
            }
            self.prefix_table.clear();
            for &existing in &self.inline_prefix[..self.inline_prefix_len] {
                self.prefix_table.insert(existing, ());
            }
            self.inline_prefix_len = 0;
            self.prefix_touched = true;
        }
        self.prefix_table.insert(index, ()).is_none()
    }

    #[inline]
    pub(super) fn contains(&self, index: u32) -> bool {
        if index > self.base_len {
            let slot = (index - self.base_len - 1) as usize;
            let word = slot >> 6;
            if word < INLINE_LOCAL_WORDS {
                let mask = 1u64 << (slot & 63);
                return word < self.inline_local_used && (self.inline_local[word] & mask) != 0;
            }
            if !self.local_overflow_touched {
                return false;
            }
            let overflow_slot = (slot - (INLINE_LOCAL_WORDS * 64)) as u32;
            return self.local_overflow.contains_key(overflow_slot);
        }
        if !self.prefix_touched {
            return self.inline_prefix[..self.inline_prefix_len].contains(&index);
        }
        self.prefix_table.contains_key(index)
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        if self.inline_local_used > 0 {
            self.inline_local[..self.inline_local_used].fill(0);
            self.inline_local_used = 0;
        }
        if self.local_overflow_touched {
            self.local_overflow_touched = false;
            self.local_overflow.clear();
        }
        self.inline_prefix_len = 0;
        if self.prefix_touched {
            self.prefix_touched = false;
            self.prefix_table.clear();
        }
    }

    #[inline]
    pub(in crate::bounded_denotation) fn reset_for_arena(&mut self, arena: &TermArena) {
        self.base_len = arena.base_len_u32();
        self.clear();
    }
}

#[derive(Clone, Copy)]
struct TermPair(TermHandle, TermHandle);

impl Default for TermPair {
    #[inline]
    fn default() -> Self {
        Self(TermHandle::invalid(), TermHandle::invalid())
    }
}

pub(in crate::bounded_denotation) struct ReplacementTable {
    inline: [((u32, u32), (TermHandle, TermHandle)); 8], // Linear scan up to 8 entries avoids hashing small rewrites.
    inline_len: usize,
    spilled: bool,
    spilled_table: arena::DirectProbeTable<(u32, u32), TermPair>,
    pub(in crate::bounded_denotation) eqs: Vec<equality::Equation>, // Recycled scratch buffer for `compositional_transport`.
}

impl Default for ReplacementTable {
    #[inline]
    fn default() -> Self {
        Self {
            inline: [((0, 0), (TermHandle::invalid(), TermHandle::invalid())); 8],
            inline_len: 0,
            spilled: false,
            spilled_table: arena::DirectProbeTable::new(),
            eqs: Vec::new(),
        }
    }
}

impl ReplacementTable {
    #[inline]
    fn get(&self, key: (u32, u32)) -> Option<(TermHandle, TermHandle)> {
        if !self.spilled {
            for &(entry_key, entry_value) in &self.inline[..self.inline_len] {
                if entry_key == key {
                    return Some(entry_value);
                }
            }
            return None;
        }
        self.spilled_table
            .get(key)
            .map(|TermPair(left, right)| (left, right))
    }

    #[inline]
    fn insert(&mut self, key: (u32, u32), value: (TermHandle, TermHandle)) {
        if !self.spilled {
            for (k, v) in &mut self.inline[..self.inline_len] {
                if *k == key {
                    *v = value;
                    return;
                }
            }
            if self.inline_len < self.inline.len() {
                self.inline[self.inline_len] = (key, value);
                self.inline_len += 1;
                return;
            }
            self.spilled_table.clear();
            for &(existing_key, (left, right)) in &self.inline[..self.inline_len] {
                self.spilled_table
                    .insert(existing_key, TermPair(left, right));
            }
            self.inline_len = 0;
            self.spilled = true;
        }
        self.spilled_table.insert(key, TermPair(value.0, value.1));
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        self.inline_len = 0;
        if self.spilled {
            self.spilled = false;
            self.spilled_table.clear();
        }
    }

    #[inline]
    pub(in crate::bounded_denotation) fn reset_bounded(&mut self) {
        self.clear();
        self.eqs.clear();
    }
}

impl Denotation {
    pub(super) fn simplify_two_expr(&mut self, mut term: TermHandle) -> TermHandle {
        for _ in 0..8 {
            let next = match self.arena.get(term) {
                Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } => {
                    if self.arena.structurally_equal(scrutinee, self.two_zero) {
                        zero_branch
                    } else if self.arena.structurally_equal(scrutinee, self.two_one) {
                        one_branch
                    } else {
                        term
                    }
                }
                Term::Apply {
                    function,
                    argument: right,
                } if self.boolean_equality.is_valid() => {
                    if let Term::Apply {
                        function: head,
                        argument: left,
                    } = self.arena.get(function)
                        && self.arena.structurally_equal(head, self.boolean_equality)
                    {
                        if self.arena.structurally_equal(left, self.two_zero) {
                            let motive = self.lam(self.two, self.two);
                            self.case_two(motive, self.two_one, self.two_zero, right)
                        } else if self.arena.structurally_equal(left, self.two_one) {
                            right
                        } else {
                            term
                        }
                    } else {
                        term
                    }
                }
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Apply { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdEliminate { .. }
                | Term::Empty
                | Term::EmptyEliminate { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashEliminate { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxEliminate { .. }
                | Term::Constant { .. } => term,
            };
            if next == term {
                break;
            }
            term = next;
        }
        term
    }

    pub(super) fn two_not_inner(&self, term: TermHandle) -> Option<TermHandle> {
        let Term::CaseTwo {
            zero_branch,
            one_branch,
            scrutinee,
            ..
        } = self.arena.get(term)
        else {
            return None;
        };
        (self.arena.structurally_equal(zero_branch, self.two_one)
            && self.arena.structurally_equal(one_branch, self.two_zero))
        .then_some(scrutinee)
    }

    pub(in crate::bounded_denotation) fn two_literal_bool(&self, term: TermHandle) -> Option<bool> {
        if self.arena.structurally_equal(term, self.two_zero) {
            Some(false)
        } else if self.arena.structurally_equal(term, self.two_one) {
            Some(true)
        } else {
            None
        }
    }

    pub(super) fn two_literal(&self, value: bool) -> TermHandle {
        if value { self.two_one } else { self.two_zero }
    }

    pub(super) fn ctx_has_type(
        &self,
        context: &[(TermHandle, TermHandle)],
        value_type: TermHandle,
    ) -> bool {
        context
            .iter()
            .any(|&(h_ty, _)| self.arena.structurally_equal(h_ty, value_type))
    }

    pub(super) fn ctx_has_two_lit(
        &self,
        context: &[(TermHandle, TermHandle)],
        atom: TermHandle,
    ) -> bool {
        context.iter().any(|&(h_ty, _)| {
            self.identity_parts(h_ty)
                .is_some_and(|(carrier, left_term, right_term)| {
                    self.arena.structurally_equal(carrier, self.two)
                        && ((self.arena.structurally_equal(left_term, atom)
                            && self.two_literal_bool(right_term).is_some())
                            || (self.arena.structurally_equal(right_term, atom)
                                && self.two_literal_bool(left_term).is_some()))
                })
        })
    }

    pub(super) fn is_cmp_app(&self, term: TermHandle) -> bool {
        matches!(
            self.arena.get(term),
            Term::Apply { function, .. }
                if matches!(
                    self.arena.get(function),
                    Term::Apply { function: head, .. }
                        if matches!(
                            self.arena.get(head),
                            Term::Constant { declaration, .. } if self.is_integer_compare_bool(declaration)
                        )
                )
        )
    }

    pub(super) fn transport_term_eq(
        &mut self,
        prop: TermHandle,
        ev: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
        rem: &mut u64,
    ) -> Option<(TermHandle, TermHandle)> {
        let next = self.rewrite_atom(prop, from, 0, AtomRewrite::Literal(to), rem)?;
        if self.arena.structurally_equal(next, prop) {
            return None;
        }
        let context = self.rewrite_atom(prop, from, 0, AtomRewrite::Binder, rem)?;
        let body = shift(&mut self.arena, context, 0, 1);
        let transported = self.id_eliminate(self.two, from, to, eq, ev, body);
        Some((next, transported))
    }

    pub(super) fn collect_goal_subterms(
        &self,
        term: TermHandle,
        out: &mut Vec<TermHandle>,
        budget: &mut usize,
    ) {
        if *budget == 0 || out.len() >= 16 {
            return;
        }
        *budget -= 1;
        if self.is_cmp_app(term)
            && !out
                .iter()
                .any(|&candidate| self.arena.structurally_equal(candidate, term))
        {
            out.push(term);
        }
        if let Some((cs, len, _)) = Self::term_children(&self.arena.node(term).owned(&self.arena)) {
            for &child_term in &cs[..len] {
                self.collect_goal_subterms(child_term, out, budget);
            }
        }
    }

    pub(super) fn pick_two_split_atom(
        &mut self,
        context: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        for &(h_ty, _) in context {
            let Some((carrier, left_term, right_term)) = self.identity_parts(h_ty) else {
                continue;
            };
            if !self.arena.structurally_equal(carrier, self.two) {
                continue;
            }
            let l_is_lit = self.two_literal_bool(left_term).is_some();
            let r_is_lit = self.two_literal_bool(right_term).is_some();
            if l_is_lit || r_is_lit {
                let expression = if l_is_lit { right_term } else { left_term };
                if let Some(atom) = self.first_boolean_atom(expression, rem)
                    && !self.ctx_has_two_lit(context, atom)
                {
                    return Some(atom);
                }
                continue;
            }
            if let Some(atom) = self.first_boolean_atom(left_term, rem)
                && !self.ctx_has_two_lit(context, atom)
            {
                return Some(atom);
            }
            if let Some(atom) = self.first_boolean_atom(right_term, rem)
                && !self.ctx_has_two_lit(context, atom)
            {
                return Some(atom);
            }
        }
        if let Some(atom) = self.first_boolean_atom(goal, rem)
            && !self.ctx_has_two_lit(context, atom)
        {
            return Some(atom);
        }
        None
    }

    pub(super) fn saturate_ctx(
        &mut self,
        hyps: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<(Vec<(TermHandle, TermHandle)>, Option<TermHandle>), BoundedDenotationError> {
        const MAX_CTX: usize = 64;
        let mut context: Vec<(TermHandle, TermHandle)> = Vec::with_capacity(hyps.len() * 2);
        let mut queue: Vec<(TermHandle, TermHandle)> = hyps.to_vec();
        let mut has_two_eq = false;
        let mut has_two_lit_eq = false;
        queue.reverse();
        while let Some((ty, ev)) = queue.pop() {
            if matches!(self.arena.get(ty), Term::Empty) {
                return Ok((context, Some(self.empty_eliminate(goal, ev))));
            }
            if let Term::Sigma { domain, codomain } = self.arena.get(ty)
                && !self.occurs_free(codomain, 0)
            {
                let second = self.snd(ev);
                let first = self.fst(ev);
                queue.push((codomain, second));
                queue.push((domain, first));
                continue;
            }
            if !self.ctx_has_type(&context, ty) {
                context.push((ty, ev));
            }
            if let Some((carrier, left_term, right_term)) = self.identity_parts(ty)
                && self.arena.structurally_equal(carrier, self.two)
            {
                has_two_eq = true;
                if self.two_literal_bool(left_term).is_some()
                    != self.two_literal_bool(right_term).is_some()
                {
                    has_two_lit_eq = true;
                }
                let (sl, sr) = (
                    self.simplify_two_expr(left_term),
                    self.simplify_two_expr(right_term),
                );
                if sl != left_term || sr != right_term {
                    if self.two_literal_bool(sl).is_some() != self.two_literal_bool(sr).is_some() {
                        has_two_lit_eq = true;
                    }
                    let simp = self.id(self.two, sl, sr);
                    if !self.ctx_has_type(&context, simp) {
                        context.push((simp, ev));
                    }
                }
            }
        }

        // Transport compound `Id Two` hypotheses along known `Id Two x lit` equalities
        // (e.g. `boolean_equality(x, y) = 1` with `x = 0` -> `boolean_equality(0, y) = 1`).
        if has_two_lit_eq {
            let mut source_equality_index = 0;
            while source_equality_index < context.len() && context.len() < MAX_CTX {
                let (ty, eq_ev) = context[source_equality_index];
                source_equality_index += 1;
                let Some((carrier, left_term, right_term)) = self.identity_parts(ty) else {
                    continue;
                };
                if !self.arena.structurally_equal(carrier, self.two) {
                    continue;
                }
                let (from, to, eq) = if self.two_literal_bool(right_term).is_some()
                    && self.two_literal_bool(left_term).is_none()
                {
                    (left_term, right_term, eq_ev)
                } else if self.two_literal_bool(left_term).is_some()
                    && self.two_literal_bool(right_term).is_none()
                {
                    (
                        right_term,
                        left_term,
                        self.symmetry(self.two, left_term, right_term, eq_ev),
                    )
                } else {
                    continue;
                };
                let hypothesis_count = context.len();
                for hypothesis_index in 0..hypothesis_count {
                    if context.len() >= MAX_CTX {
                        break;
                    }
                    let (hypothesis_type, hypothesis_evidence) = context[hypothesis_index];
                    let Some((oc, ol, or)) = self.identity_parts(hypothesis_type) else {
                        continue;
                    };
                    if !self.arena.structurally_equal(oc, self.two) {
                        continue;
                    }
                    if (self.arena.structurally_equal(ol, from)
                        && self.two_literal_bool(or).is_some())
                        || (self.arena.structurally_equal(or, from)
                            && self.two_literal_bool(ol).is_some())
                    {
                        continue;
                    }
                    if let Some((next_ty, next_ev)) = self.transport_term_eq(
                        hypothesis_type,
                        hypothesis_evidence,
                        from,
                        to,
                        eq,
                        rem,
                    ) {
                        if !self.ctx_has_type(&context, next_ty) {
                            context.push((next_ty, next_ev));
                        }
                        if let Some((_, nl, nr)) = self.identity_parts(next_ty) {
                            if self.two_literal_bool(nl).is_some()
                                != self.two_literal_bool(nr).is_some()
                            {
                                has_two_lit_eq = true;
                            }
                            let (sl, sr) = (self.simplify_two_expr(nl), self.simplify_two_expr(nr));
                            if sl != nl || sr != nr {
                                if self.two_literal_bool(sl).is_some()
                                    != self.two_literal_bool(sr).is_some()
                                {
                                    has_two_lit_eq = true;
                                }
                                let simp = self.id(self.two, sl, sr);
                                if !self.ctx_has_type(&context, simp) {
                                    context.push((simp, next_ev));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Unwrap `BooleanNot` equalities and run bounded `Id Two` transitivity.
        if has_two_eq {
            let mut goal_id_endpoints = None;
            if let Some((carrier, gl, gr)) = self.identity_parts(goal)
                && self.arena.structurally_equal(carrier, self.two)
            {
                goal_id_endpoints = Some((gl, gr));
            }
            let mut unwrapped_end = 0usize;
            let mut bool_equalities: Vec<(TermHandle, TermHandle, TermHandle, TermHandle)> =
                Vec::new();
            let mut scanned_eq_end = 0usize;
            let mut prev_bool_eq_count = 0usize;
            for _ in 0..4 {
                let mut changed = false;
                let context_length = context.len();
                for context_index in unwrapped_end..context_length {
                    if context.len() >= MAX_CTX {
                        break;
                    }
                    let (h_ty, h_ev) = context[context_index];
                    let Some((carrier, left_term, right_term)) = self.identity_parts(h_ty) else {
                        continue;
                    };
                    if !self.arena.structurally_equal(carrier, self.two) {
                        continue;
                    }
                    let (expression, lit_val) =
                        if let Some(literal_bool) = self.two_literal_bool(left_term) {
                            (right_term, literal_bool)
                        } else if let Some(literal_bool) = self.two_literal_bool(right_term) {
                            (left_term, literal_bool)
                        } else {
                            continue;
                        };
                    if let Some(inner) = self.two_not_inner(expression) {
                        let target = self.id(self.two, inner, self.two_literal(!lit_val));
                        if !self.ctx_has_type(&context, target)
                            && let Some(nev) =
                                self.boolean_goal_transport(h_ty, target, h_ev, true)?
                        {
                            context.push((target, nev));
                            has_two_lit_eq = true;
                            changed = true;
                        }
                    }
                }
                unwrapped_end = context_length;

                let context_entry_count = context.len();
                for &(eq_type, eq_ev) in &context[scanned_eq_end..context_entry_count] {
                    if let Some((carrier, left, right)) = self.identity_parts(eq_type)
                        && self.arena.structurally_equal(carrier, self.two)
                        && !self.arena.structurally_equal(left, right)
                    {
                        bool_equalities.push((eq_type, eq_ev, left, right));
                    }
                }
                scanned_eq_end = context_entry_count;
                let bool_eq_len = bool_equalities.len();

                'trans: for first_equality_index in 0..bool_eq_len {
                    let (first_equality_type, aev, al, ar) = bool_equalities[first_equality_index];
                    let second_start = (first_equality_index + 1).max(prev_bool_eq_count);
                    for &(second_equality_type, bev, bl, br) in
                        &bool_equalities[second_start..bool_eq_len]
                    {
                        if context.len() >= MAX_CTX {
                            break 'trans;
                        }
                        let candidate = if self.arena.structurally_equal(al, bl) {
                            Some((ar, br))
                        } else if self.arena.structurally_equal(al, br) {
                            Some((ar, bl))
                        } else if self.arena.structurally_equal(ar, bl) {
                            Some((al, br))
                        } else if self.arena.structurally_equal(ar, br) {
                            Some((al, bl))
                        } else {
                            None
                        };
                        let Some((cl, cr)) = candidate else {
                            continue;
                        };
                        if self.arena.structurally_equal(cl, cr) {
                            continue;
                        }
                        let cl_lit = self.two_literal_bool(cl).is_some();
                        let cr_lit = self.two_literal_bool(cr).is_some();
                        let relevant = cl_lit
                            || cr_lit
                            || goal_id_endpoints.is_some_and(|(gl, gr)| {
                                (self.arena.structurally_equal(cl, gl)
                                    && self.arena.structurally_equal(cr, gr))
                                    || (self.arena.structurally_equal(cl, gr)
                                        && self.arena.structurally_equal(cr, gl))
                            });
                        if !relevant {
                            continue;
                        }
                        let target = self.id(self.two, cl, cr);
                        let rev_target = self.id(self.two, cr, cl);
                        if !self.ctx_has_type(&context, target)
                            && !self.ctx_has_type(&context, rev_target)
                            && let Some(tev) = self.transitivity_evidence(
                                first_equality_type,
                                aev,
                                second_equality_type,
                                bev,
                                target,
                            )
                        {
                            context.push((target, tev));
                            if cl_lit != cr_lit {
                                has_two_lit_eq = true;
                            }
                            changed = true;
                        }
                    }
                }
                prev_bool_eq_count = bool_eq_len;
                if !changed {
                    break;
                }
            }
        }

        // Refute any closed/reflexive contradiction immediately present in `ctx`.
        for &(h_ty, h_ev) in &context {
            if let Some(absurd) = self.closed_relation_refutation(h_ty, h_ev, goal)? {
                return Ok((context, Some(absurd)));
            }
        }

        // Promote `Id Two cmp_app lit` into integer relations (with cycle-free guard for `!=`).
        if has_two_lit_eq && let Some(ops) = self.tables.integer_theory.compare_ops() {
            let context_length = context.len();
            for context_index in 0..context_length {
                if context.len() >= MAX_CTX {
                    break;
                }
                let (h_ty, h_ev) = context[context_index];
                let Some((carrier, left_term, right_term)) = self.identity_parts(h_ty) else {
                    continue;
                };
                if !self.arena.structurally_equal(carrier, self.two) {
                    continue;
                }
                let (expression, lit_val) =
                    if let Some(literal_bool) = self.two_literal_bool(left_term) {
                        (right_term, literal_bool)
                    } else if let Some(literal_bool) = self.two_literal_bool(right_term) {
                        (left_term, literal_bool)
                    } else {
                        continue;
                    };
                let Term::Apply {
                    function,
                    argument: second_arg,
                } = self.arena.get(expression)
                else {
                    continue;
                };
                let Term::Apply {
                    function: head,
                    argument: first_arg,
                } = self.arena.get(function)
                else {
                    continue;
                };
                let Term::Constant { declaration, .. } = self.arena.get(head) else {
                    continue;
                };
                let target = if declaration == ops.int_eq_bool {
                    if lit_val {
                        let int = self.integer_constant()?;
                        Some(self.id(int, first_arg, second_arg))
                    } else {
                        let lt1 = self.order_term(true, first_arg, second_arg)?;
                        let lt2 = self.order_term(true, second_arg, first_arg)?;
                        let sum1 = self.tagged_sum(lt1, lt2);
                        let sum2 = self.tagged_sum(lt2, lt1);
                        if self.ctx_has_type(&context, lt1)
                            || self.ctx_has_type(&context, lt2)
                            || self.ctx_has_type(&context, sum1)
                            || self.ctx_has_type(&context, sum2)
                        {
                            None
                        } else {
                            Some(sum1)
                        }
                    }
                } else if declaration == ops.int_lt_bool {
                    Some(if lit_val {
                        self.order_term(true, first_arg, second_arg)?
                    } else {
                        self.order_term(false, second_arg, first_arg)?
                    })
                } else if declaration == ops.int_le_bool {
                    Some(if lit_val {
                        self.order_term(false, first_arg, second_arg)?
                    } else {
                        self.order_term(true, second_arg, first_arg)?
                    })
                } else {
                    None
                };
                let Some(target) = target else {
                    continue;
                };
                if !self.ctx_has_type(&context, target)
                    && let Some(nev) = self.integer_comparison_from_two(h_ty, target, h_ev)?
                {
                    context.push((target, nev));
                }
            }
        }

        // Check pairwise integer order / equality contradictions in `ctx`.
        let mut ord_rels = Vec::new();
        let mut int_eqs = Vec::new();
        for &(h_ty, h_ev) in &context {
            match self.integer_relation(h_ty) {
                Some(IntegerRelation::LessThan { left, right }) => {
                    ord_rels.push((true, left, right, h_ty, h_ev));
                }
                Some(IntegerRelation::LessOrEqual { left, right }) => {
                    ord_rels.push((false, left, right, h_ty, h_ev));
                }
                Some(IntegerRelation::Equality { left, right }) => {
                    int_eqs.push((left, right, h_ty, h_ev));
                }
                None => {}
            }
        }
        if !ord_rels.is_empty() {
            for &(s1, first_arg, second_arg, _, e1) in &ord_rels {
                for &(s2, carrier, d, _, e2) in &ord_rels {
                    if !self.arena.structurally_equal(second_arg, carrier) {
                        continue;
                    }
                    let strict = s1 || s2;
                    if strict && self.arena.structurally_equal(first_arg, d) {
                        let looped = self.ord_trans(s1, s2, first_arg, second_arg, d, e1, e2)?;
                        let absurd = self.irreflexive(first_arg, looped)?;
                        return Ok((context, Some(self.empty_eliminate(goal, absurd))));
                    }
                    if let (Some(av), Some(dv)) = (
                        self.closed_math_value_ref(first_arg),
                        self.closed_math_value_ref(d),
                    ) && ((strict && av >= dv) || (!strict && av > dv))
                    {
                        let (av, dv) = (av.clone(), dv.clone());
                        let combined = self.ord_trans(s1, s2, first_arg, second_arg, d, e1, e2)?;
                        if let Some(absurd) =
                            self.order_contradiction_big(strict, first_arg, d, &av, &dv, combined)?
                        {
                            return Ok((context, Some(self.empty_eliminate(goal, absurd))));
                        }
                    }
                }
            }
            for &(s, x, y, rt, rev) in &ord_rels {
                for &(el, er, et, eev) in &int_eqs {
                    let subst_target = if self.arena.structurally_equal(x, el) {
                        Some((0, self.order_term(s, er, y)?))
                    } else if self.arena.structurally_equal(x, er) {
                        Some((0, self.order_term(s, el, y)?))
                    } else if self.arena.structurally_equal(y, el) {
                        Some((1, self.order_term(s, x, er)?))
                    } else if self.arena.structurally_equal(y, er) {
                        Some((1, self.order_term(s, x, el)?))
                    } else {
                        None
                    };
                    if let Some((ep, gt)) = subst_target
                        && let Some(sev) =
                            self.order_substitution_evidence(rt, rev, et, eev, ep, gt)?
                        && let Some(absurd) = self.closed_relation_refutation(gt, sev, goal)?
                    {
                        return Ok((context, Some(absurd)));
                    }
                }
            }
        }

        Ok((context, None))
    }

    pub(super) fn integer_goal_from_ctx(
        &mut self,
        context: &[(TermHandle, TermHandle)],
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(goal_rel) = self.integer_relation(goal) else {
            return Ok(None);
        };
        for &(h_ty, h_ev) in context {
            if let Some(ev) = self.symmetry_evidence(h_ty, goal, h_ev) {
                return Ok(Some(ev));
            }
            if let Some(ev) = self.weakening_evidence(h_ty, h_ev, goal)? {
                return Ok(Some(ev));
            }
            if let Some((carrier, ..)) = self.identity_parts(h_ty)
                && self.arena.structurally_equal(carrier, self.two)
                && let Some(ev) = self.integer_comparison_from_two(h_ty, goal, h_ev)?
            {
                return Ok(Some(ev));
            }
        }
        for &(f_ty, f_ev) in context {
            for &(s_ty, s_ev) in context {
                if let Some(ev) = self.order_transitivity_evidence(f_ty, f_ev, s_ty, s_ev, goal)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) =
                    self.order_substitution_evidence(f_ty, f_ev, s_ty, s_ev, 0, goal)?
                {
                    return Ok(Some(ev));
                }
                if let Some(ev) =
                    self.order_substitution_evidence(f_ty, f_ev, s_ty, s_ev, 1, goal)?
                {
                    return Ok(Some(ev));
                }
            }
        }
        let _ = goal_rel;
        Ok(None)
    }

    pub(super) fn prove_goal_structural(
        &mut self,
        context: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        allow_splits: bool,
        splits_left: u8,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        for &(h_ty, h_ev) in context {
            if self.arena.structurally_equal(h_ty, goal) {
                return Ok(Some(h_ev));
            }
        }
        if let Some(inh) = self.closed_inhabitant(goal)? {
            return Ok(Some(inh));
        }
        if let Some((ty, gl, gr)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
            && let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) =
                (self.boolean_eval(gl, rem), self.boolean_eval(gr, rem))
            && lv == rv
        {
            return Ok(Some(self.refl(self.two, gl)));
        }
        if let Some(ev) = self.integer_goal_from_ctx(context, goal)? {
            return Ok(Some(ev));
        }
        if let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(goal)
            && self.arena.structurally_equal(left, right)
        {
            return Ok(Some(self.le_refl(left)?));
        }
        if let Some((ty, _, _)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
        {
            for &(h_ty, h_ev) in context {
                if let Some(ev) = self.boolean_goal_transport(h_ty, goal, h_ev, true)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) = self.integer_comparison_to_two(h_ty, goal, h_ev)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) = self.boolean_negation_to_complement(h_ty, goal, h_ev) {
                    return Ok(Some(ev));
                }
            }
        }
        if let Term::Sigma { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let first = if allow_splits {
                self.prove_in_context(context, domain, splits_left, rem)?
            } else {
                self.prove_goal_structural(context, domain, false, 0, rem)?
            };
            if let Some(f_ev) = first {
                let second = if allow_splits {
                    self.prove_in_context(context, codomain, splits_left, rem)?
                } else {
                    self.prove_goal_structural(context, codomain, false, 0, rem)?
                };
                if let Some(s_ev) = second {
                    return Ok(Some(self.pair(f_ev, s_ev)));
                }
            }
            return Ok(None);
        }
        if let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(goal) {
            let zero = if allow_splits {
                self.prove_in_context(context, zero_arm, splits_left, rem)?
            } else {
                self.prove_goal_structural(context, zero_arm, false, 0, rem)?
            };
            if let Some(zev) = zero {
                return Ok(Some(self.pair(self.two_zero, zev)));
            }
            let one = if allow_splits {
                self.prove_in_context(context, one_arm, splits_left, rem)?
            } else {
                self.prove_goal_structural(context, one_arm, false, 0, rem)?
            };
            if let Some(oev) = one {
                return Ok(Some(self.pair(self.two_one, oev)));
            }
            return Ok(None);
        }
        if let Term::Pi { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let mut shifted_ctx: Vec<(TermHandle, TermHandle)> = context
                .iter()
                .map(|&(hyp_ty, hyp_ev)| {
                    (
                        shift(&mut self.arena, hyp_ty, 0, 1),
                        shift(&mut self.arena, hyp_ev, 0, 1),
                    )
                })
                .collect();
            let sdom = shift(&mut self.arena, domain, 0, 1);
            let scod = shift(&mut self.arena, codomain, 0, 1);
            let v0 = self.var(0);
            shifted_ctx.push((sdom, v0));
            let body = if allow_splits {
                self.prove_in_context(&shifted_ctx, scod, splits_left, rem)?
            } else {
                self.prove_goal_structural(&shifted_ctx, scod, false, 0, rem)?
            };
            return Ok(body.map(|body_proof| self.lam(domain, body_proof)));
        }
        Ok(None)
    }

    pub(super) fn prove_in_context(
        &mut self,
        hyps: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        splits_left: u8,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(next_remaining) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = next_remaining;
        let (context, immediate) = self.saturate_ctx(hyps, goal, rem)?;
        if let Some(ev) = immediate {
            return Ok(Some(ev));
        }

        // Fast structural proof without splitting any disjunctions or booleans.
        if let Some(ev) = self.prove_goal_structural(&context, goal, false, 0, rem)? {
            return Ok(Some(ev));
        }

        // Eliminate the first `Either` (`tagged_sum`) hypothesis in `ctx`.
        if let Some(found_index) = context.iter().position(|&(target_term, _)| {
            self.tagged_sum_parts(target_term)
                .is_some_and(|(_, zero_arm, one_arm)| {
                    !self.occurs_free(zero_arm, 0) && !self.occurs_free(one_arm, 0)
                })
        }) {
            let (sum_type, sum_ev) = context[found_index];
            let (motive_term, zero_arm, one_arm) =
                self.tagged_sum_parts(sum_type).expect("tagged_sum checked");
            let mut base_rest = Vec::with_capacity(context.len() - 1);
            for (entry_index, &(target_term, entry_ev)) in context.iter().enumerate() {
                if entry_index != found_index {
                    base_rest.push((
                        shift(&mut self.arena, target_term, 0, 1),
                        shift(&mut self.arena, entry_ev, 0, 1),
                    ));
                }
            }
            let sgoal = shift(&mut self.arena, goal, 0, 1);
            let shifted_zero = shift(&mut self.arena, zero_arm, 0, 1);
            let so = shift(&mut self.arena, one_arm, 0, 1);
            let v0 = self.var(0);
            let mut z_hyps = base_rest.clone();
            z_hyps.push((shifted_zero, v0));
            let Some(z_body) = self.prove_in_context(&z_hyps, sgoal, splits_left, rem)? else {
                return Ok(None);
            };
            let mut o_hyps = base_rest;
            o_hyps.push((so, v0));
            let Some(o_body) = self.prove_in_context(&o_hyps, sgoal, splits_left, rem)? else {
                return Ok(None);
            };
            let zb = self.lam(zero_arm, z_body);
            let ob = self.lam(one_arm, o_body);
            let (sm, sz_m, so_m) = (
                shift(&mut self.arena, motive_term, 0, 1),
                shift(&mut self.arena, zero_arm, 0, 1),
                shift(&mut self.arena, one_arm, 0, 1),
            );
            let pf = self.case_two(sm, sz_m, so_m, v0);
            let sg = shift(&mut self.arena, goal, 0, 2);
            let mbody = self.pi(pf, sg);
            let cm = self.lam(self.two, mbody);
            let (tag, payload) = (self.fst(sum_ev), self.snd(sum_ev));
            let elim = self.case_two(cm, zb, ob, tag);
            return Ok(Some(self.app(elim, payload)));
        }

        // Rewrite `atom := lit` inside `goal` via `IdEliminate` from any `Id Two atom lit` in `ctx`.
        for &(h_ty, h_ev) in &context {
            let Some((carrier, left_term, refl_proof)) = self.identity_parts(h_ty) else {
                continue;
            };
            if !self.arena.structurally_equal(carrier, self.two) {
                continue;
            }
            let (atom, lit, needs_symmetry) = if self.two_literal_bool(refl_proof).is_some()
                && self.two_literal_bool(left_term).is_none()
            {
                (left_term, refl_proof, true)
            } else if self.two_literal_bool(left_term).is_some()
                && self.two_literal_bool(refl_proof).is_none()
            {
                (refl_proof, left_term, false)
            } else {
                continue;
            };
            if let Some(goal_lit) = self.rewrite_atom(goal, atom, 0, AtomRewrite::Literal(lit), rem)
                && goal_lit != goal
                && let Some(ctx_term) = self.rewrite_atom(goal, atom, 0, AtomRewrite::Binder, rem)
                && let Some(base_ev) =
                    self.prove_in_context(&context, goal_lit, splits_left, rem)?
            {
                let eq_lit_to_atom = if needs_symmetry {
                    self.symmetry(self.two, left_term, refl_proof, h_ev)
                } else {
                    h_ev
                };
                let body = shift(&mut self.arena, ctx_term, 0, 1);
                return Ok(Some(self.id_eliminate(
                    self.two,
                    lit,
                    atom,
                    eq_lit_to_atom,
                    base_ev,
                    body,
                )));
            }
        }

        // Bridge any `cmp_app` occurring in `goal` to `TwoZero`/`TwoOne` from integer relations in `ctx`.
        if let Some(ops) = self.tables.integer_theory.compare_ops() {
            let mut goal_cmps = Vec::new();
            let mut scan_budget = 128usize;
            self.collect_goal_subterms(goal, &mut goal_cmps, &mut scan_budget);
            for cmp_app in goal_cmps {
                let Some((cmp_decl, cmp_a, cmp_b)) = self.integer_compare_atom_parts(cmp_app)
                else {
                    continue;
                };
                let is_eq_cmp = cmp_decl == ops.int_eq_bool;
                let is_lt_cmp = cmp_decl == ops.int_lt_bool;
                let is_le_cmp = cmp_decl == ops.int_le_bool;
                for &lit in &[self.two_one, self.two_zero] {
                    let lit_is_one = lit == self.two_one;
                    let mut target = None;
                    let mut found_eq = None;
                    for &(h_ty, h_ev) in &context {
                        if let Some(rel) = self.integer_relation(h_ty) {
                            match rel {
                                IntegerRelation::Equality { left, right } => {
                                    let direct = self.arena.structurally_equal(cmp_a, left)
                                        && self.arena.structurally_equal(cmp_b, right);
                                    let swapped = !direct
                                        && self.arena.structurally_equal(cmp_a, right)
                                        && self.arena.structurally_equal(cmp_b, left);
                                    if !direct && !swapped {
                                        continue;
                                    }
                                    if is_eq_cmp && lit_is_one {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        if let Some(ev) =
                                            self.integer_comparison_to_two(h_ty, target_term, h_ev)?
                                        {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                    if (is_le_cmp && direct && lit_is_one)
                                        || (is_lt_cmp && swapped && !lit_is_one)
                                    {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        let le_ty = self.order_term(false, left, right)?;
                                        let le_ev = self.le_of_eq(left, right, h_ev)?;
                                        if let Some(ev) = self.integer_comparison_to_two(
                                            le_ty,
                                            target_term,
                                            le_ev,
                                        )? {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                    if (is_le_cmp && swapped && lit_is_one)
                                        || (is_lt_cmp && direct && !lit_is_one)
                                    {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        let int = self.integer_constant()?;
                                        let rev_eq = self.symmetry(int, left, right, h_ev);
                                        let le_rev_type = self.order_term(false, right, left)?;
                                        let le_rev_ev = self.le_of_eq(right, left, rev_eq)?;
                                        if let Some(ev) = self.integer_comparison_to_two(
                                            le_rev_type,
                                            target_term,
                                            le_rev_ev,
                                        )? {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                }
                                IntegerRelation::LessThan { left, right } => {
                                    let direct = self.arena.structurally_equal(cmp_a, left)
                                        && self.arena.structurally_equal(cmp_b, right);
                                    let swapped = !direct
                                        && self.arena.structurally_equal(cmp_a, right)
                                        && self.arena.structurally_equal(cmp_b, left);
                                    if !direct && !swapped {
                                        continue;
                                    }
                                    if (is_lt_cmp && direct && lit_is_one)
                                        || (is_le_cmp && swapped && !lit_is_one)
                                    {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        if let Some(ev) =
                                            self.integer_comparison_to_two(h_ty, target_term, h_ev)?
                                        {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                    if (is_le_cmp && direct && lit_is_one)
                                        || (is_lt_cmp && swapped && !lit_is_one)
                                    {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        let le_ty = self.order_term(false, left, right)?;
                                        let le_ev = self.le_of_lt(left, right, h_ev)?;
                                        if let Some(ev) = self.integer_comparison_to_two(
                                            le_ty,
                                            target_term,
                                            le_ev,
                                        )? {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                }
                                IntegerRelation::LessOrEqual { left, right } => {
                                    let direct = self.arena.structurally_equal(cmp_a, left)
                                        && self.arena.structurally_equal(cmp_b, right);
                                    let swapped = !direct
                                        && self.arena.structurally_equal(cmp_a, right)
                                        && self.arena.structurally_equal(cmp_b, left);
                                    if !direct && !swapped {
                                        continue;
                                    }
                                    if (is_le_cmp && direct && lit_is_one)
                                        || (is_lt_cmp && swapped && !lit_is_one)
                                    {
                                        let target_term = *target
                                            .get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                                        if let Some(ev) =
                                            self.integer_comparison_to_two(h_ty, target_term, h_ev)?
                                        {
                                            found_eq = Some(ev);
                                            break;
                                        }
                                    }
                                }
                            }
                        } else if is_eq_cmp
                            && !lit_is_one
                            && let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(h_ty)
                            && let (
                                Some(IntegerRelation::LessThan {
                                    left: zl,
                                    right: zr,
                                }),
                                Some(IntegerRelation::LessThan {
                                    left: ol,
                                    right: or,
                                }),
                            ) = (
                                self.integer_relation(zero_arm),
                                self.integer_relation(one_arm),
                            )
                            && self.arena.structurally_equal(zl, or)
                            && self.arena.structurally_equal(zr, ol)
                            && ((self.arena.structurally_equal(cmp_a, zl)
                                && self.arena.structurally_equal(cmp_b, zr))
                                || (self.arena.structurally_equal(cmp_a, zr)
                                    && self.arena.structurally_equal(cmp_b, zl)))
                        {
                            let target_term =
                                *target.get_or_insert_with(|| self.id(self.two, cmp_app, lit));
                            if let Some(ev) =
                                self.integer_comparison_to_two(h_ty, target_term, h_ev)?
                            {
                                found_eq = Some(ev);
                                break;
                            }
                        }
                    }
                    if let Some(cmp_eq) = found_eq
                        && let Some(goal_lit) =
                            self.rewrite_atom(goal, cmp_app, 0, AtomRewrite::Literal(lit), rem)
                        && goal_lit != goal
                        && let Some(ctx_term) =
                            self.rewrite_atom(goal, cmp_app, 0, AtomRewrite::Binder, rem)
                        && let Some(base_ev) =
                            self.prove_in_context(&context, goal_lit, splits_left, rem)?
                    {
                        let eq_lit_to_cmp = self.symmetry(self.two, cmp_app, lit, cmp_eq);
                        let body = shift(&mut self.arena, ctx_term, 0, 1);
                        return Ok(Some(self.id_eliminate(
                            self.two,
                            lit,
                            cmp_app,
                            eq_lit_to_cmp,
                            base_ev,
                            body,
                        )));
                    }
                }
            }
        }

        // Decompose `goal` (`Sigma`, `tagged_sum`, `Pi`) allowing splits on children.
        if let Some(ev) = self.prove_goal_structural(&context, goal, true, splits_left, rem)? {
            return Ok(Some(ev));
        }

        // Case-split an unresolved `Two` expression with dependent `Refl` equality witness.
        if splits_left > 0
            && let Some(atom) = self.pick_two_split_atom(&context, goal, rem)
        {
            let shifted_base: Vec<(TermHandle, TermHandle)> = context
                .iter()
                .map(|&(target_term, entry_ev)| {
                    (
                        shift(&mut self.arena, target_term, 0, 1),
                        shift(&mut self.arena, entry_ev, 0, 1),
                    )
                })
                .collect();
            let satom = shift(&mut self.arena, atom, 0, 1);
            let sgoal = shift(&mut self.arena, goal, 0, 1);
            let v0 = self.var(0);
            let mut z_hyps = shifted_base.clone();
            z_hyps.push((self.id(self.two, satom, self.two_zero), v0));
            let Some(z_body) = self.prove_in_context(&z_hyps, sgoal, splits_left - 1, rem)? else {
                return Ok(None);
            };
            let mut o_hyps = shifted_base;
            o_hyps.push((self.id(self.two, satom, self.two_one), v0));
            let Some(o_body) = self.prove_in_context(&o_hyps, sgoal, splits_left - 1, rem)? else {
                return Ok(None);
            };
            let z_ty = self.id(self.two, atom, self.two_zero);
            let zb = self.lam(z_ty, z_body);
            let o_ty = self.id(self.two, atom, self.two_one);
            let ob = self.lam(o_ty, o_body);
            let m_eq = self.id(self.two, satom, v0);
            let m_goal = shift(&mut self.arena, goal, 0, 2);
            let m_pi = self.pi(m_eq, m_goal);
            let motive = self.lam(self.two, m_pi);
            let refl_proof = self.refl(self.two, atom);
            let elim = self.case_two(motive, zb, ob, atom);
            return Ok(Some(self.app(elim, refl_proof)));
        }

        Ok(None)
    }

    pub(in crate::bounded_denotation) fn source_rewrite_proof(
        &mut self,
        goal: TermHandle,
        ids: &[(TermHandle, TermHandle)],
        solve: impl FnOnce(&mut Self, TermHandle) -> Result<Option<TermHandle>, BoundedDenotationError>,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let mut eqs = Vec::new();
        let mut sources = crate::bounded_denotation::FlatU64Set::new();
        for &(stmt, ev) in ids {
            let Some((carrier, left_term, right_term)) = self.identity_parts(stmt) else {
                continue;
            };
            if !self.arena.structurally_equal(carrier, int) {
                continue;
            }
            let is_unk = |term| {
                matches!(self.arena.node(term), mathematical_kernel::KernelTerm::Constant { declaration: d, .. }
                if !self.tables.closed_math_values.contains(d)
                    && self.declarations.get(d as usize).is_some_and(|decl| decl.body.is_none()))
            };
            let (from, to, ev) = if is_unk(left_term) {
                (left_term, right_term, ev)
            } else if is_unk(right_term) {
                (
                    right_term,
                    left_term,
                    self.symmetry(carrier, left_term, right_term, ev),
                )
            } else {
                continue;
            };
            if from != to
                && sources
                    .insert(u64::from(from.arena_index()) | (u64::from(from.generation()) << 32))
            {
                eqs.push(Equation {
                    carrier,
                    from,
                    to,
                    evidence: ev,
                });
            }
        }
        let mut remaining = MAX_ELABORATION_NODES;
        let Some((normal, reps)) = self.expand_equations(goal, &eqs, &mut remaining)? else {
            return Ok(None);
        };
        let Some(mut ev) = solve(self, normal)? else {
            return Ok(None);
        };
        for rep in reps.into_iter().rev() {
            ev = self.replace_evidence(rep, ev, true);
        }
        Ok(Some(ev))
    }

    // Match only exact handles. A miss leaves the general contextual rewrite intact.
    fn endpoint_transport(
        &mut self,
        source: TermHandle,
        goal: TermHandle,
        proof: TermHandle,
        equations: &[Equation],
    ) -> Option<TermHandle> {
        let core = self.tables.integer_theory.core()?;
        let identity = self.identity_parts(source);
        let (carrier, left, right, new_left, new_right, strict) =
            if let Some((carrier, left, right)) = identity {
                let (ty, new_left, new_right) = self.identity_parts(goal)?;
                if carrier != ty {
                    return None;
                }
                (carrier, left, right, new_left, new_right, None)
            } else {
                let unpack = |relation| match relation {
                    IntegerRelation::LessThan { left, right } => Some((true, left, right)),
                    IntegerRelation::LessOrEqual { left, right } => Some((false, left, right)),
                    IntegerRelation::Equality { .. } => None,
                };
                let (strict, left, right) = unpack(self.integer_relation(source)?)?;
                let (target, new_left, new_right) = unpack(self.integer_relation(goal)?)?;
                if strict != target {
                    return None;
                }
                (
                    self.constant(core.int),
                    left,
                    right,
                    new_left,
                    new_right,
                    Some(strict),
                )
            };
        let mut change = |from, to| {
            let equation = equations.iter().find(|equation| {
                equation.carrier == carrier
                    && ((equation.from == from && equation.to == to)
                        || (equation.from == to && equation.to == from))
            })?;
            Some(if equation.from == from {
                equation.evidence
            } else {
                self.symmetry(carrier, to, from, equation.evidence)
            })
        };
        let first = if left != new_left {
            Some(change(left, new_left)?)
        } else {
            None
        };
        let second = if right != new_right {
            Some(change(right, new_right)?)
        } else {
            None
        };
        if let Some(strict) = strict {
            let order = self.tables.integer_theory.order()?;
            return Some(match (first, second) {
                (Some(first), Some(second)) => self.app_const(
                    if strict {
                        order.int_lt_subst_both
                    } else {
                        order.int_le_subst_both
                    },
                    &[left, right, new_left, new_right, first, second, proof],
                ),
                (Some(first), None) => self.app_const(
                    if strict {
                        order.int_lt_subst_left
                    } else {
                        order.int_le_subst_left
                    },
                    &[left, new_left, right, first, proof],
                ),
                (None, Some(second)) => self.app_const(
                    if strict {
                        order.int_lt_subst_right
                    } else {
                        order.int_le_subst_right
                    },
                    &[left, right, new_right, second, proof],
                ),
                (None, None) => proof,
            });
        }
        Some(match (first, second) {
            (Some(first), Some(second)) => self.app_const(
                core.id_subst_both_0,
                &[
                    carrier, left, right, new_left, new_right, first, second, proof,
                ],
            ),
            (Some(first), None) => self.app_const(
                core.id_subst_left_0,
                &[carrier, left, new_left, right, first, proof],
            ),
            (None, Some(second)) => self.app_const(
                core.id_subst_right_0,
                &[carrier, left, right, new_right, second, proof],
            ),
            (None, None) => proof,
        })
    }

    pub(in crate::bounded_denotation) fn compositional_transport(
        &mut self,
        prem: &Proposition,
        mut ev: TermHandle,
        eq_nodes: &[std::sync::Arc<ProofNode>],
        eq_evs: &[TermHandle],
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let truth_prem = matches!(prem, Proposition::Truth);
        let (pt, gt) = (self.denote(prem)?, self.denote(concl)?);
        if pt == gt {
            return Ok(Some(ev));
        }
        if (1..=2).contains(&eq_nodes.len())
            && eq_nodes.len() == eq_evs.len()
            && self.tables.integer_theory.core().is_some()
        {
            let mut direct = |index: usize| -> Result<Option<Equation>, BoundedDenotationError> {
                let ty = self.denote(&eq_nodes[index].conclusion)?;
                Ok(self.identity_parts(ty).map(|(carrier, from, to)| Equation {
                    carrier,
                    from,
                    to,
                    evidence: eq_evs[index],
                }))
            };
            let first = direct(0)?;
            let second = if eq_nodes.len() == 2 {
                direct(1)?
            } else {
                None
            };
            let result = match (first, second) {
                (Some(first), Some(second)) => {
                    self.endpoint_transport(pt, gt, ev, &[first, second])
                }
                (Some(first), None) if eq_nodes.len() == 1 => {
                    self.endpoint_transport(pt, gt, ev, &[first])
                }
                (None, _) | (Some(_), None) => None,
            };
            if let Some(term) = result {
                return Ok(Some(term));
            }
        }
        if self.arena.structurally_equal(pt, gt) {
            return Ok(Some(ev));
        }
        let mut eqs = std::mem::take(&mut self.transport_replacements.eqs);
        eqs.clear();
        eqs.reserve(eq_nodes.len());
        // Preserve the first equation for each exact source handle. The
        // inline set spills only for large transports.
        let mut sources = crate::bounded_denotation::FlatU64Set::new();
        let build_eqs = (|| -> Result<Option<()>, BoundedDenotationError> {
            for (node, &proof) in eq_nodes.iter().zip(eq_evs) {
                let projection = matches!(node.conclusion, Proposition::DeclarationIdentity(_));
                let (carrier, from, to, proof) =
                    match &node.conclusion {
                        Proposition::Equal(left, right) => {
                            if left == right {
                                continue;
                            }
                            let id = self.denote(&node.conclusion)?;
                            let Some((carrier, left_term, right_term)) = self.identity_parts(id)
                            else {
                                return Ok(None);
                            };
                            let swapped = if !left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(|ty| ty.is_computational())
                    {
                        Some(false)
                    } else if let (Some(ml), Some(mr)) = (
                        super::super::denotation::carriers::lift_simple_computational_scalar(left),
                        super::super::denotation::carriers::lift_simple_computational_scalar(right),
                    ) {
                        Some(ml > mr)
                    } else {
                        None
                    };
                            match swapped {
                                Some(false) => (carrier, left_term, right_term, proof),
                                Some(true) => (
                                    carrier,
                                    right_term,
                                    left_term,
                                    self.symmetry(carrier, left_term, right_term, proof),
                                ),
                                None => {
                                    let from = self.fixed_scalar_term(left)?;
                                    if self.arena.structurally_equal(left_term, from) {
                                        (carrier, from, right_term, proof)
                                    } else if self.arena.structurally_equal(right_term, from) {
                                        (
                                            carrier,
                                            from,
                                            left_term,
                                            self.symmetry(carrier, left_term, right_term, proof),
                                        )
                                    } else {
                                        return Ok(None);
                                    }
                                }
                            }
                        }
                        Proposition::DeclarationIdentity(clause)
                            if let Some((left, right)) = clause.float_projection_pair() =>
                        {
                            let subject = if matches!(left, ScalarTerm::IeeeFloatLiteral(_)) {
                                right
                            } else {
                                left
                            };
                            let from = self.projected_float(subject)?;
                            let id = self.denote(&node.conclusion)?;
                            let Some((carrier, left_term, right_term)) = self.identity_parts(id)
                            else {
                                return Ok(None);
                            };
                            if self.arena.structurally_equal(left_term, from) {
                                (carrier, from, right_term, proof)
                            } else if self.arena.structurally_equal(right_term, from) {
                                (
                                    carrier,
                                    from,
                                    left_term,
                                    self.symmetry(carrier, left_term, right_term, proof),
                                )
                            } else {
                                return Ok(None);
                            }
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
                        | Proposition::LessThan(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IeeeFloatComparison { .. }
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
                        | Proposition::Conjunction(_)
                        | Proposition::Disjunction(_)
                        | Proposition::Implication { .. }
                        | Proposition::ContentConservation(_)
                        | Proposition::FloatIntegerConversion(_)
                        | Proposition::IeeeFloatIntegerExact { .. }
                        | Proposition::IntegerIeeeFloatExact { .. }
                        | Proposition::DeclarationIdentity(_)
                        | Proposition::IsMere(_)
                        | Proposition::Squash(_)
                        | Proposition::Boxed(_)
                        | Proposition::Universal { .. }
                        | Proposition::PortWritten { .. }
                        | Proposition::ModelSpecificWritten { .. } => return Ok(None),
                    };
                if self.arena.structurally_equal(from, to)
                    || !sources.insert(
                        u64::from(from.arena_index()) | (u64::from(from.generation()) << 32),
                    )
                {
                    continue;
                }
                if !projection
                    && !matches!(
                        self.arena.get(from),
                        Term::Constant { .. } | Term::Apply { .. }
                    )
                {
                    return Ok(None);
                }
                eqs.push(Equation {
                    carrier,
                    from,
                    to,
                    evidence: proof,
                });
            }
            Ok(Some(()))
        })();
        match build_eqs {
            Ok(Some(())) => {}
            Ok(None) => {
                self.transport_replacements.eqs = eqs;
                return Ok(None);
            }
            Err(error) => {
                self.transport_replacements.eqs = eqs;
                return Err(error);
            }
        }
        let mut remaining = MAX_ELABORATION_NODES;
        let mut scratch_seen = std::mem::take(&mut self.transport_seen);
        let mut scratch_no_redex = std::mem::take(&mut self.transport_no_redex);
        let mut scratch_replacements = std::mem::take(&mut self.transport_replacements);
        scratch_seen.reset_for_arena(&self.arena);
        scratch_replacements.clear();
        let mut no_redex_version = self.transport_no_redex_version;
        let current_version = self.transport_no_redex_version();
        if no_redex_version != current_version {
            scratch_no_redex.clear();
            no_redex_version = current_version;
        }
        let simplify_res = self.simplify_closed_equations_with_scratch(
            &mut eqs,
            &mut remaining,
            &mut scratch_seen,
            &mut scratch_no_redex,
            &mut scratch_replacements,
            &mut no_redex_version,
        );
        if let Err(error) = simplify_res {
            scratch_replacements.eqs = eqs;
            self.transport_seen = scratch_seen;
            self.transport_no_redex = scratch_no_redex;
            self.transport_no_redex_version = no_redex_version;
            self.transport_replacements = scratch_replacements;
            return Err(error);
        }
        let normalized_step = (|| -> Result<Option<(TermHandle, TermHandle, Vec<Replacement>, Vec<Replacement>)>, BoundedDenotationError> {
            let (mut next_prem, mut fwd) = if truth_prem {
                (pt, Vec::new())
            } else {
                let Some((expanded, reps)) = self.expand_equations_with_scratch(
                    pt,
                    &eqs,
                    &mut remaining,
                    &mut scratch_seen,
                    &mut scratch_replacements,
                )?
                else {
                    return Ok(None);
                };
                (expanded, reps)
            };
            let Some((mut ng, mut bwd)) = self.expand_equations_with_scratch(
                gt,
                &eqs,
                &mut remaining,
                &mut scratch_seen,
                &mut scratch_replacements,
            )?
            else {
                return Ok(None);
            };
            let already_matched = if truth_prem {
                self.identity_parts(ng)
                    .is_some_and(|(_, left_eq, right_eq)| self.arena.structurally_equal(left_eq, right_eq))
            } else {
                self.arena.structurally_equal(next_prem, ng)
            };
            if !already_matched {
                if !truth_prem {
                    let Some((norm_p, norm_fwd)) = self.normalize_transport_term_with_scratch(
                        next_prem,
                        &mut remaining,
                        &mut scratch_seen,
                        &mut scratch_no_redex,
                        &mut no_redex_version,
                        &mut scratch_replacements,
                    )?
                    else {
                        return Ok(None);
                    };
                    next_prem = norm_p;
                    fwd.extend(norm_fwd);
                }
                let Some((norm_g, norm_bwd)) = self.normalize_transport_term_with_scratch(
                    ng,
                    &mut remaining,
                    &mut scratch_seen,
                    &mut scratch_no_redex,
                    &mut no_redex_version,
                    &mut scratch_replacements,
                )?
                else {
                    return Ok(None);
                };
                ng = norm_g;
                bwd.extend(norm_bwd);
            }
            Ok(Some((next_prem, ng, fwd, bwd)))
        })();
        scratch_replacements.eqs = eqs;
        self.transport_seen = scratch_seen;
        self.transport_no_redex = scratch_no_redex;
        self.transport_no_redex_version = no_redex_version;
        self.transport_replacements = scratch_replacements;
        let Some((next_prem, ng, fwd, bwd)) = normalized_step? else {
            return Ok(None);
        };
        if truth_prem
            && eq_nodes
                .iter()
                .any(|eq| matches!(eq.conclusion, Proposition::DeclarationIdentity(_)))
        {
            let Some(closed) = equality_rules::closed_projection_comparison(
                concl,
                eq_nodes.iter().map(|eq| &eq.conclusion),
            ) else {
                return Ok(None);
            };
            let checked = self.denote(&closed)?;
            let mut scratch_seen = std::mem::take(&mut self.transport_seen);
            let mut scratch_no_redex = std::mem::take(&mut self.transport_no_redex);
            let mut scratch_replacements = std::mem::take(&mut self.transport_replacements);
            scratch_seen.reset_for_arena(&self.arena);
            scratch_replacements.clear();
            let mut no_redex_version = self.transport_no_redex_version;
            let norm_checked_res = self.normalize_transport_term_with_scratch(
                checked,
                &mut remaining,
                &mut scratch_seen,
                &mut scratch_no_redex,
                &mut no_redex_version,
                &mut scratch_replacements,
            );
            self.transport_seen = scratch_seen;
            self.transport_no_redex = scratch_no_redex;
            self.transport_no_redex_version = no_redex_version;
            self.transport_replacements = scratch_replacements;
            let Some((norm_checked, checked_fwd)) = norm_checked_res? else {
                return Ok(None);
            };
            if !self.arena.structurally_equal(ng, norm_checked) {
                return Ok(None);
            }
            // This is the existing closed IEEE decision. The replacements below
            // carry it back to the actual operands by identity elimination.
            ev = self.decision(checked)?;
            for rep in checked_fwd {
                ev = self.replace_evidence(rep, ev, false);
            }
        } else if truth_prem
            && let Some((ty, val_term, _)) = self
                .identity_parts(ng)
                .filter(|(_, left_eq, right_eq)| self.arena.structurally_equal(*left_eq, *right_eq))
        {
            ev = self.refl(ty, val_term);
        } else {
            for rep in fwd {
                ev = self.replace_evidence(rep, ev, false);
            }
            if !self.arena.structurally_equal(next_prem, ng) {
                let Some(oriented) = self.oriented_evidence(next_prem, ng, ev)? else {
                    return Ok(None);
                };
                ev = oriented;
            }
        }
        for rep in bwd.into_iter().rev() {
            ev = self.replace_evidence(rep, ev, true);
        }
        Ok(Some(ev))
    }

    pub(super) fn collect_reachable_handles(&self, root: TermHandle, seen: &mut DenseIndexSet) {
        let mut inline_stack = [TermHandle::invalid(); 32];
        inline_stack[0] = root;
        let mut inline_len = 1usize;
        let mut overflow = Vec::new();
        while let Some(handle) = if let Some(top) = overflow.pop() {
            Some(top)
        } else if inline_len > 0 {
            inline_len -= 1;
            Some(inline_stack[inline_len])
        } else {
            None
        } {
            if !seen.insert(handle.arena_index()) {
                continue;
            }
            if self.is_closed_literal(handle) {
                continue;
            }
            if let Some((cs, len, _)) =
                Self::term_children(&self.arena.node(handle).owned(&self.arena))
            {
                for &child_term in &cs[..len] {
                    if overflow.is_empty() && inline_len < inline_stack.len() {
                        inline_stack[inline_len] = child_term;
                        inline_len += 1;
                    } else {
                        overflow.push(child_term);
                    }
                }
            }
        }
    }

    pub(super) fn is_closed_literal(&self, term: TermHandle) -> bool {
        self.has_closed_math_value(term)
            || self.arena.structurally_equal(term, self.two_zero)
            || self.arena.structurally_equal(term, self.two_one)
    }

    /// Collapse equations whose right-hand sides fold to closed literals once, so
    /// chained definitions (such as multi-step LCG/arithmetic chains) substitute
    /// directly in O(N) instead of re-expanding and re-folding at every use site.
    pub(super) fn simplify_closed_equations_with_scratch(
        &mut self,
        equations: &mut [Equation],
        remaining_budget: &mut u64,
        scratch_seen: &mut DenseIndexSet,
        scratch_no_redex: &mut DenseIndexSet,
        scratch_replacements: &mut ReplacementTable,
        no_redex_version: &mut u64,
    ) -> Result<(), BoundedDenotationError> {
        let equation_count = equations.len();
        if equation_count < 2 {
            return Ok(());
        }
        if equation_count <= 8 {
            let all_mask = u8::MAX >> (8 - equation_count);
            let mut closed_mask = 0u8;
            let mut closed_equations = [equations[0]; 8];
            let mut closed_len = 0usize;
            for (equation_index, equation) in equations.iter().enumerate() {
                if self.is_closed_literal(equation.to) {
                    closed_mask |= 1u8 << equation_index;
                    closed_equations[closed_len] = *equation;
                    closed_len += 1;
                }
            }
            let mut ready_mask = all_mask & !closed_mask;
            while ready_mask != 0 {
                let equation_index = ready_mask.trailing_zeros() as usize;
                ready_mask &= !(1u8 << equation_index);
                if (closed_mask & (1u8 << equation_index)) != 0 {
                    continue;
                }
                let rhs = equations[equation_index].to;
                if matches!(
                    self.arena.node(rhs),
                    mathematical_kernel::KernelTerm::Constant { .. }
                        | mathematical_kernel::KernelTerm::Variable(_)
                        | mathematical_kernel::KernelTerm::Sort(_)
                        | mathematical_kernel::KernelTerm::Two
                        | mathematical_kernel::KernelTerm::Empty
                ) && !closed_equations[..closed_len]
                    .iter()
                    .any(|eq| eq.from == rhs)
                {
                    continue;
                }
                let mut rewrite_budget = (*remaining_budget).min(MAX_ELABORATION_NODES / 4);
                let (expanded_term, mut replacements) = if closed_len == 0 {
                    (rhs, Vec::new())
                } else {
                    let Some(res) = self.expand_equations_with_scratch(
                        rhs,
                        &closed_equations[..closed_len],
                        &mut rewrite_budget,
                        scratch_seen,
                        scratch_replacements,
                    )?
                    else {
                        continue;
                    };
                    res
                };
                if matches!(
                    self.arena.node(expanded_term),
                    mathematical_kernel::KernelTerm::Constant { .. }
                        | mathematical_kernel::KernelTerm::Variable(_)
                        | mathematical_kernel::KernelTerm::Sort(_)
                        | mathematical_kernel::KernelTerm::Two
                        | mathematical_kernel::KernelTerm::Empty
                ) && !self.is_closed_literal(expanded_term)
                {
                    continue;
                }
                let Some((normalized_term, normalization_replacements)) = self
                    .normalize_transport_term_with_scratch(
                        expanded_term,
                        &mut rewrite_budget,
                        scratch_seen,
                        scratch_no_redex,
                        no_redex_version,
                        scratch_replacements,
                    )?
                else {
                    continue;
                };
                if !self.is_closed_literal(normalized_term) {
                    continue;
                }
                replacements.extend(normalization_replacements);
                let mut evidence = equations[equation_index].evidence;
                let shifted_carrier =
                    shift(&mut self.arena, equations[equation_index].carrier, 0, 1);
                let shifted_source_term =
                    shift(&mut self.arena, equations[equation_index].from, 0, 1);
                for replacement in replacements {
                    let identity_context =
                        self.id(shifted_carrier, shifted_source_term, replacement.context);
                    evidence = self.replace_evidence(
                        Replacement {
                            equation: replacement.equation,
                            context: identity_context,
                        },
                        evidence,
                        false,
                    );
                }
                equations[equation_index].to = normalized_term;
                equations[equation_index].evidence = evidence;
                closed_mask |= 1u8 << equation_index;
                closed_equations[closed_len] = equations[equation_index];
                closed_len += 1;
                ready_mask |= all_mask & !closed_mask;
            }
            return Ok(());
        }
        let mut is_closed = vec![false; equation_count];
        let mut closed_equations = Vec::with_capacity(equation_count);
        let mut ready_queue = std::collections::VecDeque::with_capacity(equation_count);
        let mut in_queue = vec![false; equation_count];
        for (equation_index, equation) in equations.iter().enumerate() {
            if self.is_closed_literal(equation.to) {
                is_closed[equation_index] = true;
                closed_equations.push(*equation);
            } else {
                ready_queue.push_back(equation_index);
                in_queue[equation_index] = true;
            }
        }
        if ready_queue.is_empty() {
            return Ok(());
        }

        // Build flat CSR mapping each equation `from` handle to the non-closed
        // equations whose `to` term directly mentions that handle, so closing
        // one equation only wakes up dependent equations.
        let mut from_keys: Vec<u32> = equations
            .iter()
            .map(|equation| equation.from.arena_index())
            .collect();
        from_keys.sort_unstable();
        from_keys.dedup();
        let key_count = from_keys.len();

        let mut dependency_edges: Vec<(usize, usize)> = Vec::new();
        let mut seen_handles = DenseIndexSet::for_arena(&self.arena);
        let mut traversal_stack: Vec<TermHandle> = Vec::new();
        for (equation_index, equation) in equations.iter().enumerate() {
            if is_closed[equation_index] {
                continue;
            }
            seen_handles.clear();
            traversal_stack.clear();
            traversal_stack.push(equation.to);
            while let Some(handle) = traversal_stack.pop() {
                let raw_index = handle.arena_index();
                if !seen_handles.insert(raw_index) {
                    continue;
                }
                if let Ok(key_node) = from_keys.binary_search(&raw_index) {
                    dependency_edges.push((key_node, equation_index));
                }
                if self.is_closed_literal(handle) {
                    continue;
                }
                if let Some((children, child_len, _)) =
                    Self::term_children(&self.arena.node(handle).owned(&self.arena))
                {
                    for &child in &children[..child_len] {
                        traversal_stack.push(child);
                    }
                }
            }
        }

        let mut waiting_offsets = vec![0usize; key_count + 1];
        for &(key_node, _) in &dependency_edges {
            waiting_offsets[key_node + 1] += 1;
        }
        for key_node in 0..key_count {
            waiting_offsets[key_node + 1] += waiting_offsets[key_node];
        }
        let mut waiting_equations = vec![0usize; waiting_offsets[key_count]];
        let mut write_cursor = waiting_offsets[..key_count].to_vec();
        for &(key_node, equation_index) in &dependency_edges {
            let slot = write_cursor[key_node];
            waiting_equations[slot] = equation_index;
            write_cursor[key_node] = slot + 1;
        }

        while let Some(equation_index) = ready_queue.pop_front() {
            in_queue[equation_index] = false;
            if is_closed[equation_index] {
                continue;
            }
            let mut rewrite_budget = (*remaining_budget).min(MAX_ELABORATION_NODES / 4);
            let Some((expanded_term, mut replacements)) = self.expand_equations_with_scratch(
                equations[equation_index].to,
                &closed_equations,
                &mut rewrite_budget,
                scratch_seen,
                scratch_replacements,
            )?
            else {
                continue;
            };
            let Some((normalized_term, normalization_replacements)) = self
                .normalize_transport_term_with_scratch(
                    expanded_term,
                    &mut rewrite_budget,
                    scratch_seen,
                    scratch_no_redex,
                    no_redex_version,
                    scratch_replacements,
                )?
            else {
                continue;
            };
            if !self.is_closed_literal(normalized_term) {
                continue;
            }
            replacements.extend(normalization_replacements);
            let mut evidence = equations[equation_index].evidence;
            let shifted_carrier = shift(&mut self.arena, equations[equation_index].carrier, 0, 1);
            let shifted_source_term = shift(&mut self.arena, equations[equation_index].from, 0, 1);
            for replacement in replacements {
                let identity_context =
                    self.id(shifted_carrier, shifted_source_term, replacement.context);
                evidence = self.replace_evidence(
                    Replacement {
                        equation: replacement.equation,
                        context: identity_context,
                    },
                    evidence,
                    false,
                );
            }
            equations[equation_index].to = normalized_term;
            equations[equation_index].evidence = evidence;
            is_closed[equation_index] = true;
            closed_equations.push(equations[equation_index]);

            let closed_key = equations[equation_index].from.arena_index();
            if let Ok(key_node) = from_keys.binary_search(&closed_key) {
                for &waiting_index in
                    &waiting_equations[waiting_offsets[key_node]..waiting_offsets[key_node + 1]]
                {
                    if !is_closed[waiting_index] && !in_queue[waiting_index] {
                        in_queue[waiting_index] = true;
                        ready_queue.push_back(waiting_index);
                    }
                }
            }
        }
        Ok(())
    }

    pub(in crate::bounded_denotation) fn expand_equations(
        &mut self,
        statement: TermHandle,
        eqs: &[Equation],
        rem: &mut u64,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        let mut reachable = DenseIndexSet::for_arena(&self.arena);
        let mut memo = ReplacementTable::default();
        self.expand_equations_with_scratch(statement, eqs, rem, &mut reachable, &mut memo)
    }

    fn mark_eq_froms_in_term(&self, root: TermHandle, eqs: &[Equation], mask: &mut u64) {
        let mut inline_stack = [TermHandle::invalid(); 32];
        inline_stack[0] = root;
        let mut inline_len = 1usize;
        let mut overflow = Vec::new();
        while let Some(handle) = if let Some(top) = overflow.pop() {
            Some(top)
        } else if inline_len > 0 {
            inline_len -= 1;
            Some(inline_stack[inline_len])
        } else {
            None
        } {
            for (index, eq) in eqs.iter().enumerate() {
                if eq.from == handle {
                    *mask |= 1u64 << index;
                }
            }
            if self.is_closed_literal(handle) {
                continue;
            }
            if let Some((cs, len, _)) =
                Self::term_children(&self.arena.node(handle).owned(&self.arena))
            {
                for &child_term in &cs[..len] {
                    if overflow.is_empty() && inline_len < inline_stack.len() {
                        inline_stack[inline_len] = child_term;
                        inline_len += 1;
                    } else {
                        overflow.push(child_term);
                    }
                }
            }
        }
    }

    pub(super) fn expand_equations_with_scratch(
        &mut self,
        mut statement: TermHandle,
        eqs: &[Equation],
        rem: &mut u64,
        reachable: &mut DenseIndexSet,
        memo: &mut ReplacementTable,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        if eqs.is_empty() {
            return Ok(Some((statement, Vec::new())));
        }
        let mut reps = Vec::new();
        reachable.clear();
        self.collect_reachable_handles(statement, reachable);
        if eqs.len() <= 64 {
            let mut pending_mask = 0u64;
            let mut compound_from_mask = 0u64;
            for (index, eq) in eqs.iter().enumerate() {
                let bit = 1u64 << index;
                if !matches!(
                    self.arena.node(eq.from),
                    mathematical_kernel::KernelTerm::Constant { .. }
                ) {
                    compound_from_mask |= bit;
                }
                if reachable.contains(eq.from.arena_index()) {
                    pending_mask |= bit;
                }
            }
            for _ in 0..=eqs.len() {
                if pending_mask == 0 {
                    return Ok(Some((statement, reps)));
                }
                let mut changed = false;
                for eq_index in (0..eqs.len()).rev() {
                    let bit = 1u64 << eq_index;
                    if (pending_mask & bit) == 0 {
                        continue;
                    }
                    pending_mask &= !bit;
                    let eq = eqs[eq_index];
                    memo.clear();
                    let Some((next, context)) =
                        self.replacement_context_memo(statement, eq, 0, rem, memo)?
                    else {
                        return Ok(None);
                    };
                    if next != statement {
                        reps.push(Replacement {
                            equation: eq,
                            context,
                        });
                        statement = next;
                        changed = true;
                        pending_mask |= compound_from_mask;
                        if !self.is_closed_literal(eq.to) {
                            self.mark_eq_froms_in_term(eq.to, eqs, &mut pending_mask);
                        }
                    }
                }
                if !changed || pending_mask == 0 {
                    return Ok(Some((statement, reps)));
                }
            }
            return Ok(None);
        }
        let mut missed_mask = 0u64;
        for _ in 0..=eqs.len() {
            let mut changed = false;
            for (eq_index, &eq) in eqs.iter().enumerate().rev() {
                if !reachable.contains(eq.from.arena_index()) {
                    continue;
                }
                if eq_index < 64 && (missed_mask & (1u64 << eq_index)) != 0 {
                    continue;
                }
                memo.clear();
                let Some((next, context)) =
                    self.replacement_context_memo(statement, eq, 0, rem, memo)?
                else {
                    return Ok(None);
                };
                if next != statement {
                    reps.push(Replacement {
                        equation: eq,
                        context,
                    });
                    statement = next;
                    self.collect_reachable_handles(eq.to, reachable);
                    missed_mask = 0;
                    changed = true;
                } else if eq_index < 64 {
                    missed_mask |= 1u64 << eq_index;
                }
            }
            if !changed {
                return Ok(Some((statement, reps)));
            }
        }
        Ok(None)
    }

    pub(in crate::bounded_denotation) fn replace_evidence(
        &mut self,
        rep: Replacement,
        ev: TermHandle,
        reverse: bool,
    ) -> TermHandle {
        let Equation {
            carrier,
            from,
            to,
            evidence: eq,
        } = rep.equation;
        let (from, to, eq) = if reverse {
            (to, from, self.symmetry(carrier, from, to, eq))
        } else {
            (from, to, eq)
        };
        if let Some(core) = self.tables.integer_theory.core() {
            let predicate = self.lam(carrier, rep.context);
            return self.app_const(core.id_transport_0, &[carrier, predicate, from, to, eq, ev]);
        }
        let body = shift(&mut self.arena, rep.context, 0, 1);
        self.id_eliminate(carrier, from, to, eq, ev, body)
    }

    /// Build the rewritten term and a predicate body under one endpoint binder.
    pub(super) fn replacement_context_memo(
        &mut self,
        original_term: TermHandle,
        equation: Equation,
        depth: u32,
        remaining_budget: &mut u64,
        memo: &mut ReplacementTable,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        if original_term == equation.from {
            let Some(next_budget) = remaining_budget.checked_sub(1) else {
                return Ok(None);
            };
            *remaining_budget = next_budget;
            return Ok(Some((equation.to, self.var(depth))));
        }
        // A closed binary numeral has no free variables and cannot strictly
        // contain a non-literal `equation.from`, so skip walking its bit spine.
        if self.is_closed_literal(original_term) && !self.is_closed_literal(equation.from) {
            let Some(next_budget) = remaining_budget.checked_sub(1) else {
                return Ok(None);
            };
            *remaining_budget = next_budget;
            return Ok(Some((original_term, original_term)));
        }
        let (kind, children, child_count, binds_variable) = match self
            .arena
            .node(original_term)
            .owned(&self.arena)
        {
            Term::Variable(variable_position) => {
                let Some(next_budget) = remaining_budget.checked_sub(1) else {
                    return Ok(None);
                };
                *remaining_budget = next_budget;
                let shifted_position = if variable_position >= depth {
                    // Variables at or above `depth` refer outside the binders we walked
                    // under, so make room for the predicate binder.
                    variable_position
                        .checked_add(1)
                        .ok_or(BoundedDenotationError::DepthLimitExceeded)?
                } else {
                    variable_position
                };
                let replacement = (
                    original_term,
                    if shifted_position == variable_position {
                        original_term
                    } else {
                        self.var(shifted_position)
                    },
                );
                return Ok(Some(replacement));
            }
            Term::Constant { .. } | Term::Sort(_) | Term::Two | Term::TwoZero | Term::TwoOne => {
                let Some(next_budget) = remaining_budget.checked_sub(1) else {
                    return Ok(None);
                };
                *remaining_budget = next_budget;
                return Ok(Some((original_term, original_term)));
            }
            Term::Dummy
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. } => {
                let key = (original_term.arena_index(), depth);
                if let Some(prior) = memo.get(key) {
                    return Ok(Some(prior));
                }
                let Some(next_budget) = remaining_budget.checked_sub(1) else {
                    return Ok(None);
                };
                *remaining_budget = next_budget;
                let Some(decomposed) = Self::term_children_with_kind(
                    &self.arena.node(original_term).owned(&self.arena),
                ) else {
                    return Ok(None);
                };
                decomposed
            }
        };
        let key = (original_term.arena_index(), depth);
        let (mut rewritten_children, mut context_children) = (children, children);
        for child_index in 0..child_count {
            let child_depth = if binds_variable && child_index == 1 {
                depth
                    .checked_add(1)
                    .ok_or(BoundedDenotationError::DepthLimitExceeded)?
            } else {
                depth
            };
            let Some((rewritten_child, context_child)) = self.replacement_context_memo(
                children[child_index],
                equation,
                child_depth,
                remaining_budget,
                memo,
            )?
            else {
                return Ok(None);
            };
            rewritten_children[child_index] = rewritten_child;
            context_children[child_index] = context_child;
        }
        let replacement = (
            self.rebuild_term_kind(kind, children, original_term, rewritten_children),
            self.rebuild_term_kind(kind, children, original_term, context_children),
        );
        memo.insert(key, replacement);
        Ok(Some(replacement))
    }

    pub(super) fn swap_tagged_sum(
        &mut self,
        z: TermHandle,
        o: TermHandle,
        ev: TermHandle,
    ) -> TermHandle {
        let swapped = self.tagged_sum(o, z);
        let (tag, payload) = (self.fst(ev), self.snd(ev));
        let h0 = self.var(0);
        let zb = self.pair(self.two_one, h0);
        let zb = self.lam(z, zb);
        let ob = self.pair(self.two_zero, h0);
        let ob = self.lam(o, ob);
        let fam_motive = self.lam(self.two, self.type_zero);
        let t0 = self.var(0);
        let fam = self.case_two(fam_motive, z, o, t0);
        let sswapped = shift(&mut self.arena, swapped, 0, 1);
        let body = self.pi(fam, sswapped);
        let cm = self.lam(self.two, body);
        let elim = self.case_two(cm, zb, ob, tag);
        self.app(elim, payload)
    }

    pub(super) fn try_bridge_from_two(
        &mut self,
        prem: TermHandle,
        ev: TermHandle,
        declaration: u32,
        a: TermHandle,
        b: TermHandle,
        expected: TermHandle,
        lemma: u32,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let head = self.constant(declaration);
        let app = self.arena.apply_binary(head, a, b);
        let target = self.id(self.two, app, expected);
        let Some(bool_ev) = self.boolean_goal_transport(prem, target, ev, true)? else {
            return Ok(None);
        };
        let lemma_c = self.constant(lemma);
        Ok(Some(self.arena.apply_arguments(lemma_c, &[a, b, bool_ev])))
    }

    pub(super) fn try_bridge_to_two(
        &mut self,
        goal: TermHandle,
        declaration: u32,
        a: TermHandle,
        b: TermHandle,
        expected: TermHandle,
        lemma: u32,
        src_ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let head = self.constant(declaration);
        let app = self.arena.apply_binary(head, a, b);
        let mid_type = self.id(self.two, app, expected);
        let lemma_c = self.constant(lemma);
        let mid_ev = self.arena.apply_arguments(lemma_c, &[a, b, src_ev]);
        if self.arena.structurally_equal(mid_type, goal) {
            return Ok(Some(mid_ev));
        }
        self.boolean_goal_transport(mid_type, goal, mid_ev, true)
    }

    pub(super) fn integer_comparison_from_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(ops) = self.tables.integer_theory.compare_ops() else {
            return Ok(None);
        };
        if let Some(rel) = self.integer_relation(goal) {
            return match rel {
                IntegerRelation::Equality { left, right } => {
                    if let Some(bridge_proof) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_eq_bool,
                        left,
                        right,
                        self.two_one,
                        ops.int_eq_bool_true_to_eq,
                    )? {
                        Ok(Some(bridge_proof))
                    } else if let Some(bridge_proof) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_eq_bool,
                        right,
                        left,
                        self.two_one,
                        ops.int_eq_bool_true_to_eq,
                    )? {
                        let int = self.integer_constant()?;
                        Ok(Some(self.symmetry(int, right, left, bridge_proof)))
                    } else {
                        Ok(None)
                    }
                }
                IntegerRelation::LessThan { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(bridge_proof) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_lt_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_lt_bool_true_to_lt,
                    )? {
                        Ok(Some(bridge_proof))
                    } else {
                        self.try_bridge_from_two(
                            prem,
                            ev,
                            ops.int_le_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_le_bool_false_to_lt,
                        )
                    }
                }
                IntegerRelation::LessOrEqual { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(bridge_proof) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_le_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_le_bool_true_to_le,
                    )? {
                        Ok(Some(bridge_proof))
                    } else {
                        self.try_bridge_from_two(
                            prem,
                            ev,
                            ops.int_lt_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_lt_bool_false_to_le,
                        )
                    }
                }
            };
        }
        if let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(goal) {
            if let (
                Some(IntegerRelation::LessThan {
                    left: zl,
                    right: zr,
                }),
                Some(IntegerRelation::LessThan {
                    left: ol,
                    right: or,
                }),
            ) = (
                self.integer_relation(zero_arm),
                self.integer_relation(one_arm),
            ) && self.arena.structurally_equal(zl, or)
                && self.arena.structurally_equal(zr, ol)
            {
                let (_, _, ops, cmp) = self.integer_compare_laws()?;
                if let Some(bridge_proof) = self.try_bridge_from_two(
                    prem,
                    ev,
                    ops.int_eq_bool,
                    zl,
                    zr,
                    self.two_zero,
                    cmp.int_eq_bool_false_to_ne,
                )? {
                    return Ok(Some(bridge_proof));
                }
                if let Some(bridge_proof) = self.try_bridge_from_two(
                    prem,
                    ev,
                    ops.int_eq_bool,
                    zr,
                    zl,
                    self.two_zero,
                    cmp.int_eq_bool_false_to_ne,
                )? {
                    return Ok(Some(self.swap_tagged_sum(one_arm, zero_arm, bridge_proof)));
                }
            }
            if let Some(bridge_proof) =
                self.boolean_comparison_biconditional(prem, goal, zero_arm, one_arm, ev)?
            {
                return Ok(Some(bridge_proof));
            }
        }
        Ok(None)
    }

    /// Prove `(b = cmp(x, y)) -> ((b = 0 /\ neg_rel) \/ (b = 1 /\ pos_rel))` by
    /// case-splitting `b : Two` and converting each branch with `IntegerCompareLaws`.
    pub(super) fn boolean_comparison_biconditional(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        z: TermHandle,
        o: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ty, pl, pr)) = self.identity_parts(prem) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(ty, self.two) {
            return Ok(None);
        }
        let is_cmp_app = |denotation: &Self, term: TermHandle| {
            matches!(
                denotation.arena.get(term),
                Term::Apply { function, .. }
                    if matches!(
                        denotation.arena.get(function),
                        Term::Apply { function: head, .. }
                            if matches!(
                                denotation.arena.get(head),
                                Term::Constant { declaration, .. } if denotation.is_integer_compare_bool(declaration)
                            )
                    )
            )
        };
        let (atom, cmp_app, ev) = if self.neutral_atom_is_two(pl) && is_cmp_app(self, pr) {
            (pl, pr, ev)
        } else if self.neutral_atom_is_two(pr) && is_cmp_app(self, pl) {
            (pr, pl, self.symmetry(self.two, pl, pr, ev))
        } else {
            return Ok(None);
        };
        let mut remaining = MAX_ELABORATION_NODES;
        let (Some(ag), Some(az), Some(ao)) = (
            self.rewrite_atom(goal, atom, 1, AtomRewrite::Binder, &mut remaining),
            self.rewrite_atom(
                z,
                atom,
                0,
                AtomRewrite::Literal(self.two_zero),
                &mut remaining,
            ),
            self.rewrite_atom(
                o,
                atom,
                0,
                AtomRewrite::Literal(self.two_one),
                &mut remaining,
            ),
        ) else {
            return Ok(None);
        };
        // Check that `z` at `atom = 0` is `(0 = 0 /\ rel_z)` (or `(rel_z /\ 0 = 0)`)
        // and `o` at `atom = 1` is `(1 = 1 /\ rel_o)` (or `(rel_o /\ 1 = 1)`).
        let build_branch = |denotation: &mut Self,
                            lit: TermHandle,
                            branch_ty: TermHandle,
                            tag: TermHandle|
         -> Result<Option<TermHandle>, BoundedDenotationError> {
            let Term::Sigma { domain, codomain } = denotation.arena.get(branch_ty) else {
                return Ok(None);
            };
            if denotation.occurs_free(codomain, 0) {
                return Ok(None);
            }
            let eq_ty = denotation.id(denotation.two, lit, cmp_app);
            let eq_var = denotation.var(0);
            let cmp_eq = denotation.symmetry(denotation.two, lit, cmp_app, eq_var);
            let comparison_eq_type = denotation.id(denotation.two, cmp_app, lit);
            let id_self = denotation.id(denotation.two, lit, lit);
            let pair_val = if denotation.arena.structurally_equal(domain, id_self) {
                let Some(rel_ev) =
                    denotation.integer_comparison_from_two(comparison_eq_type, codomain, cmp_eq)?
                else {
                    return Ok(None);
                };
                let refl_proof = denotation.refl(denotation.two, lit);
                denotation.pair(refl_proof, rel_ev)
            } else if denotation.arena.structurally_equal(codomain, id_self) {
                let Some(rel_ev) =
                    denotation.integer_comparison_from_two(comparison_eq_type, domain, cmp_eq)?
                else {
                    return Ok(None);
                };
                let refl_proof = denotation.refl(denotation.two, lit);
                denotation.pair(rel_ev, refl_proof)
            } else {
                return Ok(None);
            };
            let tagged = denotation.pair(tag, pair_val);
            Ok(Some(denotation.lam(eq_ty, tagged)))
        };
        let Some(zb) = build_branch(self, self.two_zero, az, self.two_zero)? else {
            return Ok(None);
        };
        let Some(ob) = build_branch(self, self.two_one, ao, self.two_one)? else {
            return Ok(None);
        };
        let bvar = self.var(0);
        let scmp = shift(&mut self.arena, cmp_app, 0, 1);
        let pty = self.id(self.two, bvar, scmp);
        let body = self.pi(pty, ag);
        let motive = self.lam(self.two, body);
        let elim = self.case_two(motive, zb, ob, atom);
        Ok(Some(self.app(elim, ev)))
    }

    pub(super) fn integer_comparison_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(ops) = self.tables.integer_theory.compare_ops() else {
            return Ok(None);
        };
        if let Some(rel) = self.integer_relation(prem) {
            return match rel {
                IntegerRelation::Equality { left, right } => {
                    if let Some(bridge_proof) = self.try_bridge_to_two(
                        goal,
                        ops.int_eq_bool,
                        left,
                        right,
                        self.two_one,
                        ops.int_eq_to_eq_bool_true,
                        ev,
                    )? {
                        Ok(Some(bridge_proof))
                    } else {
                        let int = self.integer_constant()?;
                        let rev = self.symmetry(int, left, right, ev);
                        self.try_bridge_to_two(
                            goal,
                            ops.int_eq_bool,
                            right,
                            left,
                            self.two_one,
                            ops.int_eq_to_eq_bool_true,
                            rev,
                        )
                    }
                }
                IntegerRelation::LessThan { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(bridge_proof) = self.try_bridge_to_two(
                        goal,
                        ops.int_lt_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_lt_to_lt_bool_true,
                        ev,
                    )? {
                        Ok(Some(bridge_proof))
                    } else {
                        self.try_bridge_to_two(
                            goal,
                            ops.int_le_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_lt_to_le_bool_false,
                            ev,
                        )
                    }
                }
                IntegerRelation::LessOrEqual { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(bridge_proof) = self.try_bridge_to_two(
                        goal,
                        ops.int_le_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_le_to_le_bool_true,
                        ev,
                    )? {
                        Ok(Some(bridge_proof))
                    } else {
                        self.try_bridge_to_two(
                            goal,
                            ops.int_lt_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_le_to_lt_bool_false,
                            ev,
                        )
                    }
                }
            };
        }
        if let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(prem)
            && let (
                Some(IntegerRelation::LessThan {
                    left: zl,
                    right: zr,
                }),
                Some(IntegerRelation::LessThan {
                    left: ol,
                    right: or,
                }),
            ) = (
                self.integer_relation(zero_arm),
                self.integer_relation(one_arm),
            )
            && self.arena.structurally_equal(zl, or)
            && self.arena.structurally_equal(zr, ol)
        {
            let (_, _, ops, cmp) = self.integer_compare_laws()?;
            if let Some(bridge_proof) = self.try_bridge_to_two(
                goal,
                ops.int_eq_bool,
                zl,
                zr,
                self.two_zero,
                cmp.int_ne_to_eq_bool_false,
                ev,
            )? {
                return Ok(Some(bridge_proof));
            }
            let swapped = self.swap_tagged_sum(zero_arm, one_arm, ev);
            return self.try_bridge_to_two(
                goal,
                ops.int_eq_bool,
                zr,
                zl,
                self.two_zero,
                cmp.int_ne_to_eq_bool_false,
                swapped,
            );
        }
        Ok(None)
    }
}

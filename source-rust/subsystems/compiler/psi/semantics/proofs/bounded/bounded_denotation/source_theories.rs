// Public source-level content and integer theories, signature adoption, and assumption-driven arithmetic proofs.

use super::*;

// ============================================================================
// SourceContentTheory & SourceIntegerTheory (public source-predicate theories)
// ============================================================================

/// One arena's append-only content vocabulary. Stored handles belong to that
/// arena/signature pair.
pub struct SourceContentTheory {
    pub(super) state: Denotation,
}

impl SourceContentTheory {
    pub fn new(arena: &mut TermArena, declarations: &mut Vec<Declaration>) -> Self {
        let mut state = Denotation::new_in(std::mem::take(arena), std::mem::take(declarations));
        std::mem::swap(arena, &mut state.arena);
        std::mem::swap(declarations, &mut state.declarations);
        Self { state }
    }

    pub fn carrier(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        kind: ContentAlgebraKind,
        parameter: TermHandle,
        level: Level,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.state.with_external(arena, declarations, |denotation| {
            denotation.content_carrier_at(kind, parameter, level)
        })
    }
}

/// Declaration positions of the integer carrier and its relations and operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceIntegerVocabulary {
    pub carrier: u32,
    pub less_than: u32,
    pub less_or_equal: u32,
    pub add: u32,
    pub subtract: u32,
    pub multiply: u32,
}

/// The integer carrier and the nine arithmetic declarations that follow its definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceIntegerPositions {
    pub vocabulary: SourceIntegerVocabulary,
    pub numeral_zero: u32,
    pub numeral_double: u32,
    pub numeral_odd: u32,
    pub numeral_negate: u32,
}

impl SourceIntegerPositions {
    pub(super) fn in_declaration_order(&self) -> [u32; 10] {
        let vocabulary = self.vocabulary;
        [
            vocabulary.carrier,
            vocabulary.less_than,
            vocabulary.less_or_equal,
            vocabulary.add,
            vocabulary.subtract,
            vocabulary.multiply,
            self.numeral_zero,
            self.numeral_double,
            self.numeral_odd,
            self.numeral_negate,
        ]
    }

    pub(super) fn check(
        &self,
        arena: &mut TermArena,
        declarations: &[Declaration],
    ) -> Result<(), BoundedDenotationError> {
        let refused = || {
            BoundedDenotationError::Unsupported(
                "source integer positions do not name the declarations SourceIntegerTheory::new appended",
            )
        };
        let order = self.in_declaration_order();
        let carrier = order[0];
        let count = integer_model_length(arena, declarations, carrier).ok_or_else(refused)?;
        if (count..)
            .zip(&order[1..])
            .any(|(offset, &position)| carrier.checked_add(offset) != Some(position))
        {
            return Err(refused());
        }
        let int = arena.insert(Term::Constant {
            declaration: carrier,
            levels: Vec::new(),
        });
        let tz = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let to_t = arena.insert(Term::Pi {
            domain: int,
            codomain: tz,
        });
        let rel = arena.insert(Term::Pi {
            domain: int,
            codomain: to_t,
        });
        let ctor = arena.insert(Term::Pi {
            domain: int,
            codomain: int,
        });
        let op_type = arena.insert(Term::Pi {
            domain: int,
            codomain: ctor,
        });
        let expected = [rel, rel, op_type, op_type, op_type, int, ctor, ctor, ctor];
        for (pos, value_type) in order.into_iter().skip(1).zip(expected) {
            let Some(declaration) = declarations.get(pos as usize) else {
                return Err(refused());
            };
            if declaration.kind != mathematical_kernel::DeclarationKind::Ordinary
                || declaration.body.is_some()
                || declaration.level_arity != 0
                || !arena.structurally_equal(declaration.ty, value_type)
            {
                return Err(refused());
            }
        }
        Ok(())
    }
}

/// Zero and minus one start the nonnegative and negative integers respectively.
/// Stepping away from zero then gives each integer a unique constructor form.
fn integer_shape() -> mathematical_kernel::PlainData {
    mathematical_kernel::PlainData::recursive(vec![0, 0, 1])
        .expect("two bases and one recursive step")
}

fn integer_declarations(
    arena: &mut TermArena,
    first: u32,
) -> Result<Vec<Declaration>, BoundedDenotationError> {
    first
        .checked_add(4)
        .ok_or(BoundedDenotationError::DepthLimitExceeded)?;
    Ok(integer_shape().declarations(arena, first))
}

fn integer_model_length(
    arena: &mut TermArena,
    declarations: &[Declaration],
    carrier: u32,
) -> Option<u32> {
    let actual = declarations.get(carrier as usize..)?;
    if !matches!(
        actual.first()?.kind,
        mathematical_kernel::DeclarationKind::Inductive {
            num_constructors: 3,
            ..
        }
    ) {
        return None;
    }
    let model = integer_declarations(arena, carrier).ok()?;
    let recorded = actual.get(..model.len())?;
    recorded
        .iter()
        .zip(&model)
        .all(|(row, expected)| {
            row.kind == expected.kind
                && row.level_arity == expected.level_arity
                && row.body.is_none()
                && arena.structurally_equal(row.ty, expected.ty)
        })
        .then_some(model.len() as u32)
}

/// One integer vocabulary in one caller's arena and declarations, and proof
/// searches against it.
pub struct SourceIntegerTheory {
    pub(super) state: Denotation,
    pub(super) positions: SourceIntegerPositions,
}

impl SourceIntegerTheory {
    pub fn new(
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Result<Self, BoundedDenotationError> {
        let mut state = Denotation::new_in(std::mem::take(arena), std::mem::take(declarations));
        let positions = state.declare_source_integer();
        std::mem::swap(arena, &mut state.arena);
        std::mem::swap(declarations, &mut state.declarations);
        Ok(Self {
            state,
            positions: positions?,
        })
    }

    /// Fold the concrete integer model into a natural number. Callers must
    /// establish nonnegativity before using this as an exact conversion.
    /// Both roots have depth zero. Only the zero root is reachable for an
    /// unsigned argument.
    pub fn natural_depth(
        arena: &mut TermArena,
        signature: &[Declaration],
        carrier: u32,
        value: TermHandle,
        natural: TermHandle,
        zero: TermHandle,
        successor: TermHandle,
    ) -> Option<TermHandle> {
        integer_model_length(arena, signature, carrier)?;
        let shape = integer_shape();
        let domain = arena.insert(Term::Constant {
            declaration: carrier,
            levels: Vec::new(),
        });
        let motive = arena.insert(Term::Lambda {
            domain,
            body: natural,
        });
        let previous = shape.hypothesis(arena, 2, 0, 0)?;
        let next = arena.apply_arguments(successor, &[previous]);
        let step = shape.branch(arena, carrier, motive, 2, next);
        Some(shape.induct(arena, carrier, motive, &[zero, zero, step], value))
    }

    /// Build a kernel term showing that two proofs of the same integer identity
    /// agree.
    pub fn set_proof(
        arena: &mut TermArena,
        signature: &[Declaration],
        carrier: u32,
    ) -> Option<TermHandle> {
        integer_model_length(arena, signature, carrier)?;
        integer_shape().is_set(arena, carrier)
    }

    pub fn resume(
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        positions: SourceIntegerPositions,
    ) -> Result<Self, BoundedDenotationError> {
        positions.check(arena, declarations)?;
        let mut state = Denotation::new_in(std::mem::take(arena), std::mem::take(declarations));
        let adopted = state.adopt_source_integer(positions);
        std::mem::swap(arena, &mut state.arena);
        std::mem::swap(declarations, &mut state.declarations);
        adopted?;
        Ok(Self { state, positions })
    }

    pub fn positions(&self) -> SourceIntegerPositions {
        self.positions
    }
    pub fn vocabulary(&self) -> SourceIntegerVocabulary {
        self.positions.vocabulary
    }

    #[cfg(test)]
    pub fn source_safety_roster(&self) -> Vec<u32> {
        let tables = &self.state.tables;
        let mut positions: Vec<u32> = tables
            .integer
            .into_iter()
            .chain(tables.integer_less_than)
            .chain(tables.integer_less_or_equal)
            .chain(tables.binary_ops.into_iter().flatten())
            .chain(tables.numeral_zero)
            .chain(tables.numeral_ctors.into_iter().flatten())
            .chain(tables.laws.values().copied())
            .chain(tables.numeral_equations.values().copied())
            .chain(tables.numeral_quotients.values().copied())
            .collect();
        if !positions.is_sorted() {
            positions.sort_unstable();
        }
        positions.dedup();
        positions
    }

    pub fn literal(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        value: BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.state.with_external(arena, declarations, |denotation| {
            denotation.math_literal(value)
        })
    }

    #[cfg(test)]
    pub fn closed_predicate(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        self.state.with_external(arena, declarations, |denotation| {
            denotation.closed_source_predicate(goal, 0)
        })
    }

    pub fn predicate_from_assumptions(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        goal: TermHandle,
        assumptions: &[TermHandle],
        level_arity: u32,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        self.state.with_external(arena, declarations, |denotation| {
            denotation.source_assumption_predicate(goal, assumptions, level_arity)
        })
    }
}

impl Denotation {
    // Temporarily swap the caller's arena and declarations into `self` so source
    // theories reuse all `Denotation` builders without copying either table.
    pub(super) fn with_external<T>(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        operation: impl FnOnce(&mut Self) -> Result<T, BoundedDenotationError>,
    ) -> Result<T, BoundedDenotationError> {
        std::mem::swap(arena, &mut self.arena);
        std::mem::swap(declarations, &mut self.declarations);
        let result = operation(self);
        std::mem::swap(arena, &mut self.arena);
        std::mem::swap(declarations, &mut self.declarations);
        result
    }

    pub(super) fn declare_source_integer(
        &mut self,
    ) -> Result<SourceIntegerPositions, BoundedDenotationError> {
        let carrier = self.position()?;
        self.declarations
            .extend(integer_declarations(&mut self.arena, carrier)?);
        self.tables.integer = Some(carrier);
        let vocabulary = SourceIntegerVocabulary {
            carrier,
            less_than: self.integer_less_than()?,
            less_or_equal: self.integer_less_or_equal()?,
            add: self.binary_op_position(BinaryOp::Add)?,
            subtract: self.binary_op_position(BinaryOp::Sub)?,
            multiply: self.binary_op_position(BinaryOp::Mul)?,
        };
        let numeral_positions = self.declare_numerals()?;
        self.math_literal(BigInt::zero())?;
        Ok(SourceIntegerPositions {
            vocabulary,
            numeral_zero: numeral_positions.zero,
            numeral_double: numeral_positions.double,
            numeral_odd: numeral_positions.odd,
            numeral_negate: numeral_positions.negate,
        })
    }

    pub(super) fn adopt_source_integer(
        &mut self,
        positions: SourceIntegerPositions,
    ) -> Result<(), BoundedDenotationError> {
        let vocabulary = positions.vocabulary;
        self.tables.integer = Some(vocabulary.carrier);
        self.tables.integer_less_than = Some(vocabulary.less_than);
        self.tables.integer_less_or_equal = Some(vocabulary.less_or_equal);
        self.tables.binary_ops = [
            Some(vocabulary.add),
            Some(vocabulary.subtract),
            Some(vocabulary.multiply),
        ];
        self.adopt_numerals(NumeralPositions {
            zero: positions.numeral_zero,
            double: positions.numeral_double,
            odd: positions.numeral_odd,
            negate: positions.numeral_negate,
        })
    }

    pub(super) fn source_head(
        &mut self,
        term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let values = &self.tables.closed_math_values;
        let bin = self.tables.binary_ops;
        let ctors = self.tables.numeral_ctors;
        let lt = self.tables.integer_less_than;
        let le = self.tables.integer_less_or_equal;
        let zero = self.tables.numeral_zero;
        let pow2 = self
            .tables
            .integer_theory
            .pow2_laws()
            .map(|pow2_laws| pow2_laws.int_pow2);
        let retained = |decl_pos: u32| {
            values.contains(decl_pos)
                || bin.contains(&Some(decl_pos))
                || ctors.contains(&Some(decl_pos))
                || lt == Some(decl_pos)
                || le == Some(decl_pos)
                || zero == Some(decl_pos)
                || pow2 == Some(decl_pos)
        };
        if !matches!(
            *self.arena.get_ref(term),
            Term::Constant { .. }
                | Term::Apply { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::CaseTwo { .. }
                | Term::IdElim { .. }
                | Term::EmptyElim { .. }
                | Term::SquashElim { .. }
                | Term::BoxElim { .. }
        ) {
            return Ok(term);
        }
        // Fast-path: avoid cloning `self.declarations` into a `Signature` when the
        // weak head is already a retained arithmetic symbol or an opaque assumption.
        let mut head = term;
        while let Term::Apply { function, .. } = self.arena.get(head) {
            head = function;
        }
        match self.arena.get(head) {
            Term::Variable(_) => return Ok(term),
            Term::Constant { declaration, .. } => {
                if let Some(decl) = self.declarations.get(declaration as usize)
                    && (retained(declaration)
                        || (decl.body.is_none()
                            && !matches!(
                                decl.kind,
                                mathematical_kernel::DeclarationKind::Recursor { .. }
                            )))
                {
                    return Ok(term);
                }
            }
            Term::Dummy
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
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. } => {}
        }
        let signature = Signature::from_declarations(self.declarations.clone());
        weak_head_normalize_retaining(
            &mut self.arena,
            &signature,
            term,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            &retained,
        )
        .map_err(BoundedDenotationError::Kernel)
    }

    pub(super) fn source_binary(
        &mut self,
        term: TermHandle,
    ) -> Result<Option<(u32, TermHandle, TermHandle)>, BoundedDenotationError> {
        let term = self.source_head(term)?;
        let Term::Apply {
            function,
            argument: right_arg,
        } = self.arena.get(term)
        else {
            return Ok(None);
        };
        let head_term = self.source_head(function)?;
        let Term::Apply {
            function,
            argument: left_arg,
        } = self.arena.get(head_term)
        else {
            return Ok(None);
        };
        let Term::Constant { declaration, .. } = self.arena.get(function) else {
            return Ok(None);
        };
        Ok(Some((declaration, left_arg, right_arg)))
    }

    pub(super) fn source_binary_op(
        &mut self,
        declaration: u32,
    ) -> Result<Option<BinaryOp>, BoundedDenotationError> {
        for binary_op in [BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul] {
            if declaration == self.binary_op_position(binary_op)? {
                return Ok(Some(binary_op));
            }
        }
        Ok(None)
    }

    pub(super) fn source_congruence(
        &mut self,
        function: TermHandle,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (int, start, target_var) = (
            self.integer_constant()?,
            self.app(function, from),
            self.var(1),
        );
        let end = self.app(function, target_var);
        let (body, base) = (self.id(int, start, end), self.refl(int, start));
        Ok(self.id_elim(int, from, to, proof, base, body))
    }

    pub(super) fn source_binary_congruence(
        &mut self,
        int: TermHandle,
        head: TermHandle,
        term: TermHandle,
        l: TermHandle,
        r: TermHandle,
        nl: TermHandle,
        lp: TermHandle,
        nr: TermHandle,
        rp: TermHandle,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let v0 = self.var(0);
        let fl_app = self.app(head, v0);
        let fl_body = self.app(fl_app, r);
        let fl = self.lam(int, fl_body);
        let first = self.source_congruence(fl, l, nl, lp)?;
        let mid_fn = self.app(head, nl);
        let middle = self.app(mid_fn, r);
        let fr_body = self.app(mid_fn, v0);
        let fr = self.lam(int, fr_body);
        let second = self.source_congruence(fr, r, nr, rp)?;
        let norm = self.app(mid_fn, nr);
        Ok((
            norm,
            self.transitivity(int, term, middle, norm, first, second),
        ))
    }

    pub(super) fn source_integer_value(
        &mut self,
        original_term: TermHandle,
        depth: usize,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        let (term, int) = (self.source_head(original_term)?, self.integer_constant()?);
        if let Some(known_value) = self.closed_math_value(term) {
            return Ok(Some((known_value, term, self.refl(int, term))));
        }
        let Some((operation_declaration, left_expression, right_expression)) =
            self.source_binary(term)?
        else {
            return Ok(None);
        };
        let Some(operation) = self.source_binary_op(operation_declaration)? else {
            return Ok(None);
        };
        let (
            Some((left_value, left_literal, left_proof)),
            Some((right_value, right_literal, right_proof)),
        ) = (
            self.source_integer_value(left_expression, depth + 1)?,
            self.source_integer_value(right_expression, depth + 1)?,
        )
        else {
            return Ok(None);
        };
        let result_value = operation.eval_big(&left_value, &right_value);
        let (Some(left_integer), Some(right_integer), Some(result_integer)) = (
            integer_value_of(&left_value),
            integer_value_of(&right_value),
            integer_value_of(&result_value),
        ) else {
            return Ok(None);
        };
        let result_literal = self.math_literal(result_value.clone())?;
        let Some(equation_proof) = self.numeral_binary_equation(
            operation,
            left_integer,
            right_integer,
            result_integer,
            left_literal,
            right_literal,
            result_literal,
        )?
        else {
            return Ok(None);
        };
        let head = self.constant(operation_declaration);
        let (normalized_expression, congruence_proof) = self.source_binary_congruence(
            int,
            head,
            term,
            left_expression,
            right_expression,
            left_literal,
            left_proof,
            right_literal,
            right_proof,
        )?;
        Ok(Some((
            result_value,
            result_literal,
            self.transitivity(
                int,
                term,
                normalized_expression,
                result_literal,
                congruence_proof,
                equation_proof,
            ),
        )))
    }

    pub(super) fn closed_source_predicate(
        &mut self,
        orig: TermHandle,
        depth: usize,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        let goal = self.source_head(orig)?;
        if let Some((ty, left_term, right_term)) = self.identity_parts(goal) {
            if self.arena.structurally_equal(left_term, right_term) {
                return Ok(Some(self.refl(ty, left_term)));
            }
            let (Some((lv, lc, lp)), Some((rv, rc, rp))) = (
                self.source_integer_value(left_term, depth + 1)?,
                self.source_integer_value(right_term, depth + 1)?,
            ) else {
                return Ok(None);
            };
            if lv != rv {
                return Ok(None);
            }
            let int = self.integer_constant()?;
            let rev = self.symmetry(int, right_term, rc, rp);
            return Ok(Some(
                self.transitivity(int, left_term, lc, right_term, lp, rev),
            ));
        }
        if let Some(rel) = self.integer_relation(goal) {
            let (strict, left_term, right_term) = match rel {
                IntegerRelation::LessThan { left, right } => (true, left, right),
                IntegerRelation::LessOrEqual { left, right } => (false, left, right),
                IntegerRelation::Equality { .. } => return Ok(None),
            };
            let (Some((_, lc, lp)), Some((_, rc, rp))) = (
                self.source_integer_value(left_term, depth + 1)?,
                self.source_integer_value(right_term, depth + 1)?,
            ) else {
                return Ok(None);
            };
            let norm = self.order_term(strict, lc, rc)?;
            let Some(ev) = self.closed_inhabitant(norm)? else {
                return Ok(None);
            };
            let int = self.integer_constant()?;
            let (lr, rr) = (
                self.symmetry(int, left_term, lc, lp),
                self.symmetry(int, right_term, rc, rp),
            );
            let first = self.ord_subst(strict, true, lc, left_term, rc, lr, ev)?;
            return self
                .ord_subst(strict, false, rc, right_term, left_term, rr, first)
                .map(Some);
        }
        match self.arena.get(goal) {
            Term::Sigma { domain, codomain } => {
                let Some(first_proof) = self.closed_source_predicate(domain, depth + 1)? else {
                    return Ok(None);
                };
                let rest = substitute(&mut self.arena, codomain, first_proof);
                let Some(second_proof) = self.closed_source_predicate(rest, depth + 1)? else {
                    return Ok(None);
                };
                Ok(Some(self.pair(first_proof, second_proof)))
            }
            Term::Box { ty } => {
                let Term::Pi { domain, codomain } = self.arena.get(ty) else {
                    return Ok(None);
                };
                if !matches!(self.arena.get(domain), Term::Empty)
                    || !matches!(self.arena.get(codomain), Term::Empty)
                {
                    return Ok(None);
                }
                let body = self.var(0);
                let value = self.lam(domain, body);
                Ok(Some(self.arena.insert(Term::BoxIntro { ty, value })))
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => Ok(None),
        }
    }

    pub(super) fn source_normal_proposition(
        &mut self,
        term: TermHandle,
        depth: usize,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        let head = self.source_head(term)?;
        let node = match self.arena.get(head) {
            Term::Constant { levels, .. } if levels.is_empty() => return Ok(head),
            Term::Apply { function, argument } => {
                let nf = self.source_normal_proposition(function, depth + 1)?;
                let na = self.source_normal_proposition(argument, depth + 1)?;
                if nf == function && na == argument {
                    return Ok(head);
                }
                Term::Apply {
                    function: nf,
                    argument: na,
                }
            }
            Term::Id { ty, left, right } => {
                let nt = self.source_normal_proposition(ty, depth + 1)?;
                let nl = self.source_normal_proposition(left, depth + 1)?;
                let nr = self.source_normal_proposition(right, depth + 1)?;
                if nt == ty && nl == left && nr == right {
                    return Ok(head);
                }
                Term::Id {
                    ty: nt,
                    left: nl,
                    right: nr,
                }
            }
            Term::Sigma { domain, codomain } => {
                let nd = self.source_normal_proposition(domain, depth + 1)?;
                let nc = self.source_normal_proposition(codomain, depth + 1)?;
                if nd == domain && nc == codomain {
                    return Ok(head);
                }
                Term::Sigma {
                    domain: nd,
                    codomain: nc,
                }
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => return Ok(head),
        };
        Ok(self.arena.insert(node))
    }

    pub(super) fn source_normal_integer(
        &mut self,
        orig: TermHandle,
        depth: usize,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        if let Some((_, int_term, eq)) = self.source_integer_value(orig, depth + 1)? {
            return Ok((int_term, eq));
        }
        let (term, int) = (self.source_head(orig)?, self.integer_constant()?);
        let Some((decl, left_term, right_term)) = self.source_binary(term)? else {
            return Ok((term, self.refl(int, term)));
        };
        let Some(binary_op) = self.source_binary_op(decl)? else {
            return Ok((term, self.refl(int, term)));
        };
        let ((lt, leq), (rt, req)) = (
            self.source_normal_integer(left_term, depth + 1)?,
            self.source_normal_integer(right_term, depth + 1)?,
        );
        let head = self.constant(decl);
        let (norm, eq) = self
            .source_binary_congruence(int, head, term, left_term, right_term, lt, leq, rt, req)?;
        if binary_op == BinaryOp::Mul
            && let Some((ad, add_left, add_right)) = self.source_binary(rt)?
            && ad == self.binary_op_position(BinaryOp::Add)?
        {
            let exp_eq = self.law(CoreLaw::MulDistributeAdd, &[lt, add_left, add_right])?;
            let (p1, p2) = (
                self.binary_terms(BinaryOp::Mul, lt, add_left)?,
                self.binary_terms(BinaryOp::Mul, lt, add_right)?,
            );
            let exp = self.binary_terms(BinaryOp::Add, p1, p2)?;
            let (rt2, req2) = self.source_normal_integer(exp, depth + 1)?;
            let comb = self.transitivity(int, term, norm, exp, eq, exp_eq);
            return Ok((rt2, self.transitivity(int, term, exp, rt2, comb, req2)));
        }
        Ok((norm, eq))
    }

    pub(super) fn source_flat_premises(
        &mut self,
        prop: TermHandle,
        ev: TermHandle,
        out: &mut Vec<(TermHandle, TermHandle)>,
        depth: usize,
    ) -> Result<(), BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        let prop = self.source_normal_proposition(prop, 0)?;
        if let Term::Sigma { domain, codomain } = self.arena.get(prop) {
            if self.occurs_free(codomain, 0) {
                return Err(BoundedDenotationError::Unsupported(
                    "dependent source predicate premises require value abstraction",
                ));
            }
            let (first_proof, second_proof) = (self.fst(ev), self.snd(ev));
            self.source_flat_premises(domain, first_proof, out, depth + 1)?;
            let cod = substitute(&mut self.arena, codomain, first_proof);
            self.source_flat_premises(cod, second_proof, out, depth + 1)?;
        } else {
            out.push((prop, ev));
        }
        Ok(())
    }

    pub(super) fn source_order_goal(
        &mut self,
        goal: TermHandle,
        prems: &[(TermHandle, TermHandle)],
        depth: usize,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if depth > 128 {
            return Err(BoundedDenotationError::DepthLimitExceeded);
        }
        if let Some(candidate_prop) = self.closed_source_predicate(goal, 0)? {
            return Ok(Some(candidate_prop));
        }
        if let Some(&(_, ev)) = prems
            .iter()
            .find(|&&(candidate_prop, _)| self.arena.structurally_equal(goal, candidate_prop))
        {
            return Ok(Some(ev));
        }
        let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(goal) else {
            return Ok(None);
        };
        if self.arena.structurally_equal(left, right) {
            return self.le_refl(left).map(Some);
        }
        let add = self.binary_op_position(BinaryOp::Add)?;
        let lsum = self
            .source_binary(left)?
            .filter(|(decl_pos, ..)| *decl_pos == add);
        let Some((_, right_first, decl_pos)) = self
            .source_binary(right)?
            .filter(|(decl_pos, ..)| *decl_pos == add)
        else {
            return Ok(None);
        };
        if let Some((_, left_first, left_second)) = lsum {
            let (g1, g2) = (
                self.order_term(false, left_first, right_first)?,
                self.order_term(false, left_second, decl_pos)?,
            );
            if let Some(p1) = self.source_order_goal(g1, prems, depth + 1)?
                && let Some(p2) = self.source_order_goal(g2, prems, depth + 1)?
            {
                return self
                    .law(
                        CoreLaw::AddMonotoneBoth,
                        &[left_first, right_first, left_second, decl_pos, p1, p2],
                    )
                    .map(Some);
            }
        }
        let (zero, sum) = (
            self.math_literal(BigInt::zero())?,
            self.binary_terms(BinaryOp::Add, right_first, decl_pos)?,
        );
        for kept_first in [true, false] {
            let (kept, widened) = if kept_first {
                (right_first, decl_pos)
            } else {
                (decl_pos, right_first)
            };
            let (kg, zg) = (
                self.order_term(false, left, kept)?,
                self.order_term(false, zero, widened)?,
            );
            let (Some(kp), Some(zp)) = (
                self.source_order_goal(kg, prems, depth + 1)?,
                self.source_order_goal(zg, prems, depth + 1)?,
            ) else {
                continue;
            };
            let (padded, both, law) = if kept_first {
                (
                    self.binary_terms(BinaryOp::Add, left, zero)?,
                    self.law(
                        CoreLaw::AddMonotoneBoth,
                        &[left, right_first, zero, decl_pos, kp, zp],
                    )?,
                    CoreLaw::AddZeroRight,
                )
            } else {
                (
                    self.binary_terms(BinaryOp::Add, zero, left)?,
                    self.law(
                        CoreLaw::AddMonotoneBoth,
                        &[zero, right_first, left, decl_pos, zp, kp],
                    )?,
                    CoreLaw::AddZeroLeft,
                )
            };
            let ieq = self.law(law, &[left])?;
            return self
                .ord_subst(false, true, padded, left, sum, ieq, both)
                .map(Some);
        }
        Ok(None)
    }

    pub(super) fn source_assumption_predicate(
        &mut self,
        goal: TermHandle,
        assumptions: &[TermHandle],
        level_arity: u32,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let context = Context::with_level_arity(level_arity)
            .with_signature(Signature::from_declarations(self.declarations.clone()));
        for prop in assumptions.iter().copied().chain(std::iter::once(goal)) {
            infer_sort(
                &mut self.arena,
                &context,
                prop,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            )
            .map_err(BoundedDenotationError::Kernel)?;
        }
        let goal = self.source_normal_proposition(goal, 0)?;
        let mut prems = Vec::new();
        for (pos, &a) in assumptions.iter().enumerate() {
            let ev = self.var((assumptions.len() - 1 - pos) as u32);
            self.source_flat_premises(a, ev, &mut prems, 0)?;
        }
        let ids: Vec<_> = prems
            .iter()
            .copied()
            .filter(|(premise_prop, _)| self.identity_parts(*premise_prop).is_some())
            .collect();
        let mut orders = Vec::new();
        for &(premise_prop, ev) in &prems {
            let (strict, left_term, right_term) = match self.integer_relation(premise_prop) {
                Some(IntegerRelation::LessOrEqual { left, right }) => (false, left, right),
                Some(IntegerRelation::LessThan { left, right }) => (true, left, right),
                _ => continue,
            };
            let ((lt, leq), (rt, req)) = (
                self.source_normal_integer(left_term, 0)?,
                self.source_normal_integer(right_term, 0)?,
            );
            let first_subst = self.ord_subst(strict, true, left_term, lt, right_term, leq, ev)?;
            let pr = self.ord_subst(strict, false, right_term, rt, lt, req, first_subst)?;
            orders.push((self.order_term(strict, lt, rt)?, pr));
        }
        let Some(mut proof) = self.source_rewrite_proof(goal, &ids, |this, rw| {
            if let Some((ty, left_term, right_term)) = this.identity_parts(rw) {
                let int = this.integer_constant()?;
                if ty == int {
                    let ((lt, leq), (rt, req)) = (
                        this.source_normal_integer(left_term, 0)?,
                        this.source_normal_integer(right_term, 0)?,
                    );
                    if this.arena.structurally_equal(lt, rt) {
                        let rev = this.symmetry(int, right_term, rt, req);
                        return Ok(Some(
                            this.transitivity(int, left_term, lt, right_term, leq, rev),
                        ));
                    }
                }
                return this.closed_source_predicate(rw, 0);
            }
            let Some(IntegerRelation::LessOrEqual {
                left: left_term,
                right: right_term,
            }) = this.integer_relation(rw)
            else {
                return this.closed_source_predicate(rw, 0);
            };
            let ((lt, leq), (rt, req)) = (
                this.source_normal_integer(left_term, 0)?,
                this.source_normal_integer(right_term, 0)?,
            );
            let norm = this.order_term(false, lt, rt)?;
            let Some(ev) = this.source_order_goal(norm, &orders, 0)? else {
                return Ok(None);
            };
            let int = this.integer_constant()?;
            let (rl, rr) = (
                this.symmetry(int, left_term, lt, leq),
                this.symmetry(int, right_term, rt, req),
            );
            let first_subst = this.ord_subst(false, true, lt, left_term, rt, rl, ev)?;
            this.ord_subst(false, false, rt, right_term, left_term, rr, first_subst)
                .map(Some)
        })?
        else {
            return Ok(None);
        };
        for &dom in assumptions.iter().rev() {
            proof = self.lam(dom, proof);
        }
        Ok(Some(proof))
    }
}

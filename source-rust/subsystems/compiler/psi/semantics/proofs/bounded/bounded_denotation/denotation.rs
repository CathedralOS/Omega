use super::*;
use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat};

// ============================================================================
// Core Denotation state, arena combinators, and table-driven CoreLaw builder
// ============================================================================

pub(super) trait PositionRoster<K> {
    fn roster_position(&self, key: &K) -> Option<u32>;
    fn record_position(&mut self, key: K, position: u32);
}
impl<K: Ord> PositionRoster<K> for BTreeMap<K, u32> {
    fn roster_position(&self, k: &K) -> Option<u32> {
        self.get(k).copied()
    }
    fn record_position(&mut self, k: K, p: u32) {
        self.insert(k, p);
    }
}
impl<K: Eq + std::hash::Hash, S: std::hash::BuildHasher> PositionRoster<K> for HashMap<K, u32, S> {
    fn roster_position(&self, k: &K) -> Option<u32> {
        self.get(k).copied()
    }
    fn record_position(&mut self, k: K, p: u32) {
        self.insert(k, p);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum IndexedReadStep {
    Static(semantic_vocabulary::CanonicalStructuralPathSegment),
    Referent,
    Extent,
    Alignment,
    Index,
}

#[derive(PartialEq, Eq, Hash)]
pub(super) struct DeclarationIdentityKey {
    values: Vec<(
        semantic_vocabulary::ClauseCarrier,
        Option<semantic_vocabulary::ClauseOperand>,
    )>,
    left: u32,
    right: u32,
    carriers: Vec<TermHandle>,
}

#[derive(Default)]
pub(super) struct DenotationTables {
    meaning_carriers: HandleKeyMap<IeeeFloatFormat, u32>,
    projections: HandleKeyMap<IeeeFloatFormat, u32>,
    projected_terms: HandleKeyMap<ScalarTerm, TermHandle>,
    comparisons: HandleKeyMap<(IeeeFloatFormat, IeeeFloatComparisonKind), u32>,
    integer_float_exact: HandleKeyMap<IeeeFloatFormat, u32>,
    float_integer_exact_core: HandleKeyMap<(IeeeFloatFormat, IntegerType), u32>,
    float_integer_exact: HandleKeyMap<(IeeeFloatFormat, IntegerType), u32>,
    pub(super) atoms: HandleKeyMap<Proposition, u32>,
    pub(super) declaration_identity_predicates: HandleKeyMap<DeclarationIdentityKey, u32>,
    pub(super) carriers: HandleKeyMap<ScalarType, u32>,
    pub(super) terms: HandleKeyMap<ScalarTerm, u32>,
    pub(super) content_carriers: HandleKeyMap<ContentAlgebra, TermHandle>,
    pub(super) content_families: [Option<u32>; 2],
    pub(super) content_parameters: HandleKeyMap<String, u32>,
    pub(super) content_terms: HandleKeyMap<(ContentAlgebra, ContentTerm), u32>,
    pub(super) integer: Option<u32>,
    pub(super) integer_theory: mathematical_kernel::arithmetic::IntegerTheory,
    pub(super) integer_less_than: Option<u32>,
    pub(super) integer_less_or_equal: Option<u32>,
    pub(super) binary_ops: [Option<u32>; 3],
    pub(super) numeral_zero: Option<u32>,
    pub(super) numeral_ctors: [Option<u32>; 3],
    pub(super) numeral_prefixes: HandleKeyMap<(NumeralCtor, u32), u32>,
    pub(super) laws: HandleKeyMap<CoreLaw, u32>,
    pub(super) numeral_equations: HandleKeyMap<(BinaryOp, BigInt, BigInt, BigInt), u32>,
    pub(super) numeral_quotients:
        HandleKeyMap<(IntegerType, IntegerValue, IntegerValue, IntegerValue), u32>,
    pub(super) math_terms: HandleKeyMap<MathTermKey, u32>,
    pub(super) closed_math_values: Vec<Option<BigInt>>,
    pub(super) scalar_integer_terms: HandleKeyMap<ScalarTerm, u32>,
    pub(super) indexed_reads: HandleKeyMap<
        (
            semantic_vocabulary::PlaceId,
            ScalarType,
            Vec<IndexedReadStep>,
        ),
        u32,
    >,
    pub(super) integer_operations: HandleKeyMap<IntegerOperation, u32>,
    pub(super) integer_operation_by_decl: HandleKeyMap<u32, IntegerOperation>,

    pub(super) carrier_bounds: HandleKeyMap<(ScalarTerm, bool), u32>,
    pub(super) constants: Vec<Option<TermHandle>>,
}

pub(super) struct Denotation {
    pub(super) arena: TermArena,
    pub(super) type_zero: TermHandle,
    pub(super) two: TermHandle,
    pub(super) two_zero: TermHandle,
    pub(super) two_one: TermHandle,
    pub(super) boolean_equality: TermHandle,
    pub(super) declarations: Vec<Declaration>,
    pub(super) decisions: HandleKeyMap<TermHandle, u32>,
    pub(super) tables: DenotationTables,
    pub(super) denotations: logical::LogicalTable,
    pub(super) data: data_subjects::DataSubjectTables,
}

impl Denotation {
    pub(super) fn new() -> Self {
        Self::new_in(TermArena::new(), Vec::new())
    }

    pub(super) fn from_checked_integer_prefix(
        prefix: &mathematical_kernel::arithmetic::CheckedIntegerPrefix,
    ) -> Self {
        let (arena, declarations, theory) = prefix.instantiate();
        let mut denotation = Self::new_in(arena, declarations);
        denotation.tables.integer_theory = theory;
        if let Some(core) = theory.core() {
            denotation.tables.integer = Some(core.int);
            denotation.tables.integer_less_than = Some(core.int_lt);
            denotation.tables.integer_less_or_equal = Some(core.int_le);
            denotation.tables.binary_ops =
                [Some(core.int_add), Some(core.int_sub), Some(core.int_mul)];
            denotation.tables.numeral_zero = Some(core.int_zero);
            denotation.tables.numeral_ctors = [
                Some(core.int_double),
                Some(core.int_odd),
                Some(core.int_neg),
            ];
        }
        denotation
    }

    pub(super) fn new_in(mut arena: TermArena, declarations: Vec<Declaration>) -> Self {
        let type_zero = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let two = arena.insert(Term::Two);
        let two_zero = arena.insert(Term::TwoZero);
        let two_one = arena.insert(Term::TwoOne);
        Self {
            arena,
            type_zero,
            two,
            two_zero,
            two_one,
            boolean_equality: TermHandle::invalid(),
            declarations,
            decisions: HandleKeyMap::default(),
            tables: DenotationTables::default(),
            denotations: logical::LogicalTable::default(),
            data: data_subjects::DataSubjectTables::default(),
        }
    }

    pub(super) fn var(&mut self, index: u32) -> TermHandle {
        self.arena.insert(Term::Variable(index))
    }
    pub(super) fn pi(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.arena.insert(Term::Pi { domain, codomain })
    }
    pub(super) fn lam(&mut self, domain: TermHandle, body: TermHandle) -> TermHandle {
        self.arena.insert(Term::Lambda { domain, body })
    }
    pub(super) fn sigma(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.arena.insert(Term::Sigma { domain, codomain })
    }
    pub(super) fn pair(&mut self, first: TermHandle, second: TermHandle) -> TermHandle {
        self.arena.insert(Term::Pair { first, second })
    }
    /// `(λ (x : ty). x) term`: the kernel checks `term` against `ty` and infers `ty`.
    pub(super) fn ascribe(&mut self, ty: TermHandle, term: TermHandle) -> TermHandle {
        let bound = self.var(0);
        let identity = self.lam(ty, bound);
        self.app(identity, term)
    }
    pub(super) fn fst(&mut self, pair: TermHandle) -> TermHandle {
        self.arena.insert(Term::Fst { pair })
    }
    pub(super) fn snd(&mut self, pair: TermHandle) -> TermHandle {
        self.arena.insert(Term::Snd { pair })
    }
    pub(super) fn app(&mut self, function: TermHandle, argument: TermHandle) -> TermHandle {
        self.arena.insert(Term::Apply { function, argument })
    }
    pub(super) fn id(&mut self, ty: TermHandle, left: TermHandle, right: TermHandle) -> TermHandle {
        self.arena.insert(Term::Id { ty, left, right })
    }
    pub(super) fn refl(&mut self, ty: TermHandle, value: TermHandle) -> TermHandle {
        self.arena.insert(Term::Refl { ty, value })
    }
    pub(super) fn empty_elim(&mut self, ty: TermHandle, scrutinee: TermHandle) -> TermHandle {
        self.arena.insert(Term::EmptyElim { ty, scrutinee })
    }
    pub(super) fn case_two(
        &mut self,
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        self.arena.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        })
    }

    pub(super) fn position(&self) -> Result<u32, BoundedDenotationError> {
        u32::try_from(self.declarations.len())
            .map_err(|_| BoundedDenotationError::DepthLimitExceeded)
    }

    pub(super) fn constant(&mut self, decl: u32) -> TermHandle {
        let idx = decl as usize;
        if let Some(&Some(h)) = self.tables.constants.get(idx) {
            return h;
        }
        let h = self.arena.insert(Term::Constant {
            declaration: decl,
            levels: Vec::new(),
        });
        if self.tables.constants.len() <= idx {
            self.tables.constants.resize(idx + 1, None);
        }
        self.tables.constants[idx] = Some(h);
        h
    }

    pub(super) fn record_closed_math_value(&mut self, pos: u32, value: BigInt) {
        let idx = pos as usize;
        if self.tables.closed_math_values.len() <= idx {
            self.tables.closed_math_values.resize(idx + 1, None);
        }
        self.tables.closed_math_values[idx] = Some(value);
    }

    pub(super) fn closed_math_value(&self, term: TermHandle) -> Option<BigInt> {
        let Term::Constant { declaration, .. } = self.arena.get(term) else {
            return None;
        };
        self.tables
            .closed_math_values
            .get(declaration as usize)
            .and_then(Clone::clone)
    }

    pub(super) fn interned_slot(
        &mut self,
        slot: impl Fn(&mut Self) -> &mut Option<u32>,
        ty_fn: impl FnOnce(&mut Self) -> Result<TermHandle, BoundedDenotationError>,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(p) = *slot(self) {
            return Ok(p);
        }
        let ty = ty_fn(self)?;
        if let Some(p) = *slot(self) {
            return Ok(p);
        }
        let p = self.position()?;
        self.declarations.push(Declaration::assumption(0, ty));
        *slot(self) = Some(p);
        Ok(p)
    }

    pub(super) fn interned_keyed<K, M: PositionRoster<K>>(
        &mut self,
        roster: impl Fn(&mut Self) -> &mut M,
        key: K,
        ty_fn: impl FnOnce(&mut Self) -> Result<TermHandle, BoundedDenotationError>,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(p) = roster(self).roster_position(&key) {
            return Ok(p);
        }
        let ty = ty_fn(self)?;
        let p = self.position()?;
        self.declarations.push(Declaration::assumption(0, ty));
        roster(self).record_position(key, p);
        Ok(p)
    }

    pub(super) fn integer(&mut self) -> Result<u32, BoundedDenotationError> {
        if let Some(p) = self.tables.integer {
            return Ok(p);
        }
        let core = self
            .tables
            .integer_theory
            .ensure_core(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)?;
        self.tables.integer = Some(core.int);
        self.tables.integer_less_than = Some(core.int_lt);
        self.tables.integer_less_or_equal = Some(core.int_le);
        self.tables.binary_ops = [Some(core.int_add), Some(core.int_sub), Some(core.int_mul)];
        self.tables.numeral_zero = Some(core.int_zero);
        self.tables.numeral_ctors = [
            Some(core.int_double),
            Some(core.int_odd),
            Some(core.int_neg),
        ];
        Ok(core.int)
    }
    pub(super) fn ensure_integer_order_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_order_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_integer_mul_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_mul_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_integer_pow2_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerPow2Laws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_pow2_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_clamp_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerClampLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_clamp_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::IeeeOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_order_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryOrderLaws,
            mathematical_kernel::arithmetic::IeeeOrderLaws,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_order_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_basic_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_basic_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_narrow_widen_law(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeNarrowWidenLaw,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_narrow_widen_law(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_arith_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeArithOps,
        ),
        BoundedDenotationError,
    > {
        self.tables
            .integer_theory
            .ensure_ieee_arith_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_ieee_div_sqrt_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::BinaryDivSqrtOps,
            mathematical_kernel::arithmetic::IeeeOps,
            mathematical_kernel::arithmetic::IeeeBasicOps,
            mathematical_kernel::arithmetic::IeeeArithOps,
            mathematical_kernel::arithmetic::IeeeDivSqrtOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_ieee_div_sqrt_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn ensure_binary_int_bridge(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::BinaryOps,
            mathematical_kernel::arithmetic::BinaryArithOps,
            mathematical_kernel::arithmetic::BinaryIntBridge,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_binary_int_bridge(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_compare_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerCompareOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_compare_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_compare_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerCompareOps,
            mathematical_kernel::arithmetic::IntegerCompareLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_compare_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn is_integer_compare_bool(&self, decl: u32) -> bool {
        self.tables.integer_theory.compare_ops().is_some_and(|c| {
            decl == c.int_le_bool || decl == c.int_lt_bool || decl == c.int_eq_bool
        })
    }
    pub(super) fn integer_div_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerDivOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_div_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_div_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerDivOps,
            mathematical_kernel::arithmetic::IntegerDivLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_div_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn int_quot_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_div_ops()?;
        let h = self.constant(ops.int_quot);
        Ok(self.arena.apply_binary(h, l, r))
    }
    pub(super) fn int_rem_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_div_ops()?;
        let h = self.constant(ops.int_rem);
        Ok(self.arena.apply_binary(h, l, r))
    }
    pub(super) fn integer_bitwise_ops(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerBitwiseOps,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_bitwise_ops(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_bitwise_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerPow2Laws,
            mathematical_kernel::arithmetic::IntegerBitwiseOps,
            mathematical_kernel::arithmetic::IntegerBitwiseLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_bitwise_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn int_and_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_bitwise_ops()?;
        let h = self.constant(ops.int_and);
        Ok(self.arena.apply_binary(h, l, r))
    }
    pub(super) fn int_or_terms(
        &mut self,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, ops) = self.integer_bitwise_ops()?;
        let h = self.constant(ops.int_or);
        Ok(self.arena.apply_binary(h, l, r))
    }
    pub(super) fn clamp_nonneg_term(
        &mut self,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let op = self.constant(clamp.int_clamp_nonneg);
        Ok(self.app(op, value))
    }
    pub(super) fn clamp_range_term(
        &mut self,
        lo: TermHandle,
        hi: TermHandle,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let op = self.constant(clamp.int_clamp_range);
        Ok(self.arena.apply_arguments(op, &[lo, hi, value]))
    }
    pub(super) fn wrap_range_term(
        &mut self,
        lo: TermHandle,
        modulus: TermHandle,
        value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, div_ops) = self.integer_div_ops()?;
        let op = self.constant(div_ops.int_wrap_range);
        Ok(self.arena.apply_arguments(op, &[lo, modulus, value]))
    }
    pub(super) fn integer_wrap_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerWrapLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_wrap_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn floor_div_term(
        &mut self,
        value: TermHandle,
        divisor: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, div_ops) = self.integer_div_ops()?;
        let op = self.constant(div_ops.int_floor_div);
        Ok(self.arena.apply_binary(op, value, divisor))
    }
    pub(super) fn integer_floor_div_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerMulLaws,
            mathematical_kernel::arithmetic::IntegerFloorDivLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_floor_div_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn integer_binary_add_laws(
        &mut self,
    ) -> Result<
        (
            mathematical_kernel::arithmetic::IntegerCore,
            mathematical_kernel::arithmetic::IntegerOrderLaws,
            mathematical_kernel::arithmetic::IntegerBinaryAddLaws,
        ),
        BoundedDenotationError,
    > {
        self.integer()?;
        self.tables
            .integer_theory
            .ensure_binary_add_laws(&mut self.arena, &mut self.declarations)
            .ok_or(BoundedDenotationError::DepthLimitExceeded)
    }
    pub(super) fn pow2_term(
        &mut self,
        exponent: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, _, pow2) = self.ensure_integer_pow2_laws()?;
        let head = self.constant(pow2.int_pow2);
        Ok(self.app(head, exponent))
    }
    pub(super) fn integer_constant(&mut self) -> Result<TermHandle, BoundedDenotationError> {
        let p = self.integer()?;
        Ok(self.constant(p))
    }
    pub(super) fn integer_order_type(&mut self) -> Result<TermHandle, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let t = self.pi(int, self.type_zero);
        Ok(self.pi(int, t))
    }
    pub(super) fn integer_less_than(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |s| &mut s.tables.integer_less_than,
            Self::integer_order_type,
        )
    }
    pub(super) fn integer_less_or_equal(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |s| &mut s.tables.integer_less_or_equal,
            Self::integer_order_type,
        )
    }
    pub(super) fn binary_op_position(
        &mut self,
        op: BinaryOp,
    ) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |s| &mut s.tables.binary_ops[op.slot()],
            |s| {
                let int = s.integer_constant()?;
                let inner = s.pi(int, int);
                Ok(s.pi(int, inner))
            },
        )
    }
    pub(super) fn binary_terms(
        &mut self,
        op: BinaryOp,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let head = self.binary_op_position(op)?;
        let h = self.constant(head);
        Ok(self.arena.apply_binary(h, l, r))
    }
    pub(super) fn order_term(
        &mut self,
        strict: bool,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let p = if strict {
            self.integer_less_than()?
        } else {
            self.integer_less_or_equal()?
        };
        let h = self.constant(p);
        Ok(self.arena.apply_binary(h, l, r))
    }

    // --- Table-driven CoreLaw instantiation ---

    pub(super) fn checked_core_law(
        &mut self,
        law: CoreLaw,
    ) -> Result<Option<u32>, BoundedDenotationError> {
        use CoreLaw as L;
        if self.tables.integer_theory.core().is_none() {
            return Ok(None);
        }
        let pos = match law {
            L::EqToLe => self.ensure_integer_order_laws()?.1.int_eq_to_le,
            L::LtToLe => self.ensure_integer_order_laws()?.1.int_lt_to_le,
            L::LeTrans => self.ensure_integer_order_laws()?.1.int_le_trans,
            L::LtTrans => self.ensure_integer_order_laws()?.1.int_lt_trans,
            L::LtLeTrans => self.ensure_integer_order_laws()?.1.int_lt_le_trans,
            L::LeLtTrans => self.ensure_integer_order_laws()?.1.int_le_lt_trans,
            L::LtSubstLeft => self.ensure_integer_order_laws()?.1.int_lt_subst_left,
            L::LtSubstRight => self.ensure_integer_order_laws()?.1.int_lt_subst_right,
            L::LeSubstLeft => self.ensure_integer_order_laws()?.1.int_le_subst_left,
            L::LeSubstRight => self.ensure_integer_order_laws()?.1.int_le_subst_right,
            L::LtIrrefl => self.ensure_integer_order_laws()?.1.int_lt_irrefl,
            L::LeAntisym => self.ensure_integer_order_laws()?.1.int_le_antisym,
            L::DoubleZero => self.ensure_integer_order_laws()?.1.int_double_zero,
            L::NegateZero => self.ensure_integer_order_laws()?.1.int_negate_zero,
            L::EvenBeforeOdd => self.ensure_integer_order_laws()?.1.int_even_before_odd,
            L::OddBeforeNextEven => self.ensure_integer_order_laws()?.1.int_odd_before_next_even,
            L::NegateOrder => self.ensure_integer_order_laws()?.1.int_negate_order,
            L::AddMonotone => self.ensure_integer_order_laws()?.1.int_add_monotone,
            L::AddCancelSub => self.ensure_integer_order_laws()?.1.int_add_cancel_sub,
            L::AddMonotoneBoth => self.ensure_integer_order_laws()?.1.int_add_monotone_both,
            L::AddZeroRight => self.ensure_integer_order_laws()?.1.int_add_zero_right,
            L::AddZeroLeft => self.ensure_integer_order_laws()?.1.int_add_zero_left,
            L::SubZero => self.ensure_integer_order_laws()?.1.int_sub_zero,
            L::SubAntitone => self.ensure_integer_order_laws()?.1.int_sub_antitone,
            L::SubSelfZero => self.ensure_integer_order_laws()?.1.int_sub_self_zero,
            L::SubLeAntitone => self.ensure_integer_order_laws()?.1.int_sub_le_antitone,
            L::SubCancelAddLeft => self.ensure_integer_order_laws()?.1.int_sub_cancel_add_left,
            L::SubCancelAddRight => self.ensure_integer_order_laws()?.1.int_sub_cancel_add_right,
            L::SubMonotoneAntitone => {
                self.ensure_integer_order_laws()?
                    .1
                    .int_sub_monotone_antitone
            }
            L::AddRightInv => self.ensure_integer_order_laws()?.1.int_add_right_inv,
            L::SubRightInv => self.ensure_integer_order_laws()?.1.int_sub_right_inv,
            L::DivisorCaseSplit => self.ensure_integer_order_laws()?.1.int_divisor_case_split,
            L::MulDistributeAdd => self.ensure_integer_mul_laws()?.2.int_mul_distrib_add,
            L::MulMonotonePos => self.ensure_integer_mul_laws()?.2.int_mul_monotone_pos,
            L::MulAntitoneNeg => self.ensure_integer_mul_laws()?.2.int_mul_antitone_neg,
            L::QuotBound {
                upper, positive, ..
            } => {
                let laws = self.integer_div_laws()?.4;
                match (upper, positive) {
                    (false, false) => laws.int_quot_bound_neg_upper,
                    (false, true) => laws.int_quot_bound_pos_upper,
                    (true, false) => laws.int_quot_bound_neg_lower,
                    (true, true) => laws.int_quot_bound_pos_lower,
                }
            }
            L::IntegerValueRoundTrip(_) | L::CastId(_) | L::ExactOperationId(_) => return Ok(None),
            #[cfg(test)]
            L::DivBound { .. } | L::IntegerComparison { .. } => return Ok(None),
        };
        Ok(Some(pos))
    }

    pub(super) fn law(
        &mut self,
        law: CoreLaw,
        args: &[TermHandle],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let pos = if let Some(&p) = self.tables.laws.get(&law) {
            p
        } else {
            self.integer()?;
            let p = if let Some(checked) = self.checked_core_law(law)? {
                checked
            } else {
                let ty = self.build_law_type(law)?;
                let p = self.position()?;
                self.declarations.push(Declaration::assumption(0, ty));
                p
            };
            self.tables.laws.insert(law, p);
            p
        };
        let head = self.constant(pos);
        Ok(self.arena.apply_arguments(head, args))
    }

    pub(super) fn parse_law_expr(
        &mut self,
        src: &mut &[u8],
        depth: u32,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let b = src[0];
        *src = &src[1..];
        Ok(match b {
            b'0'..=b'3' => self.var(depth - 1 - u32::from(b - b'0')),
            b'z' => {
                let p = self.numeral_zero()?;
                self.constant(p)
            }
            b'#' => {
                let neg = src[0] == b'-';
                if neg {
                    *src = &src[1..];
                }
                let mag = u128::from(src[0] - b'0');
                *src = &src[1..];
                self.binary_term(neg, mag)?
            }
            b'd' | b'o' | b'n' => {
                let ctor = match b {
                    b'd' => NumeralCtor::Double,
                    b'o' => NumeralCtor::Odd,
                    _ => NumeralCtor::Negate,
                };
                debug_assert_eq!(src[0], b'(');
                *src = &src[1..];
                let inner = self.parse_law_expr(src, depth)?;
                debug_assert_eq!(src[0], b')');
                *src = &src[1..];
                let f = self.numeral_ctor(ctor)?;
                let fh = self.constant(f);
                self.app(fh, inner)
            }
            b'(' => {
                let l = self.parse_law_expr(src, depth)?;
                let op = src[0];
                *src = &src[1..];
                let r = self.parse_law_expr(src, depth)?;
                debug_assert_eq!(src[0], b')');
                *src = &src[1..];
                match op {
                    b'+' => self.binary_terms(BinaryOp::Add, l, r)?,
                    b'-' => self.binary_terms(BinaryOp::Sub, l, r)?,
                    b'*' => self.binary_terms(BinaryOp::Mul, l, r)?,
                    b'/' => self.int_quot_terms(l, r)?,
                    _ => unreachable!("invalid law operator"),
                }
            }
            _ => unreachable!("invalid law expression"),
        })
    }

    pub(super) fn build_law_formula(
        &mut self,
        arity: u8,
        formula: &str,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let parts: Vec<&str> = formula.split(" -> ").collect();
        let k = u32::from(arity);
        let int = self.integer_constant()?;
        let mut built = Vec::with_capacity(parts.len());
        for (j, raw) in parts.into_iter().enumerate() {
            let depth = k + j as u32;
            let (op, l_str, r_str) = if let Some((l, r)) = raw.split_once("<=") {
                self.integer_less_or_equal()?;
                (0u8, l, r)
            } else if let Some((l, r)) = raw.split_once('<') {
                self.integer_less_than()?;
                (1u8, l, r)
            } else {
                let (l, r) = raw.split_once('=').expect("law atom relation");
                (2u8, l, r)
            };
            let (mut lb, mut rb) = (l_str.as_bytes(), r_str.as_bytes());
            let (lh, rh) = (
                self.parse_law_expr(&mut lb, depth)?,
                self.parse_law_expr(&mut rb, depth)?,
            );
            debug_assert!(lb.is_empty() && rb.is_empty());
            built.push(match op {
                0 => self.order_term(false, lh, rh)?,
                1 => self.order_term(true, lh, rh)?,
                _ => self.id(int, lh, rh),
            });
        }
        let mut ty = built.pop().expect("law conclusion");
        for dom in built.into_iter().rev() {
            ty = self.pi(dom, ty);
        }
        for _ in 0..k {
            ty = self.pi(int, ty);
        }
        Ok(ty)
    }

    pub(super) fn build_law_type(
        &mut self,
        law: CoreLaw,
    ) -> Result<TermHandle, BoundedDenotationError> {
        use CoreLaw as L;
        let int = self.integer_constant()?;
        match law {
            L::IntegerValueRoundTrip(ty) => {
                let x = self.var(0);
                let typed =
                    self.apply_integer_operation(IntegerOperation::TypedValue(ty), x, None)?;
                let numeric = self.apply_integer_operation(
                    IntegerOperation::MathematicalValue(ty),
                    typed,
                    None,
                )?;
                let mut result = self.id(int, numeric, x);
                // Only representable mathematical integers round-trip through T.
                let [min_ep, max_ep] = round_trip_endpoints(ty)?;
                for (lower, endpoint) in [(false, max_ep), (true, min_ep)] {
                    let Some(endpoint) = endpoint else {
                        continue;
                    };
                    let endpoint =
                        self.binary_digits(endpoint.is_negative(), magnitude_bits(&endpoint))?;
                    let endpoint = self.constant(endpoint);
                    let bound = if lower {
                        self.order_term(false, endpoint, x)?
                    } else {
                        self.order_term(false, x, endpoint)?
                    };
                    result = shift(&mut self.arena, result, 0, 1);
                    result = self.pi(bound, result);
                }
                return Ok(self.pi(int, result));
            }
            #[cfg(test)]
            L::IntegerComparison {
                ty,
                comparison_first,
            } => {
                let (x, y) = (self.var(1), self.var(0));
                let carrier = self.carrier(ScalarType::Integer(ty))?;
                let identity = self.id(carrier, x, y);
                let compared =
                    self.apply_integer_operation(IntegerOperation::TypedEqual(ty), x, Some(y))?;
                let truth = self.id(self.two, compared, self.two_one);
                let (premise, conclusion) = if comparison_first {
                    (truth, identity)
                } else {
                    (identity, truth)
                };
                let conclusion = shift(&mut self.arena, conclusion, 0, 1);
                let implication = self.pi(premise, conclusion);
                let at_y = self.pi(carrier, implication);
                return Ok(self.pi(carrier, at_y));
            }
            L::LtIrrefl => {
                let lt = self.integer_less_than()?;
                let (lth, x, empty) = (
                    self.constant(lt),
                    self.var(0),
                    self.arena.insert(Term::Empty),
                );
                let dom = self.arena.apply_binary(lth, x, x);
                let cod = self.pi(dom, empty);
                return Ok(self.pi(int, cod));
            }
            L::CastId(op) => {
                let p = self.integer_operation(op)?;
                let (fh, x) = (self.constant(p), self.var(0));
                let app = self.app(fh, x);
                let eq = self.id(int, app, x);
                return Ok(self.pi(int, eq));
            }
            L::ExactOperationId(op) => {
                let (x, y) = (self.var(1), self.var(0));
                let math = match op {
                    IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, _) => {
                        self.int_quot_terms(x, y)?
                    }
                    IntegerOperation::Arith(
                        ArithPolicy::Wrapping | ArithPolicy::Saturating,
                        ArithKind::Div,
                        ty,
                    ) if ty.sign() == semantic_vocabulary::IntegerSign::Unsigned => {
                        self.int_quot_terms(x, y)?
                    }
                    IntegerOperation::Arith(
                        ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                        ArithKind::Rem,
                        _,
                    ) => self.int_rem_terms(x, y)?,
                    IntegerOperation::Shift(ShiftOp::ExactShl, _, _) => {
                        let pow = self.pow2_term(y)?;
                        self.binary_terms(BinaryOp::Mul, x, pow)?
                    }
                    _ => {
                        return Err(BoundedDenotationError::Unsupported(
                            "exact operation correspondence",
                        ));
                    }
                };
                let app = self.apply_integer_operation(op, x, Some(y))?;
                let eq = self.id(int, app, math);
                let inner = self.pi(int, eq);
                return Ok(self.pi(int, inner));
            }
            L::EqToLe
            | L::LtToLe
            | L::LeTrans
            | L::LtTrans
            | L::LtLeTrans
            | L::LeLtTrans
            | L::LtSubstLeft
            | L::LtSubstRight
            | L::LeSubstLeft
            | L::LeSubstRight => {
                self.integer_less_than()?;
                self.integer_less_or_equal()?;
            }
            L::DoubleZero
            | L::NegateZero
            | L::EvenBeforeOdd
            | L::OddBeforeNextEven
            | L::NegateOrder => {
                self.integer_less_than()?;
                self.declare_numerals()?;
            }
            L::AddMonotone
            | L::AddCancelSub
            | L::AddMonotoneBoth
            | L::AddZeroRight
            | L::AddZeroLeft => {
                self.binary_op_position(BinaryOp::Add)?;
            }
            L::SubZero
            | L::SubAntitone
            | L::SubSelfZero
            | L::SubLeAntitone
            | L::SubCancelAddLeft
            | L::SubCancelAddRight
            | L::SubMonotoneAntitone => {
                self.binary_op_position(BinaryOp::Sub)?;
                self.integer_less_than()?;
                self.binary_integer(false, 0)?;
            }
            L::MulDistributeAdd | L::MulMonotonePos | L::MulAntitoneNeg => {
                self.binary_op_position(BinaryOp::Mul)?;
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1)] {
                    self.binary_integer(neg, mag)?;
                }
            }
            #[cfg(test)]
            L::DivBound { .. } => {
                self.binary_op_position(BinaryOp::Mul)?;
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1)] {
                    self.binary_integer(neg, mag)?;
                }
            }
            L::AddRightInv
            | L::SubRightInv
            | L::QuotBound { .. }
            | L::LeAntisym
            | L::DivisorCaseSplit => {
                for op in [BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul] {
                    self.binary_op_position(op)?;
                }
                self.integer_less_or_equal()?;
                for (neg, mag) in [(false, 0), (false, 1), (true, 1), (true, 2)] {
                    self.binary_integer(neg, mag)?;
                }
            }
        }
        if law == L::DivisorCaseSplit {
            let (z, one, m1, m2) = (
                self.binary_term(false, 0)?,
                self.binary_term(false, 1)?,
                self.binary_term(true, 1)?,
                self.binary_term(true, 2)?,
            );
            let (d1, d2, d3) = (self.var(1), self.var(2), self.var(3));
            let (c0, c1) = (self.id(int, d3, z), self.order_term(false, one, d3)?);
            let inner = self.tagged_sum(c0, c1);
            let cm1 = self.id(int, d2, m1);
            let mid = self.tagged_sum(cm1, inner);
            let cm2 = self.order_term(false, d1, m2)?;
            let top = self.tagged_sum(cm2, mid);
            return Ok(self.pi(int, top));
        }
        let (arity, formula) = match law {
            #[cfg(test)]
            L::DivBound {
                lower, positive, ..
            } => (
                2,
                DIV_BOUND_FORMULAS[usize::from(lower)][usize::from(positive)],
            ),
            L::QuotBound {
                upper, positive, ..
            } => (
                3,
                QUOT_BOUND_FORMULAS[usize::from(upper)][usize::from(positive)],
            ),
            _ => {
                let &(_, arity, formula) = CORE_LAW_FORMULAS
                    .iter()
                    .find(|&&(l, ..)| l == law)
                    .expect("law in table");
                (arity, formula)
            }
        };
        self.build_law_formula(arity, formula)
    }

    // --- Shared proof combinators ---

    pub(super) fn ord_subst(
        &mut self,
        strict: bool,
        left_side: bool,
        from: TermHandle,
        to: TermHandle,
        other: TermHandle,
        eq: TermHandle,
        order: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let law = match (strict, left_side) {
            (true, true) => CoreLaw::LtSubstLeft,
            (true, false) => CoreLaw::LtSubstRight,
            (false, true) => CoreLaw::LeSubstLeft,
            (false, false) => CoreLaw::LeSubstRight,
        };
        let args = if left_side {
            [from, to, other, eq, order]
        } else {
            [other, from, to, eq, order]
        };
        self.law(law, &args)
    }

    pub(super) fn ord_trans(
        &mut self,
        s1: bool,
        s2: bool,
        a: TermHandle,
        b: TermHandle,
        c: TermHandle,
        first: TermHandle,
        second: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let law = match (s1, s2) {
            (false, false) => CoreLaw::LeTrans,
            (true, true) => CoreLaw::LtTrans,
            (true, false) => CoreLaw::LtLeTrans,
            (false, true) => CoreLaw::LeLtTrans,
        };
        self.law(law, &[a, b, c, first, second])
    }

    pub(super) fn le_of_eq(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        eq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::EqToLe, &[a, b, eq])
    }
    pub(super) fn le_of_lt(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        lt: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::LtToLe, &[a, b, lt])
    }
    pub(super) fn le_refl(&mut self, a: TermHandle) -> Result<TermHandle, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let r = self.refl(int, a);
        self.le_of_eq(a, a, r)
    }
    pub(super) fn irreflexive(
        &mut self,
        v: TermHandle,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.law(CoreLaw::LtIrrefl, &[v, ev])
    }

    pub(super) fn id_elim(
        &mut self,
        ty: TermHandle,
        from: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
        base: TermHandle,
        body: TermHandle,
    ) -> TermHandle {
        let bound = self.var(0);
        let identity = self.id(ty, from, bound);
        let inner = self.lam(identity, body);
        let motive = self.lam(ty, inner);
        self.arena.insert(Term::IdElim {
            motive,
            base,
            endpoint,
            proof,
        })
    }

    pub(super) fn symmetry(
        &mut self,
        ty: TermHandle,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
    ) -> TermHandle {
        let flipped = self.var(1);
        let body = self.id(ty, flipped, from);
        let base = self.refl(ty, from);
        self.id_elim(ty, from, to, proof, base, body)
    }

    pub(super) fn transitivity(
        &mut self,
        ty: TermHandle,
        left: TermHandle,
        mid: TermHandle,
        right: TermHandle,
        first: TermHandle,
        second: TermHandle,
    ) -> TermHandle {
        let ep = self.var(1);
        let body = self.id(ty, left, ep);
        self.id_elim(ty, mid, right, second, first, body)
    }

    pub(super) fn tagged_sum(&mut self, zero: TermHandle, one: TermHandle) -> TermHandle {
        let motive = self.lam(self.two, self.type_zero);
        let bound = self.var(0);
        let fam = self.case_two(motive, zero, one, bound);
        self.sigma(self.two, fam)
    }

    pub(super) fn tagged_sum_elim_with(
        &mut self,
        zero: TermHandle,
        rest: TermHandle,
        tag: TermHandle,
        payload: TermHandle,
        zb: TermHandle,
        ob: TermHandle,
        goal: TermHandle,
    ) -> TermHandle {
        let im = self.lam(self.two, self.type_zero);
        let bound = self.var(0);
        let fam = self.case_two(im, zero, rest, bound);
        let body = self.pi(fam, goal);
        let motive = self.lam(self.two, body);
        let elim = self.case_two(motive, zb, ob, tag);
        self.app(elim, payload)
    }

    pub(super) fn tagged_sum_elim(
        &mut self,
        zero: TermHandle,
        rest: TermHandle,
        scrutinee: TermHandle,
        zb: TermHandle,
        ob: TermHandle,
        goal: TermHandle,
    ) -> TermHandle {
        let (tag, payload) = (self.fst(scrutinee), self.snd(scrutinee));
        self.tagged_sum_elim_with(zero, rest, tag, payload, zb, ob, goal)
    }

    pub(super) fn directed_equality(
        &mut self,
        s: TermHandle,
        t: TermHandle,
        old: TermHandle,
        new: TermHandle,
        ev: TermHandle,
    ) -> Option<TermHandle> {
        if self.arena.structurally_equal(s, old) && self.arena.structurally_equal(t, new) {
            Some(ev)
        } else if self.arena.structurally_equal(s, new) && self.arena.structurally_equal(t, old) {
            let int = self.integer_constant().ok()?;
            Some(self.symmetry(int, s, t, ev))
        } else {
            None
        }
    }

    pub(super) fn directed_prop_eq(
        &mut self,
        prop: &Proposition,
        ev: TermHandle,
        old: TermHandle,
        new: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let denoted = self.denote(prop)?;
        let Some((_, from, to)) = self.identity_parts(denoted) else {
            return Ok(None);
        };
        Ok(self.directed_equality(from, to, old, new, ev))
    }

    pub(super) fn identity_parts(
        &self,
        term: TermHandle,
    ) -> Option<(TermHandle, TermHandle, TermHandle)> {
        match self.arena.get(term) {
            Term::Id { ty, left, right } => Some((ty, left, right)),
            _ => None,
        }
    }

    pub(super) fn integer_relation(&self, term: TermHandle) -> Option<IntegerRelation> {
        match self.arena.get(term) {
            Term::Id { ty, left, right } => match self.arena.get(ty) {
                Term::Constant { declaration, .. } if Some(declaration) == self.tables.integer => {
                    Some(IntegerRelation::Equality { left, right })
                }
                _ => None,
            },
            Term::Apply {
                function,
                argument: right,
            } => match self.arena.get(function) {
                Term::Apply {
                    function: rel,
                    argument: left,
                } => match self.arena.get(rel) {
                    Term::Constant { declaration, .. }
                        if Some(declaration) == self.tables.integer_less_than =>
                    {
                        Some(IntegerRelation::LessThan { left, right })
                    }
                    Term::Constant { declaration, .. }
                        if Some(declaration) == self.tables.integer_less_or_equal =>
                    {
                        Some(IntegerRelation::LessOrEqual { left, right })
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn occurs_free(&self, term: TermHandle, index: u32) -> bool {
        self.arena.contains_free_variable(term, index)
    }

    pub(super) fn atom(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let key = lift_fixed_integer_relation(prop).unwrap_or_else(|| prop.clone());
        let p = self.interned_keyed(|s| &mut s.tables.atoms, key, |s| Ok(s.type_zero))?;
        Ok(self.constant(p))
    }

    pub(super) fn meaning_carrier(
        &mut self,
        format: IeeeFloatFormat,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&pos) = self.tables.meaning_carriers.get(&format) {
            return Ok(self.constant(pos));
        }
        let (_, ieee) = self.ensure_ieee_ops()?;
        let body = self.constant(ieee.ieee_meaning);
        let pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, self.type_zero, body));
        self.tables.meaning_carriers.insert(format, pos);
        Ok(self.constant(pos))
    }

    pub(super) fn projected_float(
        &mut self,
        source: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&term) = self.tables.projected_terms.get(source) {
            return Ok(term);
        }
        let format =
            source
                .scalar_type()
                .as_ieee_float()
                .ok_or(BoundedDenotationError::Unsupported(
                    "float meaning source type",
                ))?;
        let pos = if let Some(&p) = self.tables.projections.get(&format) {
            p
        } else {
            let raw = self.carrier(source.scalar_type())?;
            let meaning = self.meaning_carrier(format)?;
            let ty = self.pi(raw, meaning);
            let v0 = self.var(0);
            let snd_v0 = self.snd(v0);
            let body = self.lam(raw, snd_v0);
            let p = self.position()?;
            self.declarations.push(Declaration::definition(0, ty, body));
            self.tables.projections.insert(format, p);
            p
        };
        let project = self.constant(pos);
        let raw = self.scalar_term(source)?;
        let term = self.arena.apply_arguments(project, &[raw]);
        self.tables.projected_terms.insert(source.clone(), term);
        Ok(term)
    }

    /// Denotes one validated `FloatMeaning` application directly as its checked
    /// `mathematical-kernel` IEEE-754 definition (zero kernel assumptions).
    pub(super) fn denote_float_meaning_application(
        &mut self,
        contract: numerics::float_semantics::FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        meaning_arg_formats: &[IeeeFloatFormat],
        arg_terms: &[TermHandle],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        use numerics::float_semantics::{FloatSemanticName, FloatSemanticOperation};
        let Some(operation) = FloatSemanticOperation::for_contract_identity(&contract) else {
            return Ok(None);
        };
        let fmt_const = |s: &mut Self, ia: mathematical_kernel::arithmetic::IeeeArithOps| {
            s.constant(match format {
                IeeeFloatFormat::Binary32 => ia.fmt_32,
                IeeeFloatFormat::Binary64 => ia.fmt_64,
            })
        };
        let term = match (operation.name, arg_terms) {
            (FloatSemanticName::Fixed("negate"), &[x]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let f = self.constant(basic.ieee_negate);
                self.app(f, x)
            }
            (FloatSemanticName::Fixed("minimum"), &[x, y]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let f = self.constant(basic.ieee_min);
                self.arena.apply_binary(f, x, y)
            }
            (FloatSemanticName::Fixed("maximum"), &[x, y]) => {
                let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                let f = self.constant(basic.ieee_max);
                self.arena.apply_binary(f, x, y)
            }
            (FloatSemanticName::Fixed("convert"), &[x]) => {
                let &[source_format] = meaning_arg_formats else {
                    return Ok(None);
                };
                match (source_format, format) {
                    (IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64) => {
                        let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                        let f = self.constant(basic.ieee_widen_32_to_64);
                        self.app(f, x)
                    }
                    (IeeeFloatFormat::Binary64, IeeeFloatFormat::Binary32) => {
                        let (_, _, _, basic) = self.ensure_ieee_basic_ops()?;
                        let f = self.constant(basic.ieee_narrow_64_to_32);
                        self.app(f, x)
                    }
                    (a, b) if a == b => x,
                    _ => return Ok(None),
                }
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("add"
                    | "add_toward_zero"
                    | "add_toward_positive"
                    | "add_toward_negative"
                    | "subtract"
                    | "subtract_toward_zero"
                    | "subtract_toward_positive"
                    | "subtract_toward_negative"
                    | "multiply"
                    | "multiply_toward_zero"
                    | "multiply_toward_positive"
                    | "multiply_toward_negative"),
                ),
                &[x, y],
            ) => {
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let (op_decl, dir_decl) = match name {
                    "add" => (ia.ieee_add, ia.dir_rne),
                    "add_toward_zero" => (ia.ieee_add, ia.dir_rtz),
                    "add_toward_positive" => (ia.ieee_add, ia.dir_rtp),
                    "add_toward_negative" => (ia.ieee_add, ia.dir_rtn),
                    "subtract" => (ia.ieee_sub, ia.dir_rne),
                    "subtract_toward_zero" => (ia.ieee_sub, ia.dir_rtz),
                    "subtract_toward_positive" => (ia.ieee_sub, ia.dir_rtp),
                    "subtract_toward_negative" => (ia.ieee_sub, ia.dir_rtn),
                    "multiply" => (ia.ieee_mul, ia.dir_rne),
                    "multiply_toward_zero" => (ia.ieee_mul, ia.dir_rtz),
                    "multiply_toward_positive" => (ia.ieee_mul, ia.dir_rtp),
                    "multiply_toward_negative" => (ia.ieee_mul, ia.dir_rtn),
                    _ => unreachable!(),
                };
                let f = self.constant(op_decl);
                let dir_c = self.constant(dir_decl);
                self.arena.apply_arguments(f, &[fmt_c, dir_c, x, y])
            }
            (FloatSemanticName::Fixed("multiply_then_add"), &[x, y, z]) => {
                // Definitional identity from numeric_values.md:
                // multiply_then_add(a, b, c) = add(multiply(a, b), c) with RNE.
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let rne = self.constant(ia.dir_rne);
                let mul_f = self.constant(ia.ieee_mul);
                let add_f = self.constant(ia.ieee_add);
                let prod = self.arena.apply_arguments(mul_f, &[fmt_c, rne, x, y]);
                self.arena.apply_arguments(add_f, &[fmt_c, rne, prod, z])
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("fused_multiply_add"
                    | "fused_multiply_add_toward_zero"
                    | "fused_multiply_add_toward_positive"
                    | "fused_multiply_add_toward_negative"),
                ),
                &[x, y, z],
            ) => {
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let dir_decl = match name {
                    "fused_multiply_add" => ia.dir_rne,
                    "fused_multiply_add_toward_zero" => ia.dir_rtz,
                    "fused_multiply_add_toward_positive" => ia.dir_rtp,
                    "fused_multiply_add_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let f = self.constant(ia.ieee_fma);
                let dir_c = self.constant(dir_decl);
                self.arena.apply_arguments(f, &[fmt_c, dir_c, x, y, z])
            }
            (FloatSemanticName::FromInteger, &[n]) => {
                let (_, _, _, bridge) = self.ensure_binary_int_bridge()?;
                let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
                let fmt_c = fmt_const(self, ia);
                let rne = self.constant(ia.dir_rne);
                let to_bin = self.constant(bridge.int_to_bin);
                let n_bin = self.app(to_bin, n);
                let f = self.constant(ia.ieee_from_bin_int);
                self.arena.apply_arguments(f, &[fmt_c, rne, n_bin])
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("divide"
                    | "divide_toward_zero"
                    | "divide_toward_positive"
                    | "divide_toward_negative"),
                ),
                &[x, y],
            ) => {
                let (_, _, _, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
                let fmt_c = fmt_const(self, ia);
                let dir_decl = match name {
                    "divide" => ia.dir_rne,
                    "divide_toward_zero" => ia.dir_rtz,
                    "divide_toward_positive" => ia.dir_rtp,
                    "divide_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let f = self.constant(ids.ieee_div);
                let dir_c = self.constant(dir_decl);
                self.arena.apply_arguments(f, &[fmt_c, dir_c, x, y])
            }
            (
                FloatSemanticName::Fixed(
                    name @ ("square_root"
                    | "square_root_toward_zero"
                    | "square_root_toward_positive"
                    | "square_root_toward_negative"),
                ),
                &[x],
            ) => {
                let (_, _, _, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
                let fmt_c = fmt_const(self, ia);
                let dir_decl = match name {
                    "square_root" => ia.dir_rne,
                    "square_root_toward_zero" => ia.dir_rtz,
                    "square_root_toward_positive" => ia.dir_rtp,
                    "square_root_toward_negative" => ia.dir_rtn,
                    _ => unreachable!(),
                };
                let f = self.constant(ids.ieee_sqrt);
                let dir_c = self.constant(dir_decl);
                self.arena.apply_arguments(f, &[fmt_c, dir_c, x])
            }
            _ => return Ok(None),
        };
        Ok(Some(term))
    }

    fn float_meaning_identity(
        &mut self,
        clause: &semantic_vocabulary::ClauseIdentity,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        use semantic_vocabulary::{
            ClauseOperand, FloatMeaningClauseOperand as Operand, FloatMeaningClauseValue as Value,
        };
        if !clause.is_float_meaning() || clause.validate_float_meaning().is_err() {
            return Ok(None);
        }
        let mut rows: Vec<(IeeeFloatFormat, TermHandle)> = Vec::with_capacity(clause.values.len());
        for value in &clause.values {
            let ClauseOperand::FloatMeaning(row) = &value.operand else {
                return Ok(None);
            };
            let entry = match row {
                Value::Projection { source, .. } => {
                    let Some(format) = source.scalar_type().as_ieee_float() else {
                        return Ok(None);
                    };
                    (format, self.projected_float(source)?)
                }
                Value::Application {
                    contract,
                    format,
                    operands,
                } => {
                    let mut meaning_arg_formats = Vec::with_capacity(operands.len());
                    let mut arg_terms = Vec::with_capacity(operands.len());
                    for operand in operands {
                        match operand {
                            Operand::Format(_) => {}
                            Operand::Meaning(slot) => {
                                let Some(&(arg_format, arg_term)) = rows.get(slot.0 as usize)
                                else {
                                    return Ok(None);
                                };
                                meaning_arg_formats.push(arg_format);
                                arg_terms.push(arg_term);
                            }
                            Operand::Integer(term) => {
                                if term.scalar_type().as_integer().is_none() {
                                    return Ok(None);
                                }
                                arg_terms.push(self.fixed_scalar_term(term)?);
                            }
                        }
                    }
                    let Some(applied) = self.denote_float_meaning_application(
                        *contract,
                        *format,
                        &meaning_arg_formats,
                        &arg_terms,
                    )?
                    else {
                        return Ok(None);
                    };
                    (*format, applied)
                }
            };
            rows.push(entry);
        }
        let Some(&(left_format, left)) = rows.get(clause.left as usize) else {
            return Ok(None);
        };
        let Some(&(right_format, right)) = rows.get(clause.right as usize) else {
            return Ok(None);
        };
        if left_format != right_format {
            return Ok(None);
        }
        let ty = self.meaning_carrier(left_format)?;
        Ok(Some(self.id(ty, left, right)))
    }

    pub(super) fn ieee_equal_comparison_format(&self, declaration: u32) -> Option<IeeeFloatFormat> {
        [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64]
            .into_iter()
            .find(|&format| {
                self.tables
                    .comparisons
                    .get(&(format, IeeeFloatComparisonKind::Equal))
                    == Some(&declaration)
            })
    }

    pub(super) fn is_ieee_compare_bool(&self, declaration: u32) -> bool {
        self.tables.comparisons.values().any(|&p| p == declaration)
    }

    fn ieee_comparison_decl(
        &mut self,
        format: IeeeFloatFormat,
        canonical_kind: IeeeFloatComparisonKind,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&pos) = self.tables.comparisons.get(&(format, canonical_kind)) {
            return Ok(pos);
        }
        let (_, ieee) = self.ensure_ieee_ops()?;
        let rel_decl = match canonical_kind {
            IeeeFloatComparisonKind::Equal => ieee.ieee_eq,
            IeeeFloatComparisonKind::LessThan => ieee.ieee_lt,
            IeeeFloatComparisonKind::LessOrEqual => ieee.ieee_le,
            _ => {
                return Err(BoundedDenotationError::Unsupported(
                    "non-canonical IEEE comparison kind",
                ));
            }
        };
        let ty = self.meaning_carrier(format)?;
        let tail = self.pi(ty, self.two);
        let comp_ty = self.pi(ty, tail);
        let body = self.constant(rel_decl);
        let pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, comp_ty, body));
        self.tables
            .comparisons
            .insert((format, canonical_kind), pos);
        Ok(pos)
    }

    pub(super) fn ieee_equal_symmetry(
        &mut self,
        format: IeeeFloatFormat,
        left: TermHandle,
        right: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let _ = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::Equal)?;
        let (_, _, ieee) = self.ensure_ieee_order_laws()?;
        let sym = self.constant(ieee.ieee_eq_sym_eq);
        Ok(self.arena.apply_arguments(sym, &[left, right]))
    }

    /// Derives `ProofRule::IeeeFloatOrderChain` directly from checked
    /// `IeeeOrderLaws` theorems in the mathematical kernel.
    pub(super) fn ieee_float_order_chain_evidence(
        &mut self,
        conclusion: &Proposition,
        premises: &[(&Proposition, TermHandle)],
    ) -> Result<TermHandle, BoundedDenotationError> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum EdgeKind {
            Eq,
            Le,
            Lt,
        }
        fn parse_edge(
            prop: &Proposition,
        ) -> Option<(IeeeFloatFormat, EdgeKind, &ScalarTerm, &ScalarTerm)> {
            let Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } = prop
            else {
                return None;
            };
            let ek = match kind {
                IeeeFloatComparisonKind::Equal => EdgeKind::Eq,
                IeeeFloatComparisonKind::LessOrEqual => EdgeKind::Le,
                IeeeFloatComparisonKind::LessThan => EdgeKind::Lt,
                _ => return None,
            };
            Some((*format, ek, left, right))
        }
        let (goal_fmt, goal_kind, goal_left, goal_right) =
            parse_edge(conclusion).ok_or(BoundedDenotationError::Unsupported(
                "IEEE float order chain requires a positive IEEE comparison conclusion",
            ))?;
        let (_, _, ieee) = self.ensure_ieee_order_laws()?;
        let eq_sym = self.constant(ieee.ieee_eq_sym);
        let eq_trans = self.constant(ieee.ieee_eq_trans);
        let eq_to_le = self.constant(ieee.ieee_eq_to_le);
        let lt_to_le = self.constant(ieee.ieee_lt_to_le);
        let le_trans = self.constant(ieee.ieee_le_trans);
        let lt_trans = self.constant(ieee.ieee_lt_trans);
        let lt_le_trans = self.constant(ieee.ieee_lt_le_trans);
        let le_lt_trans = self.constant(ieee.ieee_le_lt_trans);

        let mut parsed = Vec::with_capacity(premises.len());
        for &(prop, ev) in premises {
            let (fmt, kind, l, r) = parse_edge(prop).ok_or(BoundedDenotationError::Unsupported(
                "IEEE float order chain premise is not a positive IEEE comparison",
            ))?;
            if fmt != goal_fmt {
                return Err(BoundedDenotationError::Unsupported(
                    "IEEE float order chain format mismatch",
                ));
            }
            parsed.push((kind, l, r, ev));
        }

        let try_walk = |this: &mut Self,
                        start: &ScalarTerm,
                        end: &ScalarTerm|
         -> Result<Option<(EdgeKind, TermHandle)>, BoundedDenotationError> {
            let mut cur = start;
            let mut acc: Option<(EdgeKind, TermHandle)> = None;
            let start_t = this.projected_float(start)?;
            for &(ek, l, r, ev) in &parsed {
                let (next, step_ev) = if l == cur {
                    (r, ev)
                } else if ek == EdgeKind::Eq && r == cur {
                    let lt = this.projected_float(l)?;
                    let rt = this.projected_float(r)?;
                    (l, this.arena.apply_arguments(eq_sym, &[lt, rt, ev]))
                } else {
                    return Ok(None);
                };
                acc = Some(match acc {
                    None => (ek, step_ev),
                    Some((ak, aev)) => {
                        let mid_t = this.projected_float(cur)?;
                        let next_t = this.projected_float(next)?;
                        match (ak, ek) {
                            (EdgeKind::Eq, EdgeKind::Eq) => (
                                EdgeKind::Eq,
                                this.arena.apply_arguments(
                                    eq_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Eq, EdgeKind::Le) => {
                                let a_le =
                                    this.arena.apply_arguments(eq_to_le, &[start_t, mid_t, aev]);
                                (
                                    EdgeKind::Le,
                                    this.arena.apply_arguments(
                                        le_trans,
                                        &[start_t, mid_t, next_t, a_le, step_ev],
                                    ),
                                )
                            }
                            (EdgeKind::Eq, EdgeKind::Lt) => {
                                let a_le =
                                    this.arena.apply_arguments(eq_to_le, &[start_t, mid_t, aev]);
                                (
                                    EdgeKind::Lt,
                                    this.arena.apply_arguments(
                                        le_lt_trans,
                                        &[start_t, mid_t, next_t, a_le, step_ev],
                                    ),
                                )
                            }
                            (EdgeKind::Le, EdgeKind::Eq) => {
                                let s_le = this
                                    .arena
                                    .apply_arguments(eq_to_le, &[mid_t, next_t, step_ev]);
                                (
                                    EdgeKind::Le,
                                    this.arena.apply_arguments(
                                        le_trans,
                                        &[start_t, mid_t, next_t, aev, s_le],
                                    ),
                                )
                            }
                            (EdgeKind::Le, EdgeKind::Le) => (
                                EdgeKind::Le,
                                this.arena.apply_arguments(
                                    le_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Le, EdgeKind::Lt) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    le_lt_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Lt, EdgeKind::Eq) => {
                                let s_le = this
                                    .arena
                                    .apply_arguments(eq_to_le, &[mid_t, next_t, step_ev]);
                                (
                                    EdgeKind::Lt,
                                    this.arena.apply_arguments(
                                        lt_le_trans,
                                        &[start_t, mid_t, next_t, aev, s_le],
                                    ),
                                )
                            }
                            (EdgeKind::Lt, EdgeKind::Le) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    lt_le_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                            (EdgeKind::Lt, EdgeKind::Lt) => (
                                EdgeKind::Lt,
                                this.arena.apply_arguments(
                                    lt_trans,
                                    &[start_t, mid_t, next_t, aev, step_ev],
                                ),
                            ),
                        }
                    }
                });
                cur = next;
            }
            Ok((cur == end).then_some(acc).flatten())
        };

        let left_t = self.projected_float(goal_left)?;
        let right_t = self.projected_float(goal_right)?;
        let (final_kind, mut final_ev) = if let Some(res) = try_walk(self, goal_left, goal_right)? {
            res
        } else if goal_kind == EdgeKind::Eq
            && let Some((EdgeKind::Eq, rev_ev)) = try_walk(self, goal_right, goal_left)?
        {
            (
                EdgeKind::Eq,
                self.arena
                    .apply_arguments(eq_sym, &[right_t, left_t, rev_ev]),
            )
        } else {
            return Err(BoundedDenotationError::Unsupported(
                "IEEE float order chain endpoints did not connect",
            ));
        };

        final_ev = match (final_kind, goal_kind) {
            (EdgeKind::Eq, EdgeKind::Eq)
            | (EdgeKind::Le, EdgeKind::Le)
            | (EdgeKind::Lt, EdgeKind::Lt) => final_ev,
            (EdgeKind::Eq, EdgeKind::Le) => self
                .arena
                .apply_arguments(eq_to_le, &[left_t, right_t, final_ev]),
            (EdgeKind::Lt, EdgeKind::Le) => self
                .arena
                .apply_arguments(lt_to_le, &[left_t, right_t, final_ev]),
            _ => {
                return Err(BoundedDenotationError::Unsupported(
                    "IEEE float order chain relation does not entail goal",
                ));
            }
        };
        Ok(final_ev)
    }

    pub(super) fn carrier(&mut self, ty: ScalarType) -> Result<TermHandle, BoundedDenotationError> {
        if ty == ScalarType::Boolean {
            return Ok(self.two);
        }
        if let ScalarType::IeeeFloat(format) = ty {
            if let Some(&p) = self.tables.carriers.get(&ty) {
                return Ok(self.constant(p));
            }
            let int = self.integer_constant()?;
            let meaning = self.meaning_carrier(format)?;
            let body = self.sigma(int, meaning);
            let p = self.position()?;
            self.declarations
                .push(Declaration::definition(0, self.type_zero, body));
            self.tables.carriers.insert(ty, p);
            return Ok(self.constant(p));
        }
        let p = self.interned_keyed(|s| &mut s.tables.carriers, ty, |s| Ok(s.type_zero))?;
        Ok(self.constant(p))
    }

    /// Classifies an IEEE-754 float literal into `(raw_bits, meaning_tag)` where
    /// finite values carry their order-isomorphic signed-magnitude integer.
    fn ieee_float_literal_parts(
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> (u128, Option<Result<i128, u8>>) {
        let (raw_bits, sign, exp_all_ones, frac_nonzero, mag) = match value {
            semantic_vocabulary::IeeeFloatValue::Binary32(bits) => (
                u128::from(bits),
                (bits >> 31) != 0,
                ((bits >> 23) & 0xff) == 0xff,
                (bits & 0x7f_ffff) != 0,
                u128::from(bits & 0x7fff_ffff),
            ),
            semantic_vocabulary::IeeeFloatValue::Binary64(bits) => (
                u128::from(bits),
                (bits >> 63) != 0,
                ((bits >> 52) & 0x7ff) == 0x7ff,
                (bits & 0xf_ffff_ffff_ffff) != 0,
                u128::from(bits & 0x7fff_ffff_ffff_ffff),
            ),
        };
        let meaning = if exp_all_ones {
            if frac_nonzero {
                Some(Err(0)) // NaN
            } else if sign {
                Some(Err(1)) // NegInf
            } else {
                Some(Err(2)) // PosInf
            }
        } else if mag == 0 {
            if sign {
                Some(Err(3)) // NegZero
            } else {
                Some(Ok(0)) // +0.0
            }
        } else {
            let signed = if sign { -(mag as i128) } else { mag as i128 };
            Some(Ok(signed))
        };
        (raw_bits, meaning)
    }

    pub(super) fn ieee_literal_meaning_term(
        &mut self,
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (bin, ops) = self.ensure_ieee_ops()?;
        let (_, meaning_tag) = Self::ieee_float_literal_parts(value);
        Ok(match meaning_tag {
            Some(Err(0)) => self.constant(ops.ieee_nan),
            Some(Err(1)) => self.constant(ops.ieee_neg_inf),
            Some(Err(2)) => self.constant(ops.ieee_pos_inf),
            Some(Err(3)) => self.constant(ops.ieee_neg_zero),
            Some(Ok(q)) => {
                let q_t = mathematical_kernel::arithmetic::bin_int_literal(
                    &mut self.arena,
                    bin,
                    q < 0,
                    q.unsigned_abs(),
                );
                let fin = self.constant(ops.ieee_finite);
                self.app(fin, q_t)
            }
            _ => unreachable!(),
        })
    }

    pub(super) fn ieee_float_literal_term(
        &mut self,
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let key = ScalarTerm::IeeeFloatLiteral(value);
        if let Some(&p) = self.tables.terms.get(&key) {
            return Ok(self.constant(p));
        }
        let format = value.format();
        let raw_ty = self.carrier(ScalarType::IeeeFloat(format))?;
        let (raw_bits, _) = Self::ieee_float_literal_parts(value);
        let bits_t = self.binary_term(false, raw_bits)?;
        let meaning_t = self.ieee_literal_meaning_term(value)?;
        let body = self.pair(bits_t, meaning_t);
        let p = self.position()?;
        self.declarations
            .push(Declaration::definition(0, raw_ty, body));
        self.tables.terms.insert(key, p);
        Ok(self.constant(p))
    }

    /// Defines `float_int_exact(format, target) : Meaning(format) -> Type0` as
    /// the product of its three IEEE converter preconditions together with an
    /// exact-integrality core predicate so precondition entailment is projection.
    pub(super) fn float_integer_exact_predicate(
        &mut self,
        format: IeeeFloatFormat,
        target: IntegerType,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&pos) = self.tables.float_integer_exact.get(&(format, target)) {
            return Ok(pos);
        }
        let carrier = semantic_vocabulary::fixed_integer_type(target).map_err(|_| {
            BoundedDenotationError::Unsupported(
                "float-to-integer exactness requires a fixed-width integer target",
            )
        })?;
        let dummy = ScalarTerm::IeeeFloatLiteral(match format {
            IeeeFloatFormat::Binary32 => semantic_vocabulary::IeeeFloatValue::Binary32(0),
            IeeeFloatFormat::Binary64 => semantic_vocabulary::IeeeFloatValue::Binary64(0),
        });
        let reqs = semantic_vocabulary::float_integer_preconditions(dummy, carrier)
            .map_err(|_| BoundedDenotationError::Unsupported("float integer preconditions"))?;
        if reqs.len() != 3 {
            return Err(BoundedDenotationError::Unsupported(
                "expected three float-to-integer preconditions",
            ));
        }
        let (
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessThan,
                right: upper_lit,
                ..
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: lower_kind,
                left: lower_lit,
                ..
            },
        ) = (&reqs[1], &reqs[2])
        else {
            return Err(BoundedDenotationError::Unsupported(
                "unexpected float-to-integer precondition shape",
            ));
        };
        let meaning_ty = self.meaning_carrier(format)?;
        let eq_decl = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::Equal)?;
        let lt_decl = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::LessThan)?;
        let lower_decl = self.ieee_comparison_decl(format, *lower_kind)?;
        let core_pos = self.interned_keyed(
            |s| &mut s.tables.float_integer_exact_core,
            (format, target),
            |s| {
                let m = s.meaning_carrier(format)?;
                Ok(s.pi(m, s.type_zero))
            },
        )?;
        let eq_c = self.constant(eq_decl);
        let lt_c = self.constant(lt_decl);
        let lower_c = self.constant(lower_decl);
        let core_c = self.constant(core_pos);
        let upper_m = self.projected_float(upper_lit)?;
        let lower_m = self.projected_float(lower_lit)?;

        // Inside `λ(m : meaning_ty). Σ(_:c0). Σ(_:c1). Σ(_:c2). c3`:
        let m3 = self.var(3);
        let c3 = self.app(core_c, m3);

        let m2 = self.var(2);
        let lower_cmp = self.arena.apply_arguments(lower_c, &[lower_m, m2]);
        let c2 = self.id(self.two, lower_cmp, self.two_one);
        let t2 = self.sigma(c2, c3);

        let m1 = self.var(1);
        let upper_cmp = self.arena.apply_arguments(lt_c, &[m1, upper_m]);
        let c1 = self.id(self.two, upper_cmp, self.two_one);
        let t1 = self.sigma(c1, t2);

        let m0 = self.var(0);
        let self_eq = self.arena.apply_arguments(eq_c, &[m0, m0]);
        let c0 = self.id(self.two, self_eq, self.two_one);
        let t0 = self.sigma(c0, t1);

        let body = self.lam(meaning_ty, t0);
        let ty = self.pi(meaning_ty, self.type_zero);
        let pos = self.position()?;
        self.declarations.push(Declaration::definition(0, ty, body));
        self.tables
            .float_integer_exact
            .insert((format, target), pos);
        Ok(pos)
    }

    /// Derives `ProofRule::FloatIntegerConversion` directly in the mathematical
    /// kernel: precondition entailment projects from `float_integer_exact_predicate`,
    /// and finite-nonzero literal transport lifts IEEE equality to `Id IeeeMeaning`
    /// via `ieee_eq_nonzero_finite_to_id` and transports with `IdElim`.
    pub(super) fn float_integer_conversion_evidence(
        &mut self,
        goal: &Proposition,
        premise: &Proposition,
        prem_ev: TermHandle,
        computed: Option<(&Proposition, TermHandle)>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Some((_comp_prop, comp_ev)) = computed else {
            let Proposition::IeeeFloatIntegerExact { source, target } = premise else {
                return Err(BoundedDenotationError::Unsupported(
                    "float integer conversion precondition requires exact premise",
                ));
            };
            let carrier = semantic_vocabulary::fixed_integer_type(*target).map_err(|_| {
                BoundedDenotationError::Unsupported("float integer conversion carrier")
            })?;
            let reqs = semantic_vocabulary::float_integer_preconditions(source.clone(), carrier)
                .map_err(|_| {
                    BoundedDenotationError::Unsupported("float integer conversion preconditions")
                })?;
            let idx =
                reqs.iter()
                    .position(|r| r == goal)
                    .ok_or(BoundedDenotationError::Unsupported(
                        "float integer conversion goal not in preconditions",
                    ))?;
            return Ok(match idx {
                0 => self.fst(prem_ev),
                1 => {
                    let s1 = self.snd(prem_ev);
                    self.fst(s1)
                }
                2 => {
                    let s1 = self.snd(prem_ev);
                    let s2 = self.snd(s1);
                    self.fst(s2)
                }
                _ => unreachable!(),
            });
        };

        // Case 2: IEEE equality `subject == lit` (or `lit == subject`) at a finite
        // nonzero literal `lit`, transporting `comp_ev` to `goal`.
        let Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format,
            left,
            right,
        } = premise
        else {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport requires IEEE equality premise",
            ));
        };
        let (subject, lit, flipped) = match (left, right) {
            (subj, ScalarTerm::IeeeFloatLiteral(v)) => (subj, *v, false),
            (ScalarTerm::IeeeFloatLiteral(v), subj) => (subj, *v, true),
            _ => {
                return Err(BoundedDenotationError::Unsupported(
                    "float integer conversion transport requires a literal operand",
                ));
            }
        };
        let (_, Some(Ok(q))) = Self::ieee_float_literal_parts(lit) else {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport requires a finite nonzero literal",
            ));
        };
        if q == 0 {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport cannot transport across zero",
            ));
        }

        let (bin, bl, ieee) = self.ensure_ieee_order_laws()?;
        let q_pos = mathematical_kernel::arithmetic::bin_pos_literal(
            &mut self.arena,
            bin,
            q.unsigned_abs(),
        );
        let q_t = mathematical_kernel::arithmetic::bin_int_literal(
            &mut self.arena,
            bin,
            q < 0,
            q.unsigned_abs(),
        );
        let lit_term = ScalarTerm::IeeeFloatLiteral(lit);
        let subj_m = self.projected_float(subject)?;
        let lit_m = self.projected_float(&lit_term)?;
        let oriented_eq = if flipped {
            let sym = self.constant(ieee.ieee_eq_sym);
            self.arena.apply_arguments(sym, &[lit_m, subj_m, prem_ev])
        } else {
            prem_ev
        };

        // Prove `nz : Id BinInt q_t BZero -> Empty` directly from constructor discrimination.
        let nz_fn = self.constant(if q > 0 {
            bl.bin_pos_ne_zero
        } else {
            bl.bin_neg_ne_zero
        });
        let nz = self.app(nz_fn, q_pos);

        let to_id = self.constant(ieee.ieee_eq_nonzero_finite_to_id);
        let subj_eq_lit = self
            .arena
            .apply_arguments(to_id, &[subj_m, q_t, nz, oriented_eq]);
        let meaning_ty = self.meaning_carrier(*format)?;
        let lit_eq_subj = self.symmetry(meaning_ty, subj_m, lit_m, subj_eq_lit);

        match goal {
            Proposition::IeeeFloatIntegerExact { source, target } if source == subject => {
                let pred_pos = self.float_integer_exact_predicate(*format, *target)?;
                let pred = self.constant(pred_pos);
                let w = self.var(1);
                let body = self.app(pred, w);
                Ok(self.id_elim(meaning_ty, lit_m, subj_m, lit_eq_subj, comp_ev, body))
            }
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format: gfmt,
                left: gl,
                right: gr,
            } if gfmt == format => {
                let (canonical_kind, expected_bit) = match kind {
                    IeeeFloatComparisonKind::Equal
                    | IeeeFloatComparisonKind::LessThan
                    | IeeeFloatComparisonKind::LessOrEqual => (*kind, self.two_one),
                    IeeeFloatComparisonKind::NotEqual
                    | IeeeFloatComparisonKind::NotLessThan
                    | IeeeFloatComparisonKind::NotLessOrEqual => (kind.negated(), self.two_zero),
                };
                let comp_pos = self.ieee_comparison_decl(*gfmt, canonical_kind)?;
                let comp = self.constant(comp_pos);
                let wl = if gl == subject {
                    self.var(1)
                } else {
                    self.projected_float(gl)?
                };
                let wr = if gr == subject {
                    self.var(1)
                } else {
                    self.projected_float(gr)?
                };
                let app = self.arena.apply_arguments(comp, &[wl, wr]);
                let body = self.id(self.two, app, expected_bit);
                Ok(self.id_elim(meaning_ty, lit_m, subj_m, lit_eq_subj, comp_ev, body))
            }
            _ => Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport goal mismatch",
            )),
        }
    }

    pub(super) fn content_carrier(
        &mut self,
        alg: &ContentAlgebra,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&c) = self.tables.content_carriers.get(alg) {
            return Ok(c);
        }
        let p = self.interned_keyed(
            |s| &mut s.tables.content_parameters,
            alg.parameter.clone(),
            |s| Ok(s.type_zero),
        )?;
        let param = self.constant(p);
        let c = self.content_carrier_at(alg.kind, param, Level::Constant(0))?;
        self.tables.content_carriers.insert(alg.clone(), c);
        Ok(c)
    }

    pub(super) fn content_carrier_at(
        &mut self,
        kind: ContentAlgebraKind,
        param: TermHandle,
        level: Level,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let slot = usize::from(matches!(kind, ContentAlgebraKind::CountedQuantity));
        let decl = match self.tables.content_families[slot] {
            Some(d) => d,
            None => {
                let dom = self
                    .arena
                    .insert(Term::Sort(Sort::Type(Level::Parameter(0))));
                let ty = self.pi(dom, self.type_zero);
                let d = self.position()?;
                self.declarations.push(Declaration::assumption(1, ty));
                self.tables.content_families[slot] = Some(d);
                d
            }
        };
        let f = self.arena.insert(Term::Constant {
            declaration: decl,
            levels: vec![level],
        });
        Ok(self.app(f, param))
    }

    pub(super) fn content_term(
        &mut self,
        alg: &ContentAlgebra,
        term: &ContentTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let p = self.interned_keyed(
            |s| &mut s.tables.content_terms,
            (alg.clone(), term.clone()),
            |s| s.content_carrier(alg),
        )?;
        Ok(self.constant(p))
    }

    pub(super) fn integer_operation(
        &mut self,
        op: IntegerOperation,
    ) -> Result<u32, BoundedDenotationError> {
        let pos = self.interned_keyed(
            |s| &mut s.tables.integer_operations,
            op,
            |s| {
                let mut ty = match op {
                    #[cfg(test)]
                    IntegerOperation::TypedEqual(_) => s.two,
                    IntegerOperation::TypedValue(ty) => s.carrier(ScalarType::Integer(ty))?,
                    _ => s.integer_constant()?,
                };
                let dom = match op {
                    #[cfg(test)]
                    IntegerOperation::TypedEqual(ty) => s.carrier(ScalarType::Integer(ty))?,
                    IntegerOperation::MathematicalValue(ty) => {
                        s.carrier(ScalarType::Integer(ty))?
                    }
                    _ => s.integer_constant()?,
                };
                for _ in 0..op.arity() {
                    ty = s.pi(dom, ty);
                }
                Ok(ty)
            },
        )?;
        self.tables.integer_operation_by_decl.insert(pos, op);
        Ok(pos)
    }

    pub(super) fn apply_integer_operation(
        &mut self,
        op: IntegerOperation,
        l: TermHandle,
        r: Option<TermHandle>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let p = self.integer_operation(op)?;
        let f = self.constant(p);
        Ok(match r {
            Some(r) => self.arena.apply_binary(f, l, r),
            None => self.app(f, l),
        })
    }

    /// Integer theorem parameters bind their exact mathematical values. Map
    /// those same terms into the original computational type so abstracting a
    /// parameter also abstracts every occurrence of it in an identity.
    pub(super) fn typed_integer_value(
        &mut self,
        ty: IntegerType,
        subject: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let value = self.fixed_scalar_term(subject)?;
        self.apply_integer_operation(IntegerOperation::TypedValue(ty), value, None)
    }

    /// Apply one function to both ends of a proved identity by identity elimination.
    pub(super) fn map_integer_identity(
        &mut self,
        op: IntegerOperation,
        domain: TermHandle,
        codomain: TermHandle,
        left: TermHandle,
        right: TermHandle,
        proof: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let image = self.apply_integer_operation(op, left, None)?;
        let endpoint = self.var(1);
        let other = self.apply_integer_operation(op, endpoint, None)?;
        let body = self.id(codomain, image, other);
        let base = self.refl(codomain, image);
        Ok(self.id_elim(domain, left, right, proof, base, body))
    }

    /// A theorem binds its integer inputs together with their carrier bounds.
    /// A literal supplies those bounds by computation. Only those bounds
    /// license recovering the exact integer after conversion to a finite type.
    pub(super) fn integer_round_trip(
        &mut self,
        ty: IntegerType,
        subject: &ScalarTerm,
        value: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let mut arguments = vec![value];
        for (index, endpoint) in round_trip_endpoints(ty)?.into_iter().enumerate() {
            let Some(endpoint) = endpoint else {
                continue;
            };
            let lower = index == 0;
            let evidence = match subject {
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. } => {
                    self.carrier_bound(subject, lower, &ty)?.1
                }
                ScalarTerm::WideInteger { value, .. }
                    if lower && !value.is_negative() && endpoint.is_zero() =>
                {
                    self.positive_wide_lower_bound(value)?
                }
                literal @ ScalarTerm::Integer { .. }
                    if let Some((_, exact)) = literal.integer_value() =>
                {
                    let Some(endpoint) = ty.compact_literal(&endpoint) else {
                        return Ok(None);
                    };
                    let proof = if lower {
                        self.integer_le_numeral(endpoint, exact)?
                    } else {
                        self.integer_le_numeral(exact, endpoint)?
                    };
                    let Some(proof) = proof else {
                        return Ok(None);
                    };
                    proof
                }
                _ => return Ok(None),
            };
            arguments.push(evidence);
        }
        self.law(CoreLaw::IntegerValueRoundTrip(ty), &arguments)
            .map(Some)
    }

    /// Source predicates can spell a true comparison as an equality of exact
    /// numeric values. Construct the conversion over the same variables so
    /// that closing a theorem does not leave a subject-specific rule assumption.
    pub(super) fn numeric_comparison_evidence(
        &mut self,
        premise: &Proposition,
        goal: &Proposition,
        evidence: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (comparison, numeric, comparison_first) =
            if let Some(cmp) = equality_rules::true_integer_comparison(premise) {
                (cmp, goal, true)
            } else if let Some(cmp) = equality_rules::true_integer_comparison(goal) {
                (cmp, premise, false)
            } else {
                return Ok(None);
            };
        let (ty, left, right, truth_on_left) = comparison;
        let Proposition::Equal(x, y) = numeric else {
            return Ok(None);
        };
        if x != left
            || y != right
            || ty.is_address()
            || [x, y]
                .iter()
                .any(|t| t.scalar_type() != ScalarType::Integer(ty))
        {
            return Ok(None);
        }
        let (x, y) = (self.fixed_scalar_term(x)?, self.fixed_scalar_term(y)?);
        let (_, cmp) = self.integer_compare_ops()?;
        let int = self.integer_constant()?;
        let eq_bool = self.constant(cmp.int_eq_bool);
        let compared = self.arena.apply_binary(eq_bool, x, y);
        let numeric_identity = self.denote(numeric)?;
        let comparison_order = self.id(int, x, y);
        if !comparison_first {
            let Some(eq_int) =
                self.oriented_evidence(numeric_identity, comparison_order, evidence)?
            else {
                return Ok(None);
            };
            let to_bool = self.constant(cmp.int_eq_to_eq_bool_true);
            let applied = self.arena.apply_arguments(to_bool, &[x, y, eq_int]);
            return Ok(Some(if truth_on_left {
                self.symmetry(self.two, compared, self.two_one, applied)
            } else {
                applied
            }));
        }
        let evidence = if truth_on_left {
            self.symmetry(self.two, self.two_one, compared, evidence)
        } else {
            evidence
        };
        let to_eq = self.constant(cmp.int_eq_bool_true_to_eq);
        let numeric_proof = self.arena.apply_arguments(to_eq, &[x, y, evidence]);
        self.oriented_evidence(comparison_order, numeric_identity, numeric_proof)
    }

    /// Connect checked `int_eq_bool` equality with `DeclarationIdentity` on the
    /// integer carrier without relying on an assumed comparison law.
    pub(super) fn integer_comparison_evidence(
        &mut self,
        bridge: equality_rules::IntegerComparisonBridge<'_>,
        evidence: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let equality_rules::IntegerComparisonBridge {
            ty,
            left,
            right,
            comparison_first,
            truth_on_left,
        } = bridge;
        let (lx, ly) = (
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
        );
        let (_, cmp) = self.integer_compare_ops()?;
        let int = self.integer_constant()?;
        let carrier = self.carrier(ScalarType::Integer(ty))?;
        let encode = IntegerOperation::TypedValue(ty);
        let eq_bool = self.constant(cmp.int_eq_bool);
        let compared = self.arena.apply_binary(eq_bool, lx, ly);
        if comparison_first {
            let evidence = if truth_on_left {
                self.symmetry(self.two, self.two_one, compared, evidence)
            } else {
                evidence
            };
            let to_eq = self.constant(cmp.int_eq_bool_true_to_eq);
            let eq_int = self.arena.apply_arguments(to_eq, &[lx, ly, evidence]);
            return self.map_integer_identity(encode, int, carrier, lx, ly, eq_int);
        }
        let (Some(round_x), Some(round_y)) = (
            self.integer_round_trip(ty, left, lx)?,
            self.integer_round_trip(ty, right, ly)?,
        ) else {
            return Err(BoundedDenotationError::Unsupported(
                "integer comparison identity round trip",
            ));
        };
        let (tx, ty_y) = (
            self.apply_integer_operation(encode, lx, None)?,
            self.apply_integer_operation(encode, ly, None)?,
        );
        let decode = IntegerOperation::MathematicalValue(ty);
        let exact = self.map_integer_identity(decode, carrier, int, tx, ty_y, evidence)?;
        let (dx, dy) = (
            self.apply_integer_operation(decode, tx, None)?,
            self.apply_integer_operation(decode, ty_y, None)?,
        );
        let x_to_dx = self.symmetry(int, dx, lx, round_x);
        let x_to_dy = self.transitivity(int, lx, dx, dy, x_to_dx, exact);
        let eq_int = self.transitivity(int, lx, dy, ly, x_to_dy, round_y);
        let to_bool = self.constant(cmp.int_eq_to_eq_bool_true);
        let applied = self.arena.apply_arguments(to_bool, &[lx, ly, eq_int]);
        Ok(if truth_on_left {
            self.symmetry(self.two, compared, self.two_one, applied)
        } else {
            applied
        })
    }

    pub(super) fn integer_relation_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (kind, l, r) = match term {
            ScalarTerm::IntegerEqual { left, right, .. } => (RelOp::Eq, left, right),
            ScalarTerm::IntegerLessThan { left, right, .. } => (RelOp::Lt, left, right),
            ScalarTerm::IntegerLessOrEqual { left, right, .. } => (RelOp::Le, left, right),
            _ => return Ok(None),
        };
        let (lt, rt) = (self.fixed_scalar_term(l)?, self.fixed_scalar_term(r)?);
        let (_, cmp) = self.integer_compare_ops()?;
        let decl = match kind {
            RelOp::Eq => cmp.int_eq_bool,
            RelOp::Lt => cmp.int_lt_bool,
            RelOp::Le => cmp.int_le_bool,
        };
        let head = self.constant(decl);
        Ok(Some(self.arena.apply_binary(head, lt, rt)))
    }

    /// Denote an indexed `StructuralRead` as an applied function over its denoted
    /// index terms so equality transport rewrites indices by kernel `IdElim`.
    pub(super) fn indexed_structural_read(
        &mut self,
        term: &ScalarTerm,
        codomain: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        } = term
        else {
            return Ok(None);
        };
        let mut shape = Vec::with_capacity(path.len());
        let mut indices = Vec::new();
        for step in path {
            match step {
                semantic_vocabulary::ScalarReadProjection::Static(seg) => {
                    shape.push(IndexedReadStep::Static(*seg));
                }
                semantic_vocabulary::ScalarReadProjection::Referent => {
                    shape.push(IndexedReadStep::Referent);
                }
                semantic_vocabulary::ScalarReadProjection::Extent => {
                    shape.push(IndexedReadStep::Extent);
                }
                semantic_vocabulary::ScalarReadProjection::Alignment => {
                    shape.push(IndexedReadStep::Alignment);
                }
                semantic_vocabulary::ScalarReadProjection::Index(idx) => {
                    shape.push(IndexedReadStep::Index);
                    indices.push(idx);
                }
            }
        }
        if indices.is_empty() {
            return Ok(None);
        }
        let mut args = Vec::with_capacity(indices.len());
        for idx in indices {
            if idx.scalar_type().as_integer().is_some() {
                args.push(self.fixed_scalar_term(idx)?);
            } else {
                return Ok(None);
            }
        }
        let int = self.integer_constant()?;
        let arity = args.len();
        let pos = self.interned_keyed(
            |s| &mut s.tables.indexed_reads,
            (*root, *scalar_type, shape),
            |s| {
                let mut ty = codomain;
                for _ in 0..arity {
                    ty = s.pi(int, ty);
                }
                Ok(ty)
            },
        )?;
        let head = self.constant(pos);
        Ok(Some(self.arena.apply_arguments(head, &args)))
    }

    pub(super) fn math_term(
        &mut self,
        term: &IntegerMathTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        fn is_compositional_closed(term: &IntegerMathTerm) -> bool {
            match term {
                IntegerMathTerm::IntegerLiteral(_) => true,
                IntegerMathTerm::Embed(inner) => !contains_opaque_integer_op(inner),
                IntegerMathTerm::Add(l, r)
                | IntegerMathTerm::Subtract(l, r)
                | IntegerMathTerm::Multiply(l, r) => {
                    is_compositional_closed(l) && is_compositional_closed(r)
                }
                IntegerMathTerm::ShiftLeft { value, count } => {
                    is_compositional_closed(value) && is_compositional_closed(count)
                }
                _ => false,
            }
        }
        if let IntegerMathTerm::Embed(inner) = term {
            return self.fixed_scalar_term(inner);
        }
        let closed_val = if is_compositional_closed(term) {
            eval_closed_math(term)?
        } else {
            None
        };
        let key = match closed_val {
            Some(v) => MathTermKey::Closed(v),
            None => {
                let bin = match term {
                    IntegerMathTerm::Add(l, r) => Some((BinaryOp::Add, l, r)),
                    IntegerMathTerm::Subtract(l, r) => Some((BinaryOp::Sub, l, r)),
                    IntegerMathTerm::Multiply(l, r) => Some((BinaryOp::Mul, l, r)),
                    _ => None,
                };
                if let Some((op, l, r)) = bin
                    && ClosedIntegerEvaluator::default().evaluate_closed(l).is_ok()
                    && ClosedIntegerEvaluator::default().evaluate_closed(r).is_ok()
                {
                    let (lt, rt) = (self.math_term(l)?, self.math_term(r)?);
                    return self.binary_terms(op, lt, rt);
                }
                match term {
                    IntegerMathTerm::Quotient(l, r)
                        if ClosedIntegerEvaluator::default().evaluate_closed(l).is_ok()
                            && ClosedIntegerEvaluator::default().evaluate_closed(r).is_ok() =>
                    {
                        let (lt, rt) = (self.math_term(l)?, self.math_term(r)?);
                        return self.int_quot_terms(lt, rt);
                    }
                    IntegerMathTerm::Remainder(l, r)
                        if ClosedIntegerEvaluator::default().evaluate_closed(l).is_ok()
                            && ClosedIntegerEvaluator::default().evaluate_closed(r).is_ok() =>
                    {
                        let (lt, rt) = (self.math_term(l)?, self.math_term(r)?);
                        return self.int_rem_terms(lt, rt);
                    }
                    IntegerMathTerm::ShiftLeft { value, count }
                        if self
                            .tables
                            .integer
                            .is_none_or(|_| self.tables.integer_theory.core().is_some())
                            && ClosedIntegerEvaluator::default()
                                .evaluate_closed(value)
                                .is_ok()
                            && ClosedIntegerEvaluator::default()
                                .evaluate_closed(count)
                                .is_ok() =>
                    {
                        let count_t = self.math_term(count)?;
                        let pow = self.pow2_term(count_t)?;
                        if is_compositional_closed(value)
                            && eval_closed_math(value)? == Some(BigInt::from_u64(1))
                        {
                            return Ok(pow);
                        }
                        let value_t = self.math_term(value)?;
                        return self.binary_terms(BinaryOp::Mul, value_t, pow);
                    }
                    _ => {}
                }
                MathTermKey::Open(term.clone())
            }
        };
        self.intern_math_term(key)
    }

    pub(super) fn math_literal(
        &mut self,
        value: BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.intern_math_term(MathTermKey::Closed(value))
    }

    pub(super) fn intern_math_term(
        &mut self,
        key: MathTermKey,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&p) = self.tables.math_terms.get(&key) {
            return Ok(self.constant(p));
        }
        // A computational literal can be cited in an unsigned range proof,
        // which needs its binary constructors. Larger results of closed
        // mathematical evaluation already carry their exact value in the
        // key; an equality between them can close by reflexivity in constant
        // signature space.
        if let MathTermKey::Closed(v) = &key
            && closed_predicates::PredicateBudget::admits_literal_bits(v.bit_length())
        {
            let p = self.binary_digits(v.is_negative(), magnitude_bits(v))?;
            self.record_closed_math_value(p, v.clone());
            self.tables.math_terms.insert(key, p);
            return Ok(self.constant(p));
        }
        let ty = self.integer_constant()?;
        let p = self.position()?;
        self.declarations.push(Declaration::assumption(0, ty));
        if let MathTermKey::Closed(v) = &key {
            self.record_closed_math_value(p, v.clone());
        }
        self.tables.math_terms.insert(key, p);
        Ok(self.constant(p))
    }

    pub(super) fn fixed_scalar_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum Pending<'a> {
            Unary(IntegerOperation),
            Left(Option<BinaryOp>, Option<IntegerOperation>, &'a ScalarTerm),
            LeftClampSub(&'a ScalarTerm),
            LeftClampRange(BinaryOp, IntegerType, &'a ScalarTerm),
            LeftWrapRange(BinaryOp, IntegerType, &'a ScalarTerm),
            LeftQuot(&'a ScalarTerm),
            LeftWrapQuot(IntegerType, &'a ScalarTerm),
            LeftClampQuot(IntegerType, &'a ScalarTerm),
            LeftRem(&'a ScalarTerm),
            LeftBitAnd(&'a ScalarTerm),
            LeftBitOr(&'a ScalarTerm),
            LeftExactShl(&'a ScalarTerm),
            LeftExactShr(&'a ScalarTerm),
            LeftWrapShl(IntegerType, &'a ScalarTerm),
            LeftWrapShr(IntegerType, &'a ScalarTerm),
            Right(Option<BinaryOp>, Option<IntegerOperation>, TermHandle),
            RightClampSub(TermHandle),
            RightClampRange(BinaryOp, IntegerType, TermHandle),
            RightWrapRange(BinaryOp, IntegerType, TermHandle),
            RightQuot(TermHandle),
            RightWrapQuot(IntegerType, TermHandle),
            RightClampQuot(IntegerType, TermHandle),
            RightRem(TermHandle),
            RightBitAnd(TermHandle),
            RightBitOr(TermHandle),
            RightExactShl(TermHandle),
            RightExactShr(TermHandle),
            RightWrapShl(IntegerType, TermHandle),
            RightWrapShr(IntegerType, TermHandle),
        }
        let (mut pending, mut cur) = (Vec::new(), term);
        'enter: loop {
            // An embedded closed scalar must denote the same numeral as its
            // value in mathematical integer arithmetic, at every width. Keep
            // any scalar expression containing an opaque bitwise, division, or
            // remainder subterm compositional so equality transport rewrites
            // its operands by kernel `IdElim`.
            let mut val = if !contains_opaque_integer_op(cur)
                && let Some((_, value)) = cur.integer_big()
            {
                self.math_literal(value)?
            } else {
                match cur {
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(src),
                    } => self.math_term(&IntegerMathTerm::MathValue {
                        source_type: *src,
                        value: *id,
                    })?,
                    ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Add), None, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Sub), None, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.sign() == IntegerSign::Unsigned => {
                        pending.push(Pending::LeftClampSub(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Add, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Sub, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Mul, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Add, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Sub, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Mul, *scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Mul), None, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerDivide { left, right, .. } => {
                        pending.push(Pending::LeftQuot(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    }
                    | ScalarTerm::SaturatingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.sign() == IntegerSign::Unsigned => {
                        pending.push(Pending::LeftQuot(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational()
                        && scalar_type.bits().is_some()
                        && scalar_type.sign() == IntegerSign::Signed =>
                    {
                        pending.push(Pending::LeftWrapQuot(*scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational()
                        && scalar_type.bits().is_some()
                        && scalar_type.sign() == IntegerSign::Signed =>
                    {
                        pending.push(Pending::LeftClampQuot(*scalar_type, right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerRemainder { left, right, .. }
                    | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                    | ScalarTerm::SaturatingIntegerRemainder { left, right, .. } => {
                        pending.push(Pending::LeftRem(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
                        pending.push(Pending::LeftBitAnd(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::IntegerBitwiseOr { left, right, .. } => {
                        pending.push(Pending::LeftBitOr(right));
                        cur = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerShiftLeft { value, count, .. } => {
                        pending.push(Pending::LeftExactShl(count));
                        cur = value;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                        pending.push(Pending::LeftExactShr(count));
                        cur = value;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerShiftLeft {
                        value_type,
                        value,
                        count,
                        ..
                    } if value_type.is_computational()
                        && value_type.bits().is_some_and(|b| b > 0) =>
                    {
                        pending.push(Pending::LeftWrapShl(*value_type, count));
                        cur = value;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerShiftRight {
                        value_type,
                        value,
                        count,
                        ..
                    } if value_type.is_computational()
                        && value_type.bits().is_some_and(|b| b > 0) =>
                    {
                        pending.push(Pending::LeftWrapShr(*value_type, count));
                        cur = value;
                        continue 'enter;
                    }
                    _ => {
                        if let Some((op, l, r)) = IntegerOperation::from_scalar_term(cur) {
                            match r {
                                Some(r) => pending.push(Pending::Left(None, Some(op), r)),
                                None => pending.push(Pending::Unary(op)),
                            }
                            cur = l;
                            continue 'enter;
                        }
                        if let Some(read) = self.data_payload_read(cur)? {
                            read
                        } else if let Some(indexed) = {
                            let int = self.integer_constant()?;
                            self.indexed_structural_read(cur, int)?
                        } {
                            indexed
                        } else {
                            let p = self.interned_keyed(
                                |s| &mut s.tables.scalar_integer_terms,
                                cur.clone(),
                                Self::integer_constant,
                            )?;
                            self.constant(p)
                        }
                    }
                }
            };
            loop {
                match pending.pop() {
                    Some(Pending::Unary(op)) => {
                        val = self.apply_integer_operation(op, val, None)?
                    }
                    Some(Pending::Left(b, p, r)) => {
                        pending.push(Pending::Right(b, p, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftClampSub(r)) => {
                        pending.push(Pending::RightClampSub(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftClampRange(op, ty, r)) => {
                        pending.push(Pending::RightClampRange(op, ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftWrapRange(op, ty, r)) => {
                        pending.push(Pending::RightWrapRange(op, ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftQuot(r)) => {
                        pending.push(Pending::RightQuot(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftWrapQuot(ty, r)) => {
                        pending.push(Pending::RightWrapQuot(ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftClampQuot(ty, r)) => {
                        pending.push(Pending::RightClampQuot(ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftRem(r)) => {
                        pending.push(Pending::RightRem(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftBitAnd(r)) => {
                        pending.push(Pending::RightBitAnd(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftBitOr(r)) => {
                        pending.push(Pending::RightBitOr(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftExactShl(r)) => {
                        pending.push(Pending::RightExactShl(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftExactShr(r)) => {
                        pending.push(Pending::RightExactShr(val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftWrapShl(ty, r)) => {
                        pending.push(Pending::RightWrapShl(ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::LeftWrapShr(ty, r)) => {
                        pending.push(Pending::RightWrapShr(ty, val));
                        cur = r;
                        continue 'enter;
                    }
                    Some(Pending::Right(Some(b), None, l)) => val = self.binary_terms(b, l, val)?,
                    Some(Pending::Right(None, Some(p), l)) => {
                        val = self.apply_integer_operation(p, l, Some(val))?
                    }
                    Some(Pending::RightClampSub(l)) => {
                        let diff = self.binary_terms(BinaryOp::Sub, l, val)?;
                        val = self.clamp_nonneg_term(diff)?;
                    }
                    Some(Pending::RightClampRange(op, ty, l)) => {
                        let raw = self.binary_terms(op, l, val)?;
                        let lo = ty.minimum_big().expect("fixed-width minimum");
                        let hi = ty.maximum_big().expect("fixed-width maximum");
                        let lo_t = self.math_literal(lo)?;
                        let hi_t = self.math_literal(hi)?;
                        val = self.clamp_range_term(lo_t, hi_t, raw)?;
                    }
                    Some(Pending::RightWrapRange(op, ty, l)) => {
                        let raw = self.binary_terms(op, l, val)?;
                        let lo = ty.minimum_big().expect("fixed-width minimum");
                        let hi = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        val = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Some(Pending::RightWrapQuot(ty, l)) => {
                        let raw = self.int_quot_terms(l, val)?;
                        let lo = ty.minimum_big().expect("fixed-width minimum");
                        let hi = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        val = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Some(Pending::RightClampQuot(ty, l)) => {
                        let raw = self.int_quot_terms(l, val)?;
                        let lo = ty.minimum_big().expect("fixed-width minimum");
                        let hi = ty.maximum_big().expect("fixed-width maximum");
                        let lo_t = self.math_literal(lo)?;
                        let hi_t = self.math_literal(hi)?;
                        val = self.clamp_range_term(lo_t, hi_t, raw)?;
                    }
                    Some(Pending::RightQuot(l)) => val = self.int_quot_terms(l, val)?,
                    Some(Pending::RightRem(l)) => val = self.int_rem_terms(l, val)?,
                    Some(Pending::RightBitAnd(l)) => val = self.int_and_terms(l, val)?,
                    Some(Pending::RightBitOr(l)) => val = self.int_or_terms(l, val)?,
                    Some(Pending::RightExactShl(l)) => {
                        let pow = self.pow2_term(val)?;
                        val = self.binary_terms(BinaryOp::Mul, l, pow)?;
                    }
                    Some(Pending::RightExactShr(l)) => {
                        let pow = self.pow2_term(val)?;
                        val = self.floor_div_term(l, pow)?;
                    }
                    Some(Pending::RightWrapShl(ty, l)) => {
                        let bits = ty.bits().expect("fixed-width bits");
                        let zero_t = self.math_literal(BigInt::from(0u64))?;
                        let width_t = self.math_literal(BigInt::from(u64::from(bits)))?;
                        let masked = self.wrap_range_term(zero_t, width_t, val)?;
                        let pow = self.pow2_term(masked)?;
                        let raw = self.binary_terms(BinaryOp::Mul, l, pow)?;
                        let lo = ty.minimum_big().expect("fixed-width minimum");
                        let hi = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        val = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Some(Pending::RightWrapShr(ty, l)) => {
                        let bits = ty.bits().expect("fixed-width bits");
                        let zero_t = self.math_literal(BigInt::from(0u64))?;
                        let width_t = self.math_literal(BigInt::from(u64::from(bits)))?;
                        let masked = self.wrap_range_term(zero_t, width_t, val)?;
                        let pow = self.pow2_term(masked)?;
                        val = self.floor_div_term(l, pow)?;
                    }
                    Some(Pending::Right(..)) => unreachable!(),
                    None => return Ok(val),
                }
            }
        }
    }

    pub(super) fn integer_scalar_relation(
        &mut self,
        prop: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (l, r) = match prop {
            semantic_vocabulary::ordered_comparison_operands!(l, r) => (l, r),
            _ => return Ok(None),
        };
        // Comparing an address compares its embedded numeric value, including when
        // the certificate restates one endpoint in mathematical integers.
        if l.scalar_type().as_integer().is_none() || r.scalar_type() != l.scalar_type() {
            return Ok(None);
        }
        let (lt, rt) = (self.fixed_scalar_term(l)?, self.fixed_scalar_term(r)?);
        Ok(Some(if matches!(prop, Proposition::Equal(..)) {
            let int = self.integer_constant()?;
            self.id(int, lt, rt)
        } else {
            self.order_term(matches!(prop, Proposition::LessThan(..)), lt, rt)?
        }))
    }

    pub(super) fn denote(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        logical::denote(self, prop)
    }

    pub(super) fn denote_leaf(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        Ok(match prop {
            Proposition::Truth => self.id(self.two, self.two_zero, self.two_zero),
            Proposition::Falsehood => self.id(self.two, self.two_zero, self.two_one),
            Proposition::Equal(..) | Proposition::LessThan(..) | Proposition::LessOrEqual(..) => {
                if let Some(lifted) = lift_fixed_integer_relation(prop) {
                    self.denote(&lifted)?
                } else if let Some(d) = self.integer_scalar_relation(prop)? {
                    d
                } else if let Proposition::Equal(l, r) = prop {
                    let (ty, lt, rt) = (
                        self.carrier(l.scalar_type())?,
                        self.scalar_term(l)?,
                        self.scalar_term(r)?,
                    );
                    self.id(ty, lt, rt)
                } else {
                    self.atom(prop)?
                }
            }
            Proposition::IntegerMathEqual(l, r) => {
                let (lt, rt, int) = (
                    self.math_term(l)?,
                    self.math_term(r)?,
                    self.integer_constant()?,
                );
                self.id(int, lt, rt)
            }
            Proposition::IntegerMathLessThan(l, r) => {
                let (lt, rt) = (self.math_term(l)?, self.math_term(r)?);
                self.order_term(true, lt, rt)?
            }
            Proposition::IntegerMathLessOrEqual(l, r) => {
                let (lt, rt) = (self.math_term(l)?, self.math_term(r)?);
                self.order_term(false, lt, rt)?
            }
            Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. } => unreachable!(),

            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                match self.float_meaning_identity(clause)? {
                    Some(identity) => identity,
                    None => self.atom(prop)?,
                }
            }
            // IEEE-754 comparisons are decidable Booleans (`Two`), and each
            // negated comparison kind is the exact logical complement of its
            // positive partner (even for NaN). Denoting both through one
            // `Two`-valued predicate lets `PredicateDenotation` derive both
            // directions of `not P <-> complement(P)` constructively via
            // `case_two` without a `rule_instance` fallback.
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let (canonical_kind, expected_bit) = match kind {
                    IeeeFloatComparisonKind::Equal
                    | IeeeFloatComparisonKind::LessThan
                    | IeeeFloatComparisonKind::LessOrEqual => (*kind, self.two_one),
                    IeeeFloatComparisonKind::NotEqual
                    | IeeeFloatComparisonKind::NotLessThan
                    | IeeeFloatComparisonKind::NotLessOrEqual => (kind.negated(), self.two_zero),
                };
                let pos = self.ieee_comparison_decl(*format, canonical_kind)?;
                let compare = self.constant(pos);
                let left = self.projected_float(left)?;
                let right = self.projected_float(right)?;
                let result = self.arena.apply_arguments(compare, &[left, right]);
                self.id(self.two, result, expected_bit)
            }
            Proposition::IntegerIeeeFloatExact { source, target } => {
                let pos = self.integer_float_exact_predicate(*target)?;
                let exact = self.constant(pos);
                let source = self.fixed_scalar_term(source)?;
                self.app(exact, source)
            }
            Proposition::IeeeFloatIntegerExact { source, target } => {
                let Some(format) = source.scalar_type().as_ieee_float() else {
                    return self.atom(prop);
                };
                let pos = self.float_integer_exact_predicate(format, *target)?;
                let exact = self.constant(pos);
                let projected = self.projected_float(source)?;
                self.app(exact, projected)
            }
            Proposition::ContentConservation(c) => {
                let (ty, l, r) = (
                    self.content_carrier(c.algebra())?,
                    self.content_term(c.algebra(), c.left())?,
                    self.content_term(c.algebra(), c.right())?,
                );
                self.id(ty, l, r)
            }
            atomic => {
                if let Proposition::DeclarationIdentity(identity) = atomic
                    && let Some((ty, left, right)) = identity.integer_subjects()
                {
                    let carrier = self.carrier(ScalarType::Integer(ty))?;
                    let left = self.typed_integer_value(ty, left)?;
                    let right = self.typed_integer_value(ty, right)?;
                    self.id(carrier, left, right)
                } else if let Some(test) = self.data_case_test(atomic)? {
                    test
                } else if let Some(identity) = self.data_identity(atomic)? {
                    identity
                } else if let Proposition::DeclarationIdentity(identity) = atomic
                    && let Some(term) = self.declaration_identity_with_scalars(identity)?
                {
                    term
                } else {
                    self.atom(atomic)?
                }
            }
        })
    }

    /// Denotes a `DeclarationIdentity` that carries `ClauseOperand::Scalar`
    /// operands as an uninterpreted predicate applied to each denoted scalar
    /// argument, so `ValueEqualityTransport` can rewrite those arguments via
    /// kernel identity elimination (`J`) without any extra axioms.
    fn declaration_identity_with_scalars(
        &mut self,
        identity: &semantic_vocabulary::ClauseIdentity,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let mut skeleton_values = Vec::with_capacity(identity.values.len());
        let mut carriers = Vec::new();
        let mut args = Vec::new();
        for value in &identity.values {
            if let semantic_vocabulary::ClauseOperand::Scalar(term) = &value.operand {
                let refl = self.denote(&Proposition::Equal(term.clone(), term.clone()))?;
                let Some((carrier, arg, _)) = self.identity_parts(refl) else {
                    return Ok(None);
                };
                carriers.push(carrier);
                args.push(arg);
                skeleton_values.push((value.carrier, None));
            } else {
                skeleton_values.push((value.carrier, Some(value.operand.clone())));
            }
        }
        if args.is_empty() {
            return Ok(None);
        }
        let key = DeclarationIdentityKey {
            values: skeleton_values,
            left: identity.left,
            right: identity.right,
            carriers: carriers.clone(),
        };
        let pos = self.interned_keyed(
            |s| &mut s.tables.declaration_identity_predicates,
            key,
            |s| {
                let mut ty = s.type_zero;
                for &carrier in carriers.iter().rev() {
                    ty = s.pi(carrier, ty);
                }
                Ok(ty)
            },
        )?;
        let head = self.constant(pos);
        Ok(Some(self.arena.apply_arguments(head, &args)))
    }

    pub(super) fn conjunction_terms(&mut self, mut ms: Vec<TermHandle>) -> TermHandle {
        let mut tail = ms.pop().expect("arity >= 2");
        while let Some(d) = ms.pop() {
            tail = self.sigma(d, tail);
        }
        tail
    }

    pub(super) fn disjunction(
        &mut self,
        ds: &[Proposition],
    ) -> Result<TermHandle, BoundedDenotationError> {
        if ds.len() < 2 {
            return Err(BoundedDenotationError::Certificate(
                ProofError::RuleConclusionMismatch("disjunction arity"),
            ));
        }
        let terms = ds
            .iter()
            .map(|d| self.denote(d))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.disjunction_terms(terms))
    }

    pub(super) fn disjunction_terms(&mut self, mut ms: Vec<TermHandle>) -> TermHandle {
        let mut tail = ms.pop().expect("arity >= 2");
        while let Some(f) = ms.pop() {
            tail = self.tagged_sum(f, tail);
        }
        tail
    }

    pub(super) fn decision(
        &mut self,
        ty: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let p = self.interned_keyed(|s| &mut s.decisions, ty, |_| Ok(ty))?;
        Ok(self.constant(p))
    }

    /// Defines `exact(target) : Int -> Type0` in the mathematical kernel as the
    /// exact IEEE-754 integer representability witness:
    /// `Σ(s : Int). Σ(e : Int). 0 <= e × s * 2^e = n × -2^p <= s <= 2^p × -2^(e_max+1) < n < 2^(e_max+1)`.
    pub(super) fn integer_float_exact_predicate(
        &mut self,
        target: IeeeFloatFormat,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&pos) = self.tables.integer_float_exact.get(&target) {
            return Ok(pos);
        }
        let (precision, maximum_exponent) = match target {
            IeeeFloatFormat::Binary32 => (24u64, 127u64),
            IeeeFloatFormat::Binary64 => (53u64, 1023u64),
        };
        let (core, _, _, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let int_le = self.constant(core.int_le);
        let int_lt = self.constant(core.int_lt);
        let int_mul = self.constant(core.int_mul);
        let int_neg = self.constant(core.int_neg);
        let int_pow2 = self.constant(pow2.int_pow2);

        let zero = self.binary_term(false, 0)?;
        let p_big = BigInt::from_u64(1).shl_bits(precision as usize);
        let p_bound = self.math_literal(p_big.clone())?;
        let neg_p_bound = self.math_literal(p_big.negate())?;
        let exp_limit = self.math_literal(BigInt::from_u64(maximum_exponent + 1))?;
        let exp_bound = self.app(int_pow2, exp_limit);
        let neg_exp_bound = self.app(int_neg, exp_bound);

        let n7 = self.var(7);
        let c6 = self.arena.apply_binary(int_lt, n7, exp_bound);

        let n6 = self.var(6);
        let c5 = self.arena.apply_binary(int_lt, neg_exp_bound, n6);
        let t5 = self.sigma(c5, c6);

        let s4 = self.var(4);
        let c4 = self.arena.apply_binary(int_le, s4, p_bound);
        let t4 = self.sigma(c4, t5);

        let s3 = self.var(3);
        let c3 = self.arena.apply_binary(int_le, neg_p_bound, s3);
        let t3 = self.sigma(c3, t4);

        let n3 = self.var(3);
        let s2 = self.var(2);
        let e1 = self.var(1);
        let pow2_e1 = self.app(int_pow2, e1);
        let prod = self.arena.apply_binary(int_mul, s2, pow2_e1);
        let c2 = self.id(int, prod, n3);
        let t2 = self.sigma(c2, t3);

        let e0 = self.var(0);
        let c1 = self.arena.apply_binary(int_le, zero, e0);
        let t1 = self.sigma(c1, t2);

        let sig_e = self.sigma(int, t1);
        let sig_s = self.sigma(int, sig_e);
        let body = self.lam(int, sig_s);
        let ty = self.pi(int, self.type_zero);

        let pos = self.position()?;
        self.declarations.push(Declaration::definition(0, ty, body));
        self.tables.integer_float_exact.insert(target, pos);
        Ok(pos)
    }

    pub(super) fn carrier_bound(
        &mut self,
        op: &ScalarTerm,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<(ScalarTerm, TermHandle), BoundedDenotationError> {
        let v = if lower {
            ity.minimum_big()
        } else {
            ity.maximum_big()
        }
        .ok_or(BoundedDenotationError::Unsupported(
            "the requested integer endpoint is not a known literal",
        ))?;
        let ep = ScalarTerm::integer_literal(*ity, v).expect("carrier endpoint is representable");
        let p = self.interned_keyed(
            |s| &mut s.tables.carrier_bounds,
            (op.clone(), lower),
            |s| {
                let prop = if lower {
                    Proposition::LessOrEqual(ep.clone(), op.clone())
                } else {
                    Proposition::LessOrEqual(op.clone(), ep.clone())
                };
                s.denote(&prop)
            },
        )?;
        Ok((ep, self.constant(p)))
    }
}

fn contains_opaque_integer_op(term: &ScalarTerm) -> bool {
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        match cur {
            ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. } => return true,
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => stack.push(operand),
            ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
            | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
            | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
            | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                stack.push(value);
                stack.push(count);
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. }
            | ScalarTerm::ExactIntegerSubtract { left, right, .. }
            | ScalarTerm::ExactIntegerMultiply { left, right, .. }
            | ScalarTerm::WrappingIntegerAdd { left, right, .. }
            | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
            | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
            | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
            | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
            | ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
            _ => {}
        }
    }
    false
}

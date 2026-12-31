// Arithmetic model tests that check every assumed integer law (and its weakened negative twin) against computed values.
//
// The integer model's laws are assumptions the kernel believes without a proof
// (`kernel_metatheory.md`, "Assumed laws of the integer model"). We read the
// exact declared type `Denotation::law` hands the kernel and evaluate it over:
// - integers in `-8..=8` (signs and zero on every side),
// - every value of 4-bit carriers (and 8-bit carriers for two-variable division
//   laws) using `IntegerType::exact_div`, skipping assignments the carrier refuses,
// - every value of the source carrier for widening and exact cast laws.
// Each law with premises is re-checked with one premise weakened to `Empty -> Empty`
// at a time so missing side conditions fail; premise-free laws pair with wrong twins.

use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

use super::{
    ArithKind, ArithPolicy, BinaryOp, CORE_LAW_FORMULAS, CoreLaw, Denotation, IntegerOperation,
    NumeralCtor, ShiftOp, Term, TermHandle, UnaryOp,
};

const WINDOW: std::ops::RangeInclusive<i128> = -8..=8;

/// Every law the integer model can declare. The match in `family` lists each
/// `CoreLaw` variant, so a new law does not compile until it is placed here.
fn every_law() -> Vec<CoreLaw> {
    let mut laws: Vec<CoreLaw> = CORE_LAW_FORMULAS.iter().map(|&(law, ..)| law).collect();
    laws.push(CoreLaw::LtIrrefl);
    laws.push(CoreLaw::DivisorCaseSplit);
    for ty in division_carriers() {
        laws.push(CoreLaw::IntegerValueRoundTrip(ty));
        for comparison_first in [false, true] {
            laws.push(CoreLaw::IntegerComparison {
                ty,
                comparison_first,
            });
        }
        for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
            laws.push(CoreLaw::DivBound {
                ty,
                lower: a,
                positive: b,
            });
            laws.push(CoreLaw::QuotBound {
                ty,
                upper: a,
                positive: b,
            });
        }
    }
    laws.extend(cast_operations().into_iter().map(CoreLaw::CastId));
    laws.extend(
        exact_binary_operations()
            .into_iter()
            .map(CoreLaw::ExactOperationId),
    );
    for &law in &laws {
        let _ = family(law);
    }
    laws
}

#[derive(Debug, PartialEq, Eq)]
enum Family {
    Formula,
    Irreflexive,
    CaseSplit,
    Division(IntegerType),
    Comparison(IntegerType),
    Cast(IntegerOperation),
    ExactOperation(IntegerOperation),
}

fn family(law: CoreLaw) -> Family {
    use CoreLaw as L;
    match law {
        L::EqToLe
        | L::LtToLe
        | L::LeTrans
        | L::LtTrans
        | L::LtLeTrans
        | L::LeLtTrans
        | L::LtSubstLeft
        | L::LtSubstRight
        | L::LeSubstLeft
        | L::LeSubstRight
        | L::DoubleZero
        | L::NegateZero
        | L::EvenBeforeOdd
        | L::OddBeforeNextEven
        | L::NegateOrder
        | L::AddMonotone
        | L::AddCancelSub
        | L::AddMonotoneBoth
        | L::AddZeroRight
        | L::AddZeroLeft
        | L::SubZero
        | L::SubAntitone
        | L::SubSelfZero
        | L::SubLeAntitone
        | L::SubCancelAddLeft
        | L::SubCancelAddRight
        | L::SubMonotoneAntitone
        | L::MulDistributeAdd
        | L::MulMonotonePos
        | L::MulAntitoneNeg
        | L::AddRightInv
        | L::SubRightInv
        | L::LeAntisym => Family::Formula,
        L::LtIrrefl => Family::Irreflexive,
        L::DivisorCaseSplit => Family::CaseSplit,
        L::DivBound { ty, .. } | L::QuotBound { ty, .. } => Family::Division(ty),
        L::CastId(op) => Family::Cast(op),
        L::ExactOperationId(op) => Family::ExactOperation(op),
        L::IntegerComparison { ty, .. } | L::IntegerValueRoundTrip(ty) => Family::Comparison(ty),
    }
}

fn int_ty(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).expect("closed integer width")
}

/// Small carriers whose every value the division laws are evaluated at.
fn division_carriers() -> [IntegerType; 4] {
    [
        int_ty(IntegerSign::Signed, 4),
        int_ty(IntegerSign::Unsigned, 4),
        int_ty(IntegerSign::Signed, 8),
        int_ty(IntegerSign::Unsigned, 8),
    ]
}

/// The cast laws are declared only for widening and exact casts
/// (the cast chain in `bounded_denotation.rs` builds no other edge).
fn cast_operations() -> Vec<IntegerOperation> {
    let (i4, u4, i8, u8) = (
        int_ty(IntegerSign::Signed, 4),
        int_ty(IntegerSign::Unsigned, 4),
        int_ty(IntegerSign::Signed, 8),
        int_ty(IntegerSign::Unsigned, 8),
    );
    vec![
        IntegerOperation::Unary(UnaryOp::Widen(i8), i4),
        IntegerOperation::Unary(UnaryOp::Widen(i8), u4),
        IntegerOperation::Unary(UnaryOp::Widen(u8), u4),
        IntegerOperation::Unary(UnaryOp::ExactCast(u4), i8),
        IntegerOperation::Unary(UnaryOp::ExactCast(i4), u8),
        IntegerOperation::Unary(UnaryOp::ExactCast(i8), u8),
    ]
}

fn exact_binary_operations() -> Vec<IntegerOperation> {
    let (i4, u4) = (
        int_ty(IntegerSign::Signed, 4),
        int_ty(IntegerSign::Unsigned, 4),
    );
    vec![
        IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, i4),
        IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, u4),
        IntegerOperation::Arith(ArithPolicy::Wrapping, ArithKind::Div, u4),
        IntegerOperation::Arith(ArithPolicy::Saturating, ArithKind::Div, u4),
        IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Rem, i4),
        IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Rem, u4),
        IntegerOperation::Arith(ArithPolicy::Wrapping, ArithKind::Rem, i4),
        IntegerOperation::Arith(ArithPolicy::Wrapping, ArithKind::Rem, u4),
        IntegerOperation::Arith(ArithPolicy::Saturating, ArithKind::Rem, i4),
        IntegerOperation::Arith(ArithPolicy::Saturating, ArithKind::Rem, u4),
        IntegerOperation::Shift(ShiftOp::ExactShl, i4, u4),
        IntegerOperation::Shift(ShiftOp::ExactShl, u4, u4),
    ]
}

fn carrier_values(value_type: IntegerType) -> Vec<i128> {
    let low = to_i128(value_type.minimum_value().expect("closed width"));
    let high = to_i128(value_type.maximum_value().expect("closed width"));
    (low..=high).collect()
}

fn to_i128(value: IntegerValue) -> i128 {
    match value {
        IntegerValue::Signed(v) => v,
        IntegerValue::Unsigned(v) => i128::try_from(v).expect("small carrier value"),
    }
}

/// The carrier's own representation of `v`, or none outside its range.
fn in_carrier(value_type: IntegerType, v: i128) -> Option<IntegerValue> {
    let value = match value_type.sign() {
        IntegerSign::Signed => IntegerValue::Signed(v),
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::try_from(v).ok()?),
    };
    value_type.admits(value).then_some(value)
}

#[derive(Clone, Copy)]
enum Arithmetic {
    /// The integers: `/` is the truncating quotient, a cast is the identity.
    Integers,
    /// Each fixed operation is computed by its carrier and has no value where
    /// the carrier refuses it.
    Carriers,
}

#[derive(Clone, Copy)]
enum Meaning {
    AppendByte(i128),
    Carrier,
    Less,
    LessOrEqual,
    Binary(BinaryOp),
    Pow2,
    Quot,
    Rem,
    Constant(i128),
    Numeral(NumeralCtor),
    Operation(IntegerOperation),
    Defined(TermHandle),
}

/// What an evaluation found over every assignment.
#[derive(Debug, Default, PartialEq, Eq)]
struct Outcome {
    held: u64,
    failed: u64,
    undefined: u64,
}

struct Model<'a> {
    denotation: &'a Denotation,
    meanings: Vec<Option<Meaning>>,
    arithmetic: Arithmetic,
    values: Vec<i128>,
}

impl<'a> Model<'a> {
    fn new(denotation: &'a Denotation, arithmetic: Arithmetic, values: Vec<i128>) -> Self {
        let t = &denotation.tables;
        let mut meanings = vec![None; denotation.declarations.len()];
        let mut give = |p: Option<u32>, m: Meaning| {
            if let Some(p) = p {
                meanings[p as usize] = Some(m);
            }
        };
        give(t.integer, Meaning::Carrier);
        for (ty, &position) in &t.carriers {
            if ty.as_integer().is_some() {
                give(Some(position), Meaning::Carrier);
            }
        }
        give(t.integer_less_than, Meaning::Less);
        give(t.integer_less_or_equal, Meaning::LessOrEqual);
        for op in [BinaryOp::Add, BinaryOp::Sub, BinaryOp::Mul] {
            give(t.binary_ops[op.slot()], Meaning::Binary(op));
        }
        give(t.numeral_zero, Meaning::Constant(0));
        if let Some(core) = t.integer_theory.core() {
            give(Some(core.int_one), Meaning::Constant(1));
            give(Some(core.int_neg_one), Meaning::Constant(-1));
            give(Some(core.int_neg_two), Meaning::Constant(-2));
        }
        if let Some(pow2) = t.integer_theory.pow2_laws() {
            give(Some(pow2.int_pow2), Meaning::Pow2);
        }
        if let Some(div_ops) = t.integer_theory.div_ops() {
            give(Some(div_ops.int_quot), Meaning::Quot);
            give(Some(div_ops.int_rem), Meaning::Rem);
        }
        for c in [NumeralCtor::Double, NumeralCtor::Odd, NumeralCtor::Negate] {
            give(t.numeral_ctors[c.slot()], Meaning::Numeral(c));
        }
        for (&op, &p) in &t.integer_operations {
            give(Some(p), Meaning::Operation(op));
        }
        for &p in t.numeral_prefixes.values().chain(t.byte_literals.values()) {
            let body = denotation.declarations[p as usize]
                .body
                .expect("a numeral prefix is a definition");
            give(Some(p), Meaning::Defined(body));
        }
        if let Some(chains) = t.integer_theory.common_numerals() {
            for byte in 0..256 {
                give(
                    Some(chains.byte_start + byte),
                    Meaning::Constant(i128::from(byte)),
                );
                give(
                    Some(chains.append_byte_start + byte),
                    Meaning::AppendByte(i128::from(byte)),
                );
            }
            for offset in 0..128 {
                give(
                    Some(chains.neg_byte_start + offset),
                    Meaning::Constant(-1 - i128::from(offset)),
                );
            }
            let ranges = [
                chains.one..=chains.one,
                chains.pow2_start..=(chains.pow2_start + 63),
                chains.all_ones_start..=(chains.all_ones_start + 62),
                chains.neg_pow2_start..=(chains.neg_pow2_start + 7),
            ];
            for range in ranges {
                for position in range {
                    let body = denotation.declarations[position as usize]
                        .body
                        .expect("a common numeral is a definition");
                    give(Some(position), Meaning::Defined(body));
                }
            }
        }
        Self {
            denotation,
            meanings,
            arithmetic,
            values,
        }
    }

    fn meaning(&self, term: TermHandle) -> Option<Meaning> {
        match self.denotation.arena.get(term) {
            Term::Constant { declaration, .. } => {
                self.meanings.get(declaration as usize).copied().flatten()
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
            | Term::BoxEliminate { .. } => None,
        }
    }

    fn spine(&self, mut term: TermHandle) -> (TermHandle, Vec<TermHandle>) {
        let mut arguments = Vec::new();
        while let Term::Apply { function, argument } = self.denotation.arena.get(term) {
            arguments.push(argument);
            term = function;
        }
        arguments.reverse();
        (term, arguments)
    }

    fn unreadable(&self, term: TermHandle) -> ! {
        panic!(
            "the arithmetic model cannot read this law term: {:?}",
            self.denotation.arena.get(term)
        )
    }

    /// Evaluate `statement` at every assignment of its integer binders.
    fn evaluate(&self, statement: TermHandle) -> Outcome {
        let mut outcome = Outcome::default();
        let mut env = Vec::new();
        self.evaluate_under(statement, &mut env, &mut outcome);
        outcome
    }

    fn evaluate_under(
        &self,
        statement: TermHandle,
        env: &mut Vec<Option<i128>>,
        outcome: &mut Outcome,
    ) {
        if let Term::Pi { domain, codomain } = self.denotation.arena.get(statement)
            && matches!(self.meaning(domain), Some(Meaning::Carrier))
        {
            for &v in &self.values {
                env.push(Some(v));
                self.evaluate_under(codomain, env, outcome);
                env.pop();
            }
            return;
        }
        match self.holds(statement, env) {
            Some(true) => outcome.held += 1,
            Some(false) => outcome.failed += 1,
            None => outcome.undefined += 1,
        }
    }

    /// Whether a proposition holds; none when an operation in it has no
    /// computed value.
    fn holds(&self, term: TermHandle, env: &mut Vec<Option<i128>>) -> Option<bool> {
        match self.denotation.arena.get(term) {
            Term::Empty => Some(false),
            Term::Pi { domain, codomain } => {
                if matches!(self.meaning(domain), Some(Meaning::Carrier)) {
                    self.unreadable(term);
                }
                if !self.holds(domain, env)? {
                    return Some(true);
                }
                env.push(None);
                let held = self.holds(codomain, env);
                env.pop();
                held
            }
            Term::Sigma { domain, codomain } => {
                let Term::Two = self.denotation.arena.get(domain) else {
                    self.unreadable(term);
                };
                let Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } = self.denotation.arena.get(codomain)
                else {
                    self.unreadable(term);
                };
                if self.denotation.arena.get(scrutinee) != Term::Variable(0) {
                    self.unreadable(term);
                }
                env.push(None);
                let held = match self.holds(zero_branch, env) {
                    Some(true) => Some(true),
                    zero => match (zero, self.holds(one_branch, env)) {
                        (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    },
                };
                env.pop();
                held
            }
            Term::Id { ty, left, right } => {
                if !matches!(self.meaning(ty), Some(Meaning::Carrier))
                    && self.denotation.arena.get(ty) != Term::Two
                {
                    self.unreadable(term);
                }
                Some(self.value(left, env)? == self.value(right, env)?)
            }
            Term::Apply { .. } => {
                let (head, arguments) = self.spine(term);
                let [l, r] = arguments[..] else {
                    self.unreadable(term);
                };
                let (l, r) = (self.value(l, env)?, self.value(r, env)?);
                match self.meaning(head) {
                    Some(Meaning::Less) => Some(l < r),
                    Some(Meaning::LessOrEqual) => Some(l <= r),
                    _ => self.unreadable(term),
                }
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Lambda { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::EmptyEliminate { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. }
            | Term::Constant { .. } => self.unreadable(term),
        }
    }

    fn value(&self, term: TermHandle, env: &[Option<i128>]) -> Option<i128> {
        match self.denotation.arena.get(term) {
            Term::TwoZero => Some(0),
            Term::TwoOne => Some(1),
            Term::Variable(i) => {
                let slot = env.len().checked_sub(1 + i as usize);
                match slot.map(|s| env[s]) {
                    Some(Some(v)) => Some(v),
                    _ => self.unreadable(term),
                }
            }
            Term::Constant { .. } => match self.meaning(term) {
                Some(Meaning::Constant(v)) => Some(v),
                Some(Meaning::Defined(body)) => self.value(body, &[]),
                _ => self.unreadable(term),
            },
            Term::Apply { .. } => {
                let (head, arguments) = self.spine(term);
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    values.push(self.value(argument, env)?);
                }
                match (self.meaning(head), &values[..]) {
                    (Some(Meaning::Binary(op)), &[l, r]) => Some(op.eval_i128(l, r).unwrap()),
                    (Some(Meaning::Pow2), &[x]) => {
                        if x < 0 {
                            Some(0)
                        } else {
                            u32::try_from(x).ok().and_then(|s| 1i128.checked_shl(s))
                        }
                    }
                    (Some(Meaning::Quot), &[l, r]) => (r != 0).then(|| l / r),
                    (Some(Meaning::Rem), &[l, r]) => (r != 0).then(|| l % r),
                    (Some(Meaning::AppendByte(byte)), &[high]) => Some((high << 8) | byte),
                    (Some(Meaning::Numeral(NumeralCtor::Double)), &[x]) => Some(2 * x),
                    (Some(Meaning::Numeral(NumeralCtor::Odd)), &[x]) => Some(2 * x + 1),
                    (Some(Meaning::Numeral(NumeralCtor::Negate)), &[x]) => Some(-x),
                    (Some(Meaning::Operation(op)), values) => self.operation(op, values),
                    _ => self.unreadable(term),
                }
            }
            Term::Dummy
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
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
            | Term::BoxEliminate { .. } => self.unreadable(term),
        }
    }

    fn operation(&self, op: IntegerOperation, values: &[i128]) -> Option<i128> {
        match (op, values, self.arithmetic) {
            (IntegerOperation::MathematicalValue(_), &[x], _) => Some(x),
            (IntegerOperation::TypedValue(_), &[x], Arithmetic::Integers) => Some(x),
            (IntegerOperation::TypedValue(ty), &[x], Arithmetic::Carriers) => {
                in_carrier(ty, x).map(to_i128)
            }
            (IntegerOperation::TypedEqual(_), &[x, y], Arithmetic::Integers) => {
                Some(i128::from(x == y))
            }
            (IntegerOperation::TypedEqual(ty), &[x, y], Arithmetic::Carriers) => {
                Some(i128::from(in_carrier(ty, x)? == in_carrier(ty, y)?))
            }
            (IntegerOperation::MathQuot, &[n, d], _) => (d != 0).then(|| n / d),
            (
                IntegerOperation::Arith(
                    ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Div,
                    _,
                ),
                &[n, d],
                Arithmetic::Integers,
            ) => (d != 0).then(|| n / d),
            (
                IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .exact_div(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (
                IntegerOperation::Arith(ArithPolicy::Wrapping, ArithKind::Div, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .wrapping_div(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (
                IntegerOperation::Arith(ArithPolicy::Saturating, ArithKind::Div, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .saturating_div(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (
                IntegerOperation::Arith(
                    ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Rem,
                    _,
                ),
                &[n, d],
                Arithmetic::Integers,
            ) => (d != 0).then(|| n % d),
            (
                IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Rem, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .exact_rem(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (
                IntegerOperation::Arith(ArithPolicy::Wrapping, ArithKind::Rem, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .wrapping_rem(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (
                IntegerOperation::Arith(ArithPolicy::Saturating, ArithKind::Rem, ty),
                &[n, d],
                Arithmetic::Carriers,
            ) => ty
                .saturating_rem(in_carrier(ty, n)?, in_carrier(ty, d)?)
                .map(to_i128),
            (IntegerOperation::Shift(ShiftOp::ExactShl, _, _), &[v, c], Arithmetic::Integers) => (c
                >= 0)
                .then(|| u32::try_from(c).ok().and_then(|s| v.checked_shl(s)))
                .flatten(),
            (
                IntegerOperation::Shift(ShiftOp::ExactShl, v_ty, c_ty),
                &[v, c],
                Arithmetic::Carriers,
            ) => v_ty
                .exact_shift_left(in_carrier(v_ty, v)?, c_ty, in_carrier(c_ty, c)?)
                .map(to_i128),
            (
                IntegerOperation::Unary(UnaryOp::Widen(_) | UnaryOp::ExactCast(_), _),
                &[x],
                Arithmetic::Integers,
            ) => Some(x),
            (
                IntegerOperation::Unary(UnaryOp::Widen(target), source),
                &[x],
                Arithmetic::Carriers,
            ) => source
                .widen_value_to(target, in_carrier(source, x)?)
                .map(to_i128),
            (
                IntegerOperation::Unary(UnaryOp::ExactCast(target), source),
                &[x],
                Arithmetic::Carriers,
            ) => source
                .exact_cast_value_to(target, in_carrier(source, x)?)
                .map(to_i128),
            _ => panic!("the arithmetic model has no meaning for {op:?}"),
        }
    }
}

fn declared(denotation: &mut Denotation, law: CoreLaw) -> TermHandle {
    denotation.law(law, &[]).expect("law declares");
    let declaration_index = denotation.tables.laws[&law];
    denotation.declarations[declaration_index as usize].ty
}

/// The premises of a statement `Π(x : Int)… Π(_ : P₁)… Q`, outermost first.
fn integer_binder(denotation: &Denotation, domain: TermHandle) -> bool {
    matches!(denotation.arena.get(domain), Term::Constant { declaration, .. } if
        Some(declaration) == denotation.tables.integer ||
        denotation.tables.carriers.iter().any(|(carrier_type, position)| carrier_type.as_integer().is_some() && *position == declaration))
}

fn premise_count(denotation: &Denotation, mut statement: TermHandle) -> usize {
    let mut count = 0;
    while let Term::Pi { domain, codomain } = denotation.arena.get(statement) {
        count += usize::from(!integer_binder(denotation, domain));
        statement = codomain;
    }
    count
}

/// `statement` with its `index`th premise replaced by `Empty → Empty`, which always
/// holds. The binder stays, so no variable of the statement moves.
fn weaken_premise(denotation: &mut Denotation, statement: TermHandle, index: usize) -> TermHandle {
    let Term::Pi { domain, codomain } = denotation.arena.get(statement) else {
        panic!("premise {index} is past the statement's conclusion");
    };
    let binds_integer = integer_binder(denotation, domain);
    let (domain, codomain) = match (binds_integer, index) {
        (true, _) => (domain, weaken_premise(denotation, codomain, index)),
        (false, 0) => {
            let empty = denotation.arena.insert(Term::Empty);
            (denotation.pi(empty, empty), codomain)
        }
        (false, _) => (domain, weaken_premise(denotation, codomain, index - 1)),
    };
    denotation.pi(domain, codomain)
}

fn integers(denotation: &Denotation) -> Model<'_> {
    Model::new(denotation, Arithmetic::Integers, WINDOW.collect())
}

fn assert_holds(model: &Model<'_>, value_type: TermHandle, what: &str) {
    let outcome = model.evaluate(value_type);
    assert!(
        outcome.failed == 0 && outcome.undefined == 0 && outcome.held > 0,
        "{what} does not hold over computed arithmetic: {outcome:?}"
    );
}

fn assert_refuted(model: &Model<'_>, value_type: TermHandle, what: &str) {
    let outcome = model.evaluate(value_type);
    assert!(
        outcome.failed + outcome.undefined > 0,
        "{what} holds over computed arithmetic, so it does not show the law exact: {outcome:?}"
    );
}

#[test]
fn every_integer_law_holds_over_the_integers() {
    let mut d = Denotation::new();
    let laws = every_law();
    let statements: Vec<(CoreLaw, TermHandle)> = laws
        .iter()
        .map(|&law| (law, declared(&mut d, law)))
        .collect();
    let model = integers(&d);
    for (law, value_type) in statements {
        if matches!(family(law), Family::ExactOperation(_)) {
            let outcome = model.evaluate(value_type);
            assert!(
                outcome.failed == 0 && outcome.held > 0,
                "{law:?} does not hold over computed arithmetic: {outcome:?}"
            );
        } else {
            assert_holds(&model, value_type, &format!("{law:?}"));
        }
    }
}

#[test]
fn division_laws_hold_at_every_value_of_small_carriers() {
    for ty in division_carriers() {
        let mut d = Denotation::new();
        // A quotient law has three variables; at eight bits that is 2^24
        // assignments per law, so only the two-variable laws run there.
        let narrow = ty.bits() == Some(4);
        let statements: Vec<(CoreLaw, TermHandle)> = every_law()
            .into_iter()
            .filter(|&law| family(law) == Family::Division(ty))
            .filter(|&law| narrow || matches!(law, CoreLaw::DivBound { .. }))
            .map(|law| (law, declared(&mut d, law)))
            .collect();
        assert_eq!(statements.len(), if narrow { 8 } else { 4 });
        let model = Model::new(&d, Arithmetic::Carriers, carrier_values(ty));
        for (law, statement) in statements {
            let outcome = model.evaluate(statement);
            assert!(
                outcome.failed == 0 && outcome.held > 0,
                "{law:?} fails at a computed value of {ty:?}: {outcome:?}"
            );
        }
    }
}

#[test]
fn comparison_laws_hold_at_every_pair_of_small_integers() {
    for ty in division_carriers() {
        let mut denotation = Denotation::new();
        let laws = [true, false].map(|comparison_first| {
            declared(
                &mut denotation,
                CoreLaw::IntegerComparison {
                    ty,
                    comparison_first,
                },
            )
        });
        let round_trip = declared(&mut denotation, CoreLaw::IntegerValueRoundTrip(ty));
        let model = Model::new(&denotation, Arithmetic::Carriers, carrier_values(ty));
        assert_holds(&model, round_trip, "round trip of a representable integer");
        for statement in laws {
            assert_holds(&model, statement, "same-type integer identity");
        }
    }
}

#[test]
fn unbounded_round_trip_requires_only_the_original_domain() {
    for (sign, required_bounds) in [(IntegerSign::Signed, 0), (IntegerSign::Unsigned, 1)] {
        let integer_type = IntegerType::unbounded(sign);
        let mut denotation = Denotation::new();
        let round_trip = declared(
            &mut denotation,
            CoreLaw::IntegerValueRoundTrip(integer_type),
        );
        assert_eq!(premise_count(&denotation, round_trip), required_bounds);
        let model = Model::new(&denotation, Arithmetic::Carriers, vec![-257, -1, 0, 1, 257]);
        assert_holds(
            &model,
            round_trip,
            "value round trip at its original unbounded type",
        );
    }
}

#[test]
fn cast_laws_hold_at_every_value_of_their_source_carrier() {
    for op in cast_operations() {
        let IntegerOperation::Unary(_, source) = op else {
            unreachable!("casts are unary")
        };
        let mut d = Denotation::new();
        let statement = declared(&mut d, CoreLaw::CastId(op));
        let model = Model::new(&d, Arithmetic::Carriers, carrier_values(source));
        let outcome = model.evaluate(statement);
        assert!(
            outcome.failed == 0 && outcome.held > 0,
            "{op:?} changes a computed value: {outcome:?}"
        );
    }
}

#[test]
fn every_premise_of_every_integer_law_is_needed() {
    let mut d = Denotation::new();
    let mut weakened = Vec::new();
    let mut premise_free = Vec::new();
    for law in every_law() {
        let ty = declared(&mut d, law);
        let count = premise_count(&d, ty);
        if count == 0 {
            premise_free.push(law);
        }
        for index in 0..count {
            weakened.push((law, index, weaken_premise(&mut d, ty, index)));
        }
    }
    let model = integers(&d);
    for (law, index, ty) in weakened {
        let question = format!("{law:?} without premise {index}");
        if let CoreLaw::IntegerValueRoundTrip(carrier) = law {
            let low = to_i128(carrier.minimum_value().unwrap());
            let high = to_i128(carrier.maximum_value().unwrap());
            let limits = Model::new(&d, Arithmetic::Carriers, vec![low - 1, low, high, high + 1]);
            assert_refuted(&limits, ty, &question);
        } else {
            assert_refuted(&model, ty, &question);
        }
    }
    premise_free.sort();
    premise_free.dedup();
    let mut expected = vec![
        CoreLaw::DoubleZero,
        CoreLaw::NegateZero,
        CoreLaw::EvenBeforeOdd,
        CoreLaw::AddCancelSub,
        CoreLaw::AddZeroRight,
        CoreLaw::AddZeroLeft,
        CoreLaw::SubZero,
        CoreLaw::SubSelfZero,
        CoreLaw::MulDistributeAdd,
        CoreLaw::DivisorCaseSplit,
    ];
    expected.extend(cast_operations().into_iter().map(CoreLaw::CastId));
    expected.extend(
        exact_binary_operations()
            .into_iter()
            .map(CoreLaw::ExactOperationId),
    );
    expected.sort();
    assert_eq!(
        premise_free, expected,
        "each law with no premise has a wrong twin in `premise_free_laws_have_refuted_twins`"
    );
}

#[test]
fn exact_binary_operation_laws_hold_at_every_value_of_their_carrier() {
    for op in exact_binary_operations() {
        let mut d = Denotation::new();
        let statement = declared(&mut d, CoreLaw::ExactOperationId(op));
        let values = match op {
            IntegerOperation::Arith(_, _, ty) => carrier_values(ty),
            IntegerOperation::Shift(_, v_ty, _) => carrier_values(v_ty),
            IntegerOperation::TypedValue(_)
            | IntegerOperation::TypedEqual(_)
            | IntegerOperation::MathematicalValue(_)
            | IntegerOperation::Unary(..)
            | IntegerOperation::Bitwise(..)
            | IntegerOperation::MathQuot => {
                unreachable!("exact binary operations are div, rem, or exact shl")
            }
        };
        let model = Model::new(&d, Arithmetic::Carriers, values);
        let outcome = model.evaluate(statement);
        assert!(
            outcome.failed == 0 && outcome.held > 0,
            "{op:?} disagrees with mathematical integer arithmetic: {outcome:?}"
        );
    }
    // Signed wrapping and saturating division overflow at MIN / -1 and must not
    // admit a mathematical quotient correspondence law.
    let i4 = int_ty(IntegerSign::Signed, 4);
    for policy in [ArithPolicy::Wrapping, ArithPolicy::Saturating] {
        let op = IntegerOperation::Arith(policy, ArithKind::Div, i4);
        let mut d = Denotation::new();
        assert!(d.law(CoreLaw::ExactOperationId(op), &[]).is_err());
        let int = d.integer_constant().unwrap();
        let (x, y) = (d.var(1), d.var(0));
        let scalar = d.apply_integer_operation(op, x, Some(y)).unwrap();
        let math = d
            .apply_integer_operation(IntegerOperation::MathQuot, x, Some(y))
            .unwrap();
        let eq = d.id(int, scalar, math);
        let inner = d.pi(int, eq);
        let forged = d.pi(int, inner);
        let model = Model::new(&d, Arithmetic::Carriers, carrier_values(i4));
        assert_refuted(&model, forged, "signed wrapping/saturating division");
    }
}

#[test]
fn premise_free_laws_have_refuted_twins() {
    let mut d = Denotation::new();
    // Each pair is a premise-free law's declared formula and a near miss of
    // the same arity that the model must refute.
    use super::vocabulary::{LawAtom, LawExpression::*, RelOp};
    let twins: [(u8, &[LawAtom], &[LawAtom]); 9] = [
        (
            0,
            &[LawAtom(
                RelOp::Eq,
                Numeral(NumeralCtor::Double, &Zero),
                Zero,
            )],
            &[LawAtom(
                RelOp::Eq,
                Numeral(NumeralCtor::Double, &Literal(1)),
                Literal(1),
            )],
        ),
        (
            0,
            &[LawAtom(
                RelOp::Eq,
                Numeral(NumeralCtor::Negate, &Zero),
                Zero,
            )],
            &[LawAtom(
                RelOp::Eq,
                Numeral(NumeralCtor::Negate, &Literal(1)),
                Literal(1),
            )],
        ),
        (
            1,
            &[LawAtom(
                RelOp::Lt,
                Numeral(NumeralCtor::Double, &Variable(0)),
                Numeral(NumeralCtor::Odd, &Variable(0)),
            )],
            &[LawAtom(
                RelOp::Lt,
                Numeral(NumeralCtor::Odd, &Variable(0)),
                Numeral(NumeralCtor::Double, &Variable(0)),
            )],
        ),
        (
            2,
            &[LawAtom(
                RelOp::Eq,
                Binary(
                    BinaryOp::Add,
                    &Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
                    &Variable(1),
                ),
                Variable(0),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(
                    BinaryOp::Sub,
                    &Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
                    &Variable(1),
                ),
                Variable(0),
            )],
        ),
        (
            1,
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Add, &Variable(0), &Literal(0)),
                Variable(0),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Add, &Variable(0), &Literal(1)),
                Variable(0),
            )],
        ),
        (
            1,
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Add, &Literal(0), &Variable(0)),
                Variable(0),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Add, &Literal(1), &Variable(0)),
                Variable(0),
            )],
        ),
        (
            1,
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Sub, &Variable(0), &Literal(0)),
                Variable(0),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Sub, &Variable(0), &Literal(1)),
                Variable(0),
            )],
        ),
        (
            1,
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(0)),
                Literal(0),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(0)),
                Literal(1),
            )],
        ),
        (
            3,
            &[LawAtom(
                RelOp::Eq,
                Binary(
                    BinaryOp::Mul,
                    &Variable(0),
                    &Binary(BinaryOp::Add, &Variable(1), &Variable(2)),
                ),
                Binary(
                    BinaryOp::Add,
                    &Binary(BinaryOp::Mul, &Variable(0), &Variable(1)),
                    &Binary(BinaryOp::Mul, &Variable(0), &Variable(2)),
                ),
            )],
            &[LawAtom(
                RelOp::Eq,
                Binary(
                    BinaryOp::Mul,
                    &Variable(0),
                    &Binary(BinaryOp::Add, &Variable(1), &Variable(2)),
                ),
                Binary(
                    BinaryOp::Add,
                    &Binary(BinaryOp::Mul, &Variable(0), &Variable(1)),
                    &Variable(2),
                ),
            )],
        ),
    ];
    let mut built = Vec::new();
    for (arity, law, twin) in twins {
        assert!(
            CORE_LAW_FORMULAS
                .iter()
                .any(|&(_, a, f)| a == arity && f == law),
            "{law:?} is a declared law"
        );
        built.push((
            law,
            d.build_law_formula(arity, law).unwrap(),
            twin,
            d.build_law_formula(arity, twin).unwrap(),
        ));
    }

    // `DivisorCaseSplit` without its `d = 0` case, and a cast that doubles.
    let split = declared(&mut d, CoreLaw::DivisorCaseSplit);
    let int = d.integer_constant().unwrap();
    let (one, m1, m2) = (
        d.binary_term(false, 1).unwrap(),
        d.binary_term(true, 1).unwrap(),
        d.binary_term(true, 2).unwrap(),
    );
    let (d1, d2) = (d.var(1), d.var(2));
    let cm2 = d.order_term(false, d1, m2).unwrap();
    let cm1 = d.id(int, d2, m1);
    let positive = d.order_term(false, one, d2).unwrap();
    let rest = d.tagged_sum(cm1, positive);
    let top = d.tagged_sum(cm2, rest);
    let split_without_zero = d.pi(int, top);

    let operation = cast_operations()[0];
    let cast = declared(&mut d, CoreLaw::CastId(operation));
    let cast_fn = d.integer_operation(operation).unwrap();
    let (f, x) = (d.constant(cast_fn), d.var(0));
    let app = d.app(f, x);
    let doubler = d.numeral_ctor(NumeralCtor::Double).unwrap();
    let dh = d.constant(doubler);
    let doubled = d.app(dh, x);
    let eq = d.id(int, app, doubled);
    let doubling_cast = d.pi(int, eq);

    let exact_op = exact_binary_operations()[0];
    let exact_law = declared(&mut d, CoreLaw::ExactOperationId(exact_op));
    let (x2, y2) = (d.var(1), d.var(0));
    let exact_app = d.apply_integer_operation(exact_op, x2, Some(y2)).unwrap();
    let swapped = d
        .apply_integer_operation(IntegerOperation::MathQuot, y2, Some(x2))
        .unwrap();
    let wrong_exact_eq = d.id(int, exact_app, swapped);
    let wrong_exact_inner = d.pi(int, wrong_exact_eq);
    let wrong_exact = d.pi(int, wrong_exact_inner);

    let model = integers(&d);
    for (law, law_ty, twin, twin_ty) in built {
        assert_holds(&model, law_ty, &format!("{law:?}"));
        assert_refuted(&model, twin_ty, &format!("{twin:?}"));
    }
    assert_holds(&model, split, "DivisorCaseSplit");
    assert_refuted(&model, split_without_zero, "DivisorCaseSplit without d = 0");
    assert_holds(&model, cast, "CastId");
    assert_refuted(&model, doubling_cast, "a cast that doubles");
    let exact_outcome = model.evaluate(exact_law);
    assert!(
        exact_outcome.failed == 0 && exact_outcome.held > 0,
        "ExactOperationId failed over computed arithmetic: {exact_outcome:?}"
    );
    let wrong_exact_outcome = model.evaluate(wrong_exact);
    assert!(
        wrong_exact_outcome.failed > 0,
        "ExactOperationId with swapped operands was not refuted: {wrong_exact_outcome:?}"
    );
}

#[test]
fn a_division_law_with_the_wrong_rounding_fails_at_a_carrier_value() {
    // `DivideUpperPositive` for a truncating quotient, and the same statement
    // with the bound reversed, which holds only for a quotient rounded up.
    let ty = int_ty(IntegerSign::Signed, 4);
    let mut d = Denotation::new();
    let law = declared(
        &mut d,
        CoreLaw::DivBound {
            ty,
            lower: false,
            positive: true,
        },
    );
    use super::vocabulary::{LawAtom, LawExpression::*, RelOp};
    let rounded_up = d
        .build_law_formula(
            2,
            &[
                LawAtom(RelOp::Le, Literal(0), Variable(0)),
                LawAtom(RelOp::Le, Literal(1), Variable(1)),
                LawAtom(
                    RelOp::Le,
                    Variable(0),
                    Binary(
                        BinaryOp::Mul,
                        &Quotient(&Variable(0), &Variable(1)),
                        &Variable(1),
                    ),
                ),
            ],
        )
        .unwrap();
    let model = Model::new(&d, Arithmetic::Carriers, carrier_values(ty));
    let held = model.evaluate(law);
    assert!(held.failed == 0 && held.held > 0, "{held:?}");
    let refuted = model.evaluate(rounded_up);
    assert!(refuted.failed > 0, "{refuted:?}");
}

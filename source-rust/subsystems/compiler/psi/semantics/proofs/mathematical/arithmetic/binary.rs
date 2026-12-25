// Binary positive and signed integer arithmetic, order theory, unary bridging,
// and witness-checked division/square-root inside the mathematical kernel.
//
// `BinPos` (`POne | PX0 BinPos | PX1 BinPos`) and `BinInt`
// (`BZero | BPos BinPos | BNeg BinPos`) represent integers in O(log |n|)
// constructors so comparisons, shifts, addition, subtraction, multiplication,
// and witness-checked division/isqrt reduce directly in WHNF without unfolding
// unary `Nat`.
//
// We split the emitted declarations into five staged handle structs so callers
// only pull in what they need:
//   - `BinaryOps` (`ops.rs`): `Cmp3`, `BinPos`, `BinInt`, and O(bits) comparisons.
//   - `BinaryOrderLaws` (`order_laws.rs`): symmetry, identity, weakening, transitivity.
//   - `BinaryArithOps` (`arith_ops.rs`): paired-carry/borrow `add`/`sub`, `mul`, shifts.
//   - `BinaryIntBridge` (`int_bridge.rs`): `pos_to_int`/`bin_to_int`/`int_to_bin` roundtrips.
//   - `BinaryDivSqrtOps` (`div_sqrt.rs`): witness-verified `pos_div_rem` and `pos_isqrt_rem`.

// Every declaration here is emitted as a closed kernel definition with zero
// assumptions. Unary `Nat` evaluation only happens inside the definitions of
// `pos_div_rem` and `pos_isqrt_rem`; their uniqueness theorems take pure binary
// equalities and comparisons so proof-checking stays O(bits).

use super::*;

/// Declaration indices for `Cmp3`, `BinPos`, `BinInt`, and their O(bits) comparison operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryOps {
    pub cmp3: u32, // 3-way ordering inductive: `CLt | CEq | CGt`.
    pub cmp_lt: u32,
    pub cmp_eq: u32,
    pub cmp_gt: u32,
    pub cmp3_rec: u32,
    pub bin_pos: u32, // Positive binary integers: `POne | PX0 BinPos | PX1 BinPos` (LSB first).
    pub pos_one: u32,
    pub pos_x0: u32,
    pub pos_x1: u32,
    pub pos_rec: u32,
    pub bin_int: u32, // Signed binary integers: `BZero | BPos BinPos | BNeg BinPos` (unique zero).
    pub bin_zero: u32,
    pub bin_pos_ctor: u32,
    pub bin_neg_ctor: u32,
    pub bin_int_rec: u32,
    pub cmp3_flip: u32,
    pub cmp3_is_lt: u32,
    pub cmp3_is_eq: u32,
    pub pos_cmp_acc: u32, // Single-pass LSB-to-MSB comparison with tie-breaker accumulator.
    pub pos_eq: u32,
    pub pos_lt: u32,
    pub pos_le: u32,
    pub bin_neg: u32,
    pub bin_eq: u32,
    pub bin_lt: u32,
    pub bin_le: u32,
}

/// Checked symmetry, identity, weakening, and transitivity theorems for `BinInt` comparisons.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryOrderLaws {
    pub bin_eq_sym: u32,
    pub bin_eq_true_to_id: u32,
    pub bin_eq_to_le: u32,
    pub bin_lt_to_le: u32,
    pub bin_eq_trans: u32,
    pub bin_le_trans: u32,
    pub bin_lt_trans: u32,
    pub bin_lt_le_trans: u32,
    pub bin_le_lt_trans: u32,
    pub bin_pos_ne_zero: u32,
    pub bin_neg_ne_zero: u32,
}

/// Checked O(bits) binary arithmetic operations on `BinPos` and `BinInt`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryArithOps {
    pub pos_succ: u32,
    pub pos_pred_double: u32, // `2*a - 1` on `BinPos`, staying positive without a sign split.
    pub pos_pred_int: u32,    // `a - 1` returning `BinInt` (`POne` maps to `BZero`).
    pub pos_add_pair: u32,    // Paired `(λy. x + y, λy. x + y + 1)` so carry stays O(bits).
    pub pos_add: u32,
    pub pos_add_carry: u32,
    pub pos_sub_pair: u32, // Paired `(λy. x - y, λy. x - y - 1)` so borrow stays O(bits).
    pub pos_sub_int: u32,
    pub pos_sub_pos: u32,
    pub pos_mul: u32,
    pub bin_double: u32,
    pub bin_odd: u32,
    pub bin_succ: u32,
    pub bin_pred: u32,
    pub bin_add: u32,
    pub bin_sub: u32,
    pub bin_mul: u32,
    /// Proof that pred_double (succ x) = PX1 x.
    pub pos_pred_double_succ: u32,
    pub pos_sub_add_cancel: u32,
}

/// Checked bridge from unary `Int` (`IntegerCore`) to `BinInt` with binary-numeral
/// step lemmas and a `BinInt -> Int -> BinInt` roundtrip theorem.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryIntBridge {
    pub pos_to_int: u32,
    pub bin_to_int: u32,
    pub int_to_bin: u32,
    pub int_to_bin_zero: u32,
    pub int_to_bin_one: u32,
    pub int_to_bin_double: u32,
    pub int_to_bin_odd: u32,
    pub int_to_bin_neg: u32,
    pub int_to_bin_bin_to_int: u32,
}

/// Checked witness-verified Euclidean division (`pos_div_rem`) and integer square root
/// (`pos_isqrt_rem`) on `BinPos`, with uniqueness theorems whose hypotheses are pure binary
/// equalities and comparisons (zero unary evaluation at proof-check time).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryDivSqrtOps {
    pub bin_div_rem_ty: u32,
    pub bin_div_rem_mk: u32,
    pub bin_div_rem_rec: u32,
    pub pos_div_rem: u32,
    pub pos_div_rem_unique: u32,
    pub pos_isqrt_rem: u32,
    pub pos_isqrt_rem_unique: u32,
}

/// Discriminate `Id Cmp3 a b` when `a != b` (`tag_a != tag_b`, with 0=CLt, 1=CEq, 2=CGt).
pub(super) fn cmp3_disc(
    builder: &Builder<'_>,
    ops: BinaryOps,
    left_tag: u8,
    right_tag: u8,
    goal: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let cmp3 = builder.c0(ops.cmp3);
    let rec = builder.c_level(ops.cmp3_rec, 1);
    let ctors = [ops.cmp_lt, ops.cmp_eq, ops.cmp_gt];
    let left = builder.c0(ctors[left_tag as usize]);
    let right = builder.c0(ctors[right_tag as usize]);
    let motive = builder.lam("_cd_w", cmp3, |builder| {
        let witness = builder.var("_cd_w");
        builder.lam("_cd_p", builder.id(cmp3, left, witness), |builder| {
            let witness = builder.var("_cd_w");
            let goal2 = builder.shift(goal, 0, 2);
            let self_id = builder.id(cmp3, left, left);
            let dm = builder.lam("_cd_c", cmp3, |builder| builder.type_n(0));
            let b0 = if left_tag == 0 { self_id } else { goal2 };
            let b1 = if left_tag == 1 { self_id } else { goal2 };
            let b2 = if left_tag == 2 { self_id } else { goal2 };
            builder.apps(rec, &[dm, b0, b1, b2, witness])
        })
    });
    builder.id_elim(motive, builder.refl(cmp3, left), right, eq)
}

/// Discriminate `Id BinInt (BPos/BNeg p) BZero -> Empty` via `Box Empty`.
fn bin_nonzero_ne_zero(
    builder: &Builder<'_>,
    ops: BinaryOps,
    is_pos: bool,
    left: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let bi = builder.c0(ops.bin_int);
    let bin_pos_type = builder.c0(ops.bin_pos);
    let two = builder.two();
    let empty = builder.empty();
    // We wrap `Empty` in `Box` so both branches of the large-elimination
    // discriminator land in `Type 0` alongside `Two`.
    let box_empty = builder.boxed(empty);
    let t0 = builder.type_n(0);
    let rec1 = builder.c_level(ops.bin_int_rec, 1);
    let disc = builder.lam("_bn_x", bi, |builder| {
        let motive = builder.lam("_bn_m", bi, |_| t0);
        let cz = box_empty;
        let cp = builder.lam(
            "_bn_p",
            bin_pos_type,
            |_| if is_pos { two } else { box_empty },
        );
        let cn = builder.lam(
            "_bn_n",
            bin_pos_type,
            |_| if is_pos { box_empty } else { two },
        );
        builder.apps(rec1, &[motive, cz, cp, cn, builder.var("_bn_x")])
    });
    let boxed_e = builder.transport(
        bi,
        disc,
        left,
        builder.c0(ops.bin_zero),
        eq,
        builder.two_zero(),
    );
    let unbox_m = builder.lam("_bn_b", box_empty, |_| empty);
    let unbox_body = builder.lam("_bn_e", empty, |builder| builder.var("_bn_e"));
    builder.box_elim(unbox_m, unbox_body, boxed_e)
}

fn two_disc(
    builder: &Builder<'_>,
    left_is_one: bool,
    goal: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let two = builder.two();
    let zero_bit = builder.two_zero();
    let one_bit = builder.two_one();
    let left = if left_is_one { one_bit } else { zero_bit };
    let right = if left_is_one { zero_bit } else { one_bit };
    let motive = builder.lam("_btd_w", two, |builder| {
        let witness = builder.var("_btd_w");
        builder.lam("_btd_p", builder.id(two, left, witness), |builder| {
            let witness = builder.var("_btd_w");
            let goal2 = builder.shift(goal, 0, 2);
            let self_id = builder.id(two, left, left);
            let dm = builder.lam("_btd_b", two, |builder| builder.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            builder.case_two(dm, zb, ob, witness)
        })
    });
    builder.id_elim(motive, builder.refl(two, left), right, eq)
}

/// Build a closed `BinPos` literal term for `value >= 1`.
pub fn bin_pos_literal(arena: &mut TermArena, ops: BinaryOps, value: u128) -> TermHandle {
    assert!(value >= 1, "BinPos requires n >= 1");
    let mut term = arena.insert(Term::Constant {
        declaration: ops.pos_one,
        levels: Vec::new(),
    });
    let top_bit = 127 - value.leading_zeros();
    let mut x0 = None;
    let mut x1 = None;
    for shift in (0..top_bit).rev() {
        let ctor = if ((value >> shift) & 1) != 0 {
            *x1.get_or_insert_with(|| {
                arena.insert(Term::Constant {
                    declaration: ops.pos_x1,
                    levels: Vec::new(),
                })
            })
        } else {
            *x0.get_or_insert_with(|| {
                arena.insert(Term::Constant {
                    declaration: ops.pos_x0,
                    levels: Vec::new(),
                })
            })
        };
        term = arena.insert(Term::Apply {
            function: ctor,
            argument: term,
        });
    }
    term
}

/// Build a closed `BinInt` literal term for any signed `i128` (`neg`, `mag`).
pub fn bin_int_literal(arena: &mut TermArena, ops: BinaryOps, neg: bool, mag: u128) -> TermHandle {
    if mag == 0 {
        return arena.insert(Term::Constant {
            declaration: ops.bin_zero,
            levels: Vec::new(),
        });
    }
    let magnitude_term = bin_pos_literal(arena, ops, mag);
    let ctor = arena.insert(Term::Constant {
        declaration: if neg {
            ops.bin_neg_ctor
        } else {
            ops.bin_pos_ctor
        },
        levels: Vec::new(),
    });
    arena.insert(Term::Apply {
        function: ctor,
        argument: magnitude_term,
    })
}

/// Helper: pattern-match on `y : BinPos` without using the recursive IH.
fn pos_case(
    builder: &Builder<'_>,
    ops: BinaryOps,
    motive: TermHandle,
    scrutinee: TermHandle,
    c_one: impl FnOnce(&Builder<'_>) -> TermHandle,
    c_x0: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
    c_x1: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
) -> TermHandle {
    let bin_pos_type = builder.c0(ops.bin_pos);
    let rec = builder.c_level(ops.pos_rec, 0);
    let b1 = c_one(builder);
    let b0 = builder.lam("_pc_y0", bin_pos_type, |builder| {
        let y0 = builder.var("_pc_y0");
        let ih_ty = builder.apps(builder.shift(motive, 0, 1), &[y0]);
        builder.lam("_pc_ih0", ih_ty, |builder| {
            c_x0(builder, builder.var("_pc_y0"))
        })
    });
    let bx1 = builder.lam("_pc_y1", bin_pos_type, |builder| {
        let y1 = builder.var("_pc_y1");
        let ih_ty = builder.apps(builder.shift(motive, 0, 1), &[y1]);
        builder.lam("_pc_ih1", ih_ty, |builder| {
            c_x1(builder, builder.var("_pc_y1"))
        })
    });
    builder.apps(rec, &[motive, b1, b0, bx1, scrutinee])
}

mod arith_ops;
mod div_sqrt;
mod int_bridge;
mod ops;
mod order_laws;

pub(super) use arith_ops::emit_binary_arith_ops;
pub(super) use div_sqrt::emit_binary_div_sqrt_ops;
pub(super) use int_bridge::emit_binary_int_bridge;
pub(super) use ops::emit_binary_ops;
pub(super) use order_laws::emit_binary_order_laws;

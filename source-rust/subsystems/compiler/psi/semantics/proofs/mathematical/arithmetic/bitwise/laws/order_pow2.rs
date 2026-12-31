// Emits non-negative range bounds for `int_and`/`int_or`, `nat_pow2_nat`, and
// `int_or_lt_pow2` (`OrderPow2Laws`).

use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::*;

pub(super) struct OrderPow2Laws {
    pub(super) nat_le_double: u32,
    pub(super) nat_and_fuel_le_right: u32,
    pub(super) int_and_nonneg: u32,
    pub(super) int_and_le_right: u32,
    pub(super) int_or_ge_right: u32,
    pub(super) int_or_ge_left: u32,
    pub(super) nat_half_lt_of_lt_double: u32,
    pub(super) nat_pow2_nat: u32, // Structural `2^k` on `Nat`, matching `NonNeg (nat_pow2_nat k) = int_pow2 (NonNeg k)`.
    pub(super) nonneg_nat_pow2_nat: u32,
    pub(super) int_or_lt_pow2: u32,
}

pub(super) fn emit_order_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    nat_bit_lemmas: &NatBitLemmas,
    comm_zero_laws: &CommZeroLaws,
) -> Option<OrderPow2Laws> {
    let NatBitLemmas {
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_right,
        nat_bit_op_unfold,
        ..
    } = *nat_bit_lemmas;
    let CommZeroLaws { int_or_comm, .. } = *comm_zero_laws;
    // 25. Order helpers for nat_bit_cons:
    //     nat_le_double : Π(a y : Nat). NonNeg a <= NonNeg y -> NonNeg (nat_double a) <= NonNeg (nat_double y)
    //     nat_le_bit_cons : Π(b1 b2 : Two) (a y : Nat).
    //       (if b1 <= b2: (0,0), (0,1), (1,1)) -> NonNeg a <= NonNeg y -> NonNeg (bit_cons b1 a) <= NonNeg (bit_cons b2 y)
    let nat_le_double = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [
            a: nat_type,
            y: nat_type,
            h: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y))),
        ]
        => (call core.int_le, (call core.int_nonneg, (call core.nat_double, (var a))),
            (call core.int_nonneg, (call core.nat_double, (var y))))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let da = (call core.int_double, na);
            let dy = (call core.int_double, ny);
            let s1 = (call order_laws.int_le_subst_left, (call core.int_add, na, na), da, (call core.int_add, ny, ny),
                (sym int_type, da, (call core.int_add, na, na), (call order_laws.int_double_eq_add, na)),
                (call order_laws.int_add_monotone_both, na, ny, na, ny, (var h), (var h)));
            (call order_laws.int_le_subst_right, da, (call core.int_add, ny, ny), dy,
                (sym int_type, dy, (call core.int_add, ny, ny), (call order_laws.int_double_eq_add, ny)), s1)
        }
    }?;

    // 26. nat_and_fuel_le_right : Π(f a y : Nat). NonNeg (nat_bit_op bool_and f a y) <= NonNeg y
    let nat_and_fuel_le_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [f: nat_type, a: nat_type, y: nat_type]
            (call core.int_le,
                (call core.int_nonneg, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and), (var f), (var a), (var y))),
                (call core.int_nonneg, (var y))))
        := {
            let motive = (lam [f: nat_type]
                (pi [a: nat_type, y: nat_type]
                    (call core.int_le,
                        (call core.int_nonneg, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and), (var f), (var a), (var y))),
                        (call core.int_nonneg, (var y)))));
            let zero_case = (lam [_a: nat_type, y: nat_type] {
                let ny = (call core.int_nonneg, (var y));
                (ascribe (call core.int_le, (decl core.int_zero), ny), (pair (var y), (call order_laws.int_add_zero_left, ny)))
            });
            let succ_case = (lam [f: nat_type, ih: (apply motive, (var f)), a: nat_type, y: nat_type] {
                let la = (call bitwise_ops.nat_lsb, (var a));
                let ly = (call bitwise_ops.nat_lsb, (var y));
                let ha = (call bitwise_ops.nat_half, (var a));
                let hy = (call bitwise_ops.nat_half, (var y));
                let high_bits = (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and), (var f), ha, hy);
                let h_dbl = (call nat_le_double, high_bits, hy, (apply (var ih), ha, hy));
                let cm_x = (lam [tx: two] {
                    let ly1 = (shift ly, 0, 1);
                    (call core.int_le,
                        (call core.int_nonneg,
                            (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_and, (var tx), ly1), (shift high_bits, 0, 1))),
                        (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, ly1, (shift hy, 0, 1))))
                });
                let b0 = {
                    let cm_y = (lam [ty: two]
                        (call core.int_le, (call core.int_nonneg, (call core.nat_double, (shift high_bits, 0, 1))),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift hy, 0, 1)))));
                    let y1_le = (call order_laws.int_le_trans, (call core.int_nonneg, (call core.nat_double, high_bits)),
                        (call core.int_nonneg, (call core.nat_double, hy)),
                        (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, hy))), h_dbl,
                        (call nat_le_succ_self, (call core.nat_double, hy)));
                    (case_two cm_y, h_dbl, y1_le, ly)
                };
                let b1 = {
                    let cm_y = (lam [ty: two]
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift high_bits, 0, 1))),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift hy, 0, 1)))));
                    (case_two cm_y, h_dbl,
                        (call nat_le_succ_mono, (call core.nat_double, high_bits), (call core.nat_double, hy), h_dbl),
                        ly)
                };
                let eq_y = (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_bit_cons, ly, hy), (var y),
                    (call nat_reconstruct, (var y)));
                (call order_laws.int_le_subst_right,
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_and, la, ly), high_bits)),
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, ly, hy)),
                    (call core.int_nonneg, (var y)), eq_y, (case_two cm_x, b0, b1, la))
            });
            (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
        }
    }?;

    // 27. nat_or_fuel_ge_right : Π(f a y : Nat). NonNeg y <= NonNeg f -> NonNeg y <= NonNeg (nat_bit_op bool_or f a y)
    let nat_or_fuel_ge_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [f: nat_type, a: nat_type, y: nat_type]
            (arrow (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (var f))),
                (call core.int_le, (call core.int_nonneg, (var y)),
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), (var a), (var y))))))
        := {
            let motive = (lam [f: nat_type]
                (pi [a: nat_type, y: nat_type]
                    (arrow (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (var f))),
                        (call core.int_le, (call core.int_nonneg, (var y)),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), (var a), (var y)))))));
            let zero_case = (lam [
                _a: nat_type,
                y: nat_type,
                hy: (call core.int_le, (call core.int_nonneg, (var y)), (decl core.int_zero)),
            ]
                (var hy));
            let succ_case = (lam [
                f: nat_type,
                ih: (apply motive, (var f)),
                a: nat_type,
                y: nat_type,
                hy_le: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (call core.nat_succ, (var f)))),
            ] {
                let la = (call bitwise_ops.nat_lsb, (var a));
                let ly = (call bitwise_ops.nat_lsb, (var y));
                let ha = (call bitwise_ops.nat_half, (var a));
                let hy = (call bitwise_ops.nat_half, (var y));
                let high_bits = (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), ha, hy);
                let h_dbl = (call nat_le_double, hy, high_bits,
                    (apply (var ih), ha, hy, (call nat_half_le_pred, (var y), (var f), (var hy_le))));
                let cm_x = (lam [tx: two] {
                    let ly1 = (shift ly, 0, 1);
                    (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, ly1, (shift hy, 0, 1))),
                        (call core.int_nonneg,
                            (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_or, (var tx), ly1), (shift high_bits, 0, 1))))
                });
                let b0 = {
                    let cm_y = (lam [ty: two]
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift hy, 0, 1))),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift high_bits, 0, 1)))));
                    (case_two cm_y, h_dbl,
                        (call nat_le_succ_mono, (call core.nat_double, hy), (call core.nat_double, high_bits), h_dbl),
                        ly)
                };
                let b1 = {
                    let cm_y = (lam [ty: two]
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var ty), (shift hy, 0, 1))),
                            (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, (shift high_bits, 0, 1))))));
                    let y0_le = (call order_laws.int_le_trans, (call core.int_nonneg, (call core.nat_double, hy)),
                        (call core.int_nonneg, (call core.nat_double, high_bits)),
                        (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, high_bits))), h_dbl,
                        (call nat_le_succ_self, (call core.nat_double, high_bits)));
                    (case_two cm_y, y0_le,
                        (call nat_le_succ_mono, (call core.nat_double, hy), (call core.nat_double, high_bits), h_dbl),
                        ly)
                };
                let eq_y = (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_bit_cons, ly, hy), (var y),
                    (call nat_reconstruct, (var y)));
                (call order_laws.int_le_subst_left, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, ly, hy)),
                    (call core.int_nonneg, (var y)),
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_or, la, ly), high_bits)),
                    eq_y, (case_two cm_x, b0, b1, la))
            });
            (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
        }
    }?;

    // 28. Int-level range bounds:
    //     int_and_nonneg : Π(a y : Int). 0 <= a -> 0 <= y -> 0 <= int_and a y
    //     int_and_le_right : Π(a y : Int). 0 <= a -> 0 <= y -> int_and a y <= y
    //     int_or_ge_right : Π(a y : Int). 0 <= a -> 0 <= y -> y <= int_or a y
    //     int_or_ge_left : Π(a y : Int). 0 <= a -> 0 <= y -> a <= int_or a y
    let int_and_nonneg = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_le, zero_int, (var a)),
            hy: (call core.int_le, zero_int, (var y)),
        ]
        => (call core.int_le, zero_int, (call bitwise_ops.int_and, (var a), (var y)))
        := {
            let left_term = (var a);
            let ka = (fst (var ha));
            let nka = (call core.int_nonneg, ka);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let result = (call bitwise_ops.nat_and, ka, ky);
            let nres = (call core.int_nonneg, result);
            let s1 = (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, zero_int, (call bitwise_ops.int_and, (var t), (shift nky, 0, 1)))),
                nka, left_term,
                (trans int_type, nka, (call core.int_add, zero_int, nka), left_term,
                    (sym int_type, (call core.int_add, zero_int, nka), nka, (call order_laws.int_add_zero_left, nka)),
                    (snd (var ha))),
                (ascribe (call core.int_le, zero_int, nres), (pair result, (call order_laws.int_add_zero_left, nres))));
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, zero_int, (call bitwise_ops.int_and, (shift left_term, 0, 1), (var t)))),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                s1)
        }
    }?;

    let int_and_le_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_le, zero_int, (var a)),
            hy: (call core.int_le, zero_int, (var y)),
        ]
        => (call core.int_le, (call bitwise_ops.int_and, (var a), (var y)), (var y))
        := {
            let left_term = (var a);
            let ka = (fst (var ha));
            let nka = (call core.int_nonneg, ka);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let s1 = (transport int_type,
                (lam [t: int_type] {
                    let nky1 = (shift nky, 0, 1);
                    (call core.int_le, (call bitwise_ops.int_and, (var t), nky1), nky1)
                }),
                nka, left_term,
                (trans int_type, nka, (call core.int_add, zero_int, nka), left_term,
                    (sym int_type, (call core.int_add, zero_int, nka), nka, (call order_laws.int_add_zero_left, nka)),
                    (snd (var ha))),
                (call nat_and_fuel_le_right, (call core.nat_add, ka, ky), ka, ky));
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, (call bitwise_ops.int_and, (shift left_term, 0, 1), (var t)), (var t))),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                s1)
        }
    }?;

    let int_or_ge_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_le, zero_int, (var a)),
            hy: (call core.int_le, zero_int, (var y)),
        ]
        => (call core.int_le, (var y), (call bitwise_ops.int_or, (var a), (var y)))
        := {
            let left_term = (var a);
            let ka = (fst (var ha));
            let nka = (call core.int_nonneg, ka);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let s1 = (transport int_type,
                (lam [t: int_type] {
                    let nky1 = (shift nky, 0, 1);
                    (call core.int_le, nky1, (call bitwise_ops.int_or, (var t), nky1))
                }),
                nka, left_term,
                (trans int_type, nka, (call core.int_add, zero_int, nka), left_term,
                    (sym int_type, (call core.int_add, zero_int, nka), nka, (call order_laws.int_add_zero_left, nka)),
                    (snd (var ha))),
                (call nat_or_fuel_ge_right, (call core.nat_add, ka, ky), ka, ky, (call nat_le_add_right, ka, ky)));
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, (var t), (call bitwise_ops.int_or, (shift left_term, 0, 1), (var t)))),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                s1)
        }
    }?;

    let int_or_ge_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_le, zero_int, (var a)),
            hy: (call core.int_le, zero_int, (var y)),
        ]
        => (call core.int_le, (var a), (call bitwise_ops.int_or, (var a), (var y)))
        := (call order_laws.int_le_subst_right, (var a), (call bitwise_ops.int_or, (var y), (var a)),
            (call bitwise_ops.int_or, (var a), (var y)), (call int_or_comm, (var y), (var a)),
            (call int_or_ge_right, (var y), (var a), (var hy), (var ha)))
    }?;

    // 29. nat_half_lt_of_lt_double :
    //     Π(a : Nat) (y : Int). int_lt (NonNeg a) (int_double y) -> int_lt (NonNeg (nat_half a)) y
    //     Proof: NonNeg (nat_double (nat_half a)) <= NonNeg a < int_double y,
    //     write int_double y = NonNeg (nat_double (nat_half a)) + NonNeg (S k),
    //     if y <= NonNeg (nat_half a) then int_double y <= int_double (NonNeg (nat_half a)) < int_double y -> Empty!
    //     Wait: we can prove it directly without contradiction using `int_le` witness on `NonNeg (nat_half a)` vs `y`!
    //     Even cleaner: for `y = nat_pow2 k`, `y` is a `NonNeg`, so prove it on `Nat`:
    //     nat_half_lt_of_lt_double_nat : Π(a y : Nat). int_lt (NonNeg a) (NonNeg (nat_double y)) -> int_lt (NonNeg (nat_half a)) (NonNeg y)
    //     Proof by induction on `y`? Wait: if `int_add (NonNeg a) (NonNeg (S k)) = NonNeg (nat_double y)`,
    //     then `a + 1 + k = 2y`, and `2 * half a <= a`, so `2 * half a + 1 + k <= 2y`,
    //     Wait: `2 * half a + 2 <= 2y` because `2 * half a` and `2y` are BOTH EVEN!
    //     So `nat_lt_of_double_lt : Π(x y : Nat). int_lt (NonNeg (nat_double x)) (NonNeg (nat_double y)) -> int_lt (NonNeg x) (NonNeg y)`!
    //     Proof of `nat_lt_of_double_lt` by 8-line `nat_rec` on `x` (generalizing `y`):
    //       x = 0: y = 0 -> 0 < 0 (Empty!); y = S y' -> 0 < S y' (refl!).
    //       x = S x': y = 0 -> S (S (2x')) < 0 (Empty!); y = S y' -> peel two S's via `nat_le_pred_of_succ` twice -> IH x' y'!
    let nat_le_zero_empty = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            k: (decl core.nat),
            h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var k))), (decl core.int_zero)),
        ]
        => (empty)
        := {
            let motive = (fst (var h));
            (call order_laws.int_nonneg_succ_ne_zero, (call core.nat_add, (var k), motive),
                (trans int_type, (call core.int_nonneg, (call core.nat_succ, (call core.nat_add, (var k), motive))),
                    (call core.int_add, (call core.int_nonneg, (call core.nat_succ, (var k))), (call core.int_nonneg, motive)),
                    (decl core.int_zero),
                    (sym int_type,
                        (call core.int_add, (call core.int_nonneg, (call core.nat_succ, (var k))), (call core.int_nonneg, motive)),
                        (call core.int_nonneg, (call core.nat_succ, (call core.nat_add, (var k), motive))),
                        (call order_laws.int_add_nonneg_add, (call core.nat_succ, (var k)), motive)),
                    (snd (var h))))
        }
    }?;

    let nat_lt_of_double_lt = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: nat_type, y: nat_type]
            (arrow
                (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, (var x)))),
                    (call core.int_nonneg, (call core.nat_double, (var y)))),
                (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var x))), (call core.int_nonneg, (var y)))))
        := {
            let motive = (lam [x: nat_type]
                (pi [y: nat_type]
                    (arrow
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, (var x)))),
                            (call core.int_nonneg, (call core.nat_double, (var y)))),
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var x))), (call core.int_nonneg, (var y))))));
            let zero_case = {
                let mot_y = (lam [y: nat_type]
                    (arrow
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (decl core.nat_zero))),
                            (call core.int_nonneg, (call core.nat_double, (var y)))),
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (decl core.nat_zero))),
                            (call core.int_nonneg, (var y)))));
                let y_z = (lam [
                    h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (decl core.nat_zero))), (decl core.int_zero)),
                ]
                    (var h));
                let y_s = (lam [
                    k: nat_type,
                    _ih: (apply mot_y, (var k)),
                    _h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (decl core.nat_zero))),
                        (call core.int_nonneg, (call core.nat_double, (call core.nat_succ, (var k))))),
                ] {
                    let one_n = (call core.nat_succ, (decl core.nat_zero));
                    (ascribe
                        (call core.int_le, (call core.int_nonneg, one_n), (call core.int_nonneg, (call core.nat_succ, (var k)))),
                        (pair (var k), (call order_laws.int_add_nonneg_add, one_n, (var k))))
                });
                (lam [y: nat_type] (apply nrec, mot_y, y_z, y_s, (var y)))
            };
            let succ_case = (lam [x: nat_type, ih: (apply motive, (var x))] {
                let value_term = (var x);
                let induction_hypothesis = (var ih);
                let sx = (call core.nat_succ, value_term);
                let mot_y = (lam [y: nat_type] {
                    let sx1 = (shift sx, 0, 1);
                    (arrow
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, sx1))),
                            (call core.int_nonneg, (call core.nat_double, (var y)))),
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, sx1)), (call core.int_nonneg, (var y))))
                });
                let y_z = (lam [
                    h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, sx))),
                        (decl core.int_zero)),
                ] {
                    let sx1 = (shift sx, 0, 1);
                    (empty_eliminate (call core.int_le, (call core.int_nonneg, (call core.nat_succ, sx1)), (decl core.int_zero)),
                        (call nat_le_zero_empty, (call core.nat_double, sx1), (var h)))
                });
                let y_s = (lam [
                    y: nat_type,
                    _ihy: (apply (shift mot_y, 0, 1), (var y)),
                    h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, (shift sx, 0, 2)))),
                        (call core.int_nonneg, (call core.nat_double, (call core.nat_succ, (var y))))),
                ] {
                    let x3 = (shift value_term, 0, 3);
                    let dx = (call core.nat_double, x3);
                    let dy = (call core.nat_double, (var y));
                    let multi_argument_application_2 = (call nat_le_pred_of_succ, (call core.nat_succ, dx), dy,
                        (call nat_le_pred_of_succ, (call core.nat_succ, (call core.nat_succ, dx)), (call core.nat_succ, dy), (var h)));
                    (call nat_le_succ_mono, (call core.nat_succ, x3), (var y), (apply (shift induction_hypothesis, 0, 3), (var y), multi_argument_application_2))
                });
                (lam [y: nat_type]
                    (apply nrec, (shift mot_y, 0, 1), (shift y_z, 0, 1), (shift y_s, 0, 1), (var y)))
            });
            (lam [x: nat_type] (apply nrec, motive, zero_case, succ_case, (var x)))
        }
    }?;

    // 30. nat_half_lt_of_lt_double :
    //     Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (nat_double y)) -> int_le (NonNeg (S (nat_half a))) (NonNeg y)
    let nat_half_lt_of_lt_double = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let two = (two);
        [
            a: nat_type,
            y: nat_type,
            h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))),
                (call core.int_nonneg, (call core.nat_double, (var y)))),
        ]
        => (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_half, (var a)))),
            (call core.int_nonneg, (var y)))
        := {
            let ha = (call bitwise_ops.nat_half, (var a));
            let la = (call bitwise_ops.nat_lsb, (var a));
            let dha = (call core.nat_double, ha);
            let cm = (lam [t: two] {
                let ha1 = (shift ha, 0, 1);
                (call core.int_le, (call core.int_nonneg, (call core.nat_double, ha1)),
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var t), ha1)))
            });
            let dha_le_a = (call order_laws.int_le_subst_right, (call core.int_nonneg, dha),
                (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, la, ha)), (call core.int_nonneg, (var a)),
                (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_bit_cons, la, ha), (var a),
                    (call nat_reconstruct, (var a))),
                (case_two cm, (call order_laws.int_le_refl, (call core.int_nonneg, dha)), (call nat_le_succ_self, dha), la));
            let sdha_le_dy = (call order_laws.int_le_trans, (call core.int_nonneg, (call core.nat_succ, dha)),
                (call core.int_nonneg, (call core.nat_succ, (var a))),
                (call core.int_nonneg, (call core.nat_double, (var y))),
                (call nat_le_succ_mono, dha, (var a), dha_le_a), (var h));
            (call nat_lt_of_double_lt, ha, (var y), sdha_le_dy)
        }
    }?;

    // 31. nat_pow2_nat : Nat -> Nat (0 => 1, S k => nat_double (nat_pow2_nat k))
    //     and nonneg_nat_pow2_nat : Π(k : Nat). Id Int (NonNeg (nat_pow2_nat k)) (nat_pow2 k)
    let nat_pow2_nat = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.nat), (decl core.nat))
        := {
            let motive = (lam [_: nat_type] nat_type);
            let zero_proof = (call core.nat_succ, (decl core.nat_zero));
            let succ_case = (lam [_k: nat_type, ih: nat_type] (call core.nat_double, (var ih)));
            (lam [k: nat_type] (apply nrec, motive, zero_proof, succ_case, (var k)))
        }
    }?;

    let nonneg_nat_pow2_nat = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: (decl core.nat)]
            (id int_type, (call core.int_nonneg, (call nat_pow2_nat, (var k))), (call pow2_laws.nat_pow2, (var k))))
        := {
            let motive = (lam [k: nat_type]
                (id int_type, (call core.int_nonneg, (call nat_pow2_nat, (var k))), (call pow2_laws.nat_pow2, (var k))));
            let zero_proof = (refl int_type, (decl core.int_one));
            let succ_case = (lam [
                k: nat_type,
                ih: (id int_type, (call core.int_nonneg, (call nat_pow2_nat, (var k))), (call pow2_laws.nat_pow2, (var k))),
            ]
                (cong int_type, int_type, (decl core.int_double), (call core.int_nonneg, (call nat_pow2_nat, (var k))),
                    (call pow2_laws.nat_pow2, (var k)), (var ih)));
            (lam [k: nat_type] (apply nrec, motive, zero_proof, succ_case, (var k)))
        }
    }?;

    // 32. nat_or_lt_pow2 :
    //     Π(k a y : Nat).
    //       NonNeg (S a) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S y) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S (nat_or a y)) <= NonNeg (nat_pow2_nat k)
    let nat_or_lt_pow2 = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: nat_type, a: nat_type, y: nat_type] {
            let pk = (call core.int_nonneg, (call nat_pow2_nat, (var k)));
            (arrow (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))), pk),
                (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var y))), pk),
                (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_or, (var a), (var y)))),
                    pk))
        })
        := {
            let motive = (lam [k: nat_type]
                (pi [a: nat_type, y: nat_type] {
                    let pk = (call core.int_nonneg, (call nat_pow2_nat, (var k)));
                    (arrow (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))), pk),
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var y))), pk),
                        (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_or, (var a), (var y)))),
                            pk))
                }));
            let zero_case = (lam [a: nat_type, y: nat_type] {
                let one = (decl core.int_one);
                (lam [
                    ha: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))), one),
                    hy: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var y))), one),
                ] {
                    let right_term = (var y);
                    let nz = (decl core.nat_zero);
                    let congruence_proof_1 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_or, (var t), (shift right_term, 0, 1))),
                        (var a), nz,
                        (call nat_eq_zero_of_le_zero, (var a), (call nat_le_pred_of_succ, (var a), nz, (var ha))));
                    let congruence_proof_2 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_or, nz, (var t))), right_term, nz,
                        (call nat_eq_zero_of_le_zero, right_term, (call nat_le_pred_of_succ, right_term, nz, (var hy))));
                    let e_s = (cong nat_type, int_type, (lam [t: nat_type] (call core.int_nonneg, (call core.nat_succ, (var t)))),
                        (call bitwise_ops.nat_or, (var a), right_term), nz,
                        (trans nat_type, (call bitwise_ops.nat_or, (var a), right_term), (call bitwise_ops.nat_or, nz, right_term), nz,
                            congruence_proof_1, congruence_proof_2));
                    (call order_laws.int_le_subst_left, one,
                        (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_or, (var a), right_term))),
                        one,
                        (sym int_type, (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_or, (var a), right_term))), one,
                            e_s),
                        (call order_laws.int_le_refl, one))
                })
            });
            let succ_case = (lam [k: nat_type, ih: (apply motive, (var k)), a: nat_type, y: nat_type] {
                let ha_ty = (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))),
                    (call core.int_nonneg, (call core.nat_double, (call nat_pow2_nat, (var k)))));
                (lam [ha: ha_ty] {
                    let hy_ty = (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var y))),
                        (call core.int_nonneg, (call core.nat_double, (call nat_pow2_nat, (var k)))));
                    (lam [hy: hy_ty] {
                        let pk_n = (call nat_pow2_nat, (var k));
                        let dpk_n = (call core.nat_double, pk_n);
                        let ha = (call bitwise_ops.nat_half, (var a));
                        let hy = (call bitwise_ops.nat_half, (var y));
                        let high_bits = (call bitwise_ops.nat_or, ha, hy);
                        let h_hi = (apply (var ih), ha, hy, (call nat_half_lt_of_lt_double, (var a), pk_n, (var ha)),
                            (call nat_half_lt_of_lt_double, (var y), pk_n, (var hy)));
                        let h_dbl = (call nat_le_double, (call core.nat_succ, high_bits), pk_n, h_hi);
                        let bit = (call bitwise_ops.bool_or, (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_lsb, (var y)));
                        let cm = (lam [t: two]
                            (call core.int_le,
                                (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_bit_cons, (var t), (shift high_bits, 0, 1)))),
                                (call core.int_nonneg, (shift dpk_n, 0, 1))));
                        let b0 = (call order_laws.int_le_trans, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, high_bits))),
                            (call core.int_nonneg, (call core.nat_succ, (call core.nat_succ, (call core.nat_double, high_bits)))),
                            (call core.int_nonneg, dpk_n),
                            (call nat_le_succ_self, (call core.nat_succ, (call core.nat_double, high_bits))),
                            h_dbl);
                        let e_s = (cong nat_type, int_type, (lam [t: nat_type] (call core.int_nonneg, (call core.nat_succ, (var t)))),
                            (call bitwise_ops.nat_bit_cons, bit, high_bits),
                            (call bitwise_ops.nat_or, (var a), (var y)),
                            (sym nat_type, (call bitwise_ops.nat_or, (var a), (var y)), (call bitwise_ops.nat_bit_cons, bit, high_bits),
                                (call nat_bit_op_unfold, (decl bitwise_ops.bool_or), (refl two, (two_zero)), (var a), (var y))));
                        (call order_laws.int_le_subst_left,
                            (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_bit_cons, bit, high_bits))),
                            (call core.int_nonneg, (call core.nat_succ, (call bitwise_ops.nat_or, (var a), (var y)))),
                            (call core.int_nonneg, dpk_n), e_s, (case_two cm, b0, h_dbl, bit))
                    })
                })
            });
            (lam [k: nat_type] (apply nrec, motive, zero_case, succ_case, (var k)))
        }
    }?;

    // 33. int_or_lt_pow2 :
    //     Π(k : Nat) (a y : Int).
    //       0 <= a -> int_lt a (nat_pow2 k) -> 0 <= y -> int_lt y (nat_pow2 k) -> int_lt (int_or a y) (nat_pow2 k)
    let int_or_lt_pow2 = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        [k: (decl core.nat), a: int_type, y: int_type]
        => {
            let pk = (call pow2_laws.nat_pow2, (var k));
            (arrow (call core.int_le, zero_int, (var a)), (call core.int_lt, (var a), pk),
                (call core.int_le, zero_int, (var y)), (call core.int_lt, (var y), pk),
                (call core.int_lt, (call bitwise_ops.int_or, (var a), (var y)), pk))
        }
        := (lam [
            ha: (call core.int_le, zero_int, (var a)),
            lta: (call core.int_lt, (var a), (call pow2_laws.nat_pow2, (var k))),
            hy: (call core.int_le, zero_int, (var y)),
            lty: (call core.int_lt, (var y), (call pow2_laws.nat_pow2, (var k))),
        ] {
            let left_term = (var a);
            let ka = (fst (var ha));
            let nka = (call core.int_nonneg, ka);
            let ea = (trans int_type, nka, (call core.int_add, zero_int, nka), left_term,
                (sym int_type, (call core.int_add, zero_int, nka), nka, (call order_laws.int_add_zero_left, nka)),
                (snd (var ha)));
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let ey = (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                (snd (var hy)));
            let pk = (call pow2_laws.nat_pow2, (var k));
            let npk = (call core.int_nonneg, (call nat_pow2_nat, (var k)));
            let epk = (call nonneg_nat_pow2_nat, (var k));
            let lta_npk = (call order_laws.int_lt_subst_right, nka, pk, npk, (sym int_type, npk, pk, epk),
                (call order_laws.int_lt_subst_left, left_term, nka, pk, (sym int_type, nka, left_term, ea), (var lta)));
            let lty_npk = (call order_laws.int_lt_subst_right, nky, pk, npk, (sym int_type, npk, pk, epk),
                (call order_laws.int_lt_subst_left, (var y), nky, pk, (sym int_type, nky, (var y), ey), (var lty)));
            let le_or = (call nat_or_lt_pow2, (var k), ka, ky, (call order_laws.int_lt_to_add_one_le, nka, npk, lta_npk),
                (call order_laws.int_lt_to_add_one_le, nky, npk, lty_npk));
            let n_or = (call core.int_nonneg, (call bitwise_ops.nat_or, ka, ky));
            let s1 = (transport int_type,
                (lam [t: int_type]
                    (call core.int_lt, (call bitwise_ops.int_or, (var t), (shift nky, 0, 1)), (shift pk, 0, 1))),
                nka, left_term, ea,
                (call order_laws.int_lt_subst_right, n_or, npk, pk, epk,
                    (call order_laws.int_add_one_le_to_lt, n_or, npk, le_or)));
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_lt, (call bitwise_ops.int_or, (shift left_term, 0, 1), (var t)), (shift pk, 0, 1))),
                nky, (var y), ey, s1)
        })
    }?;
    Some(OrderPow2Laws {
        nat_le_double,
        nat_and_fuel_le_right,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_right,
        int_or_ge_left,
        nat_half_lt_of_lt_double,
        nat_pow2_nat,
        nonneg_nat_pow2_nat,
        int_or_lt_pow2,
    })
}

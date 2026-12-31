// Emits `2^k` block-splitting theorems (`int_and_split_pow2`, `int_or_split_pow2`) and
// signed-left range bounds, assembling the complete `IntegerBitwiseLaws` bundle.

use super::comm_zero::CommZeroLaws;
use super::nat_bits::NatBitLemmas;
use super::order_pow2::OrderPow2Laws;
use super::*;

pub(super) fn emit_split_signed_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    binary_add_laws: IntegerBinaryAddLaws,
    nat_bit_lemmas: &NatBitLemmas,
    comm_zero_laws: &CommZeroLaws,
    order_pow2_laws: &OrderPow2Laws,
) -> Option<IntegerBitwiseLaws> {
    let NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_eq_zero_of_le_zero,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
        ..
    } = *nat_bit_lemmas;
    let CommZeroLaws {
        nat_add_comm,
        int_and_comm,
        int_or_comm,
        int_and_zero_left,
        int_and_zero_right,
        int_or_zero_left,
        int_or_zero_right,
        int_double_nonneg,
        int_odd_nonneg,
        int_pow2_step,
        int_mul_pow2_zero,
        int_mul_pow2_step,
        int_and_double_double,
        int_and_double_odd,
        int_and_odd_double,
        int_and_odd_odd,
        int_or_double_double,
        int_or_double_odd,
        int_or_odd_double,
        int_or_odd_odd,
    } = *comm_zero_laws;
    let OrderPow2Laws {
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
    } = *order_pow2_laws;
    // 34. Helpers for block splitting:
    //     nat_mul_double_right : Π(a y : Nat). Id Nat (nat_mul a (nat_double y)) (nat_double (nat_mul a y))
    //     nat_add_double_bit_cons : Π(x : Nat) (bit : Two) (y : Nat).
    //       Id Nat (nat_add (nat_double x) (bit_cons bit y)) (bit_cons bit (nat_add x y))
    //     nat_mul_one_right : Π(a : Nat). Id Nat (nat_mul a (S 0)) a
    //     nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_mul_double_right = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [a: nat_type, y: nat_type]
        => (id nat_type, (call core.nat_mul, (var a), (call core.nat_double, (var y))),
            (call core.nat_double, (call core.nat_mul, (var a), (var y))))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let dy = (call core.nat_double, (var y));
            let ndy = (call core.int_nonneg, dy);
            let lhs_n = (call core.nat_mul, (var a), dy);
            let rhs_n = (call core.nat_double, (call core.nat_mul, (var a), (var y)));
            let e1 = (sym int_type, (call core.int_mul, na, ndy), (call core.int_nonneg, lhs_n),
                (call mul_laws.int_mul_nonneg_nat, (var a), dy));
            let e4 = (cong int_type, int_type, (decl core.int_double), (call core.int_mul, ny, na), (call core.int_mul, na, ny),
                (call mul_laws.int_mul_comm, ny, na));
            let congruence_proof_5 = (cong int_type, int_type, (decl core.int_double), (call core.int_mul, na, ny),
                (call core.int_nonneg, (call core.nat_mul, (var a), (var y))),
                (call mul_laws.int_mul_nonneg_nat, (var a), (var y)));
            (call int_nonneg_inj, lhs_n, rhs_n,
                (trans_chain int_type, (call core.int_nonneg, lhs_n), [(call core.int_mul, na, ndy), e1],
                    [(call core.int_mul, ndy, na), (call mul_laws.int_mul_comm, na, ndy)],
                    [(call core.int_double, (call core.int_mul, ny, na)), (call mul_laws.int_double_mul, ny, na)],
                    [(call core.int_double, (call core.int_mul, na, ny)), e4],
                    [(call core.int_nonneg, rhs_n), congruence_proof_5]))
        }
    }?;

    let nat_add_double_bit_cons = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: nat_type, bit: two, y: nat_type]
            (id nat_type,
                (call core.nat_add, (call core.nat_double, (var x)), (call bitwise_ops.nat_bit_cons, (var bit), (var y))),
                (call bitwise_ops.nat_bit_cons, (var bit), (call core.nat_add, (var x), (var y)))))
        := {
            let motive = (lam [x: nat_type]
                (pi [bit: two, y: nat_type]
                    (id nat_type,
                        (call core.nat_add, (call core.nat_double, (var x)), (call bitwise_ops.nat_bit_cons, (var bit), (var y))),
                        (call bitwise_ops.nat_bit_cons, (var bit), (call core.nat_add, (var x), (var y))))));
            let zero_case = (lam [bit: two, y: nat_type] (refl nat_type, (call bitwise_ops.nat_bit_cons, (var bit), (var y))));
            let succ_case = (lam [x: nat_type, ih: (apply motive, (var x)), bit: two, y: nat_type] {
                let e_ss = (cong nat_type, nat_type, (lam [t: nat_type] (call core.nat_succ, (call core.nat_succ, (var t)))),
                    (call core.nat_add, (call core.nat_double, (var x)), (call bitwise_ops.nat_bit_cons, (var bit), (var y))),
                    (call bitwise_ops.nat_bit_cons, (var bit), (call core.nat_add, (var x), (var y))),
                    (apply (var ih), (var bit), (var y)));
                let sum_term = (call core.nat_add, (var x), (var y));
                let cm = (lam [t: two] {
                    let q1 = (shift sum_term, 0, 1);
                    (id nat_type, (call core.nat_succ, (call core.nat_succ, (call bitwise_ops.nat_bit_cons, (var t), q1))),
                        (call bitwise_ops.nat_bit_cons, (var t), (call core.nat_succ, q1)))
                });
                let e_bit = (case_two cm, (refl nat_type, (call core.nat_succ, (call core.nat_succ, (call core.nat_double, sum_term)))),
                    (refl nat_type,
                        (call core.nat_succ, (call core.nat_succ, (call core.nat_succ, (call core.nat_double, sum_term))))),
                    (var bit));
                (trans nat_type,
                    (call core.nat_add, (call core.nat_double, (call core.nat_succ, (var x))),
                        (call bitwise_ops.nat_bit_cons, (var bit), (var y))),
                    (call core.nat_succ, (call core.nat_succ, (call bitwise_ops.nat_bit_cons, (var bit), sum_term))),
                    (call bitwise_ops.nat_bit_cons, (var bit), (call core.nat_succ, sum_term)), e_ss, e_bit)
            });
            (lam [x: nat_type] (apply nrec, motive, zero_case, succ_case, (var x)))
        }
    }?;

    let nat_mul_one_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let one_n = (call core.nat_succ, (decl core.nat_zero));
        let int_type = (decl core.int);
        (pi [a: nat_type] (id nat_type, (call core.nat_mul, (var a), one_n), (var a)))
        := (lam [a: (decl core.nat)] {
            let na = (call core.int_nonneg, (var a));
            let a1 = (call core.nat_mul, (var a), one_n);
            (call int_nonneg_inj, a1, (var a),
                (trans int_type, (call core.int_nonneg, a1), (call core.int_mul, na, (decl core.int_one)), na,
                    (sym int_type, (call core.int_mul, na, (decl core.int_one)), (call core.int_nonneg, a1),
                        (call mul_laws.int_mul_nonneg_nat, (var a), one_n)),
                    (call mul_laws.int_mul_one_right, na)))
        })
    }?;

    let nat_add_zero_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        (pi [a: nat_type] (id nat_type, (call core.nat_add, (var a), (decl core.nat_zero)), (var a)))
        := (lam [a: (decl core.nat)] (call nat_add_comm, (var a), (decl core.nat_zero)))
    }?;

    // 35. nat_bit_op_split_pow2 :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(k : Nat) (a_hi a_lo b_hi b_lo : Nat).
    //       NonNeg (S a_lo) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S b_lo) <= NonNeg (nat_pow2_nat k) ->
    //       Id Nat
    //         (nat_op op (nat_add (nat_mul a_hi (nat_pow2_nat k)) a_lo)
    //                    (nat_add (nat_mul b_hi (nat_pow2_nat k)) b_lo))
    //         (nat_add (nat_mul (nat_op op a_hi b_hi) (nat_pow2_nat k))
    //                  (nat_op op a_lo b_lo))
    //     where nat_op op x y = nat_bit_op op (nat_add x y) x y
    let nat_bit_op_split_pow2 = define_term! { arena, declarations, |builder|
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        let nz = (decl core.nat_zero);
        (pi [
            op: (arrow two, two, two),
            _h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)),
            k: nat_type,
            ah: nat_type,
            al: nat_type,
            bh: nat_type,
            bl: nat_type,
        ] {
            let pk = (call nat_pow2_nat, (var k));
            let npk = (call core.int_nonneg, pk);
            let a_full = (call core.nat_add, (call core.nat_mul, (var ah), pk), (var al));
            let b_full = (call core.nat_add, (call core.nat_mul, (var bh), pk), (var bl));
            let rhs = (call core.nat_add,
                (call core.nat_mul,
                    (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, (var ah), (var bh)), (var ah), (var bh)),
                    pk),
                (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, (var al), (var bl)), (var al), (var bl)));
            (arrow (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var al))), npk),
                (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var bl))), npk),
                (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, a_full, b_full), a_full, b_full), rhs))
        })
        := {
            let one_n = (call core.nat_succ, nz);
            (lam [
                op: (arrow two, two, two),
                h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)),
            ] {
                let operation = (var op);
                let motive = (lam [k: nat_type] {
                    let op1 = (shift operation, 0, 1);
                    (pi [ah: nat_type, al: nat_type, bh: nat_type, bl: nat_type] {
                        let shifted_term_5 = (shift op1, 0, 4);
                        let pk = (call nat_pow2_nat, (var k));
                        let npk = (call core.int_nonneg, pk);
                        let a_full = (call core.nat_add, (call core.nat_mul, (var ah), pk), (var al));
                        let b_full = (call core.nat_add, (call core.nat_mul, (var bh), pk), (var bl));
                        let rhs = (call core.nat_add,
                            (call core.nat_mul,
                                (call bitwise_ops.nat_bit_op, shifted_term_5, (call core.nat_add, (var ah), (var bh)), (var ah), (var bh)),
                                pk),
                            (call bitwise_ops.nat_bit_op, shifted_term_5, (call core.nat_add, (var al), (var bl)), (var al), (var bl)));
                        (arrow (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var al))), npk),
                            (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var bl))), npk),
                            (id nat_type, (call bitwise_ops.nat_bit_op, shifted_term_5, (call core.nat_add, a_full, b_full), a_full, b_full), rhs))
                    })
                });
                let z_case = (lam [ah: nat_type, al: nat_type, bh: nat_type, bl: nat_type] {
                    let one_i = (decl core.int_one);
                    (lam [
                        hal: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var al))), one_i),
                        hbl: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var bl))), one_i),
                    ] {
                        let operation = (var op);
                        let ah = (var ah);
                        let bh = (var bh);
                        let bl = (var bl);
                        let al0 = (call nat_eq_zero_of_le_zero, (var al), (call nat_le_pred_of_succ, (var al), nz, (var hal)));
                        let bl0 = (call nat_eq_zero_of_le_zero, bl, (call nat_le_pred_of_succ, bl, nz, (var hbl)));
                        let a_full = (call core.nat_add, (call core.nat_mul, ah, one_n), (var al));
                        let b_full = (call core.nat_add, (call core.nat_mul, bh, one_n), bl);
                        let e_af = {
                            let s1 = (cong nat_type, nat_type,
                                (lam [t: nat_type]
                                    (call core.nat_add, (call core.nat_mul, (shift ah, 0, 1), one_n), (var t))),
                                (var al), nz, al0);
                            (trans_chain nat_type, a_full, [(call core.nat_add, (call core.nat_mul, ah, one_n), nz), s1],
                                [(call core.nat_mul, ah, one_n), (call nat_add_zero_right, (call core.nat_mul, ah, one_n))],
                                [ah, (call nat_mul_one_right, ah)])
                        };
                        let e_bf = {
                            let s1 = (cong nat_type, nat_type,
                                (lam [t: nat_type]
                                    (call core.nat_add, (call core.nat_mul, (shift bh, 0, 1), one_n), (var t))),
                                bl, nz, bl0);
                            (trans_chain nat_type, b_full, [(call core.nat_add, (call core.nat_mul, bh, one_n), nz), s1],
                                [(call core.nat_mul, bh, one_n), (call nat_add_zero_right, (call core.nat_mul, bh, one_n))],
                                [bh, (call nat_mul_one_right, bh)])
                        };
                        let hi_op = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ah, bh), ah, bh);
                        let lo_op = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, (var al), bl), (var al), bl);
                        let e_l1 = (cong nat_type, nat_type,
                            (lam [t: nat_type] {
                                let bf1 = (shift b_full, 0, 1);
                                (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, (var t), bf1), (var t), bf1)
                            }),
                            a_full, ah, e_af);
                        let e_l2 = (cong nat_type, nat_type,
                            (lam [t: nat_type] {
                                let ah1 = (shift ah, 0, 1);
                                (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, ah1, (var t)), ah1, (var t))
                            }),
                            b_full, bh, e_bf);
                        let e_lo1 = (cong nat_type, nat_type,
                            (lam [t: nat_type] {
                                let bl1 = (shift bl, 0, 1);
                                (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, (var t), bl1), (var t), bl1)
                            }),
                            (var al), nz, al0);
                        let e_lo2 = (cong nat_type, nat_type,
                            (lam [t: nat_type]
                                (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, nz, (var t)), nz, (var t))),
                            bl, nz, bl0);
                        let rhs = (call core.nat_add, (call core.nat_mul, hi_op, one_n), lo_op);
                        let e_r1 = (cong nat_type, nat_type,
                            (lam [t: nat_type]
                                (call core.nat_add, (call core.nat_mul, (shift hi_op, 0, 1), one_n), (var t))),
                            lo_op, nz,
                            (trans nat_type, lo_op, (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, nz, bl), nz, bl), nz, e_lo1,
                                e_lo2));
                        (trans_chain nat_type,
                            (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, a_full, b_full), a_full, b_full),
                            [(call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ah, b_full), ah, b_full), e_l1],
                            [hi_op, e_l2],
                            [rhs, (sym nat_type, rhs, hi_op,
                                    (trans_chain nat_type, rhs, [(call core.nat_add, (call core.nat_mul, hi_op, one_n), nz), e_r1],
                                        [(call core.nat_mul, hi_op, one_n), (call nat_add_zero_right, (call core.nat_mul, hi_op, one_n))],
                                        [hi_op, (call nat_mul_one_right, hi_op)]))])
                    })
                });
                let s_case = (lam [
                    k: nat_type,
                    ih: (apply (shift motive, 0, 1), (var k)),
                    ah: nat_type,
                    al: nat_type,
                    bh: nat_type,
                    bl: nat_type,
                ] {
                    let hal_type = (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var al))),
                        (call core.int_nonneg, (call core.nat_double, (call nat_pow2_nat, (var k)))));
                    (lam [hal: hal_type] {
                        let hbl_type = (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var bl))),
                            (call core.int_nonneg, (call core.nat_double, (call nat_pow2_nat, (var k)))));
                        (lam [hbl: hbl_type] {
                            let operation = (var op);
                            let ah = (var ah);
                            let al = (var al);
                            let bh = (var bh);
                            let bl = (var bl);
                            let pk = (call nat_pow2_nat, (var k));
                            let dpk = (call core.nat_double, pk);
                            let hal_n = (call bitwise_ops.nat_half, al);
                            let lal = (call bitwise_ops.nat_lsb, al);
                            let hbl_n = (call bitwise_ops.nat_half, bl);
                            let lbl = (call bitwise_ops.nat_lsb, bl);
                            let qa = (call core.nat_add, (call core.nat_mul, ah, pk), hal_n);
                            let qb = (call core.nat_add, (call core.nat_mul, bh, pk), hbl_n);
                            let a_full = (call core.nat_add, (call core.nat_mul, ah, dpk), al);
                            let b_full = (call core.nat_add, (call core.nat_mul, bh, dpk), bl);
                            let ca = (call bitwise_ops.nat_bit_cons, lal, qa);
                            let cb = (call bitwise_ops.nat_bit_cons, lbl, qb);
                            let decompose = (expr |hi_v: TermHandle,
                                                                             lo_v: TermHandle,
                                                                             l_v: TermHandle,
                                                                             h_v: TermHandle| {
                                                                let mul_dpk = kernel_term!(builder, (call core.nat_mul, hi_v, dpk));
                                                                let d_mul_pk = kernel_term!(builder, (call core.nat_double, (call core.nat_mul, hi_v, pk)));
                                                                let full = kernel_term!(builder, (call core.nat_add, mul_dpk, lo_v));
                                                                let natural_sum_1 = kernel_term!(builder, (call core.nat_add, d_mul_pk, lo_v));
                                                                let recon = kernel_term!(builder, (call bitwise_ops.nat_bit_cons, l_v, h_v));
                                                                let natural_sum_2 = kernel_term!(builder, (call core.nat_add, d_mul_pk, recon));
                                                                let sum_term = kernel_term!(builder, (call core.nat_add, (call core.nat_mul, hi_v, pk), h_v));
                                                                let end = kernel_term!(builder, (call bitwise_ops.nat_bit_cons, l_v, sum_term));
                                                                let e1 = kernel_term!(builder, (cong nat_type, nat_type, (lam [t: nat_type] (call core.nat_add, (var t), (shift lo_v, 0, 1))), mul_dpk,
    d_mul_pk, (call nat_mul_double_right, hi_v, pk)));
                                                                let e2 = kernel_term!(builder, (cong nat_type, nat_type, (lam [t: nat_type] (call core.nat_add, (shift d_mul_pk, 0, 1), (var t))), lo_v, recon,
    (sym nat_type, recon, lo_v, (call nat_reconstruct, lo_v))));
                                                                let e3 = kernel_term!(builder, (call nat_add_double_bit_cons, (call core.nat_mul, hi_v, pk), l_v, h_v));
                                                                let e12 = kernel_term!(builder, (trans nat_type, full, natural_sum_1, natural_sum_2, e1, e2));
                                                                kernel_term!(builder, (trans nat_type, full, natural_sum_2, end, e12, e3))
                                                            });
                            let e_a = (expr decompose(ah, al, lal, hal_n));
                            let e_b = (expr decompose(bh, bl, lbl, hbl_n));
                            let bit = (apply operation, lal, lbl);
                            let op_q = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, qa, qb), qa, qb);
                            let hi_op = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ah, bh), ah, bh);
                            let lo_half_op = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, hal_n, hbl_n), hal_n, hbl_n);
                            let lo_op = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, al, bl), al, bl);
                            let q_split = (call core.nat_add, (call core.nat_mul, hi_op, pk), lo_half_op);
                            let natural_bit_cons_application_4 = (call bitwise_ops.nat_bit_cons, bit, q_split);
                            let d_hi_pk = (call core.nat_double, (call core.nat_mul, hi_op, pk));
                            let bit_lo_half = (call bitwise_ops.nat_bit_cons, bit, lo_half_op);
                            let natural_sum_5 = (call core.nat_add, d_hi_pk, bit_lo_half);
                            let hi_dpk = (call core.nat_mul, hi_op, dpk);
                            let p1 = (cong nat_type, nat_type,
                                (lam [t: nat_type] {
                                    let bf1 = (shift b_full, 0, 1);
                                    (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, (var t), bf1), (var t), bf1)
                                }),
                                a_full, ca, e_a);
                            let p2 = (cong nat_type, nat_type,
                                (lam [t: nat_type] {
                                    let ca1 = (shift ca, 0, 1);
                                    (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, ca1, (var t)), ca1, (var t))
                                }),
                                b_full, cb, e_b);
                            let ih_eq = (apply (var ih), ah, hal_n, bh, hbl_n, (call nat_half_lt_of_lt_double, al, pk, (var hal)),
                                (call nat_half_lt_of_lt_double, bl, pk, (var hbl)));
                            let p4 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift bit, 0, 1), (var t))), op_q,
                                q_split, ih_eq);
                            let congruence_proof_6 = (cong nat_type, nat_type, (lam [t: nat_type] (call core.nat_add, (var t), (shift bit_lo_half, 0, 1))), d_hi_pk,
                                hi_dpk, (sym nat_type, hi_dpk, d_hi_pk, (call nat_mul_double_right, hi_op, pk)));
                            let congruence_proof_7 = (cong nat_type, nat_type, (lam [t: nat_type] (call core.nat_add, (shift hi_dpk, 0, 1), (var t))), bit_lo_half,
                                lo_op,
                                (sym nat_type, lo_op, bit_lo_half, (call nat_bit_op_unfold, operation, (var h00), al, bl)));
                            (trans_chain nat_type,
                                (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, a_full, b_full), a_full, b_full),
                                [(call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ca, b_full), ca, b_full), p1],
                                [(call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ca, cb), ca, cb), p2],
                                [(call bitwise_ops.nat_bit_cons, bit, op_q), (call nat_bit_op_step_cons, operation, (var h00), lal, lbl, qa, qb)],
                                [natural_bit_cons_application_4, p4],
                                [natural_sum_5, (sym nat_type, natural_sum_5, natural_bit_cons_application_4, (call nat_add_double_bit_cons, (call core.nat_mul, hi_op, pk), bit, lo_half_op))],
                                [(call core.nat_add, hi_dpk, bit_lo_half), congruence_proof_6],
                                [(call core.nat_add, hi_dpk, lo_op), congruence_proof_7])
                        })
                    })
                });
                (lam [k: nat_type]
                    (apply nrec, (shift motive, 0, 1), (shift z_case, 0, 1), (shift s_case, 0, 1), (var k)))
            })
        }
    }?;

    // 36. Int-level block-splitting theorems: int_and_split_pow2 & int_or_split_pow2
    let emit_int_split = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          is_and: bool| {
        let int_op = if is_and {
            bitwise_ops.int_and
        } else {
            bitwise_ops.int_or
        };
        let nat_op = if is_and {
            bitwise_ops.nat_and
        } else {
            bitwise_ops.nat_or
        };
        let bool_op = if is_and {
            bitwise_ops.bool_and
        } else {
            bitwise_ops.bool_or
        };
        define_term! { arena, declarations, |builder|
                    let int_type = (decl core.int);
                    let zero_int = (decl core.int_zero);
                    let nat_type = (decl core.nat);
                    let two = (two);
                    (pi [k: (decl core.nat), ah: int_type, al: int_type, bh: int_type, bl: int_type] {
                        let pk = (call pow2_laws.nat_pow2, (var k));
                        (arrow (call core.int_le, zero_int, (var ah)), (call core.int_le, zero_int, (var al)),
                            (call core.int_lt, (var al), pk), (call core.int_le, zero_int, (var bh)),
                            (call core.int_le, zero_int, (var bl)), (call core.int_lt, (var bl), pk),
                            (id int_type,
                                (call int_op, (call core.int_add, (call core.int_mul, (var ah), pk), (var al)),
                                    (call core.int_add, (call core.int_mul, (var bh), pk), (var bl))),
                                (call core.int_add, (call core.int_mul, (call int_op, (var ah), (var bh)), pk),
                                    (call int_op, (var al), (var bl)))))
                    })
                    := (lam [
                        k: nat_type,
                        ah: int_type,
                        al: int_type,
                        bh: int_type,
                        bl: int_type,
                        hah: (call core.int_le, zero_int, (var ah)),
                        hal: (call core.int_le, zero_int, (var al)),
                        lt_al: (call core.int_lt, (var al), (call pow2_laws.nat_pow2, (var k))),
                        hbh: (call core.int_le, zero_int, (var bh)),
                        hbl: (call core.int_le, zero_int, (var bl)),
                        lt_bl: (call core.int_lt, (var bl), (call pow2_laws.nat_pow2, (var k))),
                    ]
                        (expr {
        let exponent_term = kernel_term!(builder, (var k));
                                                                    let ah = kernel_term!(builder, (var ah));
                                                                    let al = kernel_term!(builder, (var al));
                                                                    let bh = kernel_term!(builder, (var bh));
                                                                    let bl = kernel_term!(builder, (var bl));
                                                                    let hah = kernel_term!(builder, (var hah));
                                                                    let hal = kernel_term!(builder, (var hal));
                                                                    let lt_al = kernel_term!(builder, (var lt_al));
                                                                    let hbh = kernel_term!(builder, (var hbh));
                                                                    let hbl = kernel_term!(builder, (var hbl));
                                                                    let lt_bl = kernel_term!(builder, (var lt_bl));
                                                                    let unpack = |value_term: TermHandle, hypothesis: TermHandle| {
                                                                        let kx = kernel_term!(builder, (fst hypothesis));
                                                                        let nx = kernel_term!(builder, (call core.int_nonneg, kx));
                                                                        let ex = kernel_term!(builder, (trans int_type, nx, (call core.int_add, zero_int, nx), value_term,
            (sym int_type, (call core.int_add, zero_int, nx), nx, (call order_laws.int_add_zero_left, nx)),
            (snd hypothesis)));
                                                                        (kx, nx, ex)
                                                                    };
                                                                    let (kah, n_ah, eah) = unpack(ah, hah);
                                                                    let (kal, n_al, eal) = unpack(al, hal);
                                                                    let (kbh, n_bh, ebh) = unpack(bh, hbh);
                                                                    let (kbl, n_bl, ebl) = unpack(bl, hbl);
                                                                    let pk = kernel_term!(builder, (call pow2_laws.nat_pow2, exponent_term));
                                                                    let pk_n = kernel_term!(builder, (call nat_pow2_nat, exponent_term));
                                                                    let npk = kernel_term!(builder, (call core.int_nonneg, pk_n));
                                                                    let epk = kernel_term!(builder, (call nonneg_nat_pow2_nat, exponent_term));

                                                                    let lta_npk = kernel_term!(builder, (call order_laws.int_lt_subst_right, n_al, pk, npk, (sym int_type, npk, pk, epk),
            (call order_laws.int_lt_subst_left, al, n_al, pk, (sym int_type, n_al, al, eal), lt_al)));
                                                                    let ltb_npk = kernel_term!(builder, (call order_laws.int_lt_subst_right, n_bl, pk, npk, (sym int_type, npk, pk, epk),
            (call order_laws.int_lt_subst_left, bl, n_bl, pk, (sym int_type, n_bl, bl, ebl), lt_bl)));
                                                                    let lea = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, n_al, npk, lta_npk));
                                                                    let leb = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, n_bl, npk, ltb_npk));
                                                                    let nat_eq = kernel_term!(builder, (call nat_bit_op_split_pow2, (decl bool_op), (refl two, (two_zero)), exponent_term, kah, kal, kbh, kbl, lea,
            leb));
                                                                    let a_nat = kernel_term!(builder, (call core.nat_add, (call core.nat_mul, kah, pk_n), kal));
                                                                    let b_nat = kernel_term!(builder, (call core.nat_add, (call core.nat_mul, kbh, pk_n), kbl));
                                                                    let hi_nat = kernel_term!(builder, (call nat_op, kah, kbh));
                                                                    let lo_nat = kernel_term!(builder, (call nat_op, kal, kbl));
                                                                    let right_nat = kernel_term!(builder, (call core.nat_add, (call core.nat_mul, hi_nat, pk_n), lo_nat));

                                                                    // Bridge int_add (int_mul (NonNeg x) npk) (NonNeg y) = NonNeg (nat_add (nat_mul x pk_n) y)
                                                                    let bridge = |value_term: TermHandle, right_term: TermHandle| {
                                                                        let nx = kernel_term!(builder, (call core.int_nonneg, value_term));
                                                                        let ny = kernel_term!(builder, (call core.int_nonneg, right_term));
                                                                        let m_int = kernel_term!(builder, (call core.int_mul, nx, npk));
                                                                        let m_nat = kernel_term!(builder, (call core.int_nonneg, (call core.nat_mul, value_term, pk_n)));
                                                                        let e1 = kernel_term!(builder, (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (var t), (shift ny, 0, 1))), m_int, m_nat,
            (call mul_laws.int_mul_nonneg_nat, value_term, pk_n)));
                                                                        let e2 = kernel_term!(builder, (call order_laws.int_add_nonneg_add, (call core.nat_mul, value_term, pk_n), right_term));
                                                                        kernel_term!(builder, (trans int_type, (call core.int_add, m_int, ny), (call core.int_add, m_nat, ny),
            (call core.int_nonneg, (call core.nat_add, (call core.nat_mul, value_term, pk_n), right_term)), e1, e2))
                                                                    };
                                                                    let br_a = bridge(kah, kal);
                                                                    let br_b = bridge(kbh, kbl);
                                                                    let br_r = bridge(hi_nat, lo_nat);
                                                                    let a_i_npk = kernel_term!(builder, (call core.int_add, (call core.int_mul, n_ah, npk), n_al));
                                                                    let b_i_npk = kernel_term!(builder, (call core.int_add, (call core.int_mul, n_bh, npk), n_bl));
                                                                    let r_i_npk = kernel_term!(builder, (call core.int_add, (call core.int_mul, (call core.int_nonneg, hi_nat), npk), (call core.int_nonneg, lo_nat)));
                                                                    let c1 = kernel_term!(builder, (cong int_type, int_type, (lam [t: int_type] (call int_op, (var t), (shift b_i_npk, 0, 1))), a_i_npk,
            (call core.int_nonneg, a_nat), br_a));
                                                                    let c2 = kernel_term!(builder, (cong int_type, int_type,
            (lam [t: int_type] (call int_op, (shift (call core.int_nonneg, a_nat), 0, 1), (var t))), b_i_npk,
            (call core.int_nonneg, b_nat), br_b));
                                                                    let congruence_proof_3 = kernel_term!(builder, (cong nat_type, int_type, (decl core.int_nonneg), (call nat_op, a_nat, b_nat), right_nat, nat_eq));
                                                                    let symmetry_proof_4 = kernel_term!(builder, (sym int_type, r_i_npk, (call core.int_nonneg, right_nat), br_r));
                                                                    let transitivity_proof_12 = kernel_term!(builder, (trans int_type, (call int_op, a_i_npk, b_i_npk), (call int_op, (call core.int_nonneg, a_nat), b_i_npk),
            (call int_op, (call core.int_nonneg, a_nat), (call core.int_nonneg, b_nat)), c1, c2));
                                                                    let transitivity_proof_123 = kernel_term!(builder, (trans int_type, (call int_op, a_i_npk, b_i_npk),
            (call int_op, (call core.int_nonneg, a_nat), (call core.int_nonneg, b_nat)), (call core.int_nonneg, right_nat),
            transitivity_proof_12, congruence_proof_3));
                                                                    let base_npk = kernel_term!(builder, (trans int_type, (call int_op, a_i_npk, b_i_npk), (call core.int_nonneg, right_nat), r_i_npk, transitivity_proof_123, symmetry_proof_4));
                                                                    // Transport npk -> pk, n_ah -> ah, n_al -> al, n_bh -> bh, n_bl -> bl
                                                                    let mk_goal = |builder: &Builder<'_>,
                                                                                   p_t: TermHandle,
                                                                                   ah_t: TermHandle,
                                                                                   al_t: TermHandle,
                                                                                   bh_t: TermHandle,
                                                                                   bl_t: TermHandle| {
                                                                        let af = kernel_term!(builder, (call core.int_add, (call core.int_mul, ah_t, p_t), al_t));
                                                                        let bf = kernel_term!(builder, (call core.int_add, (call core.int_mul, bh_t, p_t), bl_t));
                                                                        let rh = kernel_term!(builder, (call core.int_add, (call core.int_mul, (call int_op, ah_t, bh_t), p_t), (call int_op, al_t, bl_t)));
                                                                        kernel_term!(builder, (id int_type, (call int_op, af, bf), rh))
                                                                    };
                                                                    let s0 = kernel_term!(builder, (transport int_type,
            (lam [t: int_type]
                (expr mk_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (var t)),
                                                                                kernel_term!(builder, (shift n_ah, 0, 1)),
                                                                                kernel_term!(builder, (shift n_al, 0, 1)),
                                                                                kernel_term!(builder, (shift n_bh, 0, 1)),
                                                                                kernel_term!(builder, (shift n_bl, 0, 1)),
                                                                            ))),
            npk, pk, epk, base_npk));
                                                                    let s1 = kernel_term!(builder, (transport int_type,
            (lam [t: int_type]
                (expr mk_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (shift pk, 0, 1)),
                                                                                kernel_term!(builder, (var t)),
                                                                                kernel_term!(builder, (shift n_al, 0, 1)),
                                                                                kernel_term!(builder, (shift n_bh, 0, 1)),
                                                                                kernel_term!(builder, (shift n_bl, 0, 1)),
                                                                            ))),
            n_ah, ah, eah, s0));
                                                                    let s2 = kernel_term!(builder, (transport int_type,
            (lam [t: int_type]
                (expr mk_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (shift pk, 0, 1)),
                                                                                kernel_term!(builder, (shift ah, 0, 1)),
                                                                                kernel_term!(builder, (var t)),
                                                                                kernel_term!(builder, (shift n_bh, 0, 1)),
                                                                                kernel_term!(builder, (shift n_bl, 0, 1)),
                                                                            ))),
            n_al, al, eal, s1));
                                                                    let s3 = kernel_term!(builder, (transport int_type,
            (lam [t: int_type]
                (expr mk_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (shift pk, 0, 1)),
                                                                                kernel_term!(builder, (shift ah, 0, 1)),
                                                                                kernel_term!(builder, (shift al, 0, 1)),
                                                                                kernel_term!(builder, (var t)),
                                                                                kernel_term!(builder, (shift n_bl, 0, 1)),
                                                                            ))),
            n_bh, bh, ebh, s2));
                                                                    kernel_term!(builder, (transport int_type,
            (lam [t: int_type]
                (expr mk_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (shift pk, 0, 1)),
                                                                                kernel_term!(builder, (shift ah, 0, 1)),
                                                                                kernel_term!(builder, (shift al, 0, 1)),
                                                                                kernel_term!(builder, (shift bh, 0, 1)),
                                                                                kernel_term!(builder, (var t)),
                                                                            ))),
            n_bl, bl, ebl, s3))
        }))
                }
    };

    let int_and_split_pow2 = emit_int_split(arena, declarations, true)?;
    let int_or_split_pow2 = emit_int_split(arena, declarations, false)?;

    // int_sub_add_one : (x p : Int) -> Id Int (int_sub (int_add x int_one) p) (int_add (int_sub x p) int_one)
    let int_sub_add_one = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, p: int_type]
        => (id int_type, (call core.int_sub, (call core.int_add, (var x), (decl core.int_one)), (var p)),
            (call core.int_add, (call core.int_sub, (var x), (var p)), (decl core.int_one)))
        := {
            let value_term = (var x);
            let one = (decl core.int_one);
            let neg_p = (call core.int_neg, (var p));
            let one_negp = (call core.int_add, one, neg_p);
            let negp_one = (call core.int_add, neg_p, one);
            let s2 = (call core.int_add, value_term, negp_one);
            let s3 = (call core.int_add, (call core.int_sub, value_term, (var p)), one);
            let e12 = (cong int_type, int_type, (lam [t: int_type] (call core.int_add, (shift value_term, 0, 1), (var t))), one_negp,
                negp_one, (call order_laws.int_add_comm, one, neg_p));
            (trans_chain int_type, (call core.int_sub, (call core.int_add, value_term, one), (var p)),
                [(call core.int_add, value_term, one_negp), (call order_laws.int_add_assoc, value_term, one, neg_p)],
                [s2, e12],
                [s3, (sym int_type, s3, s2, (call order_laws.int_add_assoc, value_term, neg_p, one))])
        }
    }?;

    // nat_and_not_fuel_le_left : Π(f a y : Nat). NonNeg (nat_bit_op bool_and_not f a y) <= NonNeg a
    let nat_and_not_fuel_le_left = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [f: nat_type, a: nat_type, y: nat_type]
            (call core.int_le,
                (call core.int_nonneg,
                    (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), (var a), (var y))),
                (call core.int_nonneg, (var a))))
        := {
            let motive = (lam [f: nat_type]
                (pi [a: nat_type, y: nat_type]
                    (call core.int_le,
                        (call core.int_nonneg,
                            (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), (var a), (var y))),
                        (call core.int_nonneg, (var a)))));
            let zero_case = (lam [a: nat_type, _y: nat_type] {
                let na = (call core.int_nonneg, (var a));
                (ascribe (call core.int_le, (decl core.int_zero), na), (pair (var a), (call order_laws.int_add_zero_left, na)))
            });
            let succ_case = (lam [f: nat_type, ih: (apply motive, (var f)), a: nat_type, y: nat_type] {
                let la = (call bitwise_ops.nat_lsb, (var a));
                let ly = (call bitwise_ops.nat_lsb, (var y));
                let ha = (call bitwise_ops.nat_half, (var a));
                let hy = (call bitwise_ops.nat_half, (var y));
                let high_bits = (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), ha, hy);
                let h_dbl = (call nat_le_double, high_bits, ha, (apply (var ih), ha, hy));
                let cm_y = (lam [ty: two] {
                    let la1 = (shift la, 0, 1);
                    (call core.int_le,
                        (call core.int_nonneg,
                            (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_and_not, la1, (var ty)), (shift high_bits, 0, 1))),
                        (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, la1, (shift ha, 0, 1))))
                });
                let b0 = {
                    let cm_a = (lam [tx: two]
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var tx), (shift high_bits, 0, 1))),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var tx), (shift ha, 0, 1)))));
                    (case_two cm_a, h_dbl,
                        (call nat_le_succ_mono, (call core.nat_double, high_bits), (call core.nat_double, ha), h_dbl),
                        la)
                };
                let b1 = {
                    let cm_a = (lam [tx: two]
                        (call core.int_le, (call core.int_nonneg, (call core.nat_double, (shift high_bits, 0, 1))),
                            (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (var tx), (shift ha, 0, 1)))));
                    let multi_argument_application_1 = (call order_laws.int_le_trans, (call core.int_nonneg, (call core.nat_double, high_bits)),
                        (call core.int_nonneg, (call core.nat_double, ha)),
                        (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, ha))), h_dbl,
                        (call nat_le_succ_self, (call core.nat_double, ha)));
                    (case_two cm_a, h_dbl, multi_argument_application_1, la)
                };
                let eq_a = (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_bit_cons, la, ha), (var a),
                    (call nat_reconstruct, (var a)));
                (call order_laws.int_le_subst_right,
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, (call bitwise_ops.bool_and_not, la, ly), high_bits)),
                    (call core.int_nonneg, (call bitwise_ops.nat_bit_cons, la, ha)),
                    (call core.int_nonneg, (var a)), eq_a, (case_two cm_y, b0, b1, ly))
            });
            (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
        }
    }?;

    // int_negsucc_le_of_nat_le : Π(m k : Nat). NonNeg m <= NonNeg k -> NegSucc k <= NegSucc m
    let int_negsucc_le_of_nat_le = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let zero_int = (decl core.int_zero);
        [
            m: nat_type,
            k: nat_type,
            h: (call core.int_le, (call core.int_nonneg, (var m)), (call core.int_nonneg, (var k))),
        ]
        => (call core.int_le, (call core.int_negsucc, (var k)), (call core.int_negsucc, (var m)))
        := {
            let nsm = (call core.int_nonneg, (call core.nat_succ, (var m)));
            let nsk = (call core.int_nonneg, (call core.nat_succ, (var k)));
            let sub_le = (call order_laws.int_sub_monotone_antitone, zero_int, zero_int, nsk, nsm,
                (call order_laws.int_le_refl, zero_int), (call nat_le_succ_mono, (var m), (var k), (var h)));
            let neg_k = (call core.int_negsucc, (var k));
            let neg_m = (call core.int_negsucc, (var m));
            let sub_zm = (call core.int_sub, zero_int, nsm);
            let s1 = (call order_laws.int_le_subst_left, (call core.int_sub, zero_int, nsk), neg_k, sub_zm,
                (call order_laws.int_add_zero_left, neg_k), sub_le);
            (call order_laws.int_le_subst_right, neg_k, sub_zm, neg_m, (call order_laws.int_add_zero_left, neg_m), s1)
        }
    }?;

    // int_and_nonneg_any_left : Π(a y : Int). 0 <= y -> 0 <= int_and a y
    let int_and_nonneg_any_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type, hy: (call core.int_le, zero_int, (var y))]
        => (call core.int_le, zero_int, (call bitwise_ops.int_and, (var a), (var y)))
        := {
            let left_term = (var a);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let b_nn = (lam [na: nat_type] {
                let result = (call bitwise_ops.nat_and, (var na), (shift ky, 0, 1));
                let nres = (call core.int_nonneg, result);
                (ascribe (call core.int_le, zero_int, nres), (pair result, (call order_laws.int_add_zero_left, nres)))
            });
            let b_ns = (lam [na: nat_type] {
                let result = (call bitwise_ops.nat_and_not, (shift ky, 0, 1), (var na));
                let nres = (call core.int_nonneg, result);
                (ascribe (call core.int_le, zero_int, nres), (pair result, (call order_laws.int_add_zero_left, nres)))
            });
            let at_nky = (apply irec,
                (lam [t: int_type]
                    (call core.int_le, zero_int, (call bitwise_ops.int_and, (var t), (shift nky, 0, 1)))),
                b_nn, b_ns, left_term);
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, zero_int, (call bitwise_ops.int_and, (shift left_term, 0, 1), (var t)))),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                at_nky)
        }
    }?;

    // int_and_le_right_any_left : Π(a y : Int). 0 <= y -> int_and a y <= y
    let int_and_le_right_any_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type, hy: (call core.int_le, zero_int, (var y))]
        => (call core.int_le, (call bitwise_ops.int_and, (var a), (var y)), (var y))
        := {
            let left_term = (var a);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let motive = (lam [t: int_type] {
                let nky1 = (shift nky, 0, 1);
                (call core.int_le, (call bitwise_ops.int_and, (var t), nky1), nky1)
            });
            let b_nn = (lam [na: nat_type] {
                let ky1 = (shift ky, 0, 1);
                (call nat_and_fuel_le_right, (call core.nat_add, (var na), ky1), (var na), ky1)
            });
            let b_ns = (lam [na: nat_type] {
                let ky1 = (shift ky, 0, 1);
                (call nat_and_not_fuel_le_left, (call core.nat_add, ky1, (var na)), ky1, (var na))
            });
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, (call bitwise_ops.int_and, (shift left_term, 0, 1), (var t)), (var t))),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                (apply irec, motive, b_nn, b_ns, left_term))
        }
    }?;

    // int_or_ge_left_any_left : Π(a y : Int). 0 <= y -> a <= int_or a y
    let int_or_ge_left_any_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type, hy: (call core.int_le, zero_int, (var y))]
        => (call core.int_le, (var a), (call bitwise_ops.int_or, (var a), (var y)))
        := {
            let left_term = (var a);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let b_nn = (lam [na: nat_type] {
                let nna = (call core.int_nonneg, (var na));
                let nky1 = (shift nky, 0, 1);
                (call int_or_ge_left, nna, nky1,
                    (ascribe (call core.int_le, zero_int, nna), (pair (var na), (call order_laws.int_add_zero_left, nna))),
                    (ascribe (call core.int_le, zero_int, nky1), (pair (shift ky, 0, 1), (call order_laws.int_add_zero_left, nky1))))
            });
            let b_ns = (lam [na: nat_type] {
                let ky1 = (shift ky, 0, 1);
                (call int_negsucc_le_of_nat_le, (call bitwise_ops.nat_and_not, (var na), ky1), (var na),
                    (call nat_and_not_fuel_le_left, (call core.nat_add, (var na), ky1), (var na), ky1))
            });
            let at_nky = (apply irec,
                (lam [t: int_type]
                    (call core.int_le, (var t), (call bitwise_ops.int_or, (var t), (shift nky, 0, 1)))),
                b_nn, b_ns, left_term);
            (transport int_type,
                (lam [t: int_type] {
                    let a1 = (shift left_term, 0, 1);
                    (call core.int_le, a1, (call bitwise_ops.int_or, a1, (var t)))
                }),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                at_nky)
        }
    }?;

    // int_or_neg_le_neg_one : Π(a y : Int). a < 0 -> 0 <= y -> int_or a y <= int_neg int_one
    let int_or_neg_le_neg_one = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        let integer_negation_1 = (call core.int_neg, (decl core.int_one));
        let nat_type = (decl core.nat);
        let nz = (decl core.nat_zero);
        let irec = (decl_level core.int_rec, 0);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_lt, (var a), zero_int),
            hy: (call core.int_le, zero_int, (var y)),
        ]
        => (call core.int_le, (call bitwise_ops.int_or, (var a), (var y)), integer_negation_1)
        := {
            let left_term = (var a);
            let ky = (fst (var hy));
            let nky = (call core.int_nonneg, ky);
            let motive = (lam [t: int_type]
                (arrow (call core.int_lt, (var t), zero_int),
                    (call core.int_le, (call bitwise_ops.int_or, (var t), (shift nky, 0, 1)), integer_negation_1)));
            let b_nn = (lam [na: nat_type, hlt: (call core.int_lt, (call core.int_nonneg, (var na)), zero_int)] {
                let integer_nonneg_application_1 = (call core.int_nonneg, (var na));
                let z_lt_z = (call order_laws.int_le_lt_trans, zero_int, integer_nonneg_application_1, zero_int,
                    (ascribe (call core.int_le, zero_int, integer_nonneg_application_1), (pair (var na), (call order_laws.int_add_zero_left, integer_nonneg_application_1))),
                    (var hlt));
                (empty_eliminate (call core.int_le, (call bitwise_ops.int_or, integer_nonneg_application_1, (shift nky, 0, 2)), integer_negation_1),
                    (call order_laws.int_lt_irrefl, zero_int, z_lt_z))
            });
            let b_ns = (lam [na: nat_type, _hlt: (call core.int_lt, (call core.int_negsucc, (var na)), zero_int)] {
                let result = (call bitwise_ops.nat_and_not, (var na), (shift ky, 0, 2));
                let nres = (call core.int_nonneg, result);
                (call int_negsucc_le_of_nat_le, nz, result,
                    (ascribe (call core.int_le, zero_int, nres), (pair result, (call order_laws.int_add_zero_left, nres))))
            });
            (transport int_type,
                (lam [t: int_type]
                    (call core.int_le, (call bitwise_ops.int_or, (shift left_term, 0, 1), (var t)), integer_negation_1)),
                nky, (var y),
                (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                    (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                    (snd (var hy))),
                (apply (apply irec, motive, b_nn, b_ns, left_term), (var ha)))
        }
    }?;

    // int_or_lt_pow2_any_left :
    //     Π(k : Nat) (a y : Int). a < nat_pow2 k -> 0 <= y -> y < nat_pow2 k -> int_or a y < nat_pow2 k
    let int_or_lt_pow2_any_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let zero_int = (decl core.int_zero);
        let nat_type = (decl core.nat);
        let one = (decl core.int_one);
        (pi [k: (decl core.nat), a: int_type, y: int_type] {
            let pk = (call pow2_laws.nat_pow2, (var k));
            (arrow (call core.int_lt, (var a), pk), (call core.int_le, zero_int, (var y)), (call core.int_lt, (var y), pk),
                (call core.int_lt, (call bitwise_ops.int_or, (var a), (var y)), pk))
        })
        := {
            let integer_negation_1 = (call core.int_neg, one);
            let irec = (decl_level core.int_rec, 0);
            (lam [
                k: nat_type,
                a: int_type,
                y: int_type,
                lta: (call core.int_lt, (var a), (call pow2_laws.nat_pow2, (var k))),
                hy: (call core.int_le, zero_int, (var y)),
                lty: (call core.int_lt, (var y), (call pow2_laws.nat_pow2, (var k))),
            ] {
                let exponent_term = (var k);
                let right_term = (var y);
                let hy = (var hy);
                let lty = (var lty);
                let pk = (call pow2_laws.nat_pow2, exponent_term);
                let motive = (lam [t: int_type] {
                    let pk1 = (shift pk, 0, 1);
                    (arrow (call core.int_lt, (var t), pk1),
                        (call core.int_lt, (call bitwise_ops.int_or, (var t), (shift right_term, 0, 1)), pk1))
                });
                let b_nn = (lam [
                    na: nat_type,
                    hlta: (call core.int_lt, (call core.int_nonneg, (var na)), (shift pk, 0, 1)),
                ] {
                    let integer_nonneg_application_1 = (call core.int_nonneg, (var na));
                    (call int_or_lt_pow2, (shift exponent_term, 0, 2), integer_nonneg_application_1, (shift right_term, 0, 2),
                        (ascribe (call core.int_le, zero_int, integer_nonneg_application_1), (pair (var na), (call order_laws.int_add_zero_left, integer_nonneg_application_1))),
                        (var hlta), (shift hy, 0, 2), (shift lty, 0, 2))
                });
                let b_ns = (lam [
                    na: nat_type,
                    _hlta: (call core.int_lt, (call core.int_negsucc, (var na)), (shift pk, 0, 1)),
                ] {
                    let negative_successor_1 = (call core.int_negsucc, (var na));
                    let y2 = (shift right_term, 0, 2);
                    let nsna = (call core.int_nonneg, (call core.nat_succ, (var na)));
                    let z_lt_sna = (ascribe (call core.int_lt, zero_int, nsna),
                        (pair (var na), (call order_laws.int_add_comm, one, (call core.int_nonneg, (var na)))));
                    let nsa_lt_z = (call order_laws.int_lt_subst_right, negative_successor_1, (call core.int_neg, zero_int), zero_int,
                        (decl order_laws.int_negate_zero),
                        (call order_laws.int_negate_order, zero_int, nsna, z_lt_sna));
                    let raw_neg1 = (call order_laws.int_negate_order, zero_int, one,
                        (ascribe (call core.int_lt, zero_int, one), (pair (decl core.nat_zero), (refl int_type, one))));
                    let neg1_lt_z = (call order_laws.int_lt_subst_right, integer_negation_1, (call core.int_neg, zero_int), zero_int,
                        (decl order_laws.int_negate_zero), raw_neg1);
                    let or_t = (call bitwise_ops.int_or, negative_successor_1, y2);
                    let or_lt_z = (call order_laws.int_le_lt_trans, or_t, integer_negation_1, zero_int,
                        (call int_or_neg_le_neg_one, negative_successor_1, y2, nsa_lt_z, (shift hy, 0, 2)), neg1_lt_z);
                    (call order_laws.int_lt_le_trans, or_t, zero_int, (shift pk, 0, 2), or_lt_z,
                        (call pow2_laws.nat_pow2_nonneg, (shift exponent_term, 0, 2)))
                });
                (apply (apply irec, motive, b_nn, b_ns, (var a)), (var lta))
            })
        }
    }?;

    Some(IntegerBitwiseLaws {
        int_and_comm,
        int_or_comm,
        int_and_zero_left,
        int_and_zero_right,
        int_or_zero_left,
        int_or_zero_right,
        int_double_nonneg,
        int_odd_nonneg,
        int_pow2_step,
        int_mul_pow2_zero,
        int_mul_pow2_step,
        int_and_double_double,
        int_and_double_odd,
        int_and_odd_double,
        int_and_odd_odd,
        int_or_double_double,
        int_or_double_odd,
        int_or_odd_double,
        int_or_odd_odd,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_left,
        int_or_ge_right,
        int_or_lt_pow2,
        int_and_nonneg_any_left,
        int_and_le_right_any_left,
        int_or_ge_left_any_left,
        int_or_neg_le_neg_one,
        int_or_lt_pow2_any_left,
        int_and_split_pow2,
        int_or_split_pow2,
        int_sub_add_one,
        int_sub_add_cancel_right: binary_add_laws.int_sub_add_cancel_right,
        int_succ_double: binary_add_laws.int_succ_double,
        int_succ_odd: binary_add_laws.int_succ_odd,
        int_add_dd: binary_add_laws.int_add_dd,
        int_add_do: binary_add_laws.int_add_do,
        int_add_od: binary_add_laws.int_add_od,
        int_add_oo: binary_add_laws.int_add_oo,
    })
}

// Emits commutativity, zero identities, `pow2` step helpers, and the eight 1-bit
// `int_double`/`int_odd` step laws for `int_and` and `int_or` (`CommZeroLaws`).

use super::nat_bits::NatBitLemmas;
use super::*;

pub(super) struct CommZeroLaws {
    pub(super) nat_add_comm: u32,
    pub(super) int_and_comm: u32,
    pub(super) int_or_comm: u32,
    pub(super) int_and_zero_left: u32,
    pub(super) int_and_zero_right: u32,
    pub(super) int_or_zero_left: u32,
    pub(super) int_or_zero_right: u32,
    pub(super) int_double_nonneg: u32,
    pub(super) int_odd_nonneg: u32,
    pub(super) int_pow2_step: u32,
    pub(super) int_mul_pow2_zero: u32,
    pub(super) int_mul_pow2_step: u32,
    pub(super) int_and_double_double: u32, // 1-bit step laws for binary numeral evaluation.
    pub(super) int_and_double_odd: u32,
    pub(super) int_and_odd_double: u32,
    pub(super) int_and_odd_odd: u32,
    pub(super) int_or_double_double: u32,
    pub(super) int_or_double_odd: u32,
    pub(super) int_or_odd_double: u32,
    pub(super) int_or_odd_odd: u32,
}

pub(super) fn emit_comm_zero_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    pow2_laws: IntegerPow2Laws,
    bitwise_ops: IntegerBitwiseOps,
    nat_bit_lemmas: &NatBitLemmas,
) -> Option<CommZeroLaws> {
    let NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_left,
        nat_bit_op_step_cons,
        ..
    } = *nat_bit_lemmas;
    // 20. nat_bit_op_comm :
    //     Π(op). (Π(x y : Two). Id Two (op x y) (op y x)) ->
    //     Π(f a y : Nat). Id Nat (nat_bit_op op f a y) (nat_bit_op op f y a)
    let nat_bit_op_comm = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [op: (arrow two, two, two)]
        => {
            let operation = (var op);
            let hcomm_type = (pi [x: two, y: two] {
                let op2 = (shift operation, 0, 2);
                (id two, (apply op2, (var x), (var y)), (apply op2, (var y), (var x)))
            });
            (pi [_hc: hcomm_type, f: nat_type, a: nat_type, y: nat_type]
                (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (var f), (var a), (var y)),
                    (call bitwise_ops.nat_bit_op, (var op), (var f), (var y), (var a))))
        }
        := {
            let operation = (var op);
            let hcomm_type = (pi [x: two, y: two] {
                let op2 = (shift operation, 0, 2);
                (id two, (apply op2, (var x), (var y)), (apply op2, (var y), (var x)))
            });
            (lam [hc: hcomm_type] {
                let operation = (var op);
                let hc = (var hc);
                let motive = (lam [f: nat_type] {
                    let op1 = (shift operation, 0, 1);
                    (pi [a: nat_type, y: nat_type] {
                        let shifted_term_3 = (shift op1, 0, 2);
                        (id nat_type, (call bitwise_ops.nat_bit_op, shifted_term_3, (var f), (var a), (var y)),
                            (call bitwise_ops.nat_bit_op, shifted_term_3, (var f), (var y), (var a)))
                    })
                });
                let zero_case = (lam [_a: nat_type, _y: nat_type] (refl nat_type, (decl core.nat_zero)));
                let succ_case = (lam [f: nat_type, ih: (apply (shift motive, 0, 1), (var f)), a: nat_type, y: nat_type] {
                    let op4 = (shift operation, 0, 4);
                    let la = (call bitwise_ops.nat_lsb, (var a));
                    let ly = (call bitwise_ops.nat_lsb, (var y));
                    let ha = (call bitwise_ops.nat_half, (var a));
                    let hy = (call bitwise_ops.nat_half, (var y));
                    let low_bit_result = (apply op4, la, ly);
                    let swapped_low_bit_result = (apply op4, ly, la);
                    let upper_bits_result = (call bitwise_ops.nat_bit_op, op4, (var f), ha, hy);
                    let swapped_upper_bits_result = (call bitwise_ops.nat_bit_op, op4, (var f), hy, ha);
                    let e1 = (cong two, nat_type, (lam [t: two] (call bitwise_ops.nat_bit_cons, (var t), (shift upper_bits_result, 0, 1))), low_bit_result, swapped_low_bit_result,
                        (apply (shift hc, 0, 4), la, ly));
                    let e2 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift swapped_low_bit_result, 0, 1), (var t))), upper_bits_result,
                        swapped_upper_bits_result, (apply (var ih), ha, hy));
                    (trans nat_type, (call bitwise_ops.nat_bit_cons, low_bit_result, upper_bits_result), (call bitwise_ops.nat_bit_cons, swapped_low_bit_result, upper_bits_result),
                        (call bitwise_ops.nat_bit_cons, swapped_low_bit_result, swapped_upper_bits_result), e1, e2)
                });
                (lam [f: nat_type]
                    (apply nrec, (shift motive, 0, 1), (shift zero_case, 0, 1), (shift succ_case, 0, 1), (var f)))
            })
        }
    }?;

    // 21. nat_add_comm : Π(a y : Nat). Id Nat (nat_add a y) (nat_add y a)
    let nat_add_comm = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [a: nat_type, y: nat_type]
        => (id nat_type, (call core.nat_add, (var a), (var y)), (call core.nat_add, (var y), (var a)))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let ay = (call core.nat_add, (var a), (var y));
            let ya = (call core.nat_add, (var y), (var a));
            let e1 = (sym int_type, (call core.int_add, na, ny), (call core.int_nonneg, ay),
                (call order_laws.int_add_nonneg_add, (var a), (var y)));
            (call int_nonneg_inj, ay, ya,
                (trans_chain int_type, (call core.int_nonneg, ay), [(call core.int_add, na, ny), e1],
                    [(call core.int_add, ny, na), (call order_laws.int_add_comm, na, ny)],
                    [(call core.int_nonneg, ya), (call order_laws.int_add_nonneg_add, (var y), (var a))]))
        }
    }?;

    // 22. nat_and_comm, nat_or_comm, int_and_comm, int_or_comm
    let bool_comm = |builder: &Builder<'_>, op_decl: u32| {
        let two = builder.two();
        builder.lam("x", two, |builder| {
            builder.lam("y", two, |builder| {
                let value_term = builder.var("x");
                let right_term = builder.var("y");
                let cmx = builder.lam("tx", two, |builder| {
                    let tx = builder.var("tx");
                    let y1 = builder.shift(right_term, 0, 1);
                    builder.id(
                        two,
                        builder.app2(op_decl, tx, y1),
                        builder.app2(op_decl, y1, tx),
                    )
                });
                let b0 = {
                    let cmy = builder.lam("ty", two, |builder| {
                        let ty = builder.var("ty");
                        builder.id(
                            two,
                            builder.app2(op_decl, builder.two_zero(), ty),
                            builder.app2(op_decl, ty, builder.two_zero()),
                        )
                    });
                    builder.case_two(
                        cmy,
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_zero(), builder.two_zero()),
                        ),
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_zero(), builder.two_one()),
                        ),
                        right_term,
                    )
                };
                let b1 = {
                    let cmy = builder.lam("ty", two, |builder| {
                        let ty = builder.var("ty");
                        builder.id(
                            two,
                            builder.app2(op_decl, builder.two_one(), ty),
                            builder.app2(op_decl, ty, builder.two_one()),
                        )
                    });
                    builder.case_two(
                        cmy,
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_one(), builder.two_zero()),
                        ),
                        builder.refl(
                            two,
                            builder.app2(op_decl, builder.two_one(), builder.two_one()),
                        ),
                        right_term,
                    )
                };
                builder.case_two(cmx, b0, b1, value_term)
            })
        })
    };

    let nat_and_comm = define_term! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        (pi [a: nat_type, y: nat_type]
            (id nat_type, (call bitwise_ops.nat_and, (var a), (var y)), (call bitwise_ops.nat_and, (var y), (var a))))
        := {
            let hc = (expr bool_comm(builder, bitwise_ops.bool_and));
            (lam [a: nat_type, y: nat_type] {
                let left_term = (var a);
                let right_term = (var y);
                let ay = (call core.nat_add, left_term, right_term);
                let e2 = (cong nat_type, nat_type,
                    (lam [t: nat_type]
                        (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and), (var t), (shift right_term, 0, 1),
                            (shift left_term, 0, 1))),
                    ay, (call core.nat_add, right_term, left_term), (call nat_add_comm, left_term, right_term));
                (trans nat_type, (call bitwise_ops.nat_and, left_term, right_term),
                    (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and), ay, right_term, left_term),
                    (call bitwise_ops.nat_and, right_term, left_term),
                    (call nat_bit_op_comm, (decl bitwise_ops.bool_and), hc, ay, left_term, right_term), e2)
            })
        }
    }?;

    let nat_or_comm = define_term! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        (pi [a: nat_type, y: nat_type]
            (id nat_type, (call bitwise_ops.nat_or, (var a), (var y)), (call bitwise_ops.nat_or, (var y), (var a))))
        := {
            let hc = (expr bool_comm(builder, bitwise_ops.bool_or));
            (lam [a: nat_type, y: nat_type] {
                let left_term = (var a);
                let right_term = (var y);
                let ay = (call core.nat_add, left_term, right_term);
                let e2 = (cong nat_type, nat_type,
                    (lam [t: nat_type]
                        (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var t), (shift right_term, 0, 1),
                            (shift left_term, 0, 1))),
                    ay, (call core.nat_add, right_term, left_term), (call nat_add_comm, left_term, right_term));
                (trans nat_type, (call bitwise_ops.nat_or, left_term, right_term),
                    (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), ay, right_term, left_term),
                    (call bitwise_ops.nat_or, right_term, left_term),
                    (call nat_bit_op_comm, (decl bitwise_ops.bool_or), hc, ay, left_term, right_term), e2)
            })
        }
    }?;

    let int_and_comm = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type]
        => (id int_type, (call bitwise_ops.int_and, (var a), (var y)), (call bitwise_ops.int_and, (var y), (var a)))
        := {
            let right_term = (var y);
            let ma = (lam [x: int_type] {
                let y1 = (shift right_term, 0, 1);
                (id int_type, (call bitwise_ops.int_and, (var x), y1), (call bitwise_ops.int_and, y1, (var x)))
            });
            let a_nn = (lam [na: nat_type] {
                let na = (var na);
                let mb = (lam [z: int_type] {
                    let na1 = (shift na, 0, 1);
                    (id int_type, (call bitwise_ops.int_and, (call core.int_nonneg, na1), (var z)),
                        (call bitwise_ops.int_and, (var z), (call core.int_nonneg, na1)))
                });
                let b_nn = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_and, na1, (var nb)),
                        (call bitwise_ops.nat_and, (var nb), na1), (call nat_and_comm, na1, (var nb)))
                });
                (apply irec, mb, b_nn,
                    (lam [nb: nat_type]
                        (refl int_type, (call core.int_nonneg, (call bitwise_ops.nat_and_not, (shift na, 0, 1), (var nb))))),
                    (shift right_term, 0, 1))
            });
            let a_ns = (lam [na: nat_type] {
                let na = (var na);
                let mb = (lam [z: int_type] {
                    let na1 = (shift na, 0, 1);
                    (id int_type, (call bitwise_ops.int_and, (call core.int_negsucc, na1), (var z)),
                        (call bitwise_ops.int_and, (var z), (call core.int_negsucc, na1)))
                });
                let b_ns = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (cong nat_type, int_type, (decl core.int_negsucc), (call bitwise_ops.nat_or, na1, (var nb)),
                        (call bitwise_ops.nat_or, (var nb), na1), (call nat_or_comm, na1, (var nb)))
                });
                (apply irec, mb,
                    (lam [nb: nat_type]
                        (refl int_type, (call core.int_nonneg, (call bitwise_ops.nat_and_not, (var nb), (shift na, 0, 1))))),
                    b_ns, (shift right_term, 0, 1))
            });
            (apply irec, ma, a_nn, a_ns, (var a))
        }
    }?;

    let int_or_comm = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, y: int_type]
        => (id int_type, (call bitwise_ops.int_or, (var a), (var y)), (call bitwise_ops.int_or, (var y), (var a)))
        := {
            let right_term = (var y);
            let ma = (lam [x: int_type] {
                let y1 = (shift right_term, 0, 1);
                (id int_type, (call bitwise_ops.int_or, (var x), y1), (call bitwise_ops.int_or, y1, (var x)))
            });
            let a_nn = (lam [na: nat_type] {
                let na = (var na);
                let mb = (lam [z: int_type] {
                    let na1 = (shift na, 0, 1);
                    (id int_type, (call bitwise_ops.int_or, (call core.int_nonneg, na1), (var z)),
                        (call bitwise_ops.int_or, (var z), (call core.int_nonneg, na1)))
                });
                let b_nn = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_or, na1, (var nb)),
                        (call bitwise_ops.nat_or, (var nb), na1), (call nat_or_comm, na1, (var nb)))
                });
                let b_ns = (lam [nb: nat_type]
                    (refl int_type, (call core.int_negsucc, (call bitwise_ops.nat_and_not, (var nb), (shift na, 0, 1)))));
                (apply irec, mb, b_nn, b_ns, (shift right_term, 0, 1))
            });
            let a_ns = (lam [na: nat_type] {
                let na = (var na);
                let mb = (lam [z: int_type] {
                    let na1 = (shift na, 0, 1);
                    (id int_type, (call bitwise_ops.int_or, (call core.int_negsucc, na1), (var z)),
                        (call bitwise_ops.int_or, (var z), (call core.int_negsucc, na1)))
                });
                let b_nn = (lam [nb: nat_type]
                    (refl int_type, (call core.int_negsucc, (call bitwise_ops.nat_and_not, (shift na, 0, 1), (var nb)))));
                let b_ns = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (cong nat_type, int_type, (decl core.int_negsucc), (call bitwise_ops.nat_and, na1, (var nb)),
                        (call bitwise_ops.nat_and, (var nb), na1), (call nat_and_comm, na1, (var nb)))
                });
                (apply irec, mb, b_nn, b_ns, (shift right_term, 0, 1))
            });
            (apply irec, ma, a_nn, a_ns, (var a))
        }
    }?;

    // 23. Zero laws on Nat & Int:
    //     nat_bit_op_zero_left_zero (for bool_and and bool_and_not):
    //       Π(f y : Nat). Id Nat (nat_bit_op op f 0 y) 0
    //     nat_bit_op_zero_left_id (for bool_or):
    //       Π(f y : Nat). NonNeg y <= NonNeg f -> Id Nat (nat_bit_op bool_or f 0 y) y
    //     nat_bit_op_and_not_zero_right:
    //       Π(f a : Nat). NonNeg a <= NonNeg f -> Id Nat (nat_bit_op bool_and_not f a 0) a
    let emit_zero_left_zero = |arena: &mut TermArena,
                               declarations: &mut Vec<Declaration>,
                               op_decl: u32| {
        define_term! { arena, declarations,
            let nat_type = (decl core.nat);
            let nz = (decl core.nat_zero);
            let two = (two);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [f: nat_type, y: nat_type]
                (id nat_type, (call bitwise_ops.nat_bit_op, (decl op_decl), (var f), nz, (var y)), nz))
            := {
                let motive = (lam [f: nat_type]
                    (pi [y: nat_type]
                        (id nat_type, (call bitwise_ops.nat_bit_op, (decl op_decl), (var f), nz, (var y)), nz)));
                let zero_case = (lam [_y: nat_type] (refl nat_type, nz));
                let succ_case = (lam [f: nat_type, ih: (apply motive, (var f)), y: nat_type] {
                    let hy = (call bitwise_ops.nat_half, (var y));
                    let ly = (call bitwise_ops.nat_lsb, (var y));
                    let current_term = (call bitwise_ops.nat_bit_op, (decl op_decl), (var f), nz, hy);
                    let op0_ly = (call op_decl, (two_zero), ly);
                    let e_bit = (case_two (lam [t: two] (id two, (call op_decl, (two_zero), (var t)), (two_zero))), (refl two, (two_zero)),
                        (refl two, (two_zero)), ly);
                    let e1 = (cong two, nat_type, (lam [t: two] (call bitwise_ops.nat_bit_cons, (var t), (shift current_term, 0, 1))), op0_ly,
                        (two_zero), e_bit);
                    (trans nat_type, (call bitwise_ops.nat_bit_cons, op0_ly, current_term), (call core.nat_double, current_term), nz,
                        e1,
                        (cong nat_type, nat_type, (decl core.nat_double), current_term, nz, (apply (var ih), hy)))
                });
                (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
            }
        }
    };

    let nat_and_fuel_zero_left = emit_zero_left_zero(arena, declarations, bitwise_ops.bool_and)?;
    let nat_and_not_fuel_zero_left =
        emit_zero_left_zero(arena, declarations, bitwise_ops.bool_and_not)?;

    let nat_or_fuel_zero_left = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nz = (decl core.nat_zero);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [f: nat_type, y: nat_type]
            (arrow (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (var f))),
                (id nat_type, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), nz, (var y)), (var y))))
        := {
            let motive = (lam [f: nat_type]
                (pi [y: nat_type]
                    (arrow (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (var f))),
                        (id nat_type, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), nz, (var y)), (var y)))));
            let zero_case = (lam [y: nat_type, hy: (call core.int_le, (call core.int_nonneg, (var y)), (decl core.int_zero))]
                (sym nat_type, (var y), nz, (call nat_eq_zero_of_le_zero, (var y), (var hy))));
            let succ_case = (lam [
                f: nat_type,
                ih: (apply motive, (var f)),
                y: nat_type,
                hy: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (call core.nat_succ, (var f)))),
            ] {
                let hy = (call bitwise_ops.nat_half, (var y));
                let ly = (call bitwise_ops.nat_lsb, (var y));
                let current_term = (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_or), (var f), nz, hy);
                let e1 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift ly, 0, 1), (var t))),
                    current_term, hy, (apply (var ih), hy, (call nat_half_le_pred, (var y), (var f), (var hy))));
                (trans nat_type, (call bitwise_ops.nat_bit_cons, ly, current_term), (call bitwise_ops.nat_bit_cons, ly, hy),
                    (var y), e1, (call nat_reconstruct, (var y)))
            });
            (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
        }
    }?;

    let nat_and_not_fuel_zero_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nz = (decl core.nat_zero);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [f: nat_type, a: nat_type]
            (arrow (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var f))),
                (id nat_type, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), (var a), nz), (var a))))
        := {
            let motive = (lam [f: nat_type]
                (pi [a: nat_type]
                    (arrow (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var f))),
                        (id nat_type, (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), (var a), nz), (var a)))));
            let zero_case = (lam [a: nat_type, ha: (call core.int_le, (call core.int_nonneg, (var a)), (decl core.int_zero))]
                (sym nat_type, (var a), nz, (call nat_eq_zero_of_le_zero, (var a), (var ha))));
            let succ_case = (lam [
                f: nat_type,
                ih: (apply motive, (var f)),
                a: nat_type,
                ha: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f)))),
            ] {
                let ha = (call bitwise_ops.nat_half, (var a));
                let la = (call bitwise_ops.nat_lsb, (var a));
                let current_term = (call bitwise_ops.nat_bit_op, (decl bitwise_ops.bool_and_not), (var f), ha, nz);
                let e1 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift la, 0, 1), (var t))),
                    current_term, ha, (apply (var ih), ha, (call nat_half_le_pred, (var a), (var f), (var ha))));
                (trans nat_type, (call bitwise_ops.nat_bit_cons, la, current_term), (call bitwise_ops.nat_bit_cons, la, ha),
                    (var a), e1, (call nat_reconstruct, (var a)))
            });
            (lam [f: nat_type] (apply nrec, motive, zero_case, succ_case, (var f)))
        }
    }?;

    let int_and_zero_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nz = (decl core.nat_zero);
        (pi [y: int_type]
            (id int_type, (call bitwise_ops.int_and, (decl core.int_zero), (var y)), (decl core.int_zero)))
        := {
            let motive = (lam [y: int_type]
                (id int_type, (call bitwise_ops.int_and, (decl core.int_zero), (var y)), (decl core.int_zero)));
            let nn = (lam [k: nat_type]
                (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_and, nz, (var k)), nz,
                    (call nat_and_fuel_zero_left, (var k), (var k))));
            let ns = (lam [k: nat_type]
                (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_and_not, nz, (var k)), nz,
                    (call nat_and_not_fuel_zero_left, (var k), (var k))));
            (lam [y: int_type] (apply irec, motive, nn, ns, (var y)))
        }
    }?;

    let int_and_zero_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => (id int_type, (call bitwise_ops.int_and, (var a), (decl core.int_zero)), (decl core.int_zero))
        := {
            let zero_int = (decl core.int_zero);
            (trans int_type, (call bitwise_ops.int_and, (var a), zero_int), (call bitwise_ops.int_and, zero_int, (var a)),
                zero_int, (call int_and_comm, (var a), zero_int), (call int_and_zero_left, (var a)))
        }
    }?;

    let int_or_zero_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nz = (decl core.nat_zero);
        (pi [y: int_type] (id int_type, (call bitwise_ops.int_or, (decl core.int_zero), (var y)), (var y)))
        := {
            let motive = (lam [y: int_type] (id int_type, (call bitwise_ops.int_or, (decl core.int_zero), (var y)), (var y)));
            let nn = (lam [k: nat_type]
                (cong nat_type, int_type, (decl core.int_nonneg), (call bitwise_ops.nat_or, nz, (var k)), (var k),
                    (call nat_or_fuel_zero_left, (var k), (var k), (call order_laws.int_le_refl, (call core.int_nonneg, (var k))))));
            let ns = (lam [k: nat_type]
                (cong nat_type, int_type, (decl core.int_negsucc), (call bitwise_ops.nat_and_not, (var k), nz), (var k),
                    (call nat_and_not_fuel_zero_right, (call core.nat_add, (var k), nz), (var k),
                        (call nat_le_add_left, (var k), nz))));
            (lam [y: int_type] (apply irec, motive, nn, ns, (var y)))
        }
    }?;

    let int_or_zero_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => (id int_type, (call bitwise_ops.int_or, (var a), (decl core.int_zero)), (var a))
        := {
            let zero_int = (decl core.int_zero);
            (trans int_type, (call bitwise_ops.int_or, (var a), zero_int), (call bitwise_ops.int_or, zero_int, (var a)),
                (var a), (call int_or_comm, (var a), zero_int), (call int_or_zero_left, (var a)))
        }
    }?;

    // 24a. int_double_nonneg / int_odd_nonneg :
    //      Π(a a_full : Int). Id Int (f a) a_full -> 0 <= a -> 0 <= a_full
    let emit_nonneg_step = |arena: &mut TermArena,
                            declarations: &mut Vec<Declaration>,
                            is_odd: bool| {
        let f_decl = if is_odd {
            core.int_odd
        } else {
            core.int_double
        };
        define_theorem! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let zero_int = (decl core.int_zero);
            [
                a: int_type,
                af: int_type,
                eq: (id int_type, (call f_decl, (var a)), (var af)),
                ha: (call core.int_le, zero_int, (var a)),
            ]
            => (call core.int_le, zero_int, (var af))
            := {
                let left_term = (var a);
                let aa = (call core.int_add, left_term, left_term);
                let da = (call core.int_double, left_term);
                let z_le_da = (call order_laws.int_le_subst_right, zero_int, aa, da,
                    (sym int_type, da, aa, (call order_laws.int_double_eq_add, left_term)),
                    (call order_laws.int_add_monotone_both, zero_int, left_term, zero_int, left_term, (var ha), (var ha)));
                let z_le_fa = (expr if is_odd {
                                    let oa = kernel_term!(builder, (call core.int_odd, left_term));
                                    let da_le_oa = kernel_term!(builder, (call order_laws.int_lt_to_le, da, oa, (call order_laws.int_even_before_odd, left_term)));
                                    kernel_term!(builder, (call order_laws.int_le_trans, zero_int, da, oa, z_le_da, da_le_oa))
                                } else {
                                    z_le_da
                                });
                (call order_laws.int_le_subst_right, zero_int, (call f_decl, left_term), (var af), (var eq), z_le_fa)
            }
        }
    };

    let int_double_nonneg = emit_nonneg_step(arena, declarations, false)?;
    let int_odd_nonneg = emit_nonneg_step(arena, declarations, true)?;

    // 24b. int_pow2_step :
    //      Π(k : Nat) (cur next : Int).
    //        Id Int (nat_pow2 k) cur -> Id Int (int_double cur) next -> Id Int (nat_pow2 (S k)) next
    let int_pow2_step = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            k: (decl core.nat),
            cur: int_type,
            next: int_type,
            e1: (id int_type, (call pow2_laws.nat_pow2, (var k)), (var cur)),
            e2: (id int_type, (call core.int_double, (var cur)), (var next)),
        ]
        => (id int_type, (call pow2_laws.nat_pow2, (call core.nat_succ, (var k))), (var next))
        := {
            let pk = (call pow2_laws.nat_pow2, (var k));
            (trans int_type, (call core.int_double, pk), (call core.int_double, (var cur)), (var next),
                (cong int_type, int_type, (decl core.int_double), pk, (var cur), (var e1)), (var e2))
        }
    }?;

    // 24c0. int_mul_pow2_zero : Π(a : Int). Id Int (int_mul a (nat_pow2 0)) a
    let int_mul_pow2_zero = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [a: int_type]
            (id int_type, (call core.int_mul, (var a), (call pow2_laws.nat_pow2, (decl core.nat_zero))), (var a)))
        := (lam [a: (decl core.int)] (call mul_laws.int_mul_one_right, (var a)))
    }?;

    // 24c. int_mul_pow2_step :
    //      Π(a : Int) (k : Nat) (cur next : Int).
    //        Id Int (int_mul a (nat_pow2 k)) cur -> Id Int (int_double cur) next ->
    //        Id Int (int_mul a (nat_pow2 (S k))) next
    let int_mul_pow2_step = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [
            a: int_type,
            k: nat_type,
            cur: int_type,
            next: int_type,
            e1: (id int_type, (call core.int_mul, (var a), (call pow2_laws.nat_pow2, (var k))), (var cur)),
            e2: (id int_type, (call core.int_double, (var cur)), (var next)),
        ]
        => (id int_type, (call core.int_mul, (var a), (call pow2_laws.nat_pow2, (call core.nat_succ, (var k)))),
            (var next))
        := {
            let pk = (call pow2_laws.nat_pow2, (var k));
            let dpk = (call core.int_double, pk);
            let congruence_proof_3 = (cong int_type, int_type, (decl core.int_double), (call core.int_mul, pk, (var a)),
                (call core.int_mul, (var a), pk), (call mul_laws.int_mul_comm, pk, (var a)));
            (trans_chain int_type, (call core.int_mul, (var a), dpk),
                [(call core.int_mul, dpk, (var a)), (call mul_laws.int_mul_comm, (var a), dpk)],
                [(call core.int_double, (call core.int_mul, pk, (var a))), (call mul_laws.int_double_mul, pk, (var a))],
                [(call core.int_double, (call core.int_mul, (var a), pk)), congruence_proof_3],
                [(call core.int_double, (var cur)), (cong int_type, int_type, (decl core.int_double), (call core.int_mul, (var a), pk), (var cur), (var e1))],
                [(var next), (var e2)])
        }
    }?;

    // 24d. Eight 1-bit binary numeral evaluation step laws:
    //      int_{and,or}_{double,odd}_{double,odd} :
    //        Π(af yf rf a y r : Int).
    //          Id Int af (fa a) -> Id Int yf (fy y) -> Id Int (fres r) rf ->
    //          0 <= a -> 0 <= y -> Id Int (int_op a y) r ->
    //          Id Int (int_op af yf) rf
    let emit_bin_step = |arena: &mut TermArena,
                         declarations: &mut Vec<Declaration>,
                         is_and: bool,
                         odd_a: bool,
                         odd_y: bool| {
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
        let fa = if odd_a { core.int_odd } else { core.int_double };
        let fy = if odd_y { core.int_odd } else { core.int_double };
        let res_odd = if is_and {
            odd_a && odd_y
        } else {
            odd_a || odd_y
        };
        let fres = if res_odd {
            core.int_odd
        } else {
            core.int_double
        };
        define_theorem! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let zero_int = (decl core.int_zero);
            let nat_type = (decl core.nat);
            let two = (two);
            [
                af: int_type,
                yf: int_type,
                rf: int_type,
                a: int_type,
                y: int_type,
                r: int_type,
                eq_a: (id int_type, (var af), (call fa, (var a))),
                eq_y: (id int_type, (var yf), (call fy, (var y))),
                eq_r: (id int_type, (call fres, (var r)), (var rf)),
                ha: (call core.int_le, zero_int, (var a)),
                hy: (call core.int_le, zero_int, (var y)),
                hr: (id int_type, (call int_op, (var a), (var y)), (var r)),
            ]
            => (id int_type, (call int_op, (var af), (var yf)), (var rf))
            := {
                let yf = (var yf);
                let left_term = (var a);
                let ka = (fst (var ha));
                let nka = (call core.int_nonneg, ka);
                let ky = (fst (var hy));
                let nky = (call core.int_nonneg, ky);
                let ba = (expr if odd_a {
                                                                    kernel_term!(builder, (two_one))
                                                                } else {
                                                                    kernel_term!(builder, (two_zero))
                                                                });
                let bb = (expr if odd_y {
                                                                    kernel_term!(builder, (two_one))
                                                                } else {
                                                                    kernel_term!(builder, (two_zero))
                                                                });
                let base = (cong nat_type, int_type, (decl core.int_nonneg),
                    (call nat_op, (call bitwise_ops.nat_bit_cons, ba, ka), (call bitwise_ops.nat_bit_cons, bb, ky)),
                    (call bitwise_ops.nat_bit_cons, (call bool_op, ba, bb), (call nat_op, ka, ky)),
                    (call nat_bit_op_step_cons, (decl bool_op), (refl two, (two_zero)), ba, bb, ka, ky));
                let step_a = (transport int_type,
                    (lam [t: int_type] {
                        let nky1 = (shift nky, 0, 1);
                        (id int_type, (call int_op, (call fa, (var t)), (call fy, nky1)), (call fres, (call int_op, (var t), nky1)))
                    }),
                    nka, left_term,
                    (trans int_type, nka, (call core.int_add, zero_int, nka), left_term,
                        (sym int_type, (call core.int_add, zero_int, nka), nka, (call order_laws.int_add_zero_left, nka)),
                        (snd (var ha))),
                    base);
                let core_step = (transport int_type,
                    (lam [t: int_type] {
                        let a1 = (shift left_term, 0, 1);
                        (id int_type, (call int_op, (call fa, a1), (call fy, (var t))), (call fres, (call int_op, a1, (var t))))
                    }),
                    nky, (var y),
                    (trans int_type, nky, (call core.int_add, zero_int, nky), (var y),
                        (sym int_type, (call core.int_add, zero_int, nky), nky, (call order_laws.int_add_zero_left, nky)),
                        (snd (var hy))),
                    step_a);
                let fa_a = (call fa, left_term);
                let fy_y = (call fy, (var y));
                (trans_chain int_type, (call int_op, (var af), yf),
                    [(call int_op, fa_a, yf), (cong int_type, int_type, (lam [t: int_type] (call int_op, (var t), (shift yf, 0, 1))), (var af), fa_a,
                            (var eq_a))],
                    [(call int_op, fa_a, fy_y), (cong int_type, int_type, (lam [t: int_type] (call int_op, (shift fa_a, 0, 1), (var t))), yf, fy_y, (var eq_y))],
                    [(call fres, (call int_op, left_term, (var y))), core_step],
                    [(call fres, (var r)), (cong int_type, int_type, (decl fres), (call int_op, left_term, (var y)), (var r), (var hr))],
                    [(var rf), (var eq_r)])
            }
        }
    };

    let int_and_double_double = emit_bin_step(arena, declarations, true, false, false)?;
    let int_and_double_odd = emit_bin_step(arena, declarations, true, false, true)?;
    let int_and_odd_double = emit_bin_step(arena, declarations, true, true, false)?;
    let int_and_odd_odd = emit_bin_step(arena, declarations, true, true, true)?;
    let int_or_double_double = emit_bin_step(arena, declarations, false, false, false)?;
    let int_or_double_odd = emit_bin_step(arena, declarations, false, false, true)?;
    let int_or_odd_double = emit_bin_step(arena, declarations, false, true, false)?;
    let int_or_odd_odd = emit_bin_step(arena, declarations, false, true, true)?;

    Some(CommZeroLaws {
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
    })
}

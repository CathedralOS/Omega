// Emits `Two`-valued integer comparison operators (`IntegerCompareOps`) and their
// soundness/completeness theorems against `int_le` and `int_lt` (`IntegerCompareLaws`).

use super::*;

/// Emit `Two`-valued integer comparison operators and structural `int_eq_bool`
/// soundness/completeness directly over [`IntegerCore`] without pulling in
/// [`IntegerOrderLaws`].
pub(super) fn emit_compare_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
) -> Option<IntegerCompareOps> {
    // 1. nat_eq_bool : Nat -> Nat -> Two
    let nat_eq_bool = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        (arrow (decl core.nat), (decl core.nat), (two))
        := {
            let nt = (arrow nat_type, two);
            let nrec = (decl_level core.nat_rec, 0);
            let outer_motive = (lam [_: nat_type] nt);
            let zero_branch = (lam [k: nat_type] {
                let ks = (lam [_: nat_type, _ih: two] (two_zero));
                (apply nrec, (lam [_: nat_type] two), (two_one), ks, (var k))
            });
            let succ_branch = (lam [_m: nat_type, ih: nt, k: nat_type] {
                let ks = (lam [p: nat_type, _kih: two] (apply (var ih), (var p)));
                (apply nrec, (lam [_: nat_type] two), (two_zero), ks, (var k))
            });
            (lam [m: nat_type] (apply nrec, outer_motive, zero_branch, succ_branch, (var m)))
        }
    }?;

    // 2. nat_eq_bool_refl : Π(m : Nat). Id Two (nat_eq_bool m m) TwoOne
    let nat_eq_bool_refl = define_term! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [m: (decl core.nat)] (id two, (call nat_eq_bool, (var m), (var m)), (two_one)))
        := {
            let motive = (lam [m: nat_type] (id two, (call nat_eq_bool, (var m), (var m)), (two_one)));
            let zero_case = (refl two, (two_one));
            let succ_case = (lam [m: nat_type, ih: (id two, (call nat_eq_bool, (var m), (var m)), (two_one))] (var ih));
            (lam [m: nat_type] (apply nrec, motive, zero_case, succ_case, (var m)))
        }
    }?;

    // 3. nat_eq_bool_true_to_eq : Π(m k : Nat). Id Two (nat_eq_bool m k) TwoOne -> Id Nat m k
    let nat_eq_bool_true_to_eq = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [m: nat_type, k: nat_type]
            (arrow (id two, (call nat_eq_bool, (var m), (var k)), (two_one)), (id nat_type, (var m), (var k))))
        := {
            let outer_motive = (lam [m: nat_type]
                (pi [k: nat_type]
                    (arrow (id two, (call nat_eq_bool, (var m), (var k)), (two_one)), (id nat_type, (var m), (var k)))));
            let z_branch = (lam [k: nat_type] {
                let km = (lam [k: nat_type]
                    (arrow (id two, (call nat_eq_bool, (decl core.nat_zero), (var k)), (two_one)),
                        (id nat_type, (decl core.nat_zero), (var k))));
                let ks = (lam [p: nat_type] {
                    let ih_ty = (arrow (id two, (call nat_eq_bool, (decl core.nat_zero), (var p)), (two_one)),
                        (id nat_type, (decl core.nat_zero), (var p)));
                    (lam [_ih: ih_ty, h: (id two, (two_zero), (two_one))]
                        (two_disc false, (id nat_type, (decl core.nat_zero), (call core.nat_succ, (var p))), (var h)))
                });
                (apply nrec, km, (lam [_p: (id two, (two_one), (two_one))] (refl nat_type, (decl core.nat_zero))), ks, (var k))
            });
            let s_branch = (lam [
                m: nat_type,
                ih: (pi [k: nat_type]
                    (arrow (id two, (call nat_eq_bool, (var m), (var k)), (two_one)), (id nat_type, (var m), (var k)))),
                k: nat_type,
            ] {
                let km = (lam [k: nat_type] {
                    let sm = (call core.nat_succ, (var m));
                    (arrow (id two, (call nat_eq_bool, sm, (var k)), (two_one)), (id nat_type, sm, (var k)))
                });
                let kz = (lam [h: (id two, (two_zero), (two_one))]
                    (two_disc false, (id nat_type, (call core.nat_succ, (var m)), (decl core.nat_zero)), (var h)));
                let ks = (lam [p: nat_type] {
                    let sm = (call core.nat_succ, (var m));
                    (lam [
                        _kih: (arrow (id two, (call nat_eq_bool, sm, (var p)), (two_one)), (id nat_type, sm, (var p))),
                        h: (id two, (call nat_eq_bool, (var m), (var p)), (two_one)),
                    ]
                        (cong nat_type, nat_type, (lam [_w: nat_type] (call core.nat_succ, (var _w))), (var m), (var p),
                            (apply (var ih), (var p), (var h))))
                });
                (apply nrec, km, kz, ks, (var k))
            });
            (lam [m: nat_type] (apply nrec, outer_motive, z_branch, s_branch, (var m)))
        }
    }?;

    // 4. int_is_nonneg : Int -> Two
    let int_is_nonneg = define_term! { arena, declarations,
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        (arrow (decl core.int), (two))
        := {
            let motive = (lam [_: (decl core.int)] two);
            let nonneg = (lam [_k: (decl core.nat)] (two_one));
            let negsucc = (lam [_k: (decl core.nat)] (two_zero));
            (lam [x: (decl core.int)] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 5. int_is_pos : Int -> Two
    let int_is_pos = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.int), (two))
        := {
            let imotive = (lam [_: (decl core.int)] two);
            let nonneg = (lam [k: nat_type] {
                let succ_case = (lam [_m: nat_type, _ih: two] (two_one));
                (apply nrec, (lam [_: nat_type] two), (two_zero), succ_case, (var k))
            });
            let negsucc = (lam [_k: nat_type] (two_zero));
            (lam [x: (decl core.int)] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 6-7. int_le_bool, int_lt_bool : Int -> Int -> Two
    let mut def_sub_cmp = |pred: u32| -> Option<u32> {
        define_term! { arena, declarations,
            let int_type = (decl core.int);
            (arrow (decl core.int), (decl core.int), (two))
            := (lam [a: int_type, y: int_type] (call pred, (call core.int_sub, (var y), (var a))))
        }
    };
    let int_le_bool = def_sub_cmp(int_is_nonneg)?;
    let int_lt_bool = def_sub_cmp(int_is_pos)?;

    // 8. int_eq_bool : Int -> Int -> Two (structural on NonNeg/NegSucc via nat_eq_bool)
    let int_eq_bool = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let two = (two);
        (arrow (decl core.int), (decl core.int), (two))
        := {
            let it = (arrow int_type, two);
            let irec = (decl_level core.int_rec, 0);
            let outer_motive = (lam [_: int_type] it);
            let nonneg_a = (lam [m: nat_type, y: int_type]
                (apply irec, (lam [_: int_type] two), (lam [k: nat_type] (call nat_eq_bool, (var m), (var k))),
                    (lam [_k: nat_type] (two_zero)), (var y)));
            let negsucc_a = (lam [m: nat_type, y: int_type]
                (apply irec, (lam [_: int_type] two), (lam [_k: nat_type] (two_zero)),
                    (lam [k: nat_type] (call nat_eq_bool, (var m), (var k))), (var y)));
            (lam [a: int_type] (apply irec, outer_motive, nonneg_a, negsucc_a, (var a)))
        }
    }?;

    // 9. int_eq_bool_refl : Π(a : Int). Id Two (int_eq_bool a a) TwoOne
    let int_eq_bool_refl = define_term! { arena, declarations,
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        (pi [a: (decl core.int)] (id two, (call int_eq_bool, (var a), (var a)), (two_one)))
        := {
            let motive = (lam [a: (decl core.int)] (id two, (call int_eq_bool, (var a), (var a)), (two_one)));
            let nonneg = (lam [k: (decl core.nat)] (call nat_eq_bool_refl, (var k)));
            let negsucc = (lam [k: (decl core.nat)] (call nat_eq_bool_refl, (var k)));
            (lam [a: (decl core.int)] (apply irec, motive, nonneg, negsucc, (var a)))
        }
    }?;

    // 10. int_eq_bool_true_to_eq : Π(a y : Int). Id Two (int_eq_bool a y) TwoOne -> Id Int a y
    let int_eq_bool_true_to_eq = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let two = (two);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        (pi [a: int_type, y: int_type]
            (arrow (id two, (call int_eq_bool, (var a), (var y)), (two_one)), (id int_type, (var a), (var y))))
        := {
            let outer_motive = (lam [a: int_type]
                (pi [y: int_type]
                    (arrow (id two, (call int_eq_bool, (var a), (var y)), (two_one)), (id int_type, (var a), (var y)))));
            let nonneg_a = (lam [m: nat_type, y: int_type] {
                let ym = (lam [y: int_type] {
                    let nm = (call core.int_nonneg, (var m));
                    (arrow (id two, (call int_eq_bool, nm, (var y)), (two_one)), (id int_type, nm, (var y)))
                });
                let yn = (lam [k: nat_type, h: (id two, (call nat_eq_bool, (var m), (var k)), (two_one))]
                    (cong nat_type, int_type, (lam [_w: nat_type] (call core.int_nonneg, (var _w))), (var m), (var k),
                        (call nat_eq_bool_true_to_eq, (var m), (var k), (var h))));
                let ys = (lam [k: nat_type, h: (id two, (two_zero), (two_one))]
                    (two_disc false, (id int_type, (call core.int_nonneg, (var m)), (call core.int_negsucc, (var k))), (var h)));
                (apply irec, ym, yn, ys, (var y))
            });
            let negsucc_a = (lam [m: nat_type, y: int_type] {
                let ym = (lam [y: int_type] {
                    let nm = (call core.int_negsucc, (var m));
                    (arrow (id two, (call int_eq_bool, nm, (var y)), (two_one)), (id int_type, nm, (var y)))
                });
                let yn = (lam [k: nat_type, h: (id two, (two_zero), (two_one))]
                    (two_disc false, (id int_type, (call core.int_negsucc, (var m)), (call core.int_nonneg, (var k))), (var h)));
                let ys = (lam [k: nat_type, h: (id two, (call nat_eq_bool, (var m), (var k)), (two_one))]
                    (cong nat_type, int_type, (lam [_w: nat_type] (call core.int_negsucc, (var _w))), (var m), (var k),
                        (call nat_eq_bool_true_to_eq, (var m), (var k), (var h))));
                (apply irec, ym, yn, ys, (var y))
            });
            (lam [a: int_type] (apply irec, outer_motive, nonneg_a, negsucc_a, (var a)))
        }
    }?;

    // 11. int_eq_to_eq_bool_true : Π(a y : Int). Id Int a y -> Id Two (int_eq_bool a y) TwoOne
    let int_eq_to_eq_bool_true = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let two = (two);
        [a: int_type, y: int_type, h: (id int_type, (var a), (var y))]
        => (id two, (call int_eq_bool, (var a), (var y)), (two_one))
        := {
            let left_term = (var a);
            (transport int_type,
                (lam [_w: int_type] (id two, (call int_eq_bool, (shift left_term, 0, 1), (var _w)), (two_one))),
                left_term, (var y), (var h), (call int_eq_bool_refl, left_term))
        }
    }?;

    Some(IntegerCompareOps {
        nat_eq_bool,
        nat_eq_bool_refl,
        nat_eq_bool_true_to_eq,
        int_is_nonneg,
        int_is_pos,
        int_le_bool,
        int_lt_bool,
        int_eq_bool,
        int_eq_bool_refl,
        int_eq_bool_true_to_eq,
        int_eq_to_eq_bool_true,
    })
}

/// From `h : Id Int (int_sub b a) (NonNeg k)`, prove `Id Int (int_add a (NonNeg k)) b`.
fn add_nonneg_from_sub(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    hypothesis: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let nk = (call core.int_nonneg, witness_nat);
        let sub = (call core.int_sub, right_term, left_term);
        let congruence_proof_2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift left_term, 0, 1))), nk, sub,
            (sym int_type, sub, nk, hypothesis));
        (trans_chain int_type, (call core.int_add, left_term, nk),
            [(call core.int_add, nk, left_term), (call order_laws.int_add_comm, left_term, nk)],
            [(call core.int_add, sub, left_term), congruence_proof_2],
            [right_term, (call order_laws.int_add_cancel_sub, right_term, left_term)])
    })
}

/// Convert `eq : Id Int (int_add a (NonNeg (Succ k))) y` into `int_lt a y`.
fn lt_from_add_succ(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let one = (decl core.int_one);
        let nk = (call core.int_nonneg, witness_nat);
        let nsk = (call core.int_nonneg, (call core.nat_succ, witness_nat));
        let congruence_proof_2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (shift left_term, 0, 1), (var _w))),
            (call core.int_add, one, nk), nsk,
            (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), witness_nat));
        (ascribe (call core.int_lt, left_term, right_term),
            (pair witness_nat,
                (trans_chain int_type, (call core.int_add, (call core.int_add, left_term, one), nk),
                    [(call core.int_add, left_term, (call core.int_add, one, nk)), (call order_laws.int_add_assoc, left_term, one, nk)],
                    [(call core.int_add, left_term, nsk), congruence_proof_2], [right_term, eq])))
    })
}

/// Convert `h : int_lt a y` into `Id Int (int_add a (NonNeg (Succ (fst h)))) y`.
fn add_succ_from_lt(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    hypothesis: TermHandle,
) -> (TermHandle, TermHandle) {
    let int_type = builder.c0(core.int);
    let one = builder.c0(core.int_one);
    let witness_nat = builder.fst(hypothesis);
    let nk = builder.app1(core.int_nonneg, witness_nat);
    let nsk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, witness_nat));
    let start = builder.app2(core.int_add, left_term, nsk);
    let integer_sum_1 = builder.app2(core.int_add, left_term, builder.app2(core.int_add, one, nk));
    let integer_sum_2 = builder.app2(core.int_add, builder.app2(core.int_add, left_term, one), nk);
    let one_nat = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
    let one_plus_nk = builder.app2(order_laws.int_add_nonneg_add, one_nat, witness_nat);
    let nsk_eq = builder.sym(
        int_type,
        builder.app2(core.int_add, one, nk),
        nsk,
        one_plus_nk,
    );
    let add_a_fn = builder.lam("_w", int_type, |builder| {
        let a1 = builder.shift(left_term, 0, 1);
        builder.app2(core.int_add, a1, builder.var("_w"))
    });
    let congruence_proof_1 = builder.cong(
        int_type,
        int_type,
        add_a_fn,
        nsk,
        builder.app2(core.int_add, one, nk),
        nsk_eq,
    );
    let integer_add_associativity =
        builder.apps(builder.c0(order_laws.int_add_assoc), &[left_term, one, nk]);
    let symmetry_proof_2 = builder.sym(
        int_type,
        integer_sum_2,
        integer_sum_1,
        integer_add_associativity,
    );
    let eq = builder.trans_chain(
        int_type,
        start,
        &[
            (integer_sum_1, congruence_proof_1),
            (integer_sum_2, symmetry_proof_2),
            (right_term, builder.snd(hypothesis)),
        ],
    );
    (witness_nat, eq)
}

/// From `h : Id Int (int_sub b a) (NegSucc k)`, prove `int_lt b a`.
fn lt_rev_from_sub_negsucc(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    hypothesis: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let neg_k = (call core.int_negsucc, witness_nat);
        let pos_sk = (call core.int_nonneg, (call core.nat_succ, witness_nat));
        let neg_k_plus_a = (call core.int_add, neg_k, left_term);
        let a_plus_neg_k = (call core.int_add, left_term, neg_k);
        let add_pos_fn = (lam [_w: int_type] (call core.int_add, (var _w), (shift pos_sk, 0, 1)));
        let congruence_proof_1 = (cong int_type, int_type, add_pos_fn, right_term, neg_k_plus_a,
            (call order_laws.int_sub_right_inv, right_term, left_term, neg_k, hypothesis));
        let congruence_proof_4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (shift left_term, 0, 1), (var _w))),
            (call core.int_add, neg_k, pos_sk), (decl core.int_zero),
            (call order_laws.int_add_neg_right, neg_k));
        let eq = (trans_chain int_type, (call core.int_add, right_term, pos_sk), [(call core.int_add, neg_k_plus_a, pos_sk), congruence_proof_1],
            [(call core.int_add, a_plus_neg_k, pos_sk), (cong int_type, int_type, add_pos_fn, neg_k_plus_a, a_plus_neg_k,
                    (call order_laws.int_add_comm, neg_k, left_term))],
            [(call core.int_add, left_term, (call core.int_add, neg_k, pos_sk)), (call order_laws.int_add_assoc, left_term, neg_k, pos_sk)],
            [(call core.int_add, left_term, (decl core.int_zero)), congruence_proof_4],
            [left_term, (call order_laws.int_add_zero_right, left_term)]);
        (expr lt_from_add_succ(
        builder,
        core,
        order_laws,
        right_term,
        left_term,
        witness_nat,
        eq,
    ))
    })
}

/// From `eq : Id Int (int_add a (NonNeg k)) b`, prove `Id Int (int_sub b a) (NonNeg k)`.
fn sub_eq_nonneg_from_add(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    nk: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let nk_eq_sub = (call order_laws.int_add_right_inv, nk, left_term, right_term,
            (trans (decl core.int), (call core.int_add, nk, left_term), (call core.int_add, left_term, nk), right_term,
                (call order_laws.int_add_comm, nk, left_term), eq));
        (sym (decl core.int), nk, (call core.int_sub, right_term, left_term), nk_eq_sub)
    })
}

/// From `eq : Id Int (int_add b (NonNeg (Succ k))) a`, prove `Id Int (int_sub b a) (NegSucc k)`.
fn sub_eq_negsucc_from_lt_rev(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let neg_k = (call core.int_negsucc, witness_nat);
        let pos_sk = (call core.int_nonneg, (call core.nat_succ, witness_nat));
        let y_plus_pos = (call core.int_add, right_term, pos_sk);
        let congruence_proof_2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift neg_k, 0, 1))), left_term,
            y_plus_pos, (sym int_type, y_plus_pos, left_term, eq));
        let congruence_proof_4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (shift right_term, 0, 1), (var _w))),
            (call core.int_add, pos_sk, neg_k), (decl core.int_zero), (call order_laws.int_add_neg_left, neg_k));
        let neg_k_eq_sub = (call order_laws.int_add_right_inv, neg_k, left_term, right_term,
            (trans_chain int_type, (call core.int_add, neg_k, left_term),
                [(call core.int_add, left_term, neg_k), (call order_laws.int_add_comm, neg_k, left_term)],
                [(call core.int_add, y_plus_pos, neg_k), congruence_proof_2],
                [(call core.int_add, right_term, (call core.int_add, pos_sk, neg_k)), (call order_laws.int_add_assoc, right_term, pos_sk, neg_k)],
                [(call core.int_add, right_term, (decl core.int_zero)), congruence_proof_4],
                [right_term, (call order_laws.int_add_zero_right, right_term)]));
        (sym int_type, neg_k, (call core.int_sub, right_term, left_term), neg_k_eq_sub)
    })
}

fn split_sub_pred(
    builder: &Builder<'_>,
    core: IntegerCore,
    pred_declaration: u32,
    expected: TermHandle,
    build_goal: impl Fn(&Builder<'_>, TermHandle, TermHandle) -> TermHandle,
    build_nonneg: impl FnOnce(
        &Builder<'_>,
        TermHandle,
        TermHandle,
        TermHandle,
        TermHandle,
    ) -> TermHandle,
    build_negsucc: impl FnOnce(
        &Builder<'_>,
        TermHandle,
        TermHandle,
        TermHandle,
        TermHandle,
    ) -> TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        (lam [a: int_type, y: int_type] {
            let sub = (call core.int_sub, (var y), (var a));
            let motive = (lam [d: int_type] {
                let left_term = (var a);
                let right_term = (var y);
                let goal_type = (expr build_goal(builder, left_term, right_term));
                (arrow (id int_type, (call core.int_sub, right_term, left_term), (var d)),
                    (id two, (call pred_declaration, (var d)), expected), goal_type)
            });
            let nonneg = (lam [
                k: nat_type,
                h: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (var k))),
                p: (id two, (call pred_declaration, (call core.int_nonneg, (var k))), expected),
            ] {
                let left_term = (var a);
                let right_term = (var y);
                let step_nat = (var k);
                let hypothesis = (var h);
                (expr build_nonneg(builder, left_term, right_term, step_nat, hypothesis))
            });
            let negsucc = (lam [
                k: nat_type,
                h: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_negsucc, (var k))),
                p: (id two, (call pred_declaration, (call core.int_negsucc, (var k))), expected),
            ] {
                let left_term = (var a);
                let right_term = (var y);
                let step_nat = (var k);
                let hypothesis = (var h);
                (expr build_negsucc(builder, left_term, right_term, step_nat, hypothesis))
            });
            (apply (apply irec, motive, nonneg, negsucc, sub), (refl int_type, sub))
        })
    })
}

pub(super) fn emit_compare_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    ops: IntegerCompareOps,
) -> Option<IntegerCompareLaws> {
    // 1. int_le_bool_true_to_le
    let int_le_bool_true_to_le = define_term! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let two = (two);
        (pi [a: int_type, y: int_type]
            (arrow (id two, (call ops.int_le_bool, (var a), (var y)), (two_one)), (call core.int_le, (var a), (var y))))
        := (expr split_sub_pred(
                builder,
                core,
                ops.int_is_nonneg,
                kernel_term!(builder, (two_one)),
                |builder, left_term, right_term| kernel_term!(builder, (call core.int_le, left_term, right_term)),
                |builder, left_term, right_term, witness_nat, hypothesis| {
                    let eq = add_nonneg_from_sub(
                        builder,
                        core,
                        order_laws,
                        left_term,
                        right_term,
                        witness_nat,
                        hypothesis,
                    );
                    kernel_term!(builder, (ascribe (call core.int_le, left_term, right_term), (pair witness_nat, eq)))
                },
                |builder, left_term, right_term, _step_nat, _hypothesis| {
                    kernel_term!(builder, (two_disc false, (call core.int_le, left_term, right_term), (var p)))
                },
            ))
    }?;

    // 2. int_le_to_le_bool_true
    let int_le_to_le_bool_true = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let two = (two);
        [a: int_type, y: int_type, h: (call core.int_le, (var a), (var y))]
        => (id two, (call ops.int_le_bool, (var a), (var y)), (two_one))
        := {
            let left_term = (var a);
            let right_term = (var y);
            let hypothesis = (var h);
            let nk = (call core.int_nonneg, (fst hypothesis));
            let sub_eq = (expr sub_eq_nonneg_from_add(
                                builder,
                                core,
                                order_laws,
                                left_term,
                                right_term,
                                nk,
                                kernel_term!(builder, (snd hypothesis)),
                            ));
            (cong int_type, two, (lam [_w: int_type] (call ops.int_is_nonneg, (var _w))),
                (call core.int_sub, right_term, left_term), nk, sub_eq)
        }
    }?;

    // 3. int_le_bool_false_to_lt
    let int_le_bool_false_to_lt = define_term! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let two = (two);
        (pi [a: int_type, y: int_type]
            (arrow (id two, (call ops.int_le_bool, (var a), (var y)), (two_zero)), (call core.int_lt, (var y), (var a))))
        := (expr split_sub_pred(
                builder,
                core,
                ops.int_is_nonneg,
                kernel_term!(builder, (two_zero)),
                |builder, left_term, right_term| kernel_term!(builder, (call core.int_lt, right_term, left_term)),
                |builder, left_term, right_term, _step_nat, _hypothesis| {
                    kernel_term!(builder, (two_disc true, (call core.int_lt, right_term, left_term), (var p)))
                },
                |builder, left_term, right_term, witness_nat, hypothesis| {
                    lt_rev_from_sub_negsucc(
                        builder,
                        core,
                        order_laws,
                        left_term,
                        right_term,
                        witness_nat,
                        hypothesis,
                    )
                },
            ))
    }?;

    // 4. int_lt_to_le_bool_false
    let int_lt_to_le_bool_false = define_theorem! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let two = (two);
            [a: int_type, y: int_type]
            => (arrow (call core.int_lt, (var y), (var a)), (id two, (call ops.int_le_bool, (var a), (var y)), (two_zero)))
            := {
                let left_term = (var a);
                let right_term = (var y);
                (lam [h: (call core.int_lt, right_term, left_term)]
                    (expr {
    let left_term = kernel_term!(builder, (var a));
                                let right_term = kernel_term!(builder, (var y));
                                let hypothesis = kernel_term!(builder, (var h));
                                let (step_nat, eq) = add_succ_from_lt(
                                    builder, core, order_laws, right_term, left_term, hypothesis,
                                );
                                let sub_eq = sub_eq_negsucc_from_lt_rev(
                                    builder, core, order_laws, left_term, right_term, step_nat, eq,
                                );
                                let lambda_term = kernel_term!(builder, (lam [_w: int_type] (call ops.int_is_nonneg, (var _w))));
                                kernel_term!(builder, (cong int_type, two, lambda_term, (call core.int_sub, right_term, left_term), (call core.int_negsucc, step_nat),
        sub_eq))
    }))
            }
        }?;

    // 5. int_lt_bool_true_to_lt
    let int_lt_bool_true_to_lt = define_term! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let two = (two);
            let nat_type = (decl core.nat);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [a: int_type, y: int_type]
                (arrow (id two, (call ops.int_lt_bool, (var a), (var y)), (two_one)), (call core.int_lt, (var a), (var y))))
            := (expr split_sub_pred(
                    builder,
                    core,
                    ops.int_is_pos,
                    kernel_term!(builder, (two_one)),
                    |builder, left_term, right_term| kernel_term!(builder, (call core.int_lt, left_term, right_term)),
                    |builder, _left_term, _right_term, witness_nat, _hypothesis| {
                        let motive = kernel_term!(builder, (lam [m: nat_type] {
        let signed_witness = (call core.int_nonneg, (var m));
        (arrow (id int_type, (call core.int_sub, (var y), (var a)), signed_witness),
            (id two, (call ops.int_is_pos, signed_witness), (two_one)), (call core.int_lt, (var a), (var y)))
    }));
                        let z_case = kernel_term!(builder, (lam [
        _hz: (id int_type, (call core.int_sub, (var y), (var a)), (decl core.int_zero)),
        pz: (id two, (two_zero), (two_one)),
    ]
        (two_disc false, (call core.int_lt, (var a), (var y)), (var pz))));
                        let s_case = kernel_term!(builder, (lam [m: nat_type] {
        let dm = (call core.int_nonneg, (var m));
        let induction_hypothesis_type = (arrow (id int_type, (call core.int_sub, (var y), (var a)), dm), (id two, (call ops.int_is_pos, dm), (two_one)),
            (call core.int_lt, (var a), (var y)));
        (lam [
            _ih: induction_hypothesis_type,
            hs: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (call core.nat_succ, (var m)))),
            _ps: (id two, (two_one), (two_one)),
        ] {
            let left_term = (var a);
            let right_term = (var y);
            let magnitude = (var m);
            let sm = (call core.nat_succ, magnitude);
            let eq = (expr add_nonneg_from_sub(
                                                    builder,
                                                    core,
                                                    order_laws,
                                                    left_term,
                                                    right_term,
                                                    sm,
                                                    kernel_term!(builder, (var hs)),
                                                ));
            (expr lt_from_add_succ(
                                                    builder, core, order_laws, left_term, right_term,
                                                    magnitude, eq,
                                                ))
        })
    }));
                        let elim = kernel_term!(builder, (apply nrec, motive, z_case, s_case, witness_nat));
                        kernel_term!(builder, (apply elim, (var h), (var p)))
                    },
                    |builder, left_term, right_term, _step_nat, _hypothesis| {
                        kernel_term!(builder, (two_disc false, (call core.int_lt, left_term, right_term), (var p)))
                    },
                ))
        }?;

    // 6. int_lt_to_lt_bool_true
    let int_lt_to_lt_bool_true = define_theorem! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let two = (two);
            [a: int_type, y: int_type]
            => (arrow (call core.int_lt, (var a), (var y)), (id two, (call ops.int_lt_bool, (var a), (var y)), (two_one)))
            := {
                let left_term = (var a);
                let right_term = (var y);
                (lam [h: (call core.int_lt, left_term, right_term)]
                    (expr {
    let left_term = kernel_term!(builder, (var a));
                                let right_term = kernel_term!(builder, (var y));
                                let hypothesis = kernel_term!(builder, (var h));
                                let (step_nat, eq) = add_succ_from_lt(
                                    builder, core, order_laws, left_term, right_term, hypothesis,
                                );
                                let nsk = kernel_term!(builder, (call core.int_nonneg, (call core.nat_succ, step_nat)));
                                let sub_eq = sub_eq_nonneg_from_add(
                                    builder, core, order_laws, left_term, right_term, nsk, eq,
                                );
                                let lambda_term = kernel_term!(builder, (lam [_w: int_type] (call ops.int_is_pos, (var _w))));
                                kernel_term!(builder, (cong int_type, two, lambda_term, (call core.int_sub, right_term, left_term), nsk, sub_eq))
    }))
            }
        }?;

    // 7. int_lt_bool_false_to_le
    let int_lt_bool_false_to_le = define_term! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let two = (two);
            let nat_type = (decl core.nat);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [a: int_type, y: int_type]
                (arrow (id two, (call ops.int_lt_bool, (var a), (var y)), (two_zero)), (call core.int_le, (var y), (var a))))
            := (expr split_sub_pred(
                    builder,
                    core,
                    ops.int_is_pos,
                    kernel_term!(builder, (two_zero)),
                    |builder, left_term, right_term| kernel_term!(builder, (call core.int_le, right_term, left_term)),
                    |builder, _left_term, _right_term, witness_nat, _hypothesis| {
                        let motive = kernel_term!(builder, (lam [m: nat_type] {
        let signed_witness = (call core.int_nonneg, (var m));
        (arrow (id int_type, (call core.int_sub, (var y), (var a)), signed_witness),
            (id two, (call ops.int_is_pos, signed_witness), (two_zero)), (call core.int_le, (var y), (var a)))
    }));
                        let z_case = kernel_term!(builder, (lam [
        hz: (id int_type, (call core.int_sub, (var y), (var a)), (decl core.int_zero)),
        _pz: (id two, (two_zero), (two_zero)),
    ] {
        let left_term = (var a);
        let right_term = (var y);
        let a_eq_y = (expr add_nonneg_from_sub(
                                            builder,
                                            core,
                                            order_laws,
                                            left_term,
                                            right_term,
                                            kernel_term!(builder, (decl core.nat_zero)),
                                            kernel_term!(builder, (var hz)),
                                        ));
        (call order_laws.int_eq_to_le, right_term, left_term, (sym int_type, left_term, right_term, a_eq_y))
    }));
                        let s_case = kernel_term!(builder, (lam [m: nat_type] {
        let dm = (call core.int_nonneg, (var m));
        let induction_hypothesis_type = (arrow (id int_type, (call core.int_sub, (var y), (var a)), dm), (id two, (call ops.int_is_pos, dm), (two_zero)),
            (call core.int_le, (var y), (var a)));
        (lam [
            _ih: induction_hypothesis_type,
            _hs: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (call core.nat_succ, (var m)))),
            ps: (id two, (two_one), (two_zero)),
        ]
            (two_disc true, (call core.int_le, (var y), (var a)), (var ps)))
    }));
                        let elim = kernel_term!(builder, (apply nrec, motive, z_case, s_case, witness_nat));
                        kernel_term!(builder, (apply elim, (var h), (var p)))
                    },
                    |builder, left_term, right_term, witness_nat, hypothesis| {
                        let lt = lt_rev_from_sub_negsucc(
                            builder,
                            core,
                            order_laws,
                            left_term,
                            right_term,
                            witness_nat,
                            hypothesis,
                        );
                        kernel_term!(builder, (call order_laws.int_lt_to_le, right_term, left_term, lt))
                    },
                ))
        }?;

    // 8. int_le_to_lt_bool_false
    let int_le_to_lt_bool_false = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, y: int_type, h: (call core.int_le, (var y), (var a))]
        => (id two, (call ops.int_lt_bool, (var a), (var y)), (two_zero))
        := {
            let motive = (lam [m: nat_type]
                (arrow (id int_type, (call core.int_add, (var y), (call core.int_nonneg, (var m))), (var a)),
                    (id two, (call ops.int_lt_bool, (var a), (var y)), (two_zero))));
            let z_case = (lam [eq: (id int_type, (var y), (var a))] {
                let left_term = (var a);
                let congruence_proof_1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_sub, (var _w), (shift left_term, 0, 1))), (var y),
                    left_term, (var eq));
                (cong int_type, two, (lam [_w: int_type] (call ops.int_is_pos, (var _w))),
                    (call core.int_sub, (var y), left_term), (decl core.int_zero),
                    (trans int_type, (call core.int_sub, (var y), left_term), (call core.int_sub, left_term, left_term),
                        (decl core.int_zero), congruence_proof_1, (call order_laws.int_sub_self_zero, left_term)))
            });
            let s_case = (lam [m: nat_type] {
                let induction_hypothesis_type = (arrow (id int_type, (call core.int_add, (var y), (call core.int_nonneg, (var m))), (var a)),
                    (id two, (call ops.int_lt_bool, (var a), (var y)), (two_zero)));
                (lam [
                    _ih: induction_hypothesis_type,
                    eq: (id int_type, (call core.int_add, (var y), (call core.int_nonneg, (call core.nat_succ, (var m)))), (var a)),
                ] {
                    let left_term = (var a);
                    let right_term = (var y);
                    let magnitude = (var m);
                    let sub_eq = (expr sub_eq_negsucc_from_lt_rev(
                                                builder,
                                                core,
                                                order_laws,
                                                left_term,
                                                right_term,
                                                magnitude,
                                                kernel_term!(builder, (var eq)),
                                            ));
                    (cong int_type, two, (lam [_w: int_type] (call ops.int_is_pos, (var _w))),
                        (call core.int_sub, right_term, left_term), (call core.int_negsucc, magnitude), sub_eq)
                })
            });
            (apply (apply nrec, motive, z_case, s_case, (fst (var h))), (snd (var h)))
        }
    }?;

    // 9. int_eq_bool_false_to_ne : Π(a y : Int). Id Two (int_eq_bool a y) TwoZero -> (int_lt a y) + (int_lt y a)
    let int_eq_bool_false_to_ne = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let two = (two);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, y: int_type, p: (id two, (call ops.int_eq_bool, (var a), (var y)), (two_zero))]
        => (tagged_sum (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a)))
        := {
            let sub = (call core.int_sub, (var y), (var a));
            let motive = (lam [d: int_type]
                (arrow (id int_type, (call core.int_sub, (var y), (var a)), (var d)),
                    (tagged_sum (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a)))));
            let nonneg = (lam [k: nat_type] {
                let nm = (lam [m: nat_type]
                    (arrow (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (var m))),
                        (tagged_sum (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a)))));
                let z_case = (lam [hz: (id int_type, (call core.int_sub, (var y), (var a)), (decl core.int_zero))] {
                    let left_term = (var a);
                    let right_term = (var y);
                    let a_eq_y = (expr add_nonneg_from_sub(
                                        builder,
                                        core,
                                        order_laws,
                                        left_term,
                                        right_term,
                                        kernel_term!(builder, (decl core.nat_zero)),
                                        kernel_term!(builder, (var hz)),
                                    ));
                    (two_disc true,
                        (tagged_sum (call core.int_lt, left_term, right_term), (call core.int_lt, right_term, left_term)),
                        (trans two, (two_one), (call ops.int_eq_bool, left_term, right_term), (two_zero),
                            (sym two, (call ops.int_eq_bool, left_term, right_term), (two_one),
                                (call ops.int_eq_to_eq_bool_true, left_term, right_term, a_eq_y)),
                            (var p)))
                });
                let s_case = (lam [m: nat_type] {
                    let induction_hypothesis_type = (arrow (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (var m))),
                        (tagged_sum (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a))));
                    (lam [
                        _ih: induction_hypothesis_type,
                        hs: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_nonneg, (call core.nat_succ, (var m)))),
                    ] {
                        let left_term = (var a);
                        let right_term = (var y);
                        let magnitude = (var m);
                        let sm = (call core.nat_succ, magnitude);
                        let eq = (expr add_nonneg_from_sub(
                                                builder,
                                                core,
                                                order_laws,
                                                left_term,
                                                right_term,
                                                sm,
                                                kernel_term!(builder, (var hs)),
                                            ));
                        let lt = (expr lt_from_add_succ(
                                                builder, core, order_laws, left_term, right_term,
                                                magnitude, eq,
                                            ));
                        (ascribe (tagged_sum (call core.int_lt, left_term, right_term), (call core.int_lt, right_term, left_term)),
                            (pair (two_zero), lt))
                    })
                });
                (apply nrec, nm, z_case, s_case, (var k))
            });
            let negsucc = (lam [
                k: nat_type,
                h: (id int_type, (call core.int_sub, (var y), (var a)), (call core.int_negsucc, (var k))),
            ] {
                let left_term = (var a);
                let right_term = (var y);
                let lt = (expr lt_rev_from_sub_negsucc(
                                        builder,
                                        core,
                                        order_laws,
                                        left_term,
                                        right_term,
                                        kernel_term!(builder, (var k)),
                                        kernel_term!(builder, (var h)),
                                    ));
                (ascribe (tagged_sum (call core.int_lt, left_term, right_term), (call core.int_lt, right_term, left_term)),
                    (pair (two_one), lt))
            });
            (apply (apply irec, motive, nonneg, negsucc, sub), (refl int_type, sub))
        }
    }?;

    // 10. int_ne_to_eq_bool_false : Π(a y : Int). ((int_lt a y) + (int_lt y a)) -> Id Two (int_eq_bool a y) TwoZero
    let int_ne_to_eq_bool_false = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let two = (two);
        [
            a: int_type,
            y: int_type,
            h: (tagged_sum (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a))),
        ]
        => (id two, (call ops.int_eq_bool, (var a), (var y)), (two_zero))
        := {
            let eq_val = (call ops.int_eq_bool, (var a), (var y));
            let ob = (lam [po: (id two, (call ops.int_eq_bool, (var a), (var y)), (two_one))] {
                let target = (id two, (two_one), (two_zero));
                let fam_motive = (lam [_fm: two] (type_sort 0));
                let cm = (lam [tag: two]
                    (arrow
                        (case_two fam_motive, (call core.int_lt, (var a), (var y)), (call core.int_lt, (var y), (var a)), (var tag)),
                        target));
                let left_absurd = (lam [lt: (call core.int_lt, (var a), (var y))] {
                    let looped = (call order_laws.int_lt_subst_left, (var a), (var y), (var y),
                        (call ops.int_eq_bool_true_to_eq, (var a), (var y), (var po)), (var lt));
                    (empty_eliminate target, (call order_laws.int_lt_irrefl, (var y), looped))
                });
                let right_absurd = (lam [gt: (call core.int_lt, (var y), (var a))] {
                    let looped = (call order_laws.int_lt_subst_right, (var y), (var a), (var y),
                        (call ops.int_eq_bool_true_to_eq, (var a), (var y), (var po)), (var gt));
                    (empty_eliminate target, (call order_laws.int_lt_irrefl, (var y), looped))
                });
                (apply (case_two cm, left_absurd, right_absurd, (fst (var h))), (snd (var h)))
            });
            let elim = (case_two
                (lam [b: two]
                    (arrow (id two, (call ops.int_eq_bool, (var a), (var y)), (var b)), (id two, (var b), (two_zero)))),
                (lam [_pz: (id two, (call ops.int_eq_bool, (var a), (var y)), (two_zero))]
                    (refl two, (two_zero))),
                ob, eq_val);
            (apply elim, (refl two, eq_val))
        }
    }?;

    Some(IntegerCompareLaws {
        int_le_bool_true_to_le,
        int_le_to_le_bool_true,
        int_le_bool_false_to_lt,
        int_lt_to_le_bool_false,
        int_lt_bool_true_to_lt,
        int_lt_to_lt_bool_true,
        int_lt_bool_false_to_le,
        int_le_to_lt_bool_false,
        int_eq_bool_false_to_ne,
        int_ne_to_eq_bool_false,
    })
}

// Emits unary `Nat` integer square root (`nat_isqrt_rem`) via a rollover counter at `2*s`,
// together with its specification and uniqueness theorems (`NatIsqrtOps`).

use super::nat_div::NatDivOps;
use super::*;

pub(super) struct NatIsqrtOps {
    pub(super) nat_isqrt_rem: u32, // Counter on `a`: rolls over `(s, r)` to `(S s, 0)` when `r == 2*s`.
    pub(super) nat_isqrt_rem_unique: u32,
}

pub(super) fn emit_nat_isqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    nat_div_ops: &NatDivOps,
) -> Option<NatIsqrtOps> {
    let NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        int_nonneg_inj,
        int_add_cancel_left,
        nat_nonneg,
        nat_le_neq_to_lt,
        nat_eq_from_not_lt,
        ..
    } = *nat_div_ops;
    // 12. nat_isqrt_rem : Nat -> NatPair  (counter with rollover at 2*s!)
    let nat_isqrt_rem = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nat_pair_type = (decl nat_pair_ty);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        let nprec = (decl_level np_rec, 0);
        (arrow (decl core.nat), (decl nat_pair_ty))
        := (lam [a: nat_type] {
            let cs = (lam ["_a'": nat_type, ih: nat_pair_type] {
                let br = (lam [s: nat_type, r: nat_type]
                    (case_two (lam [_: two] nat_pair_type), (call np_mk, (var s), (call core.nat_succ, (var r))),
                        (call np_mk, (call core.nat_succ, (var s)), (decl core.nat_zero)),
                        (call cmp.nat_eq_bool, (var r), (call core.nat_double, (var s)))));
                (apply nprec, (lam [_: nat_pair_type] nat_pair_type), br, (var ih))
            });
            (apply nrec, (lam [_: nat_type] nat_pair_type), (call np_mk, (decl core.nat_zero), (decl core.nat_zero)), cs,
                (var a))
        })
    }?;

    // 13. Helper: int_succ_sq : Π(s : Int). Id Int ((s + 1) * (s + 1)) (int_succ (s * s + int_double s))
    let int_succ_sq = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [s: int_type]
        => {
            let ss = (call core.int_succ, (var s));
            (id int_type, (call core.int_mul, ss, ss),
                (call core.int_succ,
                    (call core.int_add, (call core.int_mul, (var s), (var s)), (call core.int_double, (var s)))))
        }
        := {
            let ss = (call core.int_succ, (var s));
            let s2 = (call core.int_mul, (var s), (var s));
            let ds = (call core.int_double, (var s));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_succ, (var s)))),
                (call core.int_mul, (var s), ss), (call core.int_add, s2, (var s)),
                (call mul_laws.int_mul_succ_right, (var s), (var s)));
            let congruence_proof_4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))),
                (call core.int_add, (call core.int_add, s2, (var s)), (var s)),
                (call core.int_add, s2, (call core.int_add, (var s), (var s))),
                (call order_laws.int_add_assoc, s2, (var s), (var s)));
            let congruence_proof_5 = (cong int_type, int_type,
                (lam [_w: int_type]
                    (call core.int_succ, (call core.int_add, (call core.int_mul, (var s), (var s)), (var _w)))),
                (call core.int_add, (var s), (var s)), ds,
                (sym int_type, ds, (call core.int_add, (var s), (var s)), (call order_laws.int_double_eq_add, (var s))));
            (trans_chain int_type, (call core.int_mul, ss, ss),
                [(call core.int_add, (call core.int_mul, (var s), ss), ss), (call mul_laws.int_mul_succ_left, (var s), ss)],
                [(call core.int_add, (call core.int_add, s2, (var s)), ss), e2],
                [(call core.int_succ, (call core.int_add, (call core.int_add, s2, (var s)), (var s))), (call order_laws.int_add_succ_right, (call core.int_add, s2, (var s)), (var s))],
                [(call core.int_succ, (call core.int_add, s2, (call core.int_add, (var s), (var s)))), congruence_proof_4],
                [(call core.int_succ, (call core.int_add, s2, ds)), congruence_proof_5])
        }
    }?;

    // 14. nat_isqrt_rem_spec :
    //     Π(a : Nat). let MkNP s r = nat_isqrt_rem a in (s*s + r = a) × (r <= 2*s)
    let isqrt_spec_ty = |builder: &Builder<'_>, left_term: TermHandle, pair: TermHandle| {
        let nat_type = builder.c0(core.nat);
        let int_type = builder.c0(core.int);
        let nat_pair_type = builder.c0(nat_pair_ty);
        let nprec1 = builder.c_level(np_rec, 1);
        builder.apps(
            nprec1,
            &[
                builder.lam("_", nat_pair_type, |builder| builder.type_n(0)),
                builder.lam("s", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        let shifted_term_2 = builder.shift(left_term, 0, 2);
                        let ns = builder.app1(core.int_nonneg, builder.var("s"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        let na = builder.app1(core.int_nonneg, shifted_term_2);
                        builder.sigma(
                            "_1",
                            builder.id(
                                int_type,
                                builder.app2(core.int_add, builder.app2(core.int_mul, ns, ns), nr),
                                na,
                            ),
                            |builder| {
                                builder.app2(
                                    core.int_le,
                                    builder.shift(nr, 0, 1),
                                    builder.app1(core.int_double, builder.shift(ns, 0, 1)),
                                )
                            },
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_isqrt_rem_spec = define_term! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        let nprec = (decl_level np_rec, 0);
        (pi [a: (decl core.nat)] {
            let left_term = (var a);
            (expr isqrt_spec_ty(builder, left_term, kernel_term!(builder, (call nat_isqrt_rem, left_term))))
        })
        := (lam [a: nat_type] {
            let mn = (lam [a_: nat_type]
                (expr isqrt_spec_ty(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (call nat_isqrt_rem, (var a_))))));
            let cs = (lam ["a'": nat_type] {
                let ih_ty = (expr isqrt_spec_ty(builder, kernel_term!(builder, (var "a'")), kernel_term!(builder, (call nat_isqrt_rem, (var "a'")))));
                (lam [ih: ih_ty] {
                    let mnp = (lam [p_: nat_pair_type] {
                        let p_ = (var p_);
                        let ap = (var "a'");
                        let step_p = (apply nprec, (lam [_: nat_pair_type] nat_pair_type),
                            (lam [s: nat_type, r: nat_type]
                                (case_two (lam [_: two] nat_pair_type), (call np_mk, (var s), (call core.nat_succ, (var r))),
                                    (call np_mk, (call core.nat_succ, (var s)), (decl core.nat_zero)),
                                    (call cmp.nat_eq_bool, (var r), (call core.nat_double, (var s))))),
                            p_);
                        (arrow (expr isqrt_spec_ty(builder, ap, p_)),
                            (expr isqrt_spec_ty(builder, kernel_term!(builder, (call core.nat_succ, ap)), step_p)))
                    });
                    let br = (lam [s: nat_type, r: nat_type] {
                        let p_sr = (call np_mk, (var s), (var r));
                        (lam [hsr: (expr isqrt_spec_ty(builder, kernel_term!(builder, (var "a'")), p_sr))] {
                            let eq_b = (call cmp.nat_eq_bool, (var r), (call core.nat_double, (var s)));
                            let mt = (lam [fl: two] {
                                let next_pair = (case_two (lam [_: two] nat_pair_type), (call np_mk, (var s), (call core.nat_succ, (var r))),
                                    (call np_mk, (call core.nat_succ, (var s)), (decl core.nat_zero)), (var fl));
                                (arrow (id two, (shift eq_b, 0, 1), (var fl)),
                                    (expr isqrt_spec_ty(builder, kernel_term!(builder, (call core.nat_succ, (var "a'"))), next_pair)))
                            });
                            let lambda_term_0 = (lam [hf: (id two, eq_b, (two_zero))] {
                                let ns = (call core.int_nonneg, (var s));
                                let nr = (call core.int_nonneg, (var r));
                                let s2 = (call core.int_mul, ns, ns);
                                let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_add, s2, nr),
                                    (call core.int_nonneg, (var "a'")), (fst (var hsr)));
                                (pair
                                    (trans int_type, (call core.int_add, s2, (call core.int_nonneg, (call core.nat_succ, (var r)))),
                                        (call core.int_succ, (call core.int_add, s2, nr)),
                                        (call core.int_nonneg, (call core.nat_succ, (var "a'"))),
                                        (call order_laws.int_add_succ_right, s2, nr), e2),
                                    (call nat_le_neq_to_lt, (var r), (call core.nat_double, (var s)), (snd (var hsr)), (var hf)))
                            });
                            let lambda_term_1 = (lam [ht: (id two, eq_b, (two_one))] {
                                let ns = (call core.int_nonneg, (var s));
                                let nss = (call core.int_nonneg, (call core.nat_succ, (var s)));
                                let nr = (call core.int_nonneg, (var r));
                                let ds = (call core.int_double, ns);
                                let s2 = (call core.int_mul, ns, ns);
                                let nr_eq_ds = (cong nat_type, int_type, (lam [_w: nat_type] (call core.int_nonneg, (var _w))), (var r),
                                    (call core.nat_double, (var s)),
                                    (call cmp.nat_eq_bool_true_to_eq, (var r), (call core.nat_double, (var s)), (var ht)));
                                let e3 = (cong int_type, int_type,
                                    (lam [_w: int_type]
                                        (call core.int_succ, (call core.int_add, (shift s2, 0, 1), (var _w)))),
                                    ds, nr, (sym int_type, nr, ds, nr_eq_ds));
                                let congruence_proof_4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_add, s2, nr),
                                    (call core.int_nonneg, (var "a'")), (fst (var hsr)));
                                (pair
                                    (trans_chain int_type, (call core.int_add, (call core.int_mul, nss, nss), (decl core.int_zero)),
                                        [(call core.int_mul, nss, nss), (call order_laws.int_add_zero_right, (call core.int_mul, nss, nss))],
                                        [(call core.int_succ, (call core.int_add, s2, ds)), (call int_succ_sq, ns)],
                                        [(call core.int_succ, (call core.int_add, s2, nr)), e3],
                                        [(call core.int_nonneg, (call core.nat_succ, (var "a'"))), congruence_proof_4]),
                                    (call nat_nonneg, (call core.nat_double, (call core.nat_succ, (var s)))))
                            });
                            (apply (case_two mt, lambda_term_0, lambda_term_1, eq_b), (refl two, eq_b))
                        })
                    });
                    (apply nprec, mnp, br, (call nat_isqrt_rem, (var "a'")), (var ih))
                })
            });
            (apply nrec, mn,
                (pair (refl int_type, (decl core.int_zero)), (call order_laws.int_le_refl, (decl core.int_zero))),
                cs, (var a))
        })
    }?;

    // 15. isqrt_no_lt :
    //     Π(s1 r1 s2 r2 : Nat). s1*s1 + r1 = s2*s2 + r2 -> r1 <= 2*s1 -> s1 < s2 -> Empty
    let isqrt_no_lt = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let empty = (empty);
        [s1: nat_type, r1: nat_type, s2: nat_type, r2: nat_type]
        => {
            let ns1 = (call core.int_nonneg, (var s1));
            let nr1 = (call core.int_nonneg, (var r1));
            let ns2 = (call core.int_nonneg, (var s2));
            (arrow
                (id int_type, (call core.int_add, (call core.int_mul, ns1, ns1), nr1),
                    (call core.int_add, (call core.int_mul, ns2, ns2), (call core.int_nonneg, (var r2)))),
                (call core.int_le, nr1, (call core.int_double, ns1)), (call core.int_lt, ns1, ns2), empty)
        }
        := {
            let ns1 = (call core.int_nonneg, (var s1));
            let ns2 = (call core.int_nonneg, (var s2));
            (lam [
                heq: (id int_type, (call core.int_add, (call core.int_mul, ns1, ns1), (call core.int_nonneg, (var r1))),
                    (call core.int_add, (call core.int_mul, ns2, ns2), (call core.int_nonneg, (var r2)))),
                hr1: (call core.int_le, (call core.int_nonneg, (var r1)), (call core.int_double, (call core.int_nonneg, (var s1)))),
                hss: (call core.int_lt, (call core.int_nonneg, (var s1)), (call core.int_nonneg, (var s2))),
            ] {
                let ns1 = (call core.int_nonneg, (var s1));
                let nr1 = (call core.int_nonneg, (var r1));
                let ns2 = (call core.int_nonneg, (var s2));
                let nr2 = (call core.int_nonneg, (var r2));
                let s1p1 = (call core.int_add, ns1, (decl core.int_one));
                let integer_product_1 = (call core.int_mul, ns1, ns1);
                let s2_sq = (call core.int_mul, ns2, ns2);
                let doubled_integer_1 = (call core.int_double, ns1);
                let lhs = (call core.int_add, integer_product_1, nr1);
                let mid = (call core.int_add, integer_product_1, doubled_integer_1);
                let right_term = (call core.int_add, s2_sq, nr2);
                let p2 = (call order_laws.int_eq_to_le, (call core.int_add, mid, (decl core.int_one)), (call core.int_mul, s1p1, s1p1),
                    (sym int_type, (call core.int_mul, s1p1, s1p1), (call core.int_succ, mid), (call int_succ_sq, ns1)));
                let multi_argument_application_12 = (call order_laws.int_le_lt_trans, lhs, mid, (call core.int_mul, s1p1, s1p1),
                    (call order_laws.int_add_monotone_both, integer_product_1, integer_product_1, nr1, doubled_integer_1, (call order_laws.int_le_refl, integer_product_1), (var hr1)),
                    p2);
                let multi_argument_application_3 = (call order_laws.int_le_trans, (call core.int_mul, s1p1, s1p1), (call core.int_mul, s1p1, ns2), s2_sq,
                    (call mul_laws.int_mul_le_mono_left, s1p1, s1p1, ns2, (call nat_nonneg, (call core.nat_succ, (var s1))),
                        (var hss)),
                    (call mul_laws.int_mul_le_mono_right, s1p1, ns2, ns2, (call nat_nonneg, (var s2)), (var hss)));
                let p4_raw = (call order_laws.int_add_monotone_both, s2_sq, s2_sq, (decl core.int_zero), nr2,
                    (call order_laws.int_le_refl, s2_sq), (call nat_nonneg, (var r2)));
                let p4 = (call order_laws.int_le_subst_left, (call core.int_add, s2_sq, (decl core.int_zero)), s2_sq, right_term,
                    (call order_laws.int_add_zero_right, s2_sq), p4_raw);
                let lt_rhs = (call order_laws.int_lt_le_trans, lhs, (call core.int_mul, s1p1, s1p1), right_term, multi_argument_application_12,
                    (call order_laws.int_le_trans, (call core.int_mul, s1p1, s1p1), s2_sq, right_term, multi_argument_application_3, p4));
                (call order_laws.int_lt_irrefl, lhs,
                    (call order_laws.int_lt_subst_right, lhs, right_term, lhs, (sym int_type, lhs, right_term, (var heq)), lt_rhs))
            })
        }
    }?;

    // 16. nat_isqrt_rem_unique :
    //     Π(a s r : Nat). s*s + r = a -> r <= 2*s -> Id NatPair (nat_isqrt_rem a) (MkNP s r)
    let nat_isqrt_rem_unique = define_theorem! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let nprec = (decl_level np_rec, 0);
        [a: nat_type, s: nat_type, r: nat_type]
        => {
            let ns = (call core.int_nonneg, (var s));
            let nr = (call core.int_nonneg, (var r));
            (arrow (id int_type, (call core.int_add, (call core.int_mul, ns, ns), nr), (call core.int_nonneg, (var a))),
                (call core.int_le, nr, (call core.int_double, ns)),
                (id nat_pair_type, (call nat_isqrt_rem, (var a)), (call np_mk, (var s), (var r))))
        }
        := {
            let ns = (call core.int_nonneg, (var s));
            (lam [
                heq: (id int_type, (call core.int_add, (call core.int_mul, ns, ns), (call core.int_nonneg, (var r))),
                    (call core.int_nonneg, (var a))),
                hr: (call core.int_le, (call core.int_nonneg, (var r)), (call core.int_double, (call core.int_nonneg, (var s)))),
            ] {
                let mnp = (lam [p_: nat_pair_type]
                    (arrow (expr isqrt_spec_ty(builder, kernel_term!(builder, (var a)), kernel_term!(builder, (var p_)))),
                        (id nat_pair_type, (var p_), (call np_mk, (var s), (var r)))));
                let br = (lam [s0: nat_type, r0: nat_type] {
                    let p0 = (call np_mk, (var s0), (var r0));
                    (lam [h0: (expr isqrt_spec_ty(builder, kernel_term!(builder, (var a)), p0))] {
                        let na = (call core.int_nonneg, (var a));
                        let ns0 = (call core.int_nonneg, (var s0));
                        let nr0 = (call core.int_nonneg, (var r0));
                        let ns = (call core.int_nonneg, (var s));
                        let nr = (call core.int_nonneg, (var r));
                        let sum0 = (call core.int_add, (call core.int_mul, ns0, ns0), nr0);
                        let sum1 = (call core.int_add, (call core.int_mul, ns, ns), nr);
                        let transitivity_proof_01 = (trans int_type, sum0, na, sum1, (fst (var h0)), (sym int_type, sum1, na, (var heq)));
                        let eq_s = (call nat_eq_from_not_lt, (var s0), (var s),
                            (call isqrt_no_lt, (var s0), (var r0), (var s), (var r), transitivity_proof_01, (snd (var h0))),
                            (call isqrt_no_lt, (var s), (var r), (var s0), (var r0), (sym int_type, sum0, sum1, transitivity_proof_01), (var hr)));
                        let sq_eq = (cong nat_type, int_type,
                            (lam [_w: nat_type] { let nw = (call core.int_nonneg, (var _w)); (call core.int_mul, nw, nw) }),
                            (var s0), (var s), eq_s);
                        let eq_r = (call int_nonneg_inj, (var r0), (var r),
                            (call int_add_cancel_left, (call core.int_mul, ns, ns), nr0, nr,
                                (trans int_type, (call core.int_add, (call core.int_mul, ns, ns), nr0), sum0, sum1,
                                    (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift nr0, 0, 1))),
                                        (call core.int_mul, ns, ns), (call core.int_mul, ns0, ns0),
                                        (sym int_type, (call core.int_mul, ns0, ns0), (call core.int_mul, ns, ns), sq_eq)),
                                    transitivity_proof_01)));
                        (trans nat_pair_type, (call np_mk, (var s0), (var r0)), (call np_mk, (var s), (var r0)),
                            (call np_mk, (var s), (var r)),
                            (cong nat_type, nat_pair_type, (lam [_w: nat_type] (call np_mk, (var _w), (var r0))), (var s0), (var s), eq_s),
                            (cong nat_type, nat_pair_type, (lam [_w: nat_type] (call np_mk, (var s), (var _w))), (var r0), (var r), eq_r))
                    })
                });
                (apply nprec, mnp, br, (call nat_isqrt_rem, (var a)), (call nat_isqrt_rem_spec, (var a)))
            })
        }
    }?;

    Some(NatIsqrtOps {
        nat_isqrt_rem,
        nat_isqrt_rem_unique,
    })
}

// Emits modular wrap-range (`IntegerWrapLaws`) and floor-division bound laws
// (`IntegerFloorDivLaws`) built over `IntegerDivLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_wrap_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    d: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerWrapLaws> {
    // 1. int_rem_small : Π(x mv : Int). int_le int_zero x -> int_lt x mv -> Id Int (int_rem x mv) x
    let int_rem_small = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let r = b.app2(d.int_rem, x, mv);
                    b.arrow(
                        b.app2(c.int_le, z, x),
                        b.arrow(b.app2(c.int_lt, x, mv), b.id(i, r, x)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let x = b.var("x");
                    let z = b.c0(c.int_zero);
                    let h0_ty = b.app2(c.int_le, z, x);
                    b.lam("h0", h0_ty, |b| {
                        let h1_ty = b.app2(c.int_lt, b.var("x"), b.var("mv"));
                        b.lam("h1", h1_ty, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let h0 = b.var("h0");
                            let h1 = b.var("h1");
                            let z = b.c0(c.int_zero);
                            let one = b.c0(c.int_one);
                            let z_lt_mv = b.apps(b.c0(o.int_le_lt_trans), &[z, x, mv, h0, h1]);
                            let z1_le_mv = b.apps(b.c0(o.int_lt_to_add_one_le), &[z, mv, z_lt_mv]);
                            let z1 = b.app2(c.int_add, z, one);
                            let z1_eq_1 = b.app1(o.int_add_zero_left, one);
                            let one_le_mv = b
                                .apps(b.c0(o.int_le_subst_left), &[z1, one, mv, z1_eq_1, z1_le_mv]);
                            let zm = b.app2(c.int_mul, z, mv);
                            let zm_eq_z = b.app1(m.int_mul_zero_left, mv);
                            let z_eq_zm = b.sym(i, zm, z, zm_eq_z);
                            let zm_le_x =
                                b.apps(b.c0(o.int_le_subst_left), &[z, zm, x, z_eq_zm, h0]);
                            let q = b.app2(d.int_quot, x, mv);
                            let z_le_q = b.apps(
                                b.c0(dl.int_quot_bound_pos_lower),
                                &[mv, x, z, one_le_mv, zm_le_x],
                            );
                            let z1m = b.app2(c.int_mul, z1, mv);
                            let one_m = b.app2(c.int_mul, one, mv);
                            let z1m_eq_1m = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let z1 = b.app2(c.int_add, b.c0(c.int_zero), b.c0(c.int_one));
                                    b.lam("_p", b.id(i, z1, w), |b| {
                                        let z1 =
                                            b.app2(c.int_add, b.c0(c.int_zero), b.c0(c.int_one));
                                        let z1m = b.app2(c.int_mul, z1, b.var("mv"));
                                        let wm = b.app2(c.int_mul, b.var("w"), b.var("mv"));
                                        b.id(i, z1m, wm)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, z1m), one, z1_eq_1)
                            };
                            let one_m_eq_mv = b.app1(m.int_mul_one_left, mv);
                            let z1m_eq_mv = b.trans(i, z1m, one_m, mv, z1m_eq_1m, one_m_eq_mv);
                            let mv_eq_z1m = b.sym(i, z1m, mv, z1m_eq_mv);
                            let x_lt_z1m =
                                b.apps(b.c0(o.int_lt_subst_right), &[x, mv, z1m, mv_eq_z1m, h1]);
                            let z_le_z = b.app1(o.int_le_refl, z);
                            let q_le_z = b.apps(
                                b.c0(dl.int_quot_bound_pos_upper_strict),
                                &[mv, x, z, z_le_z, one_le_mv, x_lt_z1m],
                            );
                            let q_eq_z = b.apps(b.c0(o.int_le_antisym), &[q, z, q_le_z, z_le_q]);
                            let r = b.app2(d.int_rem, x, mv);
                            let qm = b.app2(c.int_mul, q, mv);
                            let qm_plus_r = b.app2(c.int_add, qm, r);
                            let qr_eq_x = b.app2(dl.int_quot_rem_eq, x, mv);
                            let zm_plus_r = b.app2(c.int_add, zm, r);
                            let z_plus_r = b.app2(c.int_add, z, r);
                            let qmr_eq_zmr = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let q = b.app2(d.int_quot, b.var("x"), b.var("mv"));
                                    b.lam("_p", b.id(i, q, w), |b| {
                                        let q = b.app2(d.int_quot, b.var("x"), b.var("mv"));
                                        let r = b.app2(d.int_rem, b.var("x"), b.var("mv"));
                                        let qmr =
                                            b.app2(c.int_add, b.app2(c.int_mul, q, b.var("mv")), r);
                                        let wmr = b.app2(
                                            c.int_add,
                                            b.app2(c.int_mul, b.var("w"), b.var("mv")),
                                            r,
                                        );
                                        b.id(i, qmr, wmr)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, qm_plus_r), z, q_eq_z)
                            };
                            let zmr_eq_zr = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let zm = b.app2(c.int_mul, b.c0(c.int_zero), b.var("mv"));
                                    b.lam("_p", b.id(i, zm, w), |b| {
                                        let zm = b.app2(c.int_mul, b.c0(c.int_zero), b.var("mv"));
                                        let r = b.app2(d.int_rem, b.var("x"), b.var("mv"));
                                        let zmr = b.app2(c.int_add, zm, r);
                                        let wr = b.app2(c.int_add, b.var("w"), r);
                                        b.id(i, zmr, wr)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, zm_plus_r), z, zm_eq_z)
                            };
                            let zr_eq_r = b.app1(o.int_add_zero_left, r);
                            let qmr_eq_zr =
                                b.trans(i, qm_plus_r, zm_plus_r, z_plus_r, qmr_eq_zmr, zmr_eq_zr);
                            let qmr_eq_r = b.trans(i, qm_plus_r, z_plus_r, r, qmr_eq_zr, zr_eq_r);
                            let r_eq_qmr = b.sym(i, qm_plus_r, r, qmr_eq_r);
                            b.trans(i, r, qm_plus_r, x, r_eq_qmr, qr_eq_x)
                        })
                    })
                })
            })
        },
    )?;

    // 2. int_euc_mod_adjust_of_nonneg : Π(r mv : Int). int_le int_zero r -> Id Int (int_euc_mod_adjust r mv) r
    let int_euc_mod_adjust_of_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("r", i, |b| {
                b.pi("mv", i, |b| {
                    let r = b.var("r");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let adj = b.app2(d.int_euc_mod_adjust, r, mv);
                    b.arrow(b.app2(c.int_le, z, r), b.id(i, adj, r))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec0 = b.c_level(c.int_rec, 0);
            let irec1 = b.c_level(c.int_rec, 1);
            b.lam("r", i, |b| {
                b.lam("mv", i, |b| {
                    let r = b.var("r");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        let adj = b.app2(d.int_euc_mod_adjust, x, mv);
                        b.arrow(b.app2(c.int_le, z, x), b.id(i, adj, x))
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_nonneg, b.var("k"));
                        let z = b.c0(c.int_zero);
                        b.lam("_h", b.app2(c.int_le, z, nk), |b| {
                            let nk = b.app1(c.int_nonneg, b.var("k"));
                            b.refl(i, nk)
                        })
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        let z = b.c0(c.int_zero);
                        b.lam("h", b.app2(c.int_le, z, nk), |b| {
                            let nk = b.app1(c.int_negsucc, b.var("k"));
                            let z = b.c0(c.int_zero);
                            let h = b.var("h");
                            let nd = b.app1(c.int_nonneg, b.fst(h));
                            let z_plus_nd = b.app2(c.int_add, z, nd);
                            let z_eq = b.app1(o.int_add_zero_left, nd);
                            let nd_eq_z = b.sym(i, z_plus_nd, nd, z_eq);
                            let nd_eq_nk = b.trans(i, nd, z_plus_nd, nk, nd_eq_z, b.snd(h));
                            let empty = b.empty();
                            let box_empty = b.boxed(empty);
                            let disc_motive = b.lam("_", i, |b| b.type_n(0));
                            let disc_nonneg = b.lam("_m", n, |b| b.two());
                            let disc_negsucc = b.lam("_m", n, |_| box_empty);
                            let id_motive = b.lam("w", i, |b| {
                                let w = b.var("w");
                                let nd = b.app1(c.int_nonneg, b.fst(b.var("h")));
                                b.lam("_p", b.id(i, nd, w), |b| {
                                    b.apps(
                                        irec1,
                                        &[disc_motive, disc_nonneg, disc_negsucc, b.var("w")],
                                    )
                                })
                            });
                            let boxed_absurd = b.id_elim(id_motive, b.two_zero(), nk, nd_eq_nk);
                            let box_motive = b.lam("_bx", box_empty, |b| {
                                let nk = b.app1(c.int_negsucc, b.var("k"));
                                b.id(i, b.app2(d.int_euc_mod_adjust, nk, b.var("mv")), nk)
                            });
                            let box_body = b.lam("e", empty, |b| {
                                let nk = b.app1(c.int_negsucc, b.var("k"));
                                let target =
                                    b.id(i, b.app2(d.int_euc_mod_adjust, nk, b.var("mv")), nk);
                                b.empty_elim(target, b.var("e"))
                            });
                            b.box_elim(box_motive, box_body, boxed_absurd)
                        })
                    });
                    b.apps(irec0, &[motive, nonneg, negsucc, r])
                })
            })
        },
    )?;

    // 3. int_wrap_range_id : Π(lo mv x : Int). int_le lo x -> int_lt x (int_add lo mv) -> Id Int (int_wrap_range lo mv x) x
    let int_wrap_range_id = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("lo", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("x", i, |b| {
                        let lo = b.var("lo");
                        let mv = b.var("mv");
                        let x = b.var("x");
                        let lom = b.app2(c.int_add, lo, mv);
                        let w = b.apps(b.c0(d.int_wrap_range), &[lo, mv, x]);
                        b.arrow(
                            b.app2(c.int_le, lo, x),
                            b.arrow(b.app2(c.int_lt, x, lom), b.id(i, w, x)),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let x = b.var("x");
                        b.lam("h_lo", b.app2(c.int_le, lo, x), |b| {
                            let lom = b.app2(c.int_add, b.var("lo"), b.var("mv"));
                            b.lam("h_hi", b.app2(c.int_lt, b.var("x"), lom), |b| {
                                let lo = b.var("lo");
                                let mv = b.var("mv");
                                let x = b.var("x");
                                let h_lo = b.var("h_lo");
                                let h_hi = b.var("h_hi");
                                let z = b.c0(c.int_zero);
                                let one = b.c0(c.int_one);
                                let neg_lo = b.app1(c.int_neg, lo);
                                let lo_refl = b.app1(o.int_le_refl, lo);
                                let xm = b.app2(c.int_sub, x, lo);
                                let ll = b.app2(c.int_sub, lo, lo);
                                let ll_le_xm = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[lo, x, lo, lo, h_lo, lo_refl],
                                );
                                let ll_eq_z = b.app1(o.int_sub_self_zero, lo);
                                let z_le_xm = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[ll, z, xm, ll_eq_z, ll_le_xm],
                                );

                                // x < lo + mv  ==>  (x + 1) - lo <= (lo + mv) - lo  ==>  (x - lo) + 1 <= mv  ==>  xm < mv
                                let lom = b.app2(c.int_add, lo, mv);
                                let x1 = b.app2(c.int_add, x, one);
                                let x1_le_lom =
                                    b.apps(b.c0(o.int_lt_to_add_one_le), &[x, lom, h_hi]);
                                let lhs0 = b.app2(c.int_sub, x1, lo);
                                let rhs0 = b.app2(c.int_sub, lom, lo);
                                let step_sub = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[x1, lom, lo, lo, x1_le_lom, lo_refl],
                                );

                                let lhs1 = b.app2(c.int_add, x, b.app2(c.int_add, one, neg_lo));
                                let lhs2 = b.app2(c.int_add, x, b.app2(c.int_add, neg_lo, one));
                                let lhs3 = b.app2(c.int_add, xm, one);
                                let l01 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_lo]);
                                let c_1_nlo = b.app2(o.int_add_comm, one, neg_lo);
                                let l12 = {
                                    let to = b.app2(c.int_add, neg_lo, one);
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let from = b.app2(
                                            c.int_add,
                                            b.c0(c.int_one),
                                            b.app1(c.int_neg, b.var("lo")),
                                        );
                                        b.lam("_p", b.id(i, from, w), |b| {
                                            let x = b.var("x");
                                            let from = b.app2(
                                                c.int_add,
                                                b.c0(c.int_one),
                                                b.app1(c.int_neg, b.var("lo")),
                                            );
                                            let s = b.app2(c.int_add, x, from);
                                            let e = b.app2(c.int_add, x, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, lhs1), to, c_1_nlo)
                                };
                                let l32 = b.apps(b.c0(o.int_add_assoc), &[x, neg_lo, one]);
                                let l23 = b.sym(i, lhs3, lhs2, l32);
                                let l02 = b.trans(i, lhs0, lhs1, lhs2, l01, l12);
                                let eq_lhs = b.trans(i, lhs0, lhs2, lhs3, l02, l23);

                                let mlo = b.app2(c.int_add, mv, lo);
                                let rhs1 = b.app2(c.int_sub, mlo, lo);
                                let rhs2 = b.app2(c.int_add, mv, b.app2(c.int_add, lo, neg_lo));
                                let rhs3 = b.app2(c.int_add, mv, z);
                                let c_lom = b.app2(o.int_add_comm, lo, mv);
                                let r01 = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lom = b.app2(c.int_add, b.var("lo"), b.var("mv"));
                                        b.lam("_p", b.id(i, lom, w), |b| {
                                            let lo = b.var("lo");
                                            let lom = b.app2(c.int_add, lo, b.var("mv"));
                                            let s = b.app2(c.int_sub, lom, lo);
                                            let e = b.app2(c.int_sub, b.var("w"), lo);
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, rhs0), mlo, c_lom)
                                };
                                let r12 = b.apps(b.c0(o.int_add_assoc), &[mv, lo, neg_lo]);
                                let lo_nlo_eq0 = b.app1(o.int_add_neg_right, lo);
                                let r23 = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lo = b.var("lo");
                                        let from = b.app2(c.int_add, lo, b.app1(c.int_neg, lo));
                                        b.lam("_p", b.id(i, from, w), |b| {
                                            let mv = b.var("mv");
                                            let lo = b.var("lo");
                                            let from = b.app2(c.int_add, lo, b.app1(c.int_neg, lo));
                                            let s = b.app2(c.int_add, mv, from);
                                            let e = b.app2(c.int_add, mv, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, rhs2), z, lo_nlo_eq0)
                                };
                                let r34 = b.app1(o.int_add_zero_right, mv);
                                let r02 = b.trans(i, rhs0, rhs1, rhs2, r01, r12);
                                let r03 = b.trans(i, rhs0, rhs2, rhs3, r02, r23);
                                let eq_rhs = b.trans(i, rhs0, rhs3, mv, r03, r34);

                                let step_l = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[lhs0, lhs3, rhs0, eq_lhs, step_sub],
                                );
                                let xm1_le_mv = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[lhs3, rhs0, mv, eq_rhs, step_l],
                                );
                                let xm_lt_mv =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[xm, mv, xm1_le_mv]);

                                let rem = b.app2(d.int_rem, xm, mv);
                                let rem_eq_xm =
                                    b.apps(b.c0(int_rem_small), &[xm, mv, z_le_xm, xm_lt_mv]);
                                let adj_rem = b.app2(d.int_euc_mod_adjust, rem, mv);
                                let adj_xm = b.app2(d.int_euc_mod_adjust, xm, mv);
                                let adj_congr = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let xm = b.app2(c.int_sub, b.var("x"), b.var("lo"));
                                        let rem = b.app2(d.int_rem, xm, b.var("mv"));
                                        b.lam("_p", b.id(i, rem, w), |b| {
                                            let mv = b.var("mv");
                                            let xm = b.app2(c.int_sub, b.var("x"), b.var("lo"));
                                            let rem = b.app2(d.int_rem, xm, mv);
                                            let s = b.app2(d.int_euc_mod_adjust, rem, mv);
                                            let e = b.app2(d.int_euc_mod_adjust, b.var("w"), mv);
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, adj_rem), xm, rem_eq_xm)
                                };
                                let adj_xm_eq_xm =
                                    b.apps(b.c0(int_euc_mod_adjust_of_nonneg), &[xm, mv, z_le_xm]);
                                let adj_eq_xm =
                                    b.trans(i, adj_rem, adj_xm, xm, adj_congr, adj_xm_eq_xm);
                                let w_term = b.app2(c.int_add, lo, adj_rem);
                                let lo_plus_xm = b.app2(c.int_add, lo, xm);
                                let xm_plus_lo = b.app2(c.int_add, xm, lo);
                                let w_eq_loxm = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lo = b.var("lo");
                                        let mv = b.var("mv");
                                        let xm = b.app2(c.int_sub, b.var("x"), lo);
                                        let adj_rem = b.app2(
                                            d.int_euc_mod_adjust,
                                            b.app2(d.int_rem, xm, mv),
                                            mv,
                                        );
                                        b.lam("_p", b.id(i, adj_rem, w), |b| {
                                            let lo = b.var("lo");
                                            let mv = b.var("mv");
                                            let xm = b.app2(c.int_sub, b.var("x"), lo);
                                            let adj_rem = b.app2(
                                                d.int_euc_mod_adjust,
                                                b.app2(d.int_rem, xm, mv),
                                                mv,
                                            );
                                            let s = b.app2(c.int_add, lo, adj_rem);
                                            let e = b.app2(c.int_add, lo, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, w_term), xm, adj_eq_xm)
                                };
                                let loxm_eq_xmlo = b.app2(o.int_add_comm, lo, xm);
                                let xmlo_eq_x = b.app2(o.int_add_cancel_sub, x, lo);
                                let w_eq_xmlo = b.trans(
                                    i,
                                    w_term,
                                    lo_plus_xm,
                                    xm_plus_lo,
                                    w_eq_loxm,
                                    loxm_eq_xmlo,
                                );
                                b.trans(i, w_term, xm_plus_lo, x, w_eq_xmlo, xmlo_eq_x)
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerWrapLaws {
        int_rem_small,
        int_euc_mod_adjust_of_nonneg,
        int_wrap_range_id,
    })
}

pub(in crate::arithmetic) fn emit_floor_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerFloorDivLaws> {
    // Helper 1: int_floor_div_mul_le : Π(x mv : Int). int_lt int_zero mv -> int_le (int_mul (int_floor_div x mv) mv) x
    let int_floor_div_mul_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let fd = b.app2(d.int_floor_div, x, mv);
                    b.arrow(
                        b.app2(c.int_lt, z, mv),
                        b.app2(c.int_le, b.app2(c.int_mul, fd, mv), x),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let r = b.app2(d.int_rem, x, mv);
                        let motive = b.lam("rv", i, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let rv = b.var("rv");
                            let q = b.app2(d.int_quot, x, mv);
                            let r = b.app2(d.int_rem, x, mv);
                            let one = b.c0(c.int_one);
                            let qm1 = b.app2(c.int_sub, q, one);
                            let ct_m = b.lam("_", two, |_| i);
                            let fd_rv = b.case_two(ct_m, qm1, q, b.app1(cmp.int_is_nonneg, rv));
                            b.arrow(
                                b.id(i, r, rv),
                                b.app2(c.int_le, b.app2(c.int_mul, fd_rv, mv), x),
                            )
                        });
                        let nonneg_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_nonneg, k);
                            b.lam("hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let hr = b.var("hr");
                                let z = b.c0(c.int_zero);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let nk = b.app1(c.int_nonneg, k);
                                let qd = b.app2(c.int_mul, q, mv);
                                // 0 <= NonNeg k => 0 <= r => q*d + 0 <= q*d + r => q*d <= x
                                let z_le_nk = b.pair(k, b.app1(o.int_add_zero_left, nk));
                                let nk_eq_r = b.sym(i, r, nk, hr);
                                let z_le_r = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[z, nk, r, nk_eq_r, z_le_nk],
                                );
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd0_le_qdr = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, z, r, qd_le_qd, z_le_r],
                                );
                                let qd0 = b.app2(c.int_add, qd, z);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd_le_qdr = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd0, qd, qdr, b.app1(o.int_add_zero_right, qd), qd0_le_qdr],
                                );
                                b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[qd, qdr, x, b.app2(dl.int_quot_rem_eq, x, mv), qd_le_qdr],
                                )
                            })
                        });
                        let negsucc_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_negsucc, k);
                            b.lam("_hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let hd = b.var("hd");
                                let one = b.c0(c.int_one);
                                let neg_one = b.app1(c.int_neg, one);
                                let neg_d = b.app1(c.int_neg, mv);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qm1 = b.app2(c.int_sub, q, one);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qm1_d = b.app2(c.int_mul, qm1, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                // -d < r => -d <= r => q*d + (-d) <= q*d + r = x
                                let nd_lt_r = b.apps(b.c0(dl.int_rem_gt_neg_pos), &[x, mv, hd]);
                                let nd_le_r = b.apps(b.c0(o.int_lt_to_le), &[neg_d, r, nd_lt_r]);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_nd = b.app2(c.int_add, qd, neg_d);
                                let qd_nd_le_qdr = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, neg_d, r, qd_le_qd, nd_le_r],
                                );
                                let qd_nd_le_x = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        qd_nd,
                                        qdr,
                                        x,
                                        b.app2(dl.int_quot_rem_eq, x, mv),
                                        qd_nd_le_qdr,
                                    ],
                                );
                                // (q - 1) * d = q * d + (-1) * d = q * d + (-(1 * d)) = q * d + (-d)
                                let n1_d = b.app2(c.int_mul, neg_one, mv);
                                let one_d = b.app2(c.int_mul, one, mv);
                                let neg_one_d = b.app1(c.int_neg, one_d);
                                let s1 = b.app2(c.int_add, qd, n1_d);
                                let s2 = b.app2(c.int_add, qd, neg_one_d);
                                let e01 =
                                    b.apps(b.c0(m.int_mul_distrib_add_right), &[q, neg_one, mv]);
                                let n1d_eq_n1_d = b.app2(m.int_mul_neg_left, one, mv);
                                let e12 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    n1_d,
                                    neg_one_d,
                                    n1d_eq_n1_d,
                                );
                                let neg_1d_eq_nd = b.cong(
                                    i,
                                    i,
                                    b.c0(c.int_neg),
                                    one_d,
                                    mv,
                                    b.app1(m.int_mul_one_left, mv),
                                );
                                let e23 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    neg_one_d,
                                    neg_d,
                                    neg_1d_eq_nd,
                                );
                                let qm1d_eq =
                                    b.trans_chain(i, qm1_d, &[(s1, e01), (s2, e12), (qd_nd, e23)]);
                                let eq_sym = b.sym(i, qm1_d, qd_nd, qm1d_eq);
                                b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_nd, qm1_d, x, eq_sym, qd_nd_le_x],
                                )
                            })
                        });
                        let rec = b.apps(irec, &[motive, nonneg_branch, negsucc_branch, r]);
                        b.apps(rec, &[b.refl(i, r)])
                    })
                })
            })
        },
    )?;

    // Helper 2: int_floor_div_lt_succ_mul : Π(x mv : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add (int_floor_div x mv) int_one) mv)
    let int_floor_div_lt_succ_mul = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let one = b.c0(c.int_one);
                    let fd = b.app2(d.int_floor_div, x, mv);
                    b.arrow(
                        b.app2(c.int_lt, z, mv),
                        b.app2(
                            c.int_lt,
                            x,
                            b.app2(c.int_mul, b.app2(c.int_add, fd, one), mv),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let r = b.app2(d.int_rem, x, mv);
                        let motive = b.lam("rv", i, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let rv = b.var("rv");
                            let q = b.app2(d.int_quot, x, mv);
                            let r = b.app2(d.int_rem, x, mv);
                            let one = b.c0(c.int_one);
                            let qm1 = b.app2(c.int_sub, q, one);
                            let ct_m = b.lam("_", two, |_| i);
                            let fd_rv = b.case_two(ct_m, qm1, q, b.app1(cmp.int_is_nonneg, rv));
                            b.arrow(
                                b.id(i, r, rv),
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, fd_rv, one), mv),
                                ),
                            )
                        });
                        let nonneg_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_nonneg, k);
                            b.lam("_hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let hd = b.var("hd");
                                let one = b.c0(c.int_one);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd_d = b.app2(c.int_add, qd, mv);
                                let q1 = b.app2(c.int_add, q, one);
                                let q1_d = b.app2(c.int_mul, q1, mv);
                                // r < d => r + 1 <= d => (q*d + r) + 1 <= q*d + d => q*d + r < q*d + d
                                let r_lt_d = b.apps(b.c0(dl.int_rem_lt_pos), &[x, mv, hd]);
                                let r1_le_d =
                                    b.apps(b.c0(o.int_lt_to_add_one_le), &[r, mv, r_lt_d]);
                                let r1 = b.app2(c.int_add, r, one);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_r1_le = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, r1, mv, qd_le_qd, r1_le_d],
                                );
                                let qdr_1 = b.app2(c.int_add, qdr, one);
                                let qd_r1 = b.app2(c.int_add, qd, r1);
                                let assoc = b.apps(b.c0(o.int_add_assoc), &[qd, r, one]);
                                let assoc_sym = b.sym(i, qdr_1, qd_r1, assoc);
                                let qdr1_le_qdd = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_r1, qdr_1, qd_d, assoc_sym, qd_r1_le],
                                );
                                let qdr_lt_qdd =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[qdr, qd_d, qdr1_le_qdd]);
                                let x_lt_qdd = b.apps(
                                    b.c0(o.int_lt_subst_left),
                                    &[qdr, x, qd_d, b.app2(dl.int_quot_rem_eq, x, mv), qdr_lt_qdd],
                                );
                                // (q + 1) * d = q * d + 1 * d = q * d + d
                                let one_d = b.app2(c.int_mul, one, mv);
                                let s1 = b.app2(c.int_add, qd, one_d);
                                let e01 = b.apps(b.c0(m.int_mul_distrib_add_right), &[q, one, mv]);
                                let e12 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    one_d,
                                    mv,
                                    b.app1(m.int_mul_one_left, mv),
                                );
                                let q1d_eq = b.trans(i, q1_d, s1, qd_d, e01, e12);
                                let qdd_eq_q1d = b.sym(i, q1_d, qd_d, q1d_eq);
                                b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[x, qd_d, q1_d, qdd_eq_q1d, x_lt_qdd],
                                )
                            })
                        });
                        let negsucc_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_negsucc, k);
                            b.lam("hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let hr = b.var("hr");
                                let z = b.c0(c.int_zero);
                                let one = b.c0(c.int_one);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qm1 = b.app2(c.int_sub, q, one);
                                let qm1_p1 = b.app2(c.int_add, qm1, one);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd0 = b.app2(c.int_add, qd, z);
                                let nk = b.app1(c.int_negsucc, k);
                                // Prove `0 < NonNeg (Succ k)`, then negate to `NegSucc k < 0`.
                                let sk = b.app1(c.nat_succ, k);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let nk_pos = b.app1(c.int_nonneg, k);
                                let z1 = b.app2(c.int_add, z, one);
                                let z1_nk = b.app2(c.int_add, z1, nk_pos);
                                let one_nk = b.app2(c.int_add, one, nk_pos);
                                let e_z1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.var("_t"), b.shift(nk_pos, 0, 1))
                                    }),
                                    z1,
                                    one,
                                    b.app1(o.int_add_zero_left, one),
                                );
                                let one_nat = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let e_1nk = b.app2(o.int_add_nonneg_add, one_nat, k);
                                let z_lt_nsk =
                                    b.pair(k, b.trans(i, z1_nk, one_nk, nsk, e_z1, e_1nk));
                                let neg_nsk_lt_neg_z =
                                    b.apps(b.c0(o.int_negate_order), &[z, nsk, z_lt_nsk]);
                                let neg_z = b.app1(c.int_neg, z);
                                let nk_lt_z = b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[nk, neg_z, z, b.c0(o.int_negate_zero), neg_nsk_lt_neg_z],
                                );
                                let nk_eq_r = b.sym(i, r, nk, hr);
                                let r_lt_z = b
                                    .apps(b.c0(o.int_lt_subst_left), &[nk, r, z, nk_eq_r, nk_lt_z]);
                                // r < 0 => r + 1 <= 0 => (q*d + r) + 1 <= q*d + 0 => q*d + r < q*d
                                let r1_le_z = b.apps(b.c0(o.int_lt_to_add_one_le), &[r, z, r_lt_z]);
                                let r1 = b.app2(c.int_add, r, one);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_r1_le = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, r1, z, qd_le_qd, r1_le_z],
                                );
                                let qdr_1 = b.app2(c.int_add, qdr, one);
                                let qd_r1 = b.app2(c.int_add, qd, r1);
                                let assoc = b.apps(b.c0(o.int_add_assoc), &[qd, r, one]);
                                let assoc_sym = b.sym(i, qdr_1, qd_r1, assoc);
                                let qdr1_le_qd0 = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_r1, qdr_1, qd0, assoc_sym, qd_r1_le],
                                );
                                let qdr1_le_qd = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        qdr_1,
                                        qd0,
                                        qd,
                                        b.app1(o.int_add_zero_right, qd),
                                        qdr1_le_qd0,
                                    ],
                                );
                                let qdr_lt_qd =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[qdr, qd, qdr1_le_qd]);
                                let x_lt_qd = b.apps(
                                    b.c0(o.int_lt_subst_left),
                                    &[qdr, x, qd, b.app2(dl.int_quot_rem_eq, x, mv), qdr_lt_qd],
                                );
                                // ((q - 1) + 1) * d = q * d
                                let qm1p1_eq_q = b.app2(o.int_add_cancel_sub, q, one);
                                let q_eq_qm1p1 = b.sym(i, qm1_p1, q, qm1p1_eq_q);
                                let qd_eq_target = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_mul, b.var("_t"), b.shift(mv, 0, 1))
                                    }),
                                    q,
                                    qm1_p1,
                                    q_eq_qm1p1,
                                );
                                let target_rhs = b.app2(c.int_mul, qm1_p1, mv);
                                b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[x, qd, target_rhs, qd_eq_target, x_lt_qd],
                                )
                            })
                        });
                        let rec = b.apps(irec, &[motive, nonneg_branch, negsucc_branch, r]);
                        b.apps(rec, &[b.refl(i, r)])
                    })
                })
            })
        },
    )?;

    // 1. int_floor_div_lower : Π(x mv k : Int). int_lt int_zero mv -> int_le (int_mul k mv) x -> int_le k (int_floor_div x mv)
    let int_floor_div_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("k", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let k = b.var("k");
                        let z = b.c0(c.int_zero);
                        let fd = b.app2(d.int_floor_div, x, mv);
                        b.arrow(
                            b.app2(c.int_lt, z, mv),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, k, mv), x),
                                b.app2(c.int_le, k, fd),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("k", i, |b| {
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            b.lam("h_le", b.app2(c.int_le, b.app2(c.int_mul, k, mv), x), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let fd = b.app2(d.int_floor_div, x, mv);
                                let target = b.app2(c.int_le, k, fd);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    k,
                                    fd,
                                    target,
                                    |_b, le| le,
                                    |b, fd_lt_k| {
                                        let x = b.var("x");
                                        let mv = b.var("mv");
                                        let k = b.var("k");
                                        let hd = b.var("hd");
                                        let h_le = b.var("h_le");
                                        let z = b.c0(c.int_zero);
                                        let one = b.c0(c.int_one);
                                        let fd = b.app2(d.int_floor_div, x, mv);
                                        let fd1 = b.app2(c.int_add, fd, one);
                                        let fd1_le_k =
                                            b.apps(b.c0(o.int_lt_to_add_one_le), &[fd, k, fd_lt_k]);
                                        let z_le_d = b.apps(b.c0(o.int_lt_to_le), &[z, mv, hd]);
                                        let fd1_d_le_kd = b.apps(
                                            b.c0(m.int_mul_le_mono_right),
                                            &[fd1, k, mv, z_le_d, fd1_le_k],
                                        );
                                        let fd1_d = b.app2(c.int_mul, fd1, mv);
                                        let kd = b.app2(c.int_mul, k, mv);
                                        let fd1_d_le_x = b.apps(
                                            b.c0(o.int_le_trans),
                                            &[fd1_d, kd, x, fd1_d_le_kd, h_le],
                                        );
                                        let x_lt_fd1_d =
                                            b.apps(b.c0(int_floor_div_lt_succ_mul), &[x, mv, hd]);
                                        let absurd_lt = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[x, fd1_d, x, x_lt_fd1_d, fd1_d_le_x],
                                        );
                                        let absurd = b.apps(b.c0(o.int_lt_irrefl), &[x, absurd_lt]);
                                        b.empty_elim(b.app2(c.int_le, k, fd), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 2. int_floor_div_upper : Π(x mv k : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add k int_one) mv) -> int_le (int_floor_div x mv) k
    let int_floor_div_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("k", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let k = b.var("k");
                        let z = b.c0(c.int_zero);
                        let one = b.c0(c.int_one);
                        let fd = b.app2(d.int_floor_div, x, mv);
                        b.arrow(
                            b.app2(c.int_lt, z, mv),
                            b.arrow(
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, k, one), mv),
                                ),
                                b.app2(c.int_le, fd, k),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("k", i, |b| {
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        let one = b.c0(c.int_one);
                        b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            b.lam(
                                "h_lt",
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, k, one), mv),
                                ),
                                |b| {
                                    let x = b.var("x");
                                    let mv = b.var("mv");
                                    let k = b.var("k");
                                    let fd = b.app2(d.int_floor_div, x, mv);
                                    let target = b.app2(c.int_le, fd, k);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        fd,
                                        k,
                                        target,
                                        |_b, le| le,
                                        |b, k_lt_fd| {
                                            let x = b.var("x");
                                            let mv = b.var("mv");
                                            let k = b.var("k");
                                            let hd = b.var("hd");
                                            let h_lt = b.var("h_lt");
                                            let z = b.c0(c.int_zero);
                                            let one = b.c0(c.int_one);
                                            let fd = b.app2(d.int_floor_div, x, mv);
                                            let k1 = b.app2(c.int_add, k, one);
                                            let k1_le_fd = b.apps(
                                                b.c0(o.int_lt_to_add_one_le),
                                                &[k, fd, k_lt_fd],
                                            );
                                            let z_le_d = b.apps(b.c0(o.int_lt_to_le), &[z, mv, hd]);
                                            let k1_d_le_fd_d = b.apps(
                                                b.c0(m.int_mul_le_mono_right),
                                                &[k1, fd, mv, z_le_d, k1_le_fd],
                                            );
                                            let k1_d = b.app2(c.int_mul, k1, mv);
                                            let fd_d = b.app2(c.int_mul, fd, mv);
                                            let fd_d_le_x =
                                                b.apps(b.c0(int_floor_div_mul_le), &[x, mv, hd]);
                                            let k1_d_le_x = b.apps(
                                                b.c0(o.int_le_trans),
                                                &[k1_d, fd_d, x, k1_d_le_fd_d, fd_d_le_x],
                                            );
                                            let absurd_lt = b.apps(
                                                b.c0(o.int_lt_le_trans),
                                                &[x, k1_d, x, h_lt, k1_d_le_x],
                                            );
                                            let absurd =
                                                b.apps(b.c0(o.int_lt_irrefl), &[x, absurd_lt]);
                                            b.empty_elim(b.app2(c.int_le, fd, k), absurd)
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerFloorDivLaws {
        int_floor_div_lower,
        int_floor_div_upper,
    })
}

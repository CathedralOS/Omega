// Emits modular wrap-range (`IntegerWrapLaws`) and floor-division bound laws
// (`IntegerFloorDivLaws`) built over `IntegerDivLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_wrap_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    div_ops: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerWrapLaws> {
    // 1. int_rem_small : Π(x mv : Int). int_le int_zero x -> int_lt x mv -> Id Int (int_rem x mv) x
    let int_rem_small = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    let value_term = builder.var("x");
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                    builder.arrow(
                        builder.app2(core.int_le, int_zero_term, value_term),
                        builder.arrow(
                            builder.app2(core.int_lt, value_term, mv),
                            builder.id(int_type, remainder_term, value_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    let value_term = builder.var("x");
                    let int_zero_term = builder.c0(core.int_zero);
                    let h0_ty = builder.app2(core.int_le, int_zero_term, value_term);
                    builder.lam("h0", h0_ty, |builder| {
                        let h1_ty = builder.app2(core.int_lt, builder.var("x"), builder.var("mv"));
                        builder.lam("h1", h1_ty, |builder| {
                            let value_term = builder.var("x");
                            let mv = builder.var("mv");
                            let h0 = builder.var("h0");
                            let h1 = builder.var("h1");
                            let int_zero_term = builder.c0(core.int_zero);
                            let one = builder.c0(core.int_one);
                            let z_lt_mv = builder.apps(
                                builder.c0(order_laws.int_le_lt_trans),
                                &[int_zero_term, value_term, mv, h0, h1],
                            );
                            let z1_le_mv = builder.apps(
                                builder.c0(order_laws.int_lt_to_add_one_le),
                                &[int_zero_term, mv, z_lt_mv],
                            );
                            let z1 = builder.app2(core.int_add, int_zero_term, one);
                            let z1_eq_1 = builder.app1(order_laws.int_add_zero_left, one);
                            let one_le_mv = builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[z1, one, mv, z1_eq_1, z1_le_mv],
                            );
                            let zm = builder.app2(core.int_mul, int_zero_term, mv);
                            let zm_eq_z = builder.app1(mul_laws.int_mul_zero_left, mv);
                            let z_eq_zm = builder.sym(int_type, zm, int_zero_term, zm_eq_z);
                            let zm_le_x = builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[int_zero_term, zm, value_term, z_eq_zm, h0],
                            );
                            let quotient = builder.app2(div_ops.int_quot, value_term, mv);
                            let z_le_q = builder.apps(
                                builder.c0(dl.int_quot_bound_pos_lower),
                                &[mv, value_term, int_zero_term, one_le_mv, zm_le_x],
                            );
                            let z1m = builder.app2(core.int_mul, z1, mv);
                            let one_m = builder.app2(core.int_mul, one, mv);
                            let z1m_eq_1m = {
                                let motive = builder.lam("w", int_type, |builder| {
                                    let witness = builder.var("w");
                                    let z1 = builder.app2(
                                        core.int_add,
                                        builder.c0(core.int_zero),
                                        builder.c0(core.int_one),
                                    );
                                    builder.lam(
                                        "_p",
                                        builder.id(int_type, z1, witness),
                                        |builder| {
                                            let z1 = builder.app2(
                                                core.int_add,
                                                builder.c0(core.int_zero),
                                                builder.c0(core.int_one),
                                            );
                                            let z1m =
                                                builder.app2(core.int_mul, z1, builder.var("mv"));
                                            let wm = builder.app2(
                                                core.int_mul,
                                                builder.var("w"),
                                                builder.var("mv"),
                                            );
                                            builder.id(int_type, z1m, wm)
                                        },
                                    )
                                });
                                builder.id_elim(motive, builder.refl(int_type, z1m), one, z1_eq_1)
                            };
                            let one_m_eq_mv = builder.app1(mul_laws.int_mul_one_left, mv);
                            let z1m_eq_mv =
                                builder.trans(int_type, z1m, one_m, mv, z1m_eq_1m, one_m_eq_mv);
                            let mv_eq_z1m = builder.sym(int_type, z1m, mv, z1m_eq_mv);
                            let x_lt_z1m = builder.apps(
                                builder.c0(order_laws.int_lt_subst_right),
                                &[value_term, mv, z1m, mv_eq_z1m, h1],
                            );
                            let z_le_z = builder.app1(order_laws.int_le_refl, int_zero_term);
                            let q_le_z = builder.apps(
                                builder.c0(dl.int_quot_bound_pos_upper_strict),
                                &[mv, value_term, int_zero_term, z_le_z, one_le_mv, x_lt_z1m],
                            );
                            let q_eq_z = builder.apps(
                                builder.c0(order_laws.int_le_antisym),
                                &[quotient, int_zero_term, q_le_z, z_le_q],
                            );
                            let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                            let qm = builder.app2(core.int_mul, quotient, mv);
                            let qm_plus_r = builder.app2(core.int_add, qm, remainder_term);
                            let qr_eq_x = builder.app2(dl.int_quot_rem_eq, value_term, mv);
                            let zm_plus_r = builder.app2(core.int_add, zm, remainder_term);
                            let z_plus_r =
                                builder.app2(core.int_add, int_zero_term, remainder_term);
                            let qmr_eq_zmr = {
                                let motive = builder.lam("w", int_type, |builder| {
                                    let witness = builder.var("w");
                                    let quotient = builder.app2(
                                        div_ops.int_quot,
                                        builder.var("x"),
                                        builder.var("mv"),
                                    );
                                    builder.lam(
                                        "_p",
                                        builder.id(int_type, quotient, witness),
                                        |builder| {
                                            let quotient = builder.app2(
                                                div_ops.int_quot,
                                                builder.var("x"),
                                                builder.var("mv"),
                                            );
                                            let remainder_term = builder.app2(
                                                div_ops.int_rem,
                                                builder.var("x"),
                                                builder.var("mv"),
                                            );
                                            let qmr = builder.app2(
                                                core.int_add,
                                                builder.app2(
                                                    core.int_mul,
                                                    quotient,
                                                    builder.var("mv"),
                                                ),
                                                remainder_term,
                                            );
                                            let wmr = builder.app2(
                                                core.int_add,
                                                builder.app2(
                                                    core.int_mul,
                                                    builder.var("w"),
                                                    builder.var("mv"),
                                                ),
                                                remainder_term,
                                            );
                                            builder.id(int_type, qmr, wmr)
                                        },
                                    )
                                });
                                builder.id_elim(
                                    motive,
                                    builder.refl(int_type, qm_plus_r),
                                    int_zero_term,
                                    q_eq_z,
                                )
                            };
                            let zmr_eq_zr = {
                                let motive = builder.lam("w", int_type, |builder| {
                                    let witness = builder.var("w");
                                    let zm = builder.app2(
                                        core.int_mul,
                                        builder.c0(core.int_zero),
                                        builder.var("mv"),
                                    );
                                    builder.lam(
                                        "_p",
                                        builder.id(int_type, zm, witness),
                                        |builder| {
                                            let zm = builder.app2(
                                                core.int_mul,
                                                builder.c0(core.int_zero),
                                                builder.var("mv"),
                                            );
                                            let remainder_term = builder.app2(
                                                div_ops.int_rem,
                                                builder.var("x"),
                                                builder.var("mv"),
                                            );
                                            let zmr =
                                                builder.app2(core.int_add, zm, remainder_term);
                                            let wr = builder.app2(
                                                core.int_add,
                                                builder.var("w"),
                                                remainder_term,
                                            );
                                            builder.id(int_type, zmr, wr)
                                        },
                                    )
                                });
                                builder.id_elim(
                                    motive,
                                    builder.refl(int_type, zm_plus_r),
                                    int_zero_term,
                                    zm_eq_z,
                                )
                            };
                            let zr_eq_r =
                                builder.app1(order_laws.int_add_zero_left, remainder_term);
                            let qmr_eq_zr = builder.trans(
                                int_type, qm_plus_r, zm_plus_r, z_plus_r, qmr_eq_zmr, zmr_eq_zr,
                            );
                            let qmr_eq_r = builder.trans(
                                int_type,
                                qm_plus_r,
                                z_plus_r,
                                remainder_term,
                                qmr_eq_zr,
                                zr_eq_r,
                            );
                            let r_eq_qmr =
                                builder.sym(int_type, qm_plus_r, remainder_term, qmr_eq_r);
                            builder.trans(
                                int_type,
                                remainder_term,
                                qm_plus_r,
                                value_term,
                                r_eq_qmr,
                                qr_eq_x,
                            )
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("r", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    let remainder_term = builder.var("r");
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    let adj = builder.app2(div_ops.int_euc_mod_adjust, remainder_term, mv);
                    builder.arrow(
                        builder.app2(core.int_le, int_zero_term, remainder_term),
                        builder.id(int_type, adj, remainder_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec0 = builder.c_level(core.int_rec, 0);
            let irec1 = builder.c_level(core.int_rec, 1);
            builder.lam("r", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    let remainder_term = builder.var("r");
                    let motive = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let mv = builder.var("mv");
                        let int_zero_term = builder.c0(core.int_zero);
                        let adj = builder.app2(div_ops.int_euc_mod_adjust, value_term, mv);
                        builder.arrow(
                            builder.app2(core.int_le, int_zero_term, value_term),
                            builder.id(int_type, adj, value_term),
                        )
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_nonneg, builder.var("k"));
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.lam(
                            "_h",
                            builder.app2(core.int_le, int_zero_term, nk),
                            |builder| {
                                let nk = builder.app1(core.int_nonneg, builder.var("k"));
                                builder.refl(int_type, nk)
                            },
                        )
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.lam(
                            "h",
                            builder.app2(core.int_le, int_zero_term, nk),
                            |builder| {
                                let nk = builder.app1(core.int_negsucc, builder.var("k"));
                                let int_zero_term = builder.c0(core.int_zero);
                                let hypothesis = builder.var("h");
                                let nd = builder.app1(core.int_nonneg, builder.fst(hypothesis));
                                let z_plus_nd = builder.app2(core.int_add, int_zero_term, nd);
                                let z_eq = builder.app1(order_laws.int_add_zero_left, nd);
                                let nd_eq_z = builder.sym(int_type, z_plus_nd, nd, z_eq);
                                let nd_eq_nk = builder.trans(
                                    int_type,
                                    nd,
                                    z_plus_nd,
                                    nk,
                                    nd_eq_z,
                                    builder.snd(hypothesis),
                                );
                                let empty = builder.empty();
                                let box_empty = builder.boxed(empty);
                                let disc_motive =
                                    builder.lam("_", int_type, |builder| builder.type_n(0));
                                let disc_nonneg =
                                    builder.lam("_m", nat_type, |builder| builder.two());
                                let disc_negsucc = builder.lam("_m", nat_type, |_| box_empty);
                                let id_motive = builder.lam("w", int_type, |builder| {
                                    let witness = builder.var("w");
                                    let nd = builder
                                        .app1(core.int_nonneg, builder.fst(builder.var("h")));
                                    builder.lam(
                                        "_p",
                                        builder.id(int_type, nd, witness),
                                        |builder| {
                                            builder.apps(
                                                irec1,
                                                &[
                                                    disc_motive,
                                                    disc_nonneg,
                                                    disc_negsucc,
                                                    builder.var("w"),
                                                ],
                                            )
                                        },
                                    )
                                });
                                let boxed_absurd =
                                    builder.id_elim(id_motive, builder.two_zero(), nk, nd_eq_nk);
                                let box_motive = builder.lam("_bx", box_empty, |builder| {
                                    let nk = builder.app1(core.int_negsucc, builder.var("k"));
                                    builder.id(
                                        int_type,
                                        builder.app2(
                                            div_ops.int_euc_mod_adjust,
                                            nk,
                                            builder.var("mv"),
                                        ),
                                        nk,
                                    )
                                });
                                let box_body = builder.lam("e", empty, |builder| {
                                    let nk = builder.app1(core.int_negsucc, builder.var("k"));
                                    let target = builder.id(
                                        int_type,
                                        builder.app2(
                                            div_ops.int_euc_mod_adjust,
                                            nk,
                                            builder.var("mv"),
                                        ),
                                        nk,
                                    );
                                    builder.empty_elim(target, builder.var("e"))
                                });
                                builder.box_elim(box_motive, box_body, boxed_absurd)
                            },
                        )
                    });
                    builder.apps(irec0, &[motive, nonneg, negsucc, remainder_term])
                })
            })
        },
    )?;

    // 3. int_wrap_range_id : Π(lo mv x : Int). int_le lo x -> int_lt x (int_add lo mv) -> Id Int (int_wrap_range lo mv x) x
    let int_wrap_range_id = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("lo", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    builder.pi("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let mv = builder.var("mv");
                        let value_term = builder.var("x");
                        let lom = builder.app2(core.int_add, low_bound, mv);
                        let wrapped_term = builder.apps(
                            builder.c0(div_ops.int_wrap_range),
                            &[low_bound, mv, value_term],
                        );
                        builder.arrow(
                            builder.app2(core.int_le, low_bound, value_term),
                            builder.arrow(
                                builder.app2(core.int_lt, value_term, lom),
                                builder.id(int_type, wrapped_term, value_term),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let value_term = builder.var("x");
                        builder.lam(
                            "h_lo",
                            builder.app2(core.int_le, low_bound, value_term),
                            |builder| {
                                let lom = builder.app2(
                                    core.int_add,
                                    builder.var("lo"),
                                    builder.var("mv"),
                                );
                                builder.lam(
                                    "h_hi",
                                    builder.app2(core.int_lt, builder.var("x"), lom),
                                    |builder| {
                                        let low_bound = builder.var("lo");
                                        let mv = builder.var("mv");
                                        let value_term = builder.var("x");
                                        let h_lo = builder.var("h_lo");
                                        let h_hi = builder.var("h_hi");
                                        let int_zero_term = builder.c0(core.int_zero);
                                        let one = builder.c0(core.int_one);
                                        let neg_lo = builder.app1(core.int_neg, low_bound);
                                        let lo_refl =
                                            builder.app1(order_laws.int_le_refl, low_bound);
                                        let xm = builder.app2(core.int_sub, value_term, low_bound);
                                        let ll = builder.app2(core.int_sub, low_bound, low_bound);
                                        let ll_le_xm = builder.apps(
                                            builder.c0(order_laws.int_sub_monotone_antitone),
                                            &[
                                                low_bound, value_term, low_bound, low_bound, h_lo,
                                                lo_refl,
                                            ],
                                        );
                                        let ll_eq_z =
                                            builder.app1(order_laws.int_sub_self_zero, low_bound);
                                        let z_le_xm = builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[ll, int_zero_term, xm, ll_eq_z, ll_le_xm],
                                        );

                                        // x < lo + mv  ==>  (x + 1) - lo <= (lo + mv) - lo  ==>  (x - lo) + 1 <= mv  ==>  xm < mv
                                        let lom = builder.app2(core.int_add, low_bound, mv);
                                        let x1 = builder.app2(core.int_add, value_term, one);
                                        let x1_le_lom = builder.apps(
                                            builder.c0(order_laws.int_lt_to_add_one_le),
                                            &[value_term, lom, h_hi],
                                        );
                                        let lhs0 = builder.app2(core.int_sub, x1, low_bound);
                                        let rhs0 = builder.app2(core.int_sub, lom, low_bound);
                                        let step_sub = builder.apps(
                                            builder.c0(order_laws.int_sub_monotone_antitone),
                                            &[x1, lom, low_bound, low_bound, x1_le_lom, lo_refl],
                                        );

                                        let lhs1 = builder.app2(
                                            core.int_add,
                                            value_term,
                                            builder.app2(core.int_add, one, neg_lo),
                                        );
                                        let lhs2 = builder.app2(
                                            core.int_add,
                                            value_term,
                                            builder.app2(core.int_add, neg_lo, one),
                                        );
                                        let lhs3 = builder.app2(core.int_add, xm, one);
                                        let l01 = builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[value_term, one, neg_lo],
                                        );
                                        let c_1_nlo =
                                            builder.app2(order_laws.int_add_comm, one, neg_lo);
                                        let l12 = {
                                            let to = builder.app2(core.int_add, neg_lo, one);
                                            let motive = builder.lam("w", int_type, |builder| {
                                                let witness = builder.var("w");
                                                let from = builder.app2(
                                                    core.int_add,
                                                    builder.c0(core.int_one),
                                                    builder.app1(core.int_neg, builder.var("lo")),
                                                );
                                                builder.lam(
                                                    "_p",
                                                    builder.id(int_type, from, witness),
                                                    |builder| {
                                                        let value_term = builder.var("x");
                                                        let from = builder.app2(
                                                            core.int_add,
                                                            builder.c0(core.int_one),
                                                            builder.app1(
                                                                core.int_neg,
                                                                builder.var("lo"),
                                                            ),
                                                        );
                                                        let start_term = builder.app2(
                                                            core.int_add,
                                                            value_term,
                                                            from,
                                                        );
                                                        let end_term = builder.app2(
                                                            core.int_add,
                                                            value_term,
                                                            builder.var("w"),
                                                        );
                                                        builder.id(int_type, start_term, end_term)
                                                    },
                                                )
                                            });
                                            builder.id_elim(
                                                motive,
                                                builder.refl(int_type, lhs1),
                                                to,
                                                c_1_nlo,
                                            )
                                        };
                                        let l32 = builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[value_term, neg_lo, one],
                                        );
                                        let l23 = builder.sym(int_type, lhs3, lhs2, l32);
                                        let l02 =
                                            builder.trans(int_type, lhs0, lhs1, lhs2, l01, l12);
                                        let eq_lhs =
                                            builder.trans(int_type, lhs0, lhs2, lhs3, l02, l23);

                                        let mlo = builder.app2(core.int_add, mv, low_bound);
                                        let rhs1 = builder.app2(core.int_sub, mlo, low_bound);
                                        let rhs2 = builder.app2(
                                            core.int_add,
                                            mv,
                                            builder.app2(core.int_add, low_bound, neg_lo),
                                        );
                                        let rhs3 = builder.app2(core.int_add, mv, int_zero_term);
                                        let c_lom =
                                            builder.app2(order_laws.int_add_comm, low_bound, mv);
                                        let r01 = {
                                            let motive = builder.lam("w", int_type, |builder| {
                                                let witness = builder.var("w");
                                                let lom = builder.app2(
                                                    core.int_add,
                                                    builder.var("lo"),
                                                    builder.var("mv"),
                                                );
                                                builder.lam(
                                                    "_p",
                                                    builder.id(int_type, lom, witness),
                                                    |builder| {
                                                        let low_bound = builder.var("lo");
                                                        let lom = builder.app2(
                                                            core.int_add,
                                                            low_bound,
                                                            builder.var("mv"),
                                                        );
                                                        let start_term = builder.app2(
                                                            core.int_sub,
                                                            lom,
                                                            low_bound,
                                                        );
                                                        let end_term = builder.app2(
                                                            core.int_sub,
                                                            builder.var("w"),
                                                            low_bound,
                                                        );
                                                        builder.id(int_type, start_term, end_term)
                                                    },
                                                )
                                            });
                                            builder.id_elim(
                                                motive,
                                                builder.refl(int_type, rhs0),
                                                mlo,
                                                c_lom,
                                            )
                                        };
                                        let r12 = builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[mv, low_bound, neg_lo],
                                        );
                                        let lo_nlo_eq0 =
                                            builder.app1(order_laws.int_add_neg_right, low_bound);
                                        let r23 = {
                                            let motive = builder.lam("w", int_type, |builder| {
                                                let witness = builder.var("w");
                                                let low_bound = builder.var("lo");
                                                let from = builder.app2(
                                                    core.int_add,
                                                    low_bound,
                                                    builder.app1(core.int_neg, low_bound),
                                                );
                                                builder.lam(
                                                    "_p",
                                                    builder.id(int_type, from, witness),
                                                    |builder| {
                                                        let mv = builder.var("mv");
                                                        let low_bound = builder.var("lo");
                                                        let from = builder.app2(
                                                            core.int_add,
                                                            low_bound,
                                                            builder.app1(core.int_neg, low_bound),
                                                        );
                                                        let start_term =
                                                            builder.app2(core.int_add, mv, from);
                                                        let end_term = builder.app2(
                                                            core.int_add,
                                                            mv,
                                                            builder.var("w"),
                                                        );
                                                        builder.id(int_type, start_term, end_term)
                                                    },
                                                )
                                            });
                                            builder.id_elim(
                                                motive,
                                                builder.refl(int_type, rhs2),
                                                int_zero_term,
                                                lo_nlo_eq0,
                                            )
                                        };
                                        let r34 = builder.app1(order_laws.int_add_zero_right, mv);
                                        let r02 =
                                            builder.trans(int_type, rhs0, rhs1, rhs2, r01, r12);
                                        let r03 =
                                            builder.trans(int_type, rhs0, rhs2, rhs3, r02, r23);
                                        let eq_rhs =
                                            builder.trans(int_type, rhs0, rhs3, mv, r03, r34);

                                        let step_l = builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[lhs0, lhs3, rhs0, eq_lhs, step_sub],
                                        );
                                        let xm1_le_mv = builder.apps(
                                            builder.c0(order_laws.int_le_subst_right),
                                            &[lhs3, rhs0, mv, eq_rhs, step_l],
                                        );
                                        let xm_lt_mv = builder.apps(
                                            builder.c0(order_laws.int_add_one_le_to_lt),
                                            &[xm, mv, xm1_le_mv],
                                        );

                                        let remainder = builder.app2(div_ops.int_rem, xm, mv);
                                        let rem_eq_xm = builder.apps(
                                            builder.c0(int_rem_small),
                                            &[xm, mv, z_le_xm, xm_lt_mv],
                                        );
                                        let adj_rem =
                                            builder.app2(div_ops.int_euc_mod_adjust, remainder, mv);
                                        let adj_xm =
                                            builder.app2(div_ops.int_euc_mod_adjust, xm, mv);
                                        let adj_congr = {
                                            let motive = builder.lam("w", int_type, |builder| {
                                                let witness = builder.var("w");
                                                let xm = builder.app2(
                                                    core.int_sub,
                                                    builder.var("x"),
                                                    builder.var("lo"),
                                                );
                                                let remainder = builder.app2(
                                                    div_ops.int_rem,
                                                    xm,
                                                    builder.var("mv"),
                                                );
                                                builder.lam(
                                                    "_p",
                                                    builder.id(int_type, remainder, witness),
                                                    |builder| {
                                                        let mv = builder.var("mv");
                                                        let xm = builder.app2(
                                                            core.int_sub,
                                                            builder.var("x"),
                                                            builder.var("lo"),
                                                        );
                                                        let remainder =
                                                            builder.app2(div_ops.int_rem, xm, mv);
                                                        let start_term = builder.app2(
                                                            div_ops.int_euc_mod_adjust,
                                                            remainder,
                                                            mv,
                                                        );
                                                        let end_term = builder.app2(
                                                            div_ops.int_euc_mod_adjust,
                                                            builder.var("w"),
                                                            mv,
                                                        );
                                                        builder.id(int_type, start_term, end_term)
                                                    },
                                                )
                                            });
                                            builder.id_elim(
                                                motive,
                                                builder.refl(int_type, adj_rem),
                                                xm,
                                                rem_eq_xm,
                                            )
                                        };
                                        let adj_xm_eq_xm = builder.apps(
                                            builder.c0(int_euc_mod_adjust_of_nonneg),
                                            &[xm, mv, z_le_xm],
                                        );
                                        let adj_eq_xm = builder.trans(
                                            int_type,
                                            adj_rem,
                                            adj_xm,
                                            xm,
                                            adj_congr,
                                            adj_xm_eq_xm,
                                        );
                                        let w_term = builder.app2(core.int_add, low_bound, adj_rem);
                                        let lo_plus_xm = builder.app2(core.int_add, low_bound, xm);
                                        let xm_plus_lo = builder.app2(core.int_add, xm, low_bound);
                                        let w_eq_loxm = {
                                            let motive = builder.lam("w", int_type, |builder| {
                                                let witness = builder.var("w");
                                                let low_bound = builder.var("lo");
                                                let mv = builder.var("mv");
                                                let xm = builder.app2(
                                                    core.int_sub,
                                                    builder.var("x"),
                                                    low_bound,
                                                );
                                                let adj_rem = builder.app2(
                                                    div_ops.int_euc_mod_adjust,
                                                    builder.app2(div_ops.int_rem, xm, mv),
                                                    mv,
                                                );
                                                builder.lam(
                                                    "_p",
                                                    builder.id(int_type, adj_rem, witness),
                                                    |builder| {
                                                        let low_bound = builder.var("lo");
                                                        let mv = builder.var("mv");
                                                        let xm = builder.app2(
                                                            core.int_sub,
                                                            builder.var("x"),
                                                            low_bound,
                                                        );
                                                        let adj_rem = builder.app2(
                                                            div_ops.int_euc_mod_adjust,
                                                            builder.app2(div_ops.int_rem, xm, mv),
                                                            mv,
                                                        );
                                                        let start_term = builder.app2(
                                                            core.int_add,
                                                            low_bound,
                                                            adj_rem,
                                                        );
                                                        let end_term = builder.app2(
                                                            core.int_add,
                                                            low_bound,
                                                            builder.var("w"),
                                                        );
                                                        builder.id(int_type, start_term, end_term)
                                                    },
                                                )
                                            });
                                            builder.id_elim(
                                                motive,
                                                builder.refl(int_type, w_term),
                                                xm,
                                                adj_eq_xm,
                                            )
                                        };
                                        let loxm_eq_xmlo =
                                            builder.app2(order_laws.int_add_comm, low_bound, xm);
                                        let xmlo_eq_x = builder.app2(
                                            order_laws.int_add_cancel_sub,
                                            value_term,
                                            low_bound,
                                        );
                                        let w_eq_xmlo = builder.trans(
                                            int_type,
                                            w_term,
                                            lo_plus_xm,
                                            xm_plus_lo,
                                            w_eq_loxm,
                                            loxm_eq_xmlo,
                                        );
                                        builder.trans(
                                            int_type, w_term, xm_plus_lo, value_term, w_eq_xmlo,
                                            xmlo_eq_x,
                                        )
                                    },
                                )
                            },
                        )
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
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerFloorDivLaws> {
    // Helper 1: int_floor_div_mul_le : Π(x mv : Int). int_lt int_zero mv -> int_le (int_mul (int_floor_div x mv) mv) x
    let int_floor_div_mul_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    let value_term = builder.var("x");
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    let fd = builder.app2(div_ops.int_floor_div, value_term, mv);
                    builder.arrow(
                        builder.app2(core.int_lt, int_zero_term, mv),
                        builder.app2(core.int_le, builder.app2(core.int_mul, fd, mv), value_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.lam(
                        "hd",
                        builder.app2(core.int_lt, int_zero_term, mv),
                        |builder| {
                            let value_term = builder.var("x");
                            let mv = builder.var("mv");
                            let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                            let motive = builder.lam("rv", int_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let rv = builder.var("rv");
                                let quotient = builder.app2(div_ops.int_quot, value_term, mv);
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let one = builder.c0(core.int_one);
                                let qm1 = builder.app2(core.int_sub, quotient, one);
                                let ct_m = builder.lam("_", two, |_| int_type);
                                let fd_rv = builder.case_two(
                                    ct_m,
                                    qm1,
                                    quotient,
                                    builder.app1(cmp.int_is_nonneg, rv),
                                );
                                builder.arrow(
                                    builder.id(int_type, remainder_term, rv),
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(core.int_mul, fd_rv, mv),
                                        value_term,
                                    ),
                                )
                            });
                            let nonneg_branch = builder.lam("k", nat_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let nk = builder.app1(core.int_nonneg, step_nat);
                                builder.lam(
                                    "hr",
                                    builder.id(int_type, remainder_term, nk),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let step_nat = builder.var("k");
                                        let hr = builder.var("hr");
                                        let int_zero_term = builder.c0(core.int_zero);
                                        let quotient =
                                            builder.app2(div_ops.int_quot, value_term, mv);
                                        let remainder_term =
                                            builder.app2(div_ops.int_rem, value_term, mv);
                                        let nk = builder.app1(core.int_nonneg, step_nat);
                                        let qd = builder.app2(core.int_mul, quotient, mv);
                                        // 0 <= NonNeg k => 0 <= r => q*d + 0 <= q*d + r => q*d <= x
                                        let z_le_nk = builder.pair(
                                            step_nat,
                                            builder.app1(order_laws.int_add_zero_left, nk),
                                        );
                                        let nk_eq_r = builder.sym(int_type, remainder_term, nk, hr);
                                        let z_le_r = builder.apps(
                                            builder.c0(order_laws.int_le_subst_right),
                                            &[int_zero_term, nk, remainder_term, nk_eq_r, z_le_nk],
                                        );
                                        let qd_le_qd = builder.app1(order_laws.int_le_refl, qd);
                                        let qd0_le_qdr = builder.apps(
                                            builder.c0(order_laws.int_add_monotone_both),
                                            &[
                                                qd,
                                                qd,
                                                int_zero_term,
                                                remainder_term,
                                                qd_le_qd,
                                                z_le_r,
                                            ],
                                        );
                                        let qd0 = builder.app2(core.int_add, qd, int_zero_term);
                                        let qdr = builder.app2(core.int_add, qd, remainder_term);
                                        let qd_le_qdr = builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[
                                                qd0,
                                                qd,
                                                qdr,
                                                builder.app1(order_laws.int_add_zero_right, qd),
                                                qd0_le_qdr,
                                            ],
                                        );
                                        builder.apps(
                                            builder.c0(order_laws.int_le_subst_right),
                                            &[
                                                qd,
                                                qdr,
                                                value_term,
                                                builder.app2(dl.int_quot_rem_eq, value_term, mv),
                                                qd_le_qdr,
                                            ],
                                        )
                                    },
                                )
                            });
                            let negsucc_branch = builder.lam("k", nat_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let nk = builder.app1(core.int_negsucc, step_nat);
                                builder.lam(
                                    "_hr",
                                    builder.id(int_type, remainder_term, nk),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let hd = builder.var("hd");
                                        let one = builder.c0(core.int_one);
                                        let neg_one = builder.app1(core.int_neg, one);
                                        let neg_d = builder.app1(core.int_neg, mv);
                                        let quotient =
                                            builder.app2(div_ops.int_quot, value_term, mv);
                                        let remainder_term =
                                            builder.app2(div_ops.int_rem, value_term, mv);
                                        let qm1 = builder.app2(core.int_sub, quotient, one);
                                        let qd = builder.app2(core.int_mul, quotient, mv);
                                        let qm1_d = builder.app2(core.int_mul, qm1, mv);
                                        let qdr = builder.app2(core.int_add, qd, remainder_term);
                                        // -d < r => -d <= r => q*d + (-d) <= q*d + r = x
                                        let nd_lt_r = builder.apps(
                                            builder.c0(dl.int_rem_gt_neg_pos),
                                            &[value_term, mv, hd],
                                        );
                                        let nd_le_r = builder.apps(
                                            builder.c0(order_laws.int_lt_to_le),
                                            &[neg_d, remainder_term, nd_lt_r],
                                        );
                                        let qd_le_qd = builder.app1(order_laws.int_le_refl, qd);
                                        let qd_nd = builder.app2(core.int_add, qd, neg_d);
                                        let qd_nd_le_qdr = builder.apps(
                                            builder.c0(order_laws.int_add_monotone_both),
                                            &[qd, qd, neg_d, remainder_term, qd_le_qd, nd_le_r],
                                        );
                                        let qd_nd_le_x = builder.apps(
                                            builder.c0(order_laws.int_le_subst_right),
                                            &[
                                                qd_nd,
                                                qdr,
                                                value_term,
                                                builder.app2(dl.int_quot_rem_eq, value_term, mv),
                                                qd_nd_le_qdr,
                                            ],
                                        );
                                        // (q - 1) * d = q * d + (-1) * d = q * d + (-(1 * d)) = q * d + (-d)
                                        let n1_d = builder.app2(core.int_mul, neg_one, mv);
                                        let one_d = builder.app2(core.int_mul, one, mv);
                                        let neg_one_d = builder.app1(core.int_neg, one_d);
                                        let s1 = builder.app2(core.int_add, qd, n1_d);
                                        let s2 = builder.app2(core.int_add, qd, neg_one_d);
                                        let e01 = builder.apps(
                                            builder.c0(mul_laws.int_mul_distrib_add_right),
                                            &[quotient, neg_one, mv],
                                        );
                                        let n1d_eq_n1_d =
                                            builder.app2(mul_laws.int_mul_neg_left, one, mv);
                                        let e12 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_add,
                                                    builder.shift(qd, 0, 1),
                                                    builder.var("_t"),
                                                )
                                            }),
                                            n1_d,
                                            neg_one_d,
                                            n1d_eq_n1_d,
                                        );
                                        let neg_1d_eq_nd = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.c0(core.int_neg),
                                            one_d,
                                            mv,
                                            builder.app1(mul_laws.int_mul_one_left, mv),
                                        );
                                        let e23 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_add,
                                                    builder.shift(qd, 0, 1),
                                                    builder.var("_t"),
                                                )
                                            }),
                                            neg_one_d,
                                            neg_d,
                                            neg_1d_eq_nd,
                                        );
                                        let qm1d_eq = builder.trans_chain(
                                            int_type,
                                            qm1_d,
                                            &[(s1, e01), (s2, e12), (qd_nd, e23)],
                                        );
                                        let eq_sym = builder.sym(int_type, qm1_d, qd_nd, qm1d_eq);
                                        builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[qd_nd, qm1_d, value_term, eq_sym, qd_nd_le_x],
                                        )
                                    },
                                )
                            });
                            let rec = builder.apps(
                                irec,
                                &[motive, nonneg_branch, negsucc_branch, remainder_term],
                            );
                            builder.apps(rec, &[builder.refl(int_type, remainder_term)])
                        },
                    )
                })
            })
        },
    )?;

    // Helper 2: int_floor_div_lt_succ_mul : Π(x mv : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add (int_floor_div x mv) int_one) mv)
    let int_floor_div_lt_succ_mul = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    let value_term = builder.var("x");
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    let one = builder.c0(core.int_one);
                    let fd = builder.app2(div_ops.int_floor_div, value_term, mv);
                    builder.arrow(
                        builder.app2(core.int_lt, int_zero_term, mv),
                        builder.app2(
                            core.int_lt,
                            value_term,
                            builder.app2(core.int_mul, builder.app2(core.int_add, fd, one), mv),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    let mv = builder.var("mv");
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.lam(
                        "hd",
                        builder.app2(core.int_lt, int_zero_term, mv),
                        |builder| {
                            let value_term = builder.var("x");
                            let mv = builder.var("mv");
                            let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                            let motive = builder.lam("rv", int_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let rv = builder.var("rv");
                                let quotient = builder.app2(div_ops.int_quot, value_term, mv);
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let one = builder.c0(core.int_one);
                                let qm1 = builder.app2(core.int_sub, quotient, one);
                                let ct_m = builder.lam("_", two, |_| int_type);
                                let fd_rv = builder.case_two(
                                    ct_m,
                                    qm1,
                                    quotient,
                                    builder.app1(cmp.int_is_nonneg, rv),
                                );
                                builder.arrow(
                                    builder.id(int_type, remainder_term, rv),
                                    builder.app2(
                                        core.int_lt,
                                        value_term,
                                        builder.app2(
                                            core.int_mul,
                                            builder.app2(core.int_add, fd_rv, one),
                                            mv,
                                        ),
                                    ),
                                )
                            });
                            let nonneg_branch = builder.lam("k", nat_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let nk = builder.app1(core.int_nonneg, step_nat);
                                builder.lam(
                                    "_hr",
                                    builder.id(int_type, remainder_term, nk),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let hd = builder.var("hd");
                                        let one = builder.c0(core.int_one);
                                        let quotient =
                                            builder.app2(div_ops.int_quot, value_term, mv);
                                        let remainder_term =
                                            builder.app2(div_ops.int_rem, value_term, mv);
                                        let qd = builder.app2(core.int_mul, quotient, mv);
                                        let qdr = builder.app2(core.int_add, qd, remainder_term);
                                        let qd_d = builder.app2(core.int_add, qd, mv);
                                        let q1 = builder.app2(core.int_add, quotient, one);
                                        let q1_d = builder.app2(core.int_mul, q1, mv);
                                        // r < d => r + 1 <= d => (q*d + r) + 1 <= q*d + d => q*d + r < q*d + d
                                        let r_lt_d = builder.apps(
                                            builder.c0(dl.int_rem_lt_pos),
                                            &[value_term, mv, hd],
                                        );
                                        let r1_le_d = builder.apps(
                                            builder.c0(order_laws.int_lt_to_add_one_le),
                                            &[remainder_term, mv, r_lt_d],
                                        );
                                        let r1 = builder.app2(core.int_add, remainder_term, one);
                                        let qd_le_qd = builder.app1(order_laws.int_le_refl, qd);
                                        let qd_r1_le = builder.apps(
                                            builder.c0(order_laws.int_add_monotone_both),
                                            &[qd, qd, r1, mv, qd_le_qd, r1_le_d],
                                        );
                                        let qdr_1 = builder.app2(core.int_add, qdr, one);
                                        let qd_r1 = builder.app2(core.int_add, qd, r1);
                                        let assoc = builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[qd, remainder_term, one],
                                        );
                                        let assoc_sym = builder.sym(int_type, qdr_1, qd_r1, assoc);
                                        let qdr1_le_qdd = builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[qd_r1, qdr_1, qd_d, assoc_sym, qd_r1_le],
                                        );
                                        let qdr_lt_qdd = builder.apps(
                                            builder.c0(order_laws.int_add_one_le_to_lt),
                                            &[qdr, qd_d, qdr1_le_qdd],
                                        );
                                        let x_lt_qdd = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[
                                                qdr,
                                                value_term,
                                                qd_d,
                                                builder.app2(dl.int_quot_rem_eq, value_term, mv),
                                                qdr_lt_qdd,
                                            ],
                                        );
                                        // (q + 1) * d = q * d + 1 * d = q * d + d
                                        let one_d = builder.app2(core.int_mul, one, mv);
                                        let s1 = builder.app2(core.int_add, qd, one_d);
                                        let e01 = builder.apps(
                                            builder.c0(mul_laws.int_mul_distrib_add_right),
                                            &[quotient, one, mv],
                                        );
                                        let e12 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_add,
                                                    builder.shift(qd, 0, 1),
                                                    builder.var("_t"),
                                                )
                                            }),
                                            one_d,
                                            mv,
                                            builder.app1(mul_laws.int_mul_one_left, mv),
                                        );
                                        let q1d_eq =
                                            builder.trans(int_type, q1_d, s1, qd_d, e01, e12);
                                        let qdd_eq_q1d = builder.sym(int_type, q1_d, qd_d, q1d_eq);
                                        builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[value_term, qd_d, q1_d, qdd_eq_q1d, x_lt_qdd],
                                        )
                                    },
                                )
                            });
                            let negsucc_branch = builder.lam("k", nat_type, |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                let remainder_term = builder.app2(div_ops.int_rem, value_term, mv);
                                let nk = builder.app1(core.int_negsucc, step_nat);
                                builder.lam(
                                    "hr",
                                    builder.id(int_type, remainder_term, nk),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let step_nat = builder.var("k");
                                        let hr = builder.var("hr");
                                        let int_zero_term = builder.c0(core.int_zero);
                                        let one = builder.c0(core.int_one);
                                        let quotient =
                                            builder.app2(div_ops.int_quot, value_term, mv);
                                        let remainder_term =
                                            builder.app2(div_ops.int_rem, value_term, mv);
                                        let qm1 = builder.app2(core.int_sub, quotient, one);
                                        let qm1_p1 = builder.app2(core.int_add, qm1, one);
                                        let qd = builder.app2(core.int_mul, quotient, mv);
                                        let qdr = builder.app2(core.int_add, qd, remainder_term);
                                        let qd0 = builder.app2(core.int_add, qd, int_zero_term);
                                        let nk = builder.app1(core.int_negsucc, step_nat);
                                        // Prove `0 < NonNeg (Succ k)`, then negate to `NegSucc k < 0`.
                                        let sk = builder.app1(core.nat_succ, step_nat);
                                        let nsk = builder.app1(core.int_nonneg, sk);
                                        let nk_pos = builder.app1(core.int_nonneg, step_nat);
                                        let z1 = builder.app2(core.int_add, int_zero_term, one);
                                        let z1_nk = builder.app2(core.int_add, z1, nk_pos);
                                        let one_nk = builder.app2(core.int_add, one, nk_pos);
                                        let e_z1 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_add,
                                                    builder.var("_t"),
                                                    builder.shift(nk_pos, 0, 1),
                                                )
                                            }),
                                            z1,
                                            one,
                                            builder.app1(order_laws.int_add_zero_left, one),
                                        );
                                        let one_nat =
                                            builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                                        let e_1nk = builder.app2(
                                            order_laws.int_add_nonneg_add,
                                            one_nat,
                                            step_nat,
                                        );
                                        let z_lt_nsk = builder.pair(
                                            step_nat,
                                            builder
                                                .trans(int_type, z1_nk, one_nk, nsk, e_z1, e_1nk),
                                        );
                                        let neg_nsk_lt_neg_z = builder.apps(
                                            builder.c0(order_laws.int_negate_order),
                                            &[int_zero_term, nsk, z_lt_nsk],
                                        );
                                        let neg_z = builder.app1(core.int_neg, int_zero_term);
                                        let nk_lt_z = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[
                                                nk,
                                                neg_z,
                                                int_zero_term,
                                                builder.c0(order_laws.int_negate_zero),
                                                neg_nsk_lt_neg_z,
                                            ],
                                        );
                                        let nk_eq_r = builder.sym(int_type, remainder_term, nk, hr);
                                        let r_lt_z = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[nk, remainder_term, int_zero_term, nk_eq_r, nk_lt_z],
                                        );
                                        // r < 0 => r + 1 <= 0 => (q*d + r) + 1 <= q*d + 0 => q*d + r < q*d
                                        let r1_le_z = builder.apps(
                                            builder.c0(order_laws.int_lt_to_add_one_le),
                                            &[remainder_term, int_zero_term, r_lt_z],
                                        );
                                        let r1 = builder.app2(core.int_add, remainder_term, one);
                                        let qd_le_qd = builder.app1(order_laws.int_le_refl, qd);
                                        let qd_r1_le = builder.apps(
                                            builder.c0(order_laws.int_add_monotone_both),
                                            &[qd, qd, r1, int_zero_term, qd_le_qd, r1_le_z],
                                        );
                                        let qdr_1 = builder.app2(core.int_add, qdr, one);
                                        let qd_r1 = builder.app2(core.int_add, qd, r1);
                                        let assoc = builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[qd, remainder_term, one],
                                        );
                                        let assoc_sym = builder.sym(int_type, qdr_1, qd_r1, assoc);
                                        let qdr1_le_qd0 = builder.apps(
                                            builder.c0(order_laws.int_le_subst_left),
                                            &[qd_r1, qdr_1, qd0, assoc_sym, qd_r1_le],
                                        );
                                        let qdr1_le_qd = builder.apps(
                                            builder.c0(order_laws.int_le_subst_right),
                                            &[
                                                qdr_1,
                                                qd0,
                                                qd,
                                                builder.app1(order_laws.int_add_zero_right, qd),
                                                qdr1_le_qd0,
                                            ],
                                        );
                                        let qdr_lt_qd = builder.apps(
                                            builder.c0(order_laws.int_add_one_le_to_lt),
                                            &[qdr, qd, qdr1_le_qd],
                                        );
                                        let x_lt_qd = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[
                                                qdr,
                                                value_term,
                                                qd,
                                                builder.app2(dl.int_quot_rem_eq, value_term, mv),
                                                qdr_lt_qd,
                                            ],
                                        );
                                        // ((q - 1) + 1) * d = q * d
                                        let qm1p1_eq_q = builder.app2(
                                            order_laws.int_add_cancel_sub,
                                            quotient,
                                            one,
                                        );
                                        let q_eq_qm1p1 =
                                            builder.sym(int_type, qm1_p1, quotient, qm1p1_eq_q);
                                        let qd_eq_target = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("_t", int_type, |builder| {
                                                builder.app2(
                                                    core.int_mul,
                                                    builder.var("_t"),
                                                    builder.shift(mv, 0, 1),
                                                )
                                            }),
                                            quotient,
                                            qm1_p1,
                                            q_eq_qm1p1,
                                        );
                                        let target_rhs = builder.app2(core.int_mul, qm1_p1, mv);
                                        builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[value_term, qd, target_rhs, qd_eq_target, x_lt_qd],
                                        )
                                    },
                                )
                            });
                            let rec = builder.apps(
                                irec,
                                &[motive, nonneg_branch, negsucc_branch, remainder_term],
                            );
                            builder.apps(rec, &[builder.refl(int_type, remainder_term)])
                        },
                    )
                })
            })
        },
    )?;

    // 1. int_floor_div_lower : Π(x mv k : Int). int_lt int_zero mv -> int_le (int_mul k mv) x -> int_le k (int_floor_div x mv)
    let int_floor_div_lower = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    builder.pi("k", int_type, |builder| {
                        let value_term = builder.var("x");
                        let mv = builder.var("mv");
                        let step_nat = builder.var("k");
                        let int_zero_term = builder.c0(core.int_zero);
                        let fd = builder.app2(div_ops.int_floor_div, value_term, mv);
                        builder.arrow(
                            builder.app2(core.int_lt, int_zero_term, mv),
                            builder.arrow(
                                builder.app2(
                                    core.int_le,
                                    builder.app2(core.int_mul, step_nat, mv),
                                    value_term,
                                ),
                                builder.app2(core.int_le, step_nat, fd),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    builder.lam("k", int_type, |builder| {
                        let mv = builder.var("mv");
                        let int_zero_term = builder.c0(core.int_zero);
                        builder.lam(
                            "hd",
                            builder.app2(core.int_lt, int_zero_term, mv),
                            |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                builder.lam(
                                    "h_le",
                                    builder.app2(
                                        core.int_le,
                                        builder.app2(core.int_mul, step_nat, mv),
                                        value_term,
                                    ),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let step_nat = builder.var("k");
                                        let fd =
                                            builder.app2(div_ops.int_floor_div, value_term, mv);
                                        let target = builder.app2(core.int_le, step_nat, fd);
                                        int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            step_nat,
                                            fd,
                                            target,
                                            |_builder, le| le,
                                            |builder, fd_lt_k| {
                                                let value_term = builder.var("x");
                                                let mv = builder.var("mv");
                                                let step_nat = builder.var("k");
                                                let hd = builder.var("hd");
                                                let h_le = builder.var("h_le");
                                                let int_zero_term = builder.c0(core.int_zero);
                                                let one = builder.c0(core.int_one);
                                                let fd = builder.app2(
                                                    div_ops.int_floor_div,
                                                    value_term,
                                                    mv,
                                                );
                                                let fd1 = builder.app2(core.int_add, fd, one);
                                                let fd1_le_k = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[fd, step_nat, fd_lt_k],
                                                );
                                                let z_le_d = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_le),
                                                    &[int_zero_term, mv, hd],
                                                );
                                                let fd1_d_le_kd = builder.apps(
                                                    builder.c0(mul_laws.int_mul_le_mono_right),
                                                    &[fd1, step_nat, mv, z_le_d, fd1_le_k],
                                                );
                                                let fd1_d = builder.app2(core.int_mul, fd1, mv);
                                                let kd = builder.app2(core.int_mul, step_nat, mv);
                                                let fd1_d_le_x = builder.apps(
                                                    builder.c0(order_laws.int_le_trans),
                                                    &[fd1_d, kd, value_term, fd1_d_le_kd, h_le],
                                                );
                                                let x_lt_fd1_d = builder.apps(
                                                    builder.c0(int_floor_div_lt_succ_mul),
                                                    &[value_term, mv, hd],
                                                );
                                                let absurd_lt = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[
                                                        value_term, fd1_d, value_term, x_lt_fd1_d,
                                                        fd1_d_le_x,
                                                    ],
                                                );
                                                let absurd = builder.apps(
                                                    builder.c0(order_laws.int_lt_irrefl),
                                                    &[value_term, absurd_lt],
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, step_nat, fd),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    })
                })
            })
        },
    )?;

    // 2. int_floor_div_upper : Π(x mv k : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add k int_one) mv) -> int_le (int_floor_div x mv) k
    let int_floor_div_upper = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("mv", int_type, |builder| {
                    builder.pi("k", int_type, |builder| {
                        let value_term = builder.var("x");
                        let mv = builder.var("mv");
                        let step_nat = builder.var("k");
                        let int_zero_term = builder.c0(core.int_zero);
                        let one = builder.c0(core.int_one);
                        let fd = builder.app2(div_ops.int_floor_div, value_term, mv);
                        builder.arrow(
                            builder.app2(core.int_lt, int_zero_term, mv),
                            builder.arrow(
                                builder.app2(
                                    core.int_lt,
                                    value_term,
                                    builder.app2(
                                        core.int_mul,
                                        builder.app2(core.int_add, step_nat, one),
                                        mv,
                                    ),
                                ),
                                builder.app2(core.int_le, fd, step_nat),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    builder.lam("k", int_type, |builder| {
                        let mv = builder.var("mv");
                        let int_zero_term = builder.c0(core.int_zero);
                        let one = builder.c0(core.int_one);
                        builder.lam(
                            "hd",
                            builder.app2(core.int_lt, int_zero_term, mv),
                            |builder| {
                                let value_term = builder.var("x");
                                let mv = builder.var("mv");
                                let step_nat = builder.var("k");
                                builder.lam(
                                    "h_lt",
                                    builder.app2(
                                        core.int_lt,
                                        value_term,
                                        builder.app2(
                                            core.int_mul,
                                            builder.app2(core.int_add, step_nat, one),
                                            mv,
                                        ),
                                    ),
                                    |builder| {
                                        let value_term = builder.var("x");
                                        let mv = builder.var("mv");
                                        let step_nat = builder.var("k");
                                        let fd =
                                            builder.app2(div_ops.int_floor_div, value_term, mv);
                                        let target = builder.app2(core.int_le, fd, step_nat);
                                        int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            fd,
                                            step_nat,
                                            target,
                                            |_builder, le| le,
                                            |builder, k_lt_fd| {
                                                let value_term = builder.var("x");
                                                let mv = builder.var("mv");
                                                let step_nat = builder.var("k");
                                                let hd = builder.var("hd");
                                                let h_lt = builder.var("h_lt");
                                                let int_zero_term = builder.c0(core.int_zero);
                                                let one = builder.c0(core.int_one);
                                                let fd = builder.app2(
                                                    div_ops.int_floor_div,
                                                    value_term,
                                                    mv,
                                                );
                                                let k1 = builder.app2(core.int_add, step_nat, one);
                                                let k1_le_fd = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_add_one_le),
                                                    &[step_nat, fd, k_lt_fd],
                                                );
                                                let z_le_d = builder.apps(
                                                    builder.c0(order_laws.int_lt_to_le),
                                                    &[int_zero_term, mv, hd],
                                                );
                                                let k1_d_le_fd_d = builder.apps(
                                                    builder.c0(mul_laws.int_mul_le_mono_right),
                                                    &[k1, fd, mv, z_le_d, k1_le_fd],
                                                );
                                                let k1_d = builder.app2(core.int_mul, k1, mv);
                                                let fd_d = builder.app2(core.int_mul, fd, mv);
                                                let fd_d_le_x = builder.apps(
                                                    builder.c0(int_floor_div_mul_le),
                                                    &[value_term, mv, hd],
                                                );
                                                let k1_d_le_x = builder.apps(
                                                    builder.c0(order_laws.int_le_trans),
                                                    &[
                                                        k1_d,
                                                        fd_d,
                                                        value_term,
                                                        k1_d_le_fd_d,
                                                        fd_d_le_x,
                                                    ],
                                                );
                                                let absurd_lt = builder.apps(
                                                    builder.c0(order_laws.int_lt_le_trans),
                                                    &[
                                                        value_term, k1_d, value_term, h_lt,
                                                        k1_d_le_x,
                                                    ],
                                                );
                                                let absurd = builder.apps(
                                                    builder.c0(order_laws.int_lt_irrefl),
                                                    &[value_term, absurd_lt],
                                                );
                                                builder.empty_elim(
                                                    builder.app2(core.int_le, fd, step_nat),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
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

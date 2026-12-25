// Emits `Nat` bit decomposition/reconstruction roundtrips, `Nat` order helpers,
// and fuel-independence/unfolding lemmas for `nat_bit_op` (`NatBitLemmas`).

use super::*;

pub(super) struct NatBitLemmas {
    pub(super) int_nonneg_inj: u32,
    pub(super) nat_reconstruct: u32, // `nat_bit_cons (nat_lsb n) (nat_half n) = n`.
    pub(super) nat_le_succ_mono: u32,
    pub(super) nat_le_succ_self: u32,
    pub(super) nat_le_pred_of_succ: u32,
    pub(super) nat_half_le_pred: u32, // `nat_half (S k) <= k`, establishing strict decrease for fuel proofs.
    pub(super) nat_eq_zero_of_le_zero: u32,
    pub(super) nat_le_add_left: u32,
    pub(super) nat_le_add_right: u32,
    pub(super) nat_bit_op_unfold: u32, // One-step fuel-independent unfolding of `nat_bit_op` on `(a, y)`.
    pub(super) nat_bit_op_step_cons: u32, // `nat_bit_op` on `nat_bit_cons b1 a` and `nat_bit_cons b2 y`.
}

pub(super) fn emit_nat_bit_lemmas(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    bitwise_ops: IntegerBitwiseOps,
) -> Option<NatBitLemmas> {
    // 0. int_nonneg_inj : Π(a y : Nat). Id Int (NonNeg a) (NonNeg y) -> Id Nat a y
    let int_nonneg_inj = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let eq = builder.id(
                        int_type,
                        builder.app1(core.int_nonneg, left_term),
                        builder.app1(core.int_nonneg, right_term),
                    );
                    builder.arrow(eq, builder.id(nat_type, left_term, right_term))
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let irec = builder.c_level(core.int_rec, 0);
            let proj = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let mot = builder.lam("_", int_type, |_| nat_type);
                let nn = builder.lam("k", nat_type, |builder| builder.var("k"));
                let ns = builder.lam("_k", nat_type, |builder| builder.c0(core.nat_zero));
                builder.apps(irec, &[mot, nn, ns, value_term])
            });
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_nonneg, left_term);
                    let ny = builder.app1(core.int_nonneg, right_term);
                    builder.lam("h", builder.id(int_type, na, ny), |builder| {
                        let na = builder.app1(core.int_nonneg, builder.var("a"));
                        let ny = builder.app1(core.int_nonneg, builder.var("y"));
                        let hypothesis = builder.var("h");
                        builder.cong(int_type, nat_type, proj, na, ny, hypothesis)
                    })
                })
            })
        },
    )?;

    // 1. nat_lsb_double : Π(a : Nat). Id Two (nat_lsb (nat_double a)) 0
    let nat_lsb_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    two,
                    builder.app1(
                        bitwise_ops.nat_lsb,
                        builder.app1(core.nat_double, left_term),
                    ),
                    builder.two_zero(),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    two,
                    builder.app1(
                        bitwise_ops.nat_lsb,
                        builder.app1(core.nat_double, left_term),
                    ),
                    builder.two_zero(),
                )
            });
            let zero_bit = builder.refl(two, builder.two_zero());
            let flip2 = builder.lam("t", two, |builder| {
                let target_term = builder.var("t");
                let cm = builder.lam("_", two, |_| two);
                let f1 = builder.case_two(cm, builder.two_one(), builder.two_zero(), target_term);
                builder.case_two(cm, builder.two_one(), builder.two_zero(), f1)
            });
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let ldk = builder.app1(
                    bitwise_ops.nat_lsb,
                    builder.app1(core.nat_double, index_term),
                );
                builder.lam("ih", builder.id(two, ldk, builder.two_zero()), |builder| {
                    let index_term = builder.var("k");
                    let ih = builder.var("ih");
                    let ldk = builder.app1(
                        bitwise_ops.nat_lsb,
                        builder.app1(core.nat_double, index_term),
                    );
                    builder.cong(two, two, flip2, ldk, builder.two_zero(), ih)
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_bit, succ_case, left_term])
            })
        },
    )?;

    // 2. nat_lsb_succ_double : Π(a : Nat). Id Two (nat_lsb (S (nat_double a))) 1
    let nat_lsb_succ_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let sd = builder.app1(core.nat_succ, builder.app1(core.nat_double, left_term));
                builder.id(
                    two,
                    builder.app1(bitwise_ops.nat_lsb, sd),
                    builder.two_one(),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let flip = builder.lam("t", two, |builder| {
                let target_term = builder.var("t");
                let cm = builder.lam("_", two, |_| two);
                builder.case_two(cm, builder.two_one(), builder.two_zero(), target_term)
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let ldk = builder.app1(
                    bitwise_ops.nat_lsb,
                    builder.app1(core.nat_double, left_term),
                );
                builder.cong(
                    two,
                    two,
                    flip,
                    ldk,
                    builder.two_zero(),
                    builder.app1(nat_lsb_double, left_term),
                )
            })
        },
    )?;

    // 3. nat_half_double : Π(a : Nat). Id Nat (nat_half (nat_double a)) a
    let nat_half_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app1(
                        bitwise_ops.nat_half,
                        builder.app1(core.nat_double, left_term),
                    ),
                    left_term,
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app1(
                        bitwise_ops.nat_half,
                        builder.app1(core.nat_double, left_term),
                    ),
                    left_term,
                )
            });
            let zero_proof = builder.refl(nat_type, builder.c0(core.nat_zero));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let hdk = builder.app1(
                    bitwise_ops.nat_half,
                    builder.app1(core.nat_double, index_term),
                );
                builder.lam("ih", builder.id(nat_type, hdk, index_term), |builder| {
                    let index_term = builder.var("k");
                    let ih = builder.var("ih");
                    let dk = builder.app1(core.nat_double, index_term);
                    let sdk = builder.app1(core.nat_succ, dk);
                    let hdk = builder.app1(bitwise_ops.nat_half, dk);
                    let hsdk = builder.app1(bitwise_ops.nat_half, sdk);
                    let s_hsdk = builder.app1(core.nat_succ, hsdk);
                    let s_hdk = builder.app1(core.nat_succ, hdk);
                    let sk = builder.app1(core.nat_succ, index_term);
                    // Step 1: nat_half (S (S dk)) = CaseTwo (nat_lsb sdk) [hsdk, S hsdk] = S hsdk
                    let f_outer = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let hsdk1 = builder.shift(hsdk, 0, 1);
                        let cm = builder.lam("_", two, |_| nat_type);
                        builder.case_two(cm, hsdk1, builder.app1(core.nat_succ, hsdk1), target_term)
                    });
                    let e1 = builder.cong(
                        two,
                        nat_type,
                        f_outer,
                        builder.app1(bitwise_ops.nat_lsb, sdk),
                        builder.two_one(),
                        builder.app1(nat_lsb_succ_double, index_term),
                    );
                    // Step 2: hsdk = CaseTwo (nat_lsb dk) [hdk, S hdk] = hdk
                    let f_inner = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let hdk1 = builder.shift(hdk, 0, 1);
                        let cm = builder.lam("_", two, |_| nat_type);
                        builder.case_two(cm, hdk1, builder.app1(core.nat_succ, hdk1), target_term)
                    });
                    let e_in = builder.cong(
                        two,
                        nat_type,
                        f_inner,
                        builder.app1(bitwise_ops.nat_lsb, dk),
                        builder.two_zero(),
                        builder.app1(nat_lsb_double, index_term),
                    );
                    let e2 = builder.cong(
                        nat_type,
                        nat_type,
                        builder.c0(core.nat_succ),
                        hsdk,
                        hdk,
                        e_in,
                    );
                    let e3 = builder.cong(
                        nat_type,
                        nat_type,
                        builder.c0(core.nat_succ),
                        hdk,
                        index_term,
                        ih,
                    );
                    let e12 = builder.trans(
                        nat_type,
                        builder.app1(bitwise_ops.nat_half, builder.app1(core.nat_succ, sdk)),
                        s_hsdk,
                        s_hdk,
                        e1,
                        e2,
                    );
                    builder.trans(
                        nat_type,
                        builder.app1(bitwise_ops.nat_half, builder.app1(core.nat_succ, sdk)),
                        s_hdk,
                        sk,
                        e12,
                        e3,
                    )
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_proof, succ_case, left_term])
            })
        },
    )?;

    // 4. nat_half_succ_double : Π(a : Nat). Id Nat (nat_half (S (nat_double a))) a
    let nat_half_succ_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let sd = builder.app1(core.nat_succ, builder.app1(core.nat_double, left_term));
                builder.id(nat_type, builder.app1(bitwise_ops.nat_half, sd), left_term)
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let dk = builder.app1(core.nat_double, left_term);
                let sdk = builder.app1(core.nat_succ, dk);
                let hdk = builder.app1(bitwise_ops.nat_half, dk);
                let f_in = builder.lam("t", two, |builder| {
                    let target_term = builder.var("t");
                    let hdk1 = builder.shift(hdk, 0, 1);
                    let cm = builder.lam("_", two, |_| nat_type);
                    builder.case_two(cm, hdk1, builder.app1(core.nat_succ, hdk1), target_term)
                });
                let e1 = builder.cong(
                    two,
                    nat_type,
                    f_in,
                    builder.app1(bitwise_ops.nat_lsb, dk),
                    builder.two_zero(),
                    builder.app1(nat_lsb_double, left_term),
                );
                let e2 = builder.app1(nat_half_double, left_term);
                builder.trans(
                    nat_type,
                    builder.app1(bitwise_ops.nat_half, sdk),
                    hdk,
                    left_term,
                    e1,
                    e2,
                )
            })
        },
    )?;

    // 5. nat_lsb_bit_cons : Π(bit : Two) (q : Nat). Id Two (nat_lsb (nat_bit_cons bit q)) bit
    let nat_lsb_bit_cons = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            builder.pi("bit", two, |builder| {
                builder.pi("q", nat_type, |builder| {
                    let bit = builder.var("bit");
                    let quotient_term = builder.var("q");
                    builder.id(
                        two,
                        builder.app1(
                            bitwise_ops.nat_lsb,
                            builder.app2(bitwise_ops.nat_bit_cons, bit, quotient_term),
                        ),
                        bit,
                    )
                })
            })
        },
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            builder.lam("bit", two, |builder| {
                builder.lam("q", nat_type, |builder| {
                    let bit = builder.var("bit");
                    let quotient_term = builder.var("q");
                    let cm = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let q1 = builder.shift(quotient_term, 0, 1);
                        builder.id(
                            two,
                            builder.app1(
                                bitwise_ops.nat_lsb,
                                builder.app2(bitwise_ops.nat_bit_cons, target_term, q1),
                            ),
                            target_term,
                        )
                    });
                    builder.case_two(
                        cm,
                        builder.app1(nat_lsb_double, quotient_term),
                        builder.app1(nat_lsb_succ_double, quotient_term),
                        bit,
                    )
                })
            })
        },
    )?;

    // 6. nat_half_bit_cons : Π(bit : Two) (q : Nat). Id Nat (nat_half (nat_bit_cons bit q)) q
    let nat_half_bit_cons = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            builder.pi("bit", two, |builder| {
                builder.pi("q", nat_type, |builder| {
                    let bit = builder.var("bit");
                    let quotient_term = builder.var("q");
                    builder.id(
                        nat_type,
                        builder.app1(
                            bitwise_ops.nat_half,
                            builder.app2(bitwise_ops.nat_bit_cons, bit, quotient_term),
                        ),
                        quotient_term,
                    )
                })
            })
        },
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            builder.lam("bit", two, |builder| {
                builder.lam("q", nat_type, |builder| {
                    let bit = builder.var("bit");
                    let quotient_term = builder.var("q");
                    let cm = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let q1 = builder.shift(quotient_term, 0, 1);
                        builder.id(
                            nat_type,
                            builder.app1(
                                bitwise_ops.nat_half,
                                builder.app2(bitwise_ops.nat_bit_cons, target_term, q1),
                            ),
                            q1,
                        )
                    });
                    builder.case_two(
                        cm,
                        builder.app1(nat_half_double, quotient_term),
                        builder.app1(nat_half_succ_double, quotient_term),
                        bit,
                    )
                })
            })
        },
    )?;

    // 7. nat_reconstruct : Π(a : Nat). Id Nat (nat_bit_cons (nat_lsb a) (nat_half a)) a
    let nat_reconstruct = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app2(
                        bitwise_ops.nat_bit_cons,
                        builder.app1(bitwise_ops.nat_lsb, left_term),
                        builder.app1(bitwise_ops.nat_half, left_term),
                    ),
                    left_term,
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    nat_type,
                    builder.app2(
                        bitwise_ops.nat_bit_cons,
                        builder.app1(bitwise_ops.nat_lsb, left_term),
                        builder.app1(bitwise_ops.nat_half, left_term),
                    ),
                    left_term,
                )
            });
            let zero_proof = builder.refl(nat_type, builder.c0(core.nat_zero));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let ih_ty = builder.id(
                    nat_type,
                    builder.app2(
                        bitwise_ops.nat_bit_cons,
                        builder.app1(bitwise_ops.nat_lsb, index_term),
                        builder.app1(bitwise_ops.nat_half, index_term),
                    ),
                    index_term,
                );
                builder.lam("ih", ih_ty, |builder| {
                    let index_term = builder.var("k");
                    let ih = builder.var("ih");
                    let lk = builder.app1(bitwise_ops.nat_lsb, index_term);
                    // Dependent CaseTwo on `b = nat_lsb k` with equality `p : Id Two (nat_lsb k) b`
                    let cm = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let k1 = builder.shift(index_term, 0, 1);
                        let lk1 = builder.app1(bitwise_ops.nat_lsb, k1);
                        let sk1 = builder.app1(core.nat_succ, k1);
                        let eq_ty = builder.id(two, lk1, target_term);
                        builder.arrow(
                            eq_ty,
                            builder.id(
                                nat_type,
                                builder.app2(
                                    bitwise_ops.nat_bit_cons,
                                    builder.app1(bitwise_ops.nat_lsb, sk1),
                                    builder.app1(bitwise_ops.nat_half, sk1),
                                ),
                                sk1,
                            ),
                        )
                    });
                    // Branch t = 0: lk = 0 -> lsb(S k) = 1, half(S k) = hk,
                    // bit_cons 1 hk = S (double hk) = S (bit_cons 0 hk) = S (bit_cons lk hk) = S k
                    let b0 = builder.lam("p", builder.id(two, lk, builder.two_zero()), |builder| {
                        let k1 = builder.shift(index_term, 0, 1);
                        let ih1 = builder.shift(ih, 0, 1);
                        let pos_term = builder.var("p");
                        let lk1 = builder.app1(bitwise_ops.nat_lsb, k1);
                        let hk1 = builder.app1(bitwise_ops.nat_half, k1);
                        let sk1 = builder.app1(core.nat_succ, k1);
                        let f_lhs = builder.lam("t", two, |builder| {
                            let target_term = builder.var("t");
                            let hk2 = builder.shift(hk1, 0, 1);
                            let cm2 = builder.lam("_", two, |_| two);
                            let cmn = builder.lam("_", two, |_| nat_type);
                            let low_bit = builder.case_two(
                                cm2,
                                builder.two_one(),
                                builder.two_zero(),
                                target_term,
                            );
                            let high_half = builder.case_two(
                                cmn,
                                hk2,
                                builder.app1(core.nat_succ, hk2),
                                target_term,
                            );
                            builder.app2(bitwise_ops.nat_bit_cons, low_bit, high_half)
                        });
                        let e1 =
                            builder.cong(two, nat_type, f_lhs, lk1, builder.two_zero(), pos_term);
                        // At t=0: f_lhs 0 = S (nat_double hk1) = S (bit_cons 0 hk1)
                        let f_rhs = builder.lam("t", two, |builder| {
                            let target_term = builder.var("t");
                            let hk2 = builder.shift(hk1, 0, 1);
                            builder.app1(
                                core.nat_succ,
                                builder.app2(bitwise_ops.nat_bit_cons, target_term, hk2),
                            )
                        });
                        let e2 = builder.cong(
                            two,
                            nat_type,
                            f_rhs,
                            builder.two_zero(),
                            lk1,
                            builder.sym(two, lk1, builder.two_zero(), pos_term),
                        );
                        let e3 = builder.cong(
                            nat_type,
                            nat_type,
                            builder.c0(core.nat_succ),
                            builder.app2(bitwise_ops.nat_bit_cons, lk1, hk1),
                            k1,
                            ih1,
                        );
                        let lhs = builder.app2(
                            bitwise_ops.nat_bit_cons,
                            builder.app1(bitwise_ops.nat_lsb, sk1),
                            builder.app1(bitwise_ops.nat_half, sk1),
                        );
                        let m1 = builder.app1(core.nat_succ, builder.app1(core.nat_double, hk1));
                        let m2 = builder.app1(
                            core.nat_succ,
                            builder.app2(bitwise_ops.nat_bit_cons, lk1, hk1),
                        );
                        let e12 = builder.trans(nat_type, lhs, m1, m2, e1, e2);
                        builder.trans(nat_type, lhs, m2, sk1, e12, e3)
                    });
                    // Branch t = 1: lk = 1 -> lsb(S k) = 0, half(S k) = S hk,
                    // bit_cons 0 (S hk) = nat_double (S hk) = S (S (nat_double hk)) = S (bit_cons 1 hk) = S (bit_cons lk hk) = S k
                    let b1 = builder.lam("p", builder.id(two, lk, builder.two_one()), |builder| {
                        let k1 = builder.shift(index_term, 0, 1);
                        let ih1 = builder.shift(ih, 0, 1);
                        let pos_term = builder.var("p");
                        let lk1 = builder.app1(bitwise_ops.nat_lsb, k1);
                        let hk1 = builder.app1(bitwise_ops.nat_half, k1);
                        let sk1 = builder.app1(core.nat_succ, k1);
                        let f_lhs = builder.lam("t", two, |builder| {
                            let target_term = builder.var("t");
                            let hk2 = builder.shift(hk1, 0, 1);
                            let cm2 = builder.lam("_", two, |_| two);
                            let cmn = builder.lam("_", two, |_| nat_type);
                            let low_bit = builder.case_two(
                                cm2,
                                builder.two_one(),
                                builder.two_zero(),
                                target_term,
                            );
                            let high_half = builder.case_two(
                                cmn,
                                hk2,
                                builder.app1(core.nat_succ, hk2),
                                target_term,
                            );
                            builder.app2(bitwise_ops.nat_bit_cons, low_bit, high_half)
                        });
                        let e1 =
                            builder.cong(two, nat_type, f_lhs, lk1, builder.two_one(), pos_term);
                        let f_rhs = builder.lam("t", two, |builder| {
                            let target_term = builder.var("t");
                            let hk2 = builder.shift(hk1, 0, 1);
                            builder.app1(
                                core.nat_succ,
                                builder.app2(bitwise_ops.nat_bit_cons, target_term, hk2),
                            )
                        });
                        let e2 = builder.cong(
                            two,
                            nat_type,
                            f_rhs,
                            builder.two_one(),
                            lk1,
                            builder.sym(two, lk1, builder.two_one(), pos_term),
                        );
                        let e3 = builder.cong(
                            nat_type,
                            nat_type,
                            builder.c0(core.nat_succ),
                            builder.app2(bitwise_ops.nat_bit_cons, lk1, hk1),
                            k1,
                            ih1,
                        );
                        let lhs = builder.app2(
                            bitwise_ops.nat_bit_cons,
                            builder.app1(bitwise_ops.nat_lsb, sk1),
                            builder.app1(bitwise_ops.nat_half, sk1),
                        );
                        let m1 = builder.app1(
                            core.nat_succ,
                            builder.app1(core.nat_succ, builder.app1(core.nat_double, hk1)),
                        );
                        let m2 = builder.app1(
                            core.nat_succ,
                            builder.app2(bitwise_ops.nat_bit_cons, lk1, hk1),
                        );
                        let e12 = builder.trans(nat_type, lhs, m1, m2, e1, e2);
                        builder.trans(nat_type, lhs, m2, sk1, e12, e3)
                    });
                    let step_fn = builder.case_two(cm, b0, b1, lk);
                    builder.apps(step_fn, &[builder.refl(two, lk)])
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_proof, succ_case, left_term])
            })
        },
    )?;

    // 8. nat_le_succ_mono : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg (S a)) (NonNeg (S y))
    //    and nat_le_step : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg a) (NonNeg (S y))
    let nat_le_succ_mono = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, right_term)),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_nonneg, left_term);
                    let ny = builder.app1(core.int_nonneg, right_term);
                    builder.lam("h", builder.app2(core.int_le, na, ny), |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let na = builder.app1(core.int_nonneg, left_term);
                        let ny = builder.app1(core.int_nonneg, right_term);
                        let sna =
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term));
                        let sny =
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, right_term));
                        let one = builder.c0(core.int_one);
                        let add1 = builder.apps(
                            builder.c0(order_laws.int_add_monotone),
                            &[na, ny, one, hypothesis],
                        );
                        let eq_l = builder.apps(
                            builder.c0(order_laws.int_add_succ_right),
                            &[na, builder.c0(core.int_zero)],
                        );
                        let eq_l2 = builder.trans(
                            int_type,
                            builder.app2(core.int_add, na, one),
                            builder.app1(
                                core.int_succ,
                                builder.app2(core.int_add, na, builder.c0(core.int_zero)),
                            ),
                            sna,
                            eq_l,
                            builder.cong(
                                int_type,
                                int_type,
                                builder.c0(core.int_succ),
                                builder.app2(core.int_add, na, builder.c0(core.int_zero)),
                                na,
                                builder.app1(order_laws.int_add_zero_right, na),
                            ),
                        );
                        let eq_r = builder.apps(
                            builder.c0(order_laws.int_add_succ_right),
                            &[ny, builder.c0(core.int_zero)],
                        );
                        let eq_r2 = builder.trans(
                            int_type,
                            builder.app2(core.int_add, ny, one),
                            builder.app1(
                                core.int_succ,
                                builder.app2(core.int_add, ny, builder.c0(core.int_zero)),
                            ),
                            sny,
                            eq_r,
                            builder.cong(
                                int_type,
                                int_type,
                                builder.c0(core.int_succ),
                                builder.app2(core.int_add, ny, builder.c0(core.int_zero)),
                                ny,
                                builder.app1(order_laws.int_add_zero_right, ny),
                            ),
                        );
                        let step1 = builder.apps(
                            builder.c0(order_laws.int_le_subst_left),
                            &[
                                builder.app2(core.int_add, na, one),
                                sna,
                                builder.app2(core.int_add, ny, one),
                                eq_l2,
                                add1,
                            ],
                        );
                        builder.apps(
                            builder.c0(order_laws.int_le_subst_right),
                            &[sna, builder.app2(core.int_add, ny, one), sny, eq_r2, step1],
                        )
                    })
                })
            })
        },
    )?;

    // 9. nat_le_succ_self : Π(a : Nat). int_le (NonNeg a) (NonNeg (S a))
    let nat_le_succ_self = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(
                    core.int_le,
                    builder.app1(core.int_nonneg, left_term),
                    builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                let na = builder.app1(core.int_nonneg, left_term);
                let sna = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term));
                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                let ty = builder.app2(core.int_le, na, sna);
                builder.ascribe(ty, builder.pair(one_n, builder.refl(int_type, sna)))
            })
        },
    )?;

    // 10. nat_le_pred_of_succ : Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (S y)) -> int_le (NonNeg a) (NonNeg y)
    let nat_le_pred_of_succ = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term)),
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, right_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sna = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term));
                    let sny =
                        builder.app1(core.int_nonneg, builder.app1(core.nat_succ, right_term));
                    builder.lam("h", builder.app2(core.int_le, sna, sny), |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let na = builder.app1(core.int_nonneg, left_term);
                        let ny = builder.app1(core.int_nonneg, right_term);
                        let sna =
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, left_term));
                        let sny =
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, right_term));
                        let witness = builder.fst(hypothesis);
                        let eq = builder.snd(hypothesis); // int_add (NonNeg (S a)) (NonNeg k) = NonNeg (S y)
                        // int_add (int_succ na) (NonNeg k) = int_succ (int_add na (NonNeg k))
                        let nk = builder.app1(core.int_nonneg, witness);
                        let lhs = builder.app2(core.int_add, sna, nk);
                        let mid = builder.app1(core.int_succ, builder.app2(core.int_add, na, nk));
                        let e1 = builder.sym(
                            int_type,
                            lhs,
                            mid,
                            builder.app2(order_laws.int_add_succ_left, na, nk),
                        );
                        let e_full = builder.trans(int_type, mid, lhs, sny, e1, eq);
                        let e_pred = builder.cong(
                            int_type,
                            int_type,
                            builder.c0(core.int_pred),
                            mid,
                            sny,
                            e_full,
                        );
                        // int_pred (int_succ (na + nk)) = na + nk, int_pred sny = ny
                        let e_l = builder
                            .app1(order_laws.int_pred_succ, builder.app2(core.int_add, na, nk));
                        let e_final = builder.trans(
                            int_type,
                            builder.app2(core.int_add, na, nk),
                            builder.app1(core.int_pred, mid),
                            ny,
                            builder.sym(
                                int_type,
                                builder.app1(core.int_pred, mid),
                                builder.app2(core.int_add, na, nk),
                                e_l,
                            ),
                            e_pred,
                        );
                        builder.ascribe(
                            builder.app2(core.int_le, na, ny),
                            builder.pair(witness, e_final),
                        )
                    })
                })
            })
        },
    )?;

    // 11. nat_half_succ_le : Π(a : Nat). int_le (NonNeg (nat_half (S a))) (NonNeg a)
    let nat_half_succ_le = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(bitwise_ops.nat_half, builder.app1(core.nat_succ, left_term)),
                    ),
                    builder.app1(core.int_nonneg, left_term),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(bitwise_ops.nat_half, builder.app1(core.nat_succ, left_term)),
                    ),
                    builder.app1(core.int_nonneg, left_term),
                )
            });
            let zero_proof = builder.app1(order_laws.int_le_refl, builder.c0(core.int_zero));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let ih_ty = builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(
                            bitwise_ops.nat_half,
                            builder.app1(core.nat_succ, index_term),
                        ),
                    ),
                    builder.app1(core.int_nonneg, index_term),
                );
                builder.lam("ih", ih_ty, |builder| {
                    let index_term = builder.var("k");
                    let ih = builder.var("ih");
                    let sk = builder.app1(core.nat_succ, index_term);
                    let hsk = builder.app1(bitwise_ops.nat_half, sk);
                    let cm = builder.lam("t", two, |builder| {
                        let target_term = builder.var("t");
                        let hsk1 = builder.shift(hsk, 0, 1);
                        let sk1 = builder.shift(sk, 0, 1);
                        let cmn = builder.lam("_", two, |_| nat_type);
                        let result = builder.case_two(
                            cmn,
                            hsk1,
                            builder.app1(core.nat_succ, hsk1),
                            target_term,
                        );
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, result),
                            builder.app1(core.int_nonneg, sk1),
                        )
                    });
                    let b0 = builder.apps(
                        builder.c0(order_laws.int_le_trans),
                        &[
                            builder.app1(core.int_nonneg, hsk),
                            builder.app1(core.int_nonneg, index_term),
                            builder.app1(core.int_nonneg, sk),
                            ih,
                            builder.app1(nat_le_succ_self, index_term),
                        ],
                    );
                    let b1 = builder.apps(builder.c0(nat_le_succ_mono), &[hsk, index_term, ih]);
                    builder.case_two(cm, b0, b1, builder.app1(bitwise_ops.nat_lsb, sk))
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_proof, succ_case, left_term])
            })
        },
    )?;

    // 12. nat_half_le_self : Π(a : Nat). int_le (NonNeg (nat_half a)) (NonNeg a)
    let nat_half_le_self = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(bitwise_ops.nat_half, left_term),
                    ),
                    builder.app1(core.int_nonneg, left_term),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(bitwise_ops.nat_half, left_term),
                    ),
                    builder.app1(core.int_nonneg, left_term),
                )
            });
            let zero_proof = builder.app1(order_laws.int_le_refl, builder.c0(core.int_zero));
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let ih_ty = builder.app2(
                    core.int_le,
                    builder.app1(
                        core.int_nonneg,
                        builder.app1(bitwise_ops.nat_half, index_term),
                    ),
                    builder.app1(core.int_nonneg, index_term),
                );
                builder.lam("_ih", ih_ty, |builder| {
                    let index_term = builder.var("k");
                    let sk = builder.app1(core.nat_succ, index_term);
                    builder.apps(
                        builder.c0(order_laws.int_le_trans),
                        &[
                            builder.app1(core.int_nonneg, builder.app1(bitwise_ops.nat_half, sk)),
                            builder.app1(core.int_nonneg, index_term),
                            builder.app1(core.int_nonneg, sk),
                            builder.app1(nat_half_succ_le, index_term),
                            builder.app1(nat_le_succ_self, index_term),
                        ],
                    )
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_proof, succ_case, left_term])
            })
        },
    )?;

    // 13. nat_half_le_pred : Π(a f : Nat). int_le (NonNeg a) (NonNeg (S f)) -> int_le (NonNeg (nat_half a)) (NonNeg f)
    let nat_half_le_pred = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("f", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let fuel_term = builder.var("f");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, fuel_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(bitwise_ops.nat_half, left_term),
                            ),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                builder.pi("f", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let fuel_term = builder.var("f");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, left_term),
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, fuel_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(
                                core.int_nonneg,
                                builder.app1(bitwise_ops.nat_half, left_term),
                            ),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                    )
                })
            });
            let zero_case = builder.lam("f", nat_type, |builder| {
                let fuel_term = builder.var("f");
                let sf = builder.app1(core.nat_succ, fuel_term);
                builder.lam(
                    "_h",
                    builder.app2(
                        core.int_le,
                        builder.c0(core.int_zero),
                        builder.app1(core.int_nonneg, sf),
                    ),
                    |builder| {
                        let fuel_term = builder.var("f");
                        let nf = builder.app1(core.int_nonneg, fuel_term);
                        builder.ascribe(
                            builder.app2(core.int_le, builder.c0(core.int_zero), nf),
                            builder.pair(fuel_term, builder.app1(order_laws.int_add_zero_left, nf)),
                        )
                    },
                )
            });
            let succ_case = builder.lam("k", nat_type, |builder| {
                let index_term = builder.var("k");
                let ih_ty = builder.pi("f", nat_type, |builder| {
                    let k1 = builder.shift(index_term, 0, 1);
                    let fuel_term = builder.var("f");
                    builder.arrow(
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, k1),
                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, fuel_term)),
                        ),
                        builder.app2(
                            core.int_le,
                            builder.app1(core.int_nonneg, builder.app1(bitwise_ops.nat_half, k1)),
                            builder.app1(core.int_nonneg, fuel_term),
                        ),
                    )
                });
                builder.lam("_ih", ih_ty, |builder| {
                    builder.lam("f", nat_type, |builder| {
                        let index_term = builder.var("k");
                        let fuel_term = builder.var("f");
                        let sk = builder.app1(core.nat_succ, index_term);
                        let sf = builder.app1(core.nat_succ, fuel_term);
                        builder.lam(
                            "h",
                            builder.app2(
                                core.int_le,
                                builder.app1(core.int_nonneg, sk),
                                builder.app1(core.int_nonneg, sf),
                            ),
                            |builder| {
                                let index_term = builder.var("k");
                                let fuel_term = builder.var("f");
                                let hypothesis = builder.var("h");
                                let sk = builder.app1(core.nat_succ, index_term);
                                let k_le_f = builder.apps(
                                    builder.c0(nat_le_pred_of_succ),
                                    &[index_term, fuel_term, hypothesis],
                                );
                                builder.apps(
                                    builder.c0(order_laws.int_le_trans),
                                    &[
                                        builder.app1(
                                            core.int_nonneg,
                                            builder.app1(bitwise_ops.nat_half, sk),
                                        ),
                                        builder.app1(core.int_nonneg, index_term),
                                        builder.app1(core.int_nonneg, fuel_term),
                                        builder.app1(nat_half_succ_le, index_term),
                                        k_le_f,
                                    ],
                                )
                            },
                        )
                    })
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_case, succ_case, left_term])
            })
        },
    )?;

    // 14. nat_eq_zero_of_le_zero : Π(a : Nat). int_le (NonNeg a) (NonNeg 0) -> Id Nat a 0
    let nat_eq_zero_of_le_zero = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.arrow(
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, left_term),
                        builder.c0(core.int_zero),
                    ),
                    builder.id(nat_type, left_term, builder.c0(core.nat_zero)),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.lam(
                    "h",
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, left_term),
                        builder.c0(core.int_zero),
                    ),
                    |builder| {
                        let left_term = builder.var("a");
                        let hypothesis = builder.var("h");
                        let na = builder.app1(core.int_nonneg, left_term);
                        let z0 = builder.c0(core.int_zero);
                        let zero_le_a = builder.ascribe(
                            builder.app2(core.int_le, z0, na),
                            builder.pair(left_term, builder.app1(order_laws.int_add_zero_left, na)),
                        );
                        let eq_i = builder.apps(
                            builder.c0(order_laws.int_le_antisym),
                            &[na, z0, hypothesis, zero_le_a],
                        );
                        builder.apps(
                            builder.c0(int_nonneg_inj),
                            &[left_term, builder.c0(core.nat_zero), eq_i],
                        )
                    },
                )
            })
        },
    )?;

    // 15. nat_bit_op_zero_zero : Π(op). Id Two (op 0 0) 0 -> Π(f : Nat). Id Nat (nat_bit_op op f 0 0) 0
    let nat_bit_op_zero_zero = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(
                    two,
                    builder.apps(operation, &[builder.two_zero(), builder.two_zero()]),
                    builder.two_zero(),
                );
                builder.pi("_h00", h00_ty, |builder| {
                    builder.pi("f", nat_type, |builder| {
                        let operation = builder.var("op");
                        let fuel_term = builder.var("f");
                        let nz = builder.c0(core.nat_zero);
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[operation, fuel_term, nz, nz],
                            ),
                            nz,
                        )
                    })
                })
            })
        },
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(
                    two,
                    builder.apps(operation, &[builder.two_zero(), builder.two_zero()]),
                    builder.two_zero(),
                );
                builder.lam("h00", h00_ty, |builder| {
                    let operation = builder.var("op");
                    let h00 = builder.var("h00");
                    let nz = builder.c0(core.nat_zero);
                    let motive = builder.lam("f", nat_type, |builder| {
                        let op1 = builder.shift(operation, 0, 1);
                        let fuel_term = builder.var("f");
                        builder.id(
                            nat_type,
                            builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[op1, fuel_term, nz, nz],
                            ),
                            nz,
                        )
                    });
                    let zero_proof = builder.refl(nat_type, nz);
                    let succ_case = builder.lam("f", nat_type, |builder| {
                        let op1 = builder.shift(operation, 0, 1);
                        let fuel_term = builder.var("f");
                        let current_term = builder.apps(
                            builder.c0(bitwise_ops.nat_bit_op),
                            &[op1, fuel_term, nz, nz],
                        );
                        builder.lam("ih", builder.id(nat_type, current_term, nz), |builder| {
                            let op2 = builder.shift(operation, 0, 2);
                            let h002 = builder.shift(h00, 0, 2);
                            let fuel_term = builder.var("f");
                            let ih = builder.var("ih");
                            let current_term = builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[op2, fuel_term, nz, nz],
                            );
                            let op00 = builder.apps(op2, &[builder.two_zero(), builder.two_zero()]);
                            let f_bit = builder.lam("t", two, |builder| {
                                let target_term = builder.var("t");
                                let cur1 = builder.shift(current_term, 0, 1);
                                builder.app2(bitwise_ops.nat_bit_cons, target_term, cur1)
                            });
                            let e1 =
                                builder.cong(two, nat_type, f_bit, op00, builder.two_zero(), h002);
                            let e2 = builder.cong(
                                nat_type,
                                nat_type,
                                builder.c0(core.nat_double),
                                current_term,
                                nz,
                                ih,
                            );
                            builder.trans(
                                nat_type,
                                builder.app2(bitwise_ops.nat_bit_cons, op00, current_term),
                                builder.app1(core.nat_double, current_term),
                                nz,
                                e1,
                                e2,
                            )
                        })
                    });
                    builder.lam("f", nat_type, |builder| {
                        let fuel_term = builder.var("f");
                        builder.apps(
                            nrec,
                            &[
                                builder.shift(motive, 0, 1),
                                builder.shift(zero_proof, 0, 1),
                                builder.shift(succ_case, 0, 1),
                                fuel_term,
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 16. nat_bit_op_fuel_indep :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(f1 f2 a y : Nat).
    //       NonNeg a <= NonNeg f1 -> NonNeg y <= NonNeg f1 ->
    //       NonNeg a <= NonNeg f2 -> NonNeg y <= NonNeg f2 ->
    //       Id Nat (nat_bit_op op f1 a y) (nat_bit_op op f2 a y)
    #[rustfmt::skip]
    let nat_bit_op_fuel_indep = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.pi("_h00", h00_ty, |builder| {
                    builder.pi("f1", nat_type, |builder| {
                        builder.pi("f2", nat_type, |builder| {
                            builder.pi("a", nat_type, |builder| {
                                builder.pi("y", nat_type, |builder| {
                                    let operation = builder.var("op");
                                    let f1 = builder.var("f1");
                                    let f2 = builder.var("f2");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let na = builder.app1(core.int_nonneg, left_term);
                                    let ny = builder.app1(core.int_nonneg, right_term);
                                    let nf1 = builder.app1(core.int_nonneg, f1);
                                    let nf2 = builder.app1(core.int_nonneg, f2);
                                    let goal = builder.id(
                                        nat_type,
                                        builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, f1, left_term, right_term]),
                                        builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, f2, left_term, right_term]),
                                    );
                                    builder.arrow(
                                        builder.app2(core.int_le, na, nf1),
                                        builder.arrow(
                                            builder.app2(core.int_le, ny, nf1),
                                            builder.arrow(
                                                builder.app2(core.int_le, na, nf2),
                                                builder.arrow(builder.app2(core.int_le, ny, nf2), goal),
                                            ),
                                        ),
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let nz = builder.c0(core.nat_zero);
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.lam("h00", h00_ty, |builder| {
                    let operation = builder.var("op");
                    let motive = builder.lam("f1", nat_type, |builder| {
                        let op1 = builder.shift(operation, 0, 1);
                        builder.pi("f2", nat_type, |builder| {
                            builder.pi("a", nat_type, |builder| {
                                builder.pi("y", nat_type, |builder| {
                                    let op4 = builder.shift(op1, 0, 3);
                                    let f1 = builder.var("f1");
                                    let f2 = builder.var("f2");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let na = builder.app1(core.int_nonneg, left_term);
                                    let ny = builder.app1(core.int_nonneg, right_term);
                                    let nf1 = builder.app1(core.int_nonneg, f1);
                                    let nf2 = builder.app1(core.int_nonneg, f2);
                                    let goal = builder.id(
                                        nat_type,
                                        builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op4, f1, left_term, right_term]),
                                        builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op4, f2, left_term, right_term]),
                                    );
                                    builder.arrow(
                                        builder.app2(core.int_le, na, nf1),
                                        builder.arrow(
                                            builder.app2(core.int_le, ny, nf1),
                                            builder.arrow(
                                                builder.app2(core.int_le, na, nf2),
                                                builder.arrow(builder.app2(core.int_le, ny, nf2), goal),
                                            ),
                                        ),
                                    )
                                })
                            })
                        })
                    });
                    // Base f1 = 0: a = 0, y = 0 -> 0 = nat_bit_op op f2 0 0 = nat_bit_op op f2 a y
                    let z_case = builder.lam("f2", nat_type, |builder| {
                        builder.lam("a", nat_type, |builder| {
                            builder.lam("y", nat_type, |builder| {
                                let ha1_ty = builder.app2(
                                    core.int_le,
                                    builder.app1(core.int_nonneg, builder.var("a")),
                                    builder.c0(core.int_zero),
                                );
                                builder.lam("ha1", ha1_ty, |builder| {
                                    let hy1_ty = builder.app2(
                                        core.int_le,
                                        builder.app1(core.int_nonneg, builder.var("y")),
                                        builder.c0(core.int_zero),
                                    );
                                    builder.lam("hy1", hy1_ty, |builder| {
                                        let ha2_ty = builder.app2(
                                            core.int_le,
                                            builder.app1(core.int_nonneg, builder.var("a")),
                                            builder.app1(core.int_nonneg, builder.var("f2")),
                                        );
                                        builder.lam("_ha2", ha2_ty, |builder| {
                                            let hy2_ty = builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.var("y")),
                                                builder.app1(core.int_nonneg, builder.var("f2")),
                                            );
                                            builder.lam("_hy2", hy2_ty, |builder| {
                                                let operation = builder.var("op");
                                                let h00 = builder.var("h00");
                                                let f2 = builder.var("f2");
                                                let left_term = builder.var("a");
                                                let right_term = builder.var("y");
                                                let ha1 = builder.var("ha1");
                                                let hy1 = builder.var("hy1");
                                                let a0 =
                                                    builder.apps(builder.c0(nat_eq_zero_of_le_zero), &[left_term, ha1]);
                                                let y0 =
                                                    builder.apps(builder.c0(nat_eq_zero_of_le_zero), &[right_term, hy1]);
                                                let rhs_00 =
                                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, f2, nz, nz]);
                                                let rhs_0y =
                                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, f2, nz, right_term]);
                                                let rhs_ay =
                                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[operation, f2, left_term, right_term]);
                                                let e1 = builder.sym(
                                                    nat_type,
                                                    rhs_00,
                                                    nz,
                                                    builder.apps(
                                                        builder.c0(nat_bit_op_zero_zero),
                                                        &[operation, h00, f2],
                                                    ),
                                                );
                                                let f_y = builder.lam("t", nat_type, |builder| {
                                                    let op1 = builder.shift(operation, 0, 1);
                                                    let f21 = builder.shift(f2, 0, 1);
                                                    let target_term = builder.var("t");
                                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op1, f21, nz, target_term])
                                                });
                                                let e2 =
                                                    builder.cong(nat_type, nat_type, f_y, nz, right_term, builder.sym(nat_type, right_term, nz, y0));
                                                let f_a = builder.lam("t", nat_type, |builder| {
                                                    let op1 = builder.shift(operation, 0, 1);
                                                    let f21 = builder.shift(f2, 0, 1);
                                                    let y1 = builder.shift(right_term, 0, 1);
                                                    let target_term = builder.var("t");
                                                    builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op1, f21, target_term, y1])
                                                });
                                                let e3 =
                                                    builder.cong(nat_type, nat_type, f_a, nz, left_term, builder.sym(nat_type, left_term, nz, a0));
                                                let e12 = builder.trans(nat_type, nz, rhs_00, rhs_0y, e1, e2);
                                                builder.trans(nat_type, nz, rhs_0y, rhs_ay, e12, e3)
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    });
                    // Step f1 = S f1': case split on f2
                    let s_case = builder.lam("f1", nat_type, |builder| {
                        let f1 = builder.var("f1");
                        let ih_ty = builder.apps(builder.shift(motive, 0, 1), &[f1]);
                        builder.lam("ih", ih_ty, |builder| {
                            let f1 = builder.var("f1");
                            let sf1 = builder.app1(core.nat_succ, f1);
                            let mot_f2 = builder.lam("f2", nat_type, |builder| {
                                let op3 = builder.shift(operation, 0, 3);
                                let sf1_1 = builder.shift(sf1, 0, 1);
                                builder.pi("a", nat_type, |builder| {
                                    builder.pi("y", nat_type, |builder| {
                                        let op5 = builder.shift(op3, 0, 2);
                                        let sf1_3 = builder.shift(sf1_1, 0, 2);
                                        let f2 = builder.var("f2");
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let na = builder.app1(core.int_nonneg, left_term);
                                        let ny = builder.app1(core.int_nonneg, right_term);
                                        let nsf1 = builder.app1(core.int_nonneg, sf1_3);
                                        let nf2 = builder.app1(core.int_nonneg, f2);
                                        let goal = builder.id(
                                            nat_type,
                                            builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op5, sf1_3, left_term, right_term]),
                                            builder.apps(builder.c0(bitwise_ops.nat_bit_op), &[op5, f2, left_term, right_term]),
                                        );
                                        builder.arrow(
                                            builder.app2(core.int_le, na, nsf1),
                                            builder.arrow(
                                                builder.app2(core.int_le, ny, nsf1),
                                                builder.arrow(
                                                    builder.app2(core.int_le, na, nf2),
                                                    builder.arrow(builder.app2(core.int_le, ny, nf2), goal),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            });
                            // f2 = 0: a = 0, y = 0 -> nat_bit_op op (S f1) a y = nat_bit_op op (S f1) 0 0 = 0
                            let f2_z = builder.lam("a", nat_type, |builder| {
                                builder.lam("y", nat_type, |builder| {
                                    let ha1_ty = builder.app2(
                                        core.int_le,
                                        builder.app1(core.int_nonneg, builder.var("a")),
                                        builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("f1"))),
                                    );
                                    builder.lam("_ha1", ha1_ty, |builder| {
                                        let hy1_ty = builder.app2(
                                            core.int_le,
                                            builder.app1(core.int_nonneg, builder.var("y")),
                                            builder.app1(core.int_nonneg, builder.app1(core.nat_succ, builder.var("f1"))),
                                        );
                                        builder.lam("_hy1", hy1_ty, |builder| {
                                            let ha2_ty = builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.var("a")),
                                                builder.c0(core.int_zero),
                                            );
                                            builder.lam("ha2", ha2_ty, |builder| {
                                                let hy2_ty = builder.app2(
                                                    core.int_le,
                                                    builder.app1(core.int_nonneg, builder.var("y")),
                                                    builder.c0(core.int_zero),
                                                );
                                                builder.lam("hy2", hy2_ty, |builder| {
                                                    let operation = builder.var("op");
                                                    let h00 = builder.var("h00");
                                                    let sf1 = builder.app1(core.nat_succ, builder.var("f1"));
                                                    let left_term = builder.var("a");
                                                    let right_term = builder.var("y");
                                                    let ha2 = builder.var("ha2");
                                                    let hy2 = builder.var("hy2");
                                                    let a0 = builder.apps(
                                                        builder.c0(nat_eq_zero_of_le_zero),
                                                        &[left_term, ha2],
                                                    );
                                                    let y0 = builder.apps(
                                                        builder.c0(nat_eq_zero_of_le_zero),
                                                        &[right_term, hy2],
                                                    );
                                                    let lhs_ay = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, sf1, left_term, right_term],
                                                    );
                                                    let lhs_0y = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, sf1, nz, right_term],
                                                    );
                                                    let lhs_00 = builder.apps(
                                                        builder.c0(bitwise_ops.nat_bit_op),
                                                        &[operation, sf1, nz, nz],
                                                    );
                                                    let f_a = builder.lam("t", nat_type, |builder| {
                                                        let op1 = builder.shift(operation, 0, 1);
                                                        let sf11 = builder.shift(sf1, 0, 1);
                                                        let y1 = builder.shift(right_term, 0, 1);
                                                        let target_term = builder.var("t");
                                                        builder.apps(
                                                            builder.c0(bitwise_ops.nat_bit_op),
                                                            &[op1, sf11, target_term, y1],
                                                        )
                                                    });
                                                    let e1 = builder.cong(nat_type, nat_type, f_a, left_term, nz, a0);
                                                    let f_y = builder.lam("t", nat_type, |builder| {
                                                        let op1 = builder.shift(operation, 0, 1);
                                                        let sf11 = builder.shift(sf1, 0, 1);
                                                        let target_term = builder.var("t");
                                                        builder.apps(
                                                            builder.c0(bitwise_ops.nat_bit_op),
                                                            &[op1, sf11, nz, target_term],
                                                        )
                                                    });
                                                    let e2 = builder.cong(nat_type, nat_type, f_y, right_term, nz, y0);
                                                    let e3 = builder.apps(
                                                        builder.c0(nat_bit_op_zero_zero),
                                                        &[operation, h00, sf1],
                                                    );
                                                    let e12 =
                                                        builder.trans(nat_type, lhs_ay, lhs_0y, lhs_00, e1, e2);
                                                    builder.trans(nat_type, lhs_ay, lhs_00, nz, e12, e3)
                                                })
                                            })
                                        })
                                    })
                                })
                            });
                            // f2 = S f2': apply ih on (f2', half a, half y)
                            let f2_s = builder.lam("f2", nat_type, |builder| {
                                let f2 = builder.var("f2");
                                let ih2_ty = builder.apps(builder.shift(mot_f2, 0, 1), &[f2]);
                                builder.lam("_ih2", ih2_ty, |builder| {
                                    builder.lam("a", nat_type, |builder| {
                                        builder.lam("y", nat_type, |builder| {
                                            let ha1_ty = builder.app2(
                                                core.int_le,
                                                builder.app1(core.int_nonneg, builder.var("a")),
                                                builder.app1(
                                                    core.int_nonneg,
                                                    builder.app1(core.nat_succ, builder.var("f1")),
                                                ),
                                            );
                                            builder.lam("ha1", ha1_ty, |builder| {
                                                let hy1_ty = builder.app2(
                                                    core.int_le,
                                                    builder.app1(core.int_nonneg, builder.var("y")),
                                                    builder.app1(
                                                        core.int_nonneg,
                                                        builder.app1(core.nat_succ, builder.var("f1")),
                                                    ),
                                                );
                                                builder.lam("hy1", hy1_ty, |builder| {
                                                    let ha2_ty = builder.app2(
                                                        core.int_le,
                                                        builder.app1(core.int_nonneg, builder.var("a")),
                                                        builder.app1(
                                                            core.int_nonneg,
                                                            builder.app1(core.nat_succ, builder.var("f2")),
                                                        ),
                                                    );
                                                    builder.lam("ha2", ha2_ty, |builder| {
                                                        let hy2_ty = builder.app2(
                                                            core.int_le,
                                                            builder.app1(core.int_nonneg, builder.var("y")),
                                                            builder.app1(
                                                                core.int_nonneg,
                                                                builder.app1(core.nat_succ, builder.var("f2")),
                                                            ),
                                                        );
                                                        builder.lam("hy2", hy2_ty, |builder| {
                                                            let operation = builder.var("op");
                                                            let f1 = builder.var("f1");
                                                            let f2 = builder.var("f2");
                                                            let left_term = builder.var("a");
                                                            let right_term = builder.var("y");
                                                            let ih_v = builder.var("ih");
                                                            let ha1 = builder.var("ha1");
                                                            let hy1 = builder.var("hy1");
                                                            let ha2 = builder.var("ha2");
                                                            let hy2 = builder.var("hy2");
                                                            let ha = builder.app1(bitwise_ops.nat_half, left_term);
                                                            let hy = builder.app1(bitwise_ops.nat_half, right_term);
                                                            let h_ha1 = builder.apps(
                                                                builder.c0(nat_half_le_pred),
                                                                &[left_term, f1, ha1],
                                                            );
                                                            let h_hy1 = builder.apps(
                                                                builder.c0(nat_half_le_pred),
                                                                &[right_term, f1, hy1],
                                                            );
                                                            let h_ha2 = builder.apps(
                                                                builder.c0(nat_half_le_pred),
                                                                &[left_term, f2, ha2],
                                                            );
                                                            let h_hy2 = builder.apps(
                                                                builder.c0(nat_half_le_pred),
                                                                &[right_term, f2, hy2],
                                                            );
                                                            let hi_eq = builder.apps(
                                                                ih_v,
                                                                &[
                                                                    f2, ha, hy, h_ha1, h_hy1,
                                                                    h_ha2, h_hy2,
                                                                ],
                                                            );
                                                            let bit = builder.apps(
                                                                operation,
                                                                &[
                                                                    builder.app1(bitwise_ops.nat_lsb, left_term),
                                                                    builder.app1(bitwise_ops.nat_lsb, right_term),
                                                                ],
                                                            );
                                                            let f_cons = builder.lam("t", nat_type, |builder| {
                                                                let bit1 = builder.shift(bit, 0, 1);
                                                                let target_term = builder.var("t");
                                                                builder.app2(bitwise_ops.nat_bit_cons, bit1, target_term)
                                                            });
                                                            builder.cong(
                                                                nat_type,
                                                                nat_type,
                                                                f_cons,
                                                                builder.apps(
                                                                    builder.c0(bitwise_ops.nat_bit_op),
                                                                    &[operation, f1, ha, hy],
                                                                ),
                                                                builder.apps(
                                                                    builder.c0(bitwise_ops.nat_bit_op),
                                                                    &[operation, f2, ha, hy],
                                                                ),
                                                                hi_eq,
                                                            )
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            });
                            builder.lam("f2", nat_type, |builder| {
                                let f2 = builder.var("f2");
                                builder.apps(
                                    nrec,
                                    &[
                                        builder.shift(mot_f2, 0, 1),
                                        builder.shift(f2_z, 0, 1),
                                        builder.shift(f2_s, 0, 1),
                                        f2,
                                    ],
                                )
                            })
                        })
                    });
                    builder.lam("f1", nat_type, |builder| {
                        let f1 = builder.var("f1");
                        builder.apps(
                            nrec,
                            &[
                                builder.shift(motive, 0, 1),
                                builder.shift(z_case, 0, 1),
                                builder.shift(s_case, 0, 1),
                                f1,
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 17. Helper: nat_le_add_left : Π(a y : Nat). NonNeg a <= NonNeg (nat_add a y)
    //     and nat_le_add_right : Π(a y : Nat). NonNeg y <= NonNeg (nat_add a y)
    let nat_le_add_left = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, left_term),
                        builder.app1(
                            core.int_nonneg,
                            builder.app2(core.nat_add, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_nonneg, left_term);
                    let nay = builder.app1(
                        core.int_nonneg,
                        builder.app2(core.nat_add, left_term, right_term),
                    );
                    let eq = builder.app2(order_laws.int_add_nonneg_add, left_term, right_term);
                    builder.ascribe(
                        builder.app2(core.int_le, na, nay),
                        builder.pair(right_term, eq),
                    )
                })
            })
        },
    )?;

    let nat_le_add_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.app2(
                        core.int_le,
                        builder.app1(core.int_nonneg, right_term),
                        builder.app1(
                            core.int_nonneg,
                            builder.app2(core.nat_add, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_nonneg, left_term);
                    let ny = builder.app1(core.int_nonneg, right_term);
                    let nay = builder.app1(
                        core.int_nonneg,
                        builder.app2(core.nat_add, left_term, right_term),
                    );
                    let eq = builder.trans(
                        int_type,
                        builder.app2(core.int_add, ny, na),
                        builder.app2(core.int_add, na, ny),
                        nay,
                        builder.app2(order_laws.int_add_comm, ny, na),
                        builder.app2(order_laws.int_add_nonneg_add, left_term, right_term),
                    );
                    builder.ascribe(
                        builder.app2(core.int_le, ny, nay),
                        builder.pair(left_term, eq),
                    )
                })
            })
        },
    )?;

    // 18. nat_bit_op_unfold :
    //     Π(op). Id Two (op 0 0) 0 -> Π(a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add a y) a y)
    //              (nat_bit_cons (op (nat_lsb a) (nat_lsb y))
    //                            (nat_bit_op op (nat_add (nat_half a) (nat_half y)) (nat_half a) (nat_half y)))
    let nat_bit_op_unfold = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(
                    two,
                    builder.apps(operation, &[builder.two_zero(), builder.two_zero()]),
                    builder.two_zero(),
                );
                builder.pi("_h00", h00_ty, |builder| {
                    builder.pi("a", nat_type, |builder| {
                        builder.pi("y", nat_type, |builder| {
                            let operation = builder.var("op");
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.app1(bitwise_ops.nat_half, left_term);
                            let hy = builder.app1(bitwise_ops.nat_half, right_term);
                            let lhs = builder.apps(
                                builder.c0(bitwise_ops.nat_bit_op),
                                &[
                                    operation,
                                    builder.app2(core.nat_add, left_term, right_term),
                                    left_term,
                                    right_term,
                                ],
                            );
                            let rhs = builder.app2(
                                bitwise_ops.nat_bit_cons,
                                builder.apps(
                                    operation,
                                    &[
                                        builder.app1(bitwise_ops.nat_lsb, left_term),
                                        builder.app1(bitwise_ops.nat_lsb, right_term),
                                    ],
                                ),
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[operation, builder.app2(core.nat_add, ha, hy), ha, hy],
                                ),
                            );
                            builder.id(nat_type, lhs, rhs)
                        })
                    })
                })
            })
        },
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(
                    two,
                    builder.apps(operation, &[builder.two_zero(), builder.two_zero()]),
                    builder.two_zero(),
                );
                builder.lam("h00", h00_ty, |builder| {
                    builder.lam("a", nat_type, |builder| {
                        builder.lam("y", nat_type, |builder| {
                            let operation = builder.var("op");
                            let h00 = builder.var("h00");
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let fuel_sum = builder.app2(core.nat_add, left_term, right_term);
                            let sf = builder.app1(core.nat_succ, fuel_sum);
                            let ha = builder.app1(bitwise_ops.nat_half, left_term);
                            let hy = builder.app1(bitwise_ops.nat_half, right_term);
                            let hf = builder.app2(core.nat_add, ha, hy);
                            let na = builder.app1(core.int_nonneg, left_term);
                            let ny = builder.app1(core.int_nonneg, right_term);
                            let nf = builder.app1(core.int_nonneg, fuel_sum);
                            let nsf = builder.app1(core.int_nonneg, sf);
                            let nha = builder.app1(core.int_nonneg, ha);
                            let nhy = builder.app1(core.int_nonneg, hy);
                            let a_le_f = builder.app2(nat_le_add_left, left_term, right_term);
                            let y_le_f = builder.app2(nat_le_add_right, left_term, right_term);
                            let f_le_sf = builder.app1(nat_le_succ_self, fuel_sum);
                            let a_le_sf = builder.apps(
                                builder.c0(order_laws.int_le_trans),
                                &[na, nf, nsf, a_le_f, f_le_sf],
                            );
                            let y_le_sf = builder.apps(
                                builder.c0(order_laws.int_le_trans),
                                &[ny, nf, nsf, y_le_f, f_le_sf],
                            );
                            // Step 1: fuel f -> S f
                            let e1 = builder.apps(
                                builder.c0(nat_bit_op_fuel_indep),
                                &[
                                    operation, h00, fuel_sum, sf, left_term, right_term, a_le_f,
                                    y_le_f, a_le_sf, y_le_sf,
                                ],
                            );
                            // Step 2: inside S f, fuel f -> hf on (ha, hy)
                            let ha_le_f = builder.apps(
                                builder.c0(order_laws.int_le_trans),
                                &[
                                    nha,
                                    na,
                                    nf,
                                    builder.app1(nat_half_le_self, left_term),
                                    a_le_f,
                                ],
                            );
                            let hy_le_f = builder.apps(
                                builder.c0(order_laws.int_le_trans),
                                &[
                                    nhy,
                                    ny,
                                    nf,
                                    builder.app1(nat_half_le_self, right_term),
                                    y_le_f,
                                ],
                            );
                            let ha_le_hf = builder.app2(nat_le_add_left, ha, hy);
                            let hy_le_hf = builder.app2(nat_le_add_right, ha, hy);
                            let hi_eq = builder.apps(
                                builder.c0(nat_bit_op_fuel_indep),
                                &[
                                    operation, h00, fuel_sum, hf, ha, hy, ha_le_f, hy_le_f,
                                    ha_le_hf, hy_le_hf,
                                ],
                            );
                            let bit = builder.apps(
                                operation,
                                &[
                                    builder.app1(bitwise_ops.nat_lsb, left_term),
                                    builder.app1(bitwise_ops.nat_lsb, right_term),
                                ],
                            );
                            let f_cons = builder.lam("t", nat_type, |builder| {
                                let bit1 = builder.shift(bit, 0, 1);
                                let target_term = builder.var("t");
                                builder.app2(bitwise_ops.nat_bit_cons, bit1, target_term)
                            });
                            let e2 = builder.cong(
                                nat_type,
                                nat_type,
                                f_cons,
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[operation, fuel_sum, ha, hy],
                                ),
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[operation, hf, ha, hy],
                                ),
                                hi_eq,
                            );
                            builder.trans(
                                nat_type,
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[operation, fuel_sum, left_term, right_term],
                                ),
                                builder.apps(
                                    builder.c0(bitwise_ops.nat_bit_op),
                                    &[operation, sf, left_term, right_term],
                                ),
                                builder.app2(
                                    bitwise_ops.nat_bit_cons,
                                    bit,
                                    builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, hf, ha, hy],
                                    ),
                                ),
                                e1,
                                e2,
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 19. nat_bit_op_step_cons :
    //     Π(op). Id Two (op 0 0) 0 -> Π(ba bb : Two) (a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add (bit_cons ba a) (bit_cons bb y)) (bit_cons ba a) (bit_cons bb y))
    //              (bit_cons (op ba bb) (nat_bit_op op (nat_add a y) a y))
    #[rustfmt::skip]
    let nat_bit_op_step_cons = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.pi("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.pi("_h00", h00_ty, |builder| {
                    builder.pi("ba", two, |builder| {
                        builder.pi("bb", two, |builder| {
                            builder.pi("a", nat_type, |builder| {
                                builder.pi("y", nat_type, |builder| {
                                    let operation = builder.var("op");
                                    let ba = builder.var("ba");
                                    let bb = builder.var("bb");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let ca = builder.app2(bitwise_ops.nat_bit_cons, ba, left_term);
                                    let cy = builder.app2(bitwise_ops.nat_bit_cons, bb, right_term);
                                    let lhs = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, builder.app2(core.nat_add, ca, cy), ca, cy],
                                    );
                                    let rhs = builder.app2(
                                        bitwise_ops.nat_bit_cons,
                                        builder.apps(operation, &[ba, bb]),
                                        builder.apps(
                                            builder.c0(bitwise_ops.nat_bit_op),
                                            &[operation, builder.app2(core.nat_add, left_term, right_term), left_term, right_term],
                                        ),
                                    );
                                    builder.id(nat_type, lhs, rhs)
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            builder.lam("op", op_ty, |builder| {
                let operation = builder.var("op");
                let h00_ty = builder.id(two, builder.apps(operation, &[builder.two_zero(), builder.two_zero()]), builder.two_zero());
                builder.lam("h00", h00_ty, |builder| {
                    builder.lam("ba", two, |builder| {
                        builder.lam("bb", two, |builder| {
                            builder.lam("a", nat_type, |builder| {
                                builder.lam("y", nat_type, |builder| {
                                    let operation = builder.var("op");
                                    let h00 = builder.var("h00");
                                    let ba = builder.var("ba");
                                    let bb = builder.var("bb");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let ca = builder.app2(bitwise_ops.nat_bit_cons, ba, left_term);
                                    let cy = builder.app2(bitwise_ops.nat_bit_cons, bb, right_term);
                                    let lca = builder.app1(bitwise_ops.nat_lsb, ca);
                                    let lcy = builder.app1(bitwise_ops.nat_lsb, cy);
                                    let hca = builder.app1(bitwise_ops.nat_half, ca);
                                    let hcy = builder.app1(bitwise_ops.nat_half, cy);
                                    let e_unfold =
                                        builder.apps(builder.c0(nat_bit_op_unfold), &[operation, h00, ca, cy]);
                                    let e_la = builder.app2(nat_lsb_bit_cons, ba, left_term);
                                    let e_ly = builder.app2(nat_lsb_bit_cons, bb, right_term);
                                    let e_ha = builder.app2(nat_half_bit_cons, ba, left_term);
                                    let e_hy = builder.app2(nat_half_bit_cons, bb, right_term);
                                    let hi_h = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, builder.app2(core.nat_add, hca, hcy), hca, hcy],
                                    );
                                    let hi_ay = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, builder.app2(core.nat_add, left_term, right_term), left_term, right_term],
                                    );
                                    let hi_a_hcy = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, builder.app2(core.nat_add, left_term, hcy), left_term, hcy],
                                    );
                                    let e_b1 = builder.cong(
                                        two,
                                        nat_type,
                                        builder.lam("t", two, |builder| {
                                            let op1 = builder.shift(operation, 0, 1);
                                            let lcy1 = builder.shift(lcy, 0, 1);
                                            let hi_h1 = builder.shift(hi_h, 0, 1);
                                            let target_term = builder.var("t");
                                            builder.app2(bitwise_ops.nat_bit_cons, builder.apps(op1, &[target_term, lcy1]), hi_h1)
                                        }),
                                        lca,
                                        ba,
                                        e_la,
                                    );
                                    let e_b2 = builder.cong(
                                        two,
                                        nat_type,
                                        builder.lam("t", two, |builder| {
                                            let op1 = builder.shift(operation, 0, 1);
                                            let ba1 = builder.shift(ba, 0, 1);
                                            let hi_h1 = builder.shift(hi_h, 0, 1);
                                            let target_term = builder.var("t");
                                            builder.app2(bitwise_ops.nat_bit_cons, builder.apps(op1, &[ba1, target_term]), hi_h1)
                                        }),
                                        lcy,
                                        bb,
                                        e_ly,
                                    );
                                    let bit = builder.apps(operation, &[ba, bb]);
                                    let e_h1 = builder.cong(
                                        nat_type,
                                        nat_type,
                                        builder.lam("t", nat_type, |builder| {
                                            let op1 = builder.shift(operation, 0, 1);
                                            let bit1 = builder.shift(bit, 0, 1);
                                            let hcy1 = builder.shift(hcy, 0, 1);
                                            let target_term = builder.var("t");
                                            builder.app2(
                                                bitwise_ops.nat_bit_cons,
                                                bit1,
                                                builder.apps(
                                                    builder.c0(bitwise_ops.nat_bit_op),
                                                    &[op1, builder.app2(core.nat_add, target_term, hcy1), target_term, hcy1],
                                                ),
                                            )
                                        }),
                                        hca,
                                        left_term,
                                        e_ha,
                                    );
                                    let e_h2 = builder.cong(
                                        nat_type,
                                        nat_type,
                                        builder.lam("t", nat_type, |builder| {
                                            let op1 = builder.shift(operation, 0, 1);
                                            let bit1 = builder.shift(bit, 0, 1);
                                            let a1 = builder.shift(left_term, 0, 1);
                                            let target_term = builder.var("t");
                                            builder.app2(
                                                bitwise_ops.nat_bit_cons,
                                                bit1,
                                                builder.apps(
                                                    builder.c0(bitwise_ops.nat_bit_op),
                                                    &[op1, builder.app2(core.nat_add, a1, target_term), a1, target_term],
                                                ),
                                            )
                                        }),
                                        hcy,
                                        right_term,
                                        e_hy,
                                    );
                                    let lhs = builder.apps(
                                        builder.c0(bitwise_ops.nat_bit_op),
                                        &[operation, builder.app2(core.nat_add, ca, cy), ca, cy],
                                    );
                                    let s1 = builder.app2(bitwise_ops.nat_bit_cons, builder.apps(operation, &[lca, lcy]), hi_h);
                                    let s2 = builder.app2(bitwise_ops.nat_bit_cons, builder.apps(operation, &[ba, lcy]), hi_h);
                                    let s3 = builder.app2(bitwise_ops.nat_bit_cons, bit, hi_h);
                                    let s4 = builder.app2(bitwise_ops.nat_bit_cons, bit, hi_a_hcy);
                                    let s5 = builder.app2(bitwise_ops.nat_bit_cons, bit, hi_ay);
                                    let t1 = builder.trans(nat_type, lhs, s1, s2, e_unfold, e_b1);
                                    let t2 = builder.trans(nat_type, lhs, s2, s3, t1, e_b2);
                                    let t3 = builder.trans(nat_type, lhs, s3, s4, t2, e_h1);
                                    builder.trans(nat_type, lhs, s4, s5, t3, e_h2)
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;
    Some(NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_left,
        nat_le_add_right,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
    })
}

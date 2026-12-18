// Emits `int_clamp_nonneg`, `int_clamp_range`, and their order, identity, and
// monotonicity theorems (`IntegerClampLaws`).

use super::*;

pub(super) fn emit_clamp_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
) -> Option<IntegerClampLaws> {
    // 1. int_clamp_nonneg : Int -> Int
    //    int_clamp_nonneg (NonNeg n) = NonNeg n
    //    int_clamp_nonneg (NegSucc _) = int_zero
    let int_clamp_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, i)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("_", i, |_| i);
            let nonneg = b.lam("k", n, |b| b.app1(c.int_nonneg, b.var("k")));
            let negsucc = b.lam("_k", n, |b| b.c0(c.int_zero));
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 2. int_clamp_nonneg_nonneg : Π(x : Int). int_le int_zero (int_clamp_nonneg x)
    let int_clamp_nonneg_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let z = b.c0(c.int_zero);
                let cx = b.app1(int_clamp_nonneg, b.var("x"));
                b.app2(c.int_le, z, cx)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("x", i, |b| {
                let z = b.c0(c.int_zero);
                let cx = b.app1(int_clamp_nonneg, b.var("x"));
                b.app2(c.int_le, z, cx)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let nk = b.app1(c.int_nonneg, k);
                let eq = b.app1(o.int_add_zero_left, nk);
                b.ascribe(b.app2(c.int_le, z, nk), b.pair(k, eq))
            });
            let negsucc = b.lam("_k", n, |b| {
                let z = b.c0(c.int_zero);
                b.app1(o.int_le_refl, z)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 3. int_clamp_nonneg_of_nonneg : Π(x : Int). int_le int_zero x -> Id Int (int_clamp_nonneg x) x
    let int_clamp_nonneg_of_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_le, z, x);
                let cx = b.app1(int_clamp_nonneg, x);
                b.arrow(h_ty, b.id(i, cx, x))
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec0 = b.c_level(c.int_rec, 0);
            let irec1 = b.c_level(c.int_rec, 1);
            let motive = b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_le, z, x);
                let cx = b.app1(int_clamp_nonneg, x);
                b.arrow(h_ty, b.id(i, cx, x))
            });
            let nonneg = b.lam("k", n, |b| {
                let nk = b.app1(c.int_nonneg, b.var("k"));
                let z = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_le, z, nk);
                b.lam("_h", h_ty, |b| {
                    let nk = b.app1(c.int_nonneg, b.var("k"));
                    b.refl(i, nk)
                })
            });
            let negsucc = b.lam("k", n, |b| {
                let nk = b.app1(c.int_negsucc, b.var("k"));
                let z = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_le, z, nk);
                b.lam("h", h_ty, |b| {
                    let nk = b.app1(c.int_negsucc, b.var("k"));
                    let z = b.c0(c.int_zero);
                    let h = b.var("h");
                    let d = b.fst(h);
                    let e = b.snd(h);
                    let nd = b.app1(c.int_nonneg, d);
                    let z_plus_nd = b.app2(c.int_add, z, nd);
                    let z_eq = b.app1(o.int_add_zero_left, nd);
                    let nd_eq_z = b.sym(i, z_plus_nd, nd, z_eq);
                    let nd_eq_nk = b.trans(i, nd, z_plus_nd, nk, nd_eq_z, e);
                    let empty = b.empty();
                    let box_empty = b.boxed(empty);
                    let disc_motive = b.lam("_", i, |b| b.type_n(0));
                    let disc_nonneg = b.lam("_m", n, |b| b.two());
                    let disc_negsucc = b.lam("_m", n, |_| box_empty);
                    let id_motive = b.lam("w", i, |b| {
                        let w = b.var("w");
                        let nd = b.app1(c.int_nonneg, b.fst(b.var("h")));
                        let p_ty = b.id(i, nd, w);
                        b.lam("_p", p_ty, |b| {
                            let w = b.var("w");
                            b.apps(irec1, &[disc_motive, disc_nonneg, disc_negsucc, w])
                        })
                    });
                    let boxed_absurd = b.id_elim(id_motive, b.two_zero(), nk, nd_eq_nk);
                    let box_motive = b.lam("_bx", box_empty, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        b.id(i, z, nk)
                    });
                    let box_body = b.lam("e", empty, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        b.empty_elim(b.id(i, z, nk), b.var("e"))
                    });
                    b.box_elim(box_motive, box_body, boxed_absurd)
                })
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec0, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 4. int_le_clamp_nonneg : Π(x : Int). int_le x (int_clamp_nonneg x)
    let int_le_clamp_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let cx = b.app1(int_clamp_nonneg, x);
                b.app2(c.int_le, x, cx)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("x", i, |b| {
                let x = b.var("x");
                let cx = b.app1(int_clamp_nonneg, x);
                b.app2(c.int_le, x, cx)
            });
            let nonneg = b.lam("k", n, |b| {
                let nk = b.app1(c.int_nonneg, b.var("k"));
                b.app1(o.int_le_refl, nk)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let sk = b.app1(c.nat_succ, k);
                let nk = b.app1(c.int_negsucc, k);
                // `int_neg (NegSucc k)` reduces definitionally to `NonNeg (Succ k)`.
                let eq = b.app1(o.int_add_neg_right, nk);
                b.ascribe(b.app2(c.int_le, nk, z), b.pair(sk, eq))
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 5. int_clamp_nonneg_le_of_le : Π(a y : Int). int_le a y -> int_le int_zero y -> int_le (int_clamp_nonneg a) y
    let int_clamp_nonneg_le_of_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let z = b.c0(c.int_zero);
                    let h1 = b.app2(c.int_le, a, y);
                    let h2 = b.app2(c.int_le, z, y);
                    let ca = b.app1(int_clamp_nonneg, a);
                    let concl = b.app2(c.int_le, ca, y);
                    b.arrow(h1, b.arrow(h2, concl))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let z = b.c0(c.int_zero);
                        let h1 = b.app2(c.int_le, x, y);
                        let h2 = b.app2(c.int_le, z, y);
                        let cx = b.app1(int_clamp_nonneg, x);
                        let concl = b.app2(c.int_le, cx, y);
                        b.arrow(h1, b.arrow(h2, concl))
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_nonneg, b.var("k"));
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_le, nk, y);
                        b.lam("h1", h1_ty, |b| {
                            let z = b.c0(c.int_zero);
                            let h2_ty = b.app2(c.int_le, z, b.var("y"));
                            b.lam("_h2", h2_ty, |b| b.var("h1"))
                        })
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_le, nk, y);
                        b.lam("_h1", h1_ty, |b| {
                            let z = b.c0(c.int_zero);
                            let h2_ty = b.app2(c.int_le, z, b.var("y"));
                            b.lam("h2", h2_ty, |b| b.var("h2"))
                        })
                    });
                    let a = b.var("a");
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 6. int_clamp_nonneg_lt_of_lt : Π(a y : Int). int_lt a y -> int_lt int_zero y -> int_lt (int_clamp_nonneg a) y
    let int_clamp_nonneg_lt_of_lt = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let z = b.c0(c.int_zero);
                    let h1 = b.app2(c.int_lt, a, y);
                    let h2 = b.app2(c.int_lt, z, y);
                    let ca = b.app1(int_clamp_nonneg, a);
                    let concl = b.app2(c.int_lt, ca, y);
                    b.arrow(h1, b.arrow(h2, concl))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let z = b.c0(c.int_zero);
                        let h1 = b.app2(c.int_lt, x, y);
                        let h2 = b.app2(c.int_lt, z, y);
                        let cx = b.app1(int_clamp_nonneg, x);
                        let concl = b.app2(c.int_lt, cx, y);
                        b.arrow(h1, b.arrow(h2, concl))
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_nonneg, b.var("k"));
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_lt, nk, y);
                        b.lam("h1", h1_ty, |b| {
                            let z = b.c0(c.int_zero);
                            let h2_ty = b.app2(c.int_lt, z, b.var("y"));
                            b.lam("_h2", h2_ty, |b| b.var("h1"))
                        })
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_lt, nk, y);
                        b.lam("_h1", h1_ty, |b| {
                            let z = b.c0(c.int_zero);
                            let h2_ty = b.app2(c.int_lt, z, b.var("y"));
                            b.lam("h2", h2_ty, |b| b.var("h2"))
                        })
                    });
                    let a = b.var("a");
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 7. int_sub_lt_monotone_antitone_left :
    //    Π(m1 m2 b1 b2 : Int). int_lt m1 m2 -> int_le b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("m1", i, |b| {
                b.pi("m2", i, |b| {
                    b.pi("b1", i, |b| {
                        b.pi("b2", i, |b| {
                            let m1 = b.var("m1");
                            let m2 = b.var("m2");
                            let b1 = b.var("b1");
                            let b2 = b.var("b2");
                            let h1 = b.app2(c.int_lt, m1, m2);
                            let h2 = b.app2(c.int_le, b2, b1);
                            let lhs = b.app2(c.int_sub, m1, b1);
                            let rhs = b.app2(c.int_sub, m2, b2);
                            let concl = b.app2(c.int_lt, lhs, rhs);
                            b.arrow(h1, b.arrow(h2, concl))
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("m1", i, |b| {
                b.lam("m2", i, |b| {
                    b.lam("b1", i, |b| {
                        b.lam("b2", i, |b| {
                            let h1_ty = b.app2(c.int_lt, b.var("m1"), b.var("m2"));
                            b.lam("h1", h1_ty, |b| {
                                let h2_ty = b.app2(c.int_le, b.var("b2"), b.var("b1"));
                                b.lam("h2", h2_ty, |b| {
                                    let m1 = b.var("m1");
                                    let m2 = b.var("m2");
                                    let b1 = b.var("b1");
                                    let b2 = b.var("b2");
                                    let h1 = b.var("h1");
                                    let h2 = b.var("h2");
                                    let one = b.c0(c.int_one);
                                    let m1_1 = b.app2(c.int_add, m1, one);
                                    let le_m = b.apps(b.c0(o.int_lt_to_add_one_le), &[m1, m2, h1]);
                                    // `(m1 + 1) - b1 <= m2 - b2`
                                    let le_sub = b.apps(
                                        b.c0(o.int_sub_monotone_antitone),
                                        &[m1_1, m2, b1, b2, le_m, h2],
                                    );
                                    // Show `(m1 + 1) - b1 = (m1 - b1) + 1`:
                                    // `(m1 + 1) + (-b1) = m1 + (1 + (-b1)) = m1 + ((-b1) + 1) = (m1 + (-b1)) + 1`.
                                    let nb1 = b.app1(c.int_neg, b1);
                                    let lhs = b.app2(c.int_sub, m1_1, b1);
                                    let mid1 = b.app2(c.int_add, m1, b.app2(c.int_add, one, nb1));
                                    let mid2 = b.app2(c.int_add, m1, b.app2(c.int_add, nb1, one));
                                    let sub_m1_b1 = b.app2(c.int_sub, m1, b1);
                                    let target = b.app2(c.int_add, sub_m1_b1, one);
                                    let p1 = b.apps(b.c0(o.int_add_assoc), &[m1, one, nb1]);
                                    let add_m1 = b.lam("_w", i, |b| {
                                        b.app2(c.int_add, b.var("m1"), b.var("_w"))
                                    });
                                    let p2 = b.cong(
                                        i,
                                        i,
                                        add_m1,
                                        b.app2(c.int_add, one, nb1),
                                        b.app2(c.int_add, nb1, one),
                                        b.apps(b.c0(o.int_add_comm), &[one, nb1]),
                                    );
                                    let p3 = b.sym(
                                        i,
                                        target,
                                        mid2,
                                        b.apps(b.c0(o.int_add_assoc), &[m1, nb1, one]),
                                    );
                                    let p12 = b.trans(i, lhs, mid1, mid2, p1, p2);
                                    let eq = b.trans(i, lhs, mid2, target, p12, p3);
                                    let rhs = b.app2(c.int_sub, m2, b2);
                                    let le_target = b.apps(
                                        b.c0(o.int_le_subst_left),
                                        &[lhs, target, rhs, eq, le_sub],
                                    );
                                    b.apps(
                                        b.c0(o.int_add_one_le_to_lt),
                                        &[sub_m1_b1, rhs, le_target],
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 8. int_sub_lt_monotone_antitone_right :
    //    Π(m1 m2 b1 b2 : Int). int_le m1 m2 -> int_lt b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("m1", i, |b| {
                b.pi("m2", i, |b| {
                    b.pi("b1", i, |b| {
                        b.pi("b2", i, |b| {
                            let m1 = b.var("m1");
                            let m2 = b.var("m2");
                            let b1 = b.var("b1");
                            let b2 = b.var("b2");
                            let h1 = b.app2(c.int_le, m1, m2);
                            let h2 = b.app2(c.int_lt, b2, b1);
                            let lhs = b.app2(c.int_sub, m1, b1);
                            let rhs = b.app2(c.int_sub, m2, b2);
                            let concl = b.app2(c.int_lt, lhs, rhs);
                            b.arrow(h1, b.arrow(h2, concl))
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("m1", i, |b| {
                b.lam("m2", i, |b| {
                    b.lam("b1", i, |b| {
                        b.lam("b2", i, |b| {
                            let h1_ty = b.app2(c.int_le, b.var("m1"), b.var("m2"));
                            b.lam("h1", h1_ty, |b| {
                                let h2_ty = b.app2(c.int_lt, b.var("b2"), b.var("b1"));
                                b.lam("h2", h2_ty, |b| {
                                    let m1 = b.var("m1");
                                    let m2 = b.var("m2");
                                    let b1 = b.var("b1");
                                    let b2 = b.var("b2");
                                    let h1 = b.var("h1");
                                    let h2 = b.var("h2");
                                    let b1_refl = b.app1(o.int_le_refl, b1);
                                    let step1 = b.apps(
                                        b.c0(o.int_sub_monotone_antitone),
                                        &[m1, m2, b1, b1, h1, b1_refl],
                                    );
                                    let step2 = b.apps(b.c0(o.int_sub_antitone), &[m2, b2, b1, h2]);
                                    let lhs = b.app2(c.int_sub, m1, b1);
                                    let mid = b.app2(c.int_sub, m2, b1);
                                    let rhs = b.app2(c.int_sub, m2, b2);
                                    b.apps(b.c0(o.int_le_lt_trans), &[lhs, mid, rhs, step1, step2])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 9. int_lt_to_sub_pos : Π(b m : Int). int_lt b m -> int_lt int_zero (m - b)
    let int_lt_to_sub_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("m", i, |b| {
                    let bv = b.var("b");
                    let mv = b.var("m");
                    let z = b.c0(c.int_zero);
                    let h = b.app2(c.int_lt, bv, mv);
                    let diff = b.app2(c.int_sub, mv, bv);
                    b.arrow(h, b.app2(c.int_lt, z, diff))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("m", i, |b| {
                    let bv = b.var("b");
                    let mv = b.var("m");
                    let h_ty = b.app2(c.int_lt, bv, mv);
                    b.lam("h", h_ty, |b| {
                        let bv = b.var("b");
                        let mv = b.var("m");
                        let h = b.var("h");
                        let z = b.c0(c.int_zero);
                        let b_refl = b.app1(o.int_le_refl, bv);
                        let bb_lt_mb = b.apps(
                            b.c0(int_sub_lt_monotone_antitone_left),
                            &[bv, mv, bv, bv, h, b_refl],
                        );
                        let bb = b.app2(c.int_sub, bv, bv);
                        let mb = b.app2(c.int_sub, mv, bv);
                        let bb_eq_z = b.app1(o.int_sub_self_zero, bv);
                        b.apps(b.c0(o.int_lt_subst_left), &[bb, z, mb, bb_eq_z, bb_lt_mb])
                    })
                })
            })
        },
    )?;

    // 10. int_clamp_nonneg_of_le_zero : Π(x : Int). int_le x int_zero -> Id Int (int_clamp_nonneg x) int_zero
    let int_clamp_nonneg_of_le_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let cx = b.app1(int_clamp_nonneg, x);
                b.arrow(b.app2(c.int_le, x, z), b.id(i, cx, z))
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_le, x, z);
                b.lam("h", h_ty, |b| {
                    let x = b.var("x");
                    let z = b.c0(c.int_zero);
                    let h = b.var("h");
                    let cx = b.app1(int_clamp_nonneg, x);
                    let z_le_z = b.app1(o.int_le_refl, z);
                    let cx_le_z = b.apps(b.c0(int_clamp_nonneg_le_of_le), &[x, z, h, z_le_z]);
                    let z_le_cx = b.app1(int_clamp_nonneg_nonneg, x);
                    b.apps(b.c0(o.int_le_antisym), &[cx, z, cx_le_z, z_le_cx])
                })
            })
        },
    )?;

    // 11. int_clamp_nonneg_mono : Π(x y : Int). int_le x y -> int_le (int_clamp_nonneg x) (int_clamp_nonneg y)
    let int_clamp_nonneg_mono = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cx = b.app1(int_clamp_nonneg, x);
                    let cy = b.app1(int_clamp_nonneg, y);
                    b.arrow(b.app2(c.int_le, x, y), b.app2(c.int_le, cx, cy))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_le, x, y);
                    b.lam("h", h_ty, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let cy = b.app1(int_clamp_nonneg, y);
                        let y_le_cy = b.app1(int_le_clamp_nonneg, y);
                        let x_le_cy = b.apps(b.c0(o.int_le_trans), &[x, y, cy, h, y_le_cy]);
                        let z_le_cy = b.app1(int_clamp_nonneg_nonneg, y);
                        b.apps(b.c0(int_clamp_nonneg_le_of_le), &[x, cy, x_le_cy, z_le_cy])
                    })
                })
            })
        },
    )?;

    // 12. int_clamp_range : Int -> Int -> Int -> Int
    //     int_clamp_range lo hi x = hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo)))
    let int_clamp_range = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, b.arrow(i, i)))
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("hi", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let hi = b.var("hi");
                        let x = b.var("x");
                        let x_sub_lo = b.app2(c.int_sub, x, lo);
                        let lo_clamped = b.app2(c.int_add, lo, b.app1(int_clamp_nonneg, x_sub_lo));
                        let hi_sub = b.app2(c.int_sub, hi, lo_clamped);
                        b.app2(c.int_sub, hi, b.app1(int_clamp_nonneg, hi_sub))
                    })
                })
            })
        },
    )?;

    // 12b. int_clamp_range_def_eq : Π(lo hi x : Int). Id Int (int_clamp_range lo hi x) (hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo))))
    let int_clamp_range_def_eq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("lo", i, |b| {
                b.pi("hi", i, |b| {
                    b.pi("x", i, |b| {
                        let lo = b.var("lo");
                        let hi = b.var("hi");
                        let x = b.var("x");
                        let lhs = b.apps(b.c0(int_clamp_range), &[lo, hi, x]);
                        let x_sub_lo = b.app2(c.int_sub, x, lo);
                        let lo_clamped = b.app2(c.int_add, lo, b.app1(int_clamp_nonneg, x_sub_lo));
                        let hi_sub = b.app2(c.int_sub, hi, lo_clamped);
                        let rhs = b.app2(c.int_sub, hi, b.app1(int_clamp_nonneg, hi_sub));
                        b.id(i, lhs, rhs)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("hi", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let hi = b.var("hi");
                        let x = b.var("x");
                        let lhs = b.apps(b.c0(int_clamp_range), &[lo, hi, x]);
                        b.refl(i, lhs)
                    })
                })
            })
        },
    )?;

    // 13. int_clamp_range_mono : Π(lo hi x y : Int). int_le x y -> int_le (int_clamp_range lo hi x) (int_clamp_range lo hi y)
    let int_clamp_range_mono = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("lo", i, |b| {
                b.pi("hi", i, |b| {
                    b.pi("x", i, |b| {
                        b.pi("y", i, |b| {
                            let lo = b.var("lo");
                            let hi = b.var("hi");
                            let x = b.var("x");
                            let y = b.var("y");
                            let cx = b.apps(b.c0(int_clamp_range), &[lo, hi, x]);
                            let cy = b.apps(b.c0(int_clamp_range), &[lo, hi, y]);
                            b.arrow(b.app2(c.int_le, x, y), b.app2(c.int_le, cx, cy))
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("hi", i, |b| {
                    b.lam("x", i, |b| {
                        b.lam("y", i, |b| {
                            let x = b.var("x");
                            let y = b.var("y");
                            let h_ty = b.app2(c.int_le, x, y);
                            b.lam("h", h_ty, |b| {
                                let lo = b.var("lo");
                                let hi = b.var("hi");
                                let x = b.var("x");
                                let y = b.var("y");
                                let h = b.var("h");
                                let lo_refl = b.app1(o.int_le_refl, lo);
                                let hi_refl = b.app1(o.int_le_refl, hi);
                                let x_lo = b.app2(c.int_sub, x, lo);
                                let y_lo = b.app2(c.int_sub, y, lo);
                                let h1 = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[x, y, lo, lo, h, lo_refl],
                                );
                                let cx_lo = b.app1(int_clamp_nonneg, x_lo);
                                let cy_lo = b.app1(int_clamp_nonneg, y_lo);
                                let h2 = b.apps(b.c0(int_clamp_nonneg_mono), &[x_lo, y_lo, h1]);
                                let ax = b.app2(c.int_add, lo, cx_lo);
                                let ay = b.app2(c.int_add, lo, cy_lo);
                                let h3 = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[lo, lo, cx_lo, cy_lo, lo_refl, h2],
                                );
                                let hy = b.app2(c.int_sub, hi, ay);
                                let hx = b.app2(c.int_sub, hi, ax);
                                let h4 = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[hi, hi, ay, ax, hi_refl, h3],
                                );
                                let chy = b.app1(int_clamp_nonneg, hy);
                                let chx = b.app1(int_clamp_nonneg, hx);
                                let h5 = b.apps(b.c0(int_clamp_nonneg_mono), &[hy, hx, h4]);
                                b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[hi, hi, chx, chy, hi_refl, h5],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 14. int_sub_def_eq : Π(a b : Int). Id Int (int_sub a b) (int_add a (int_neg b))
    let int_sub_def_eq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let lhs = b.app2(c.int_sub, a, bv);
                    let rhs = b.app2(c.int_add, a, b.app1(c.int_neg, bv));
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.refl(i, b.app2(c.int_sub, a, bv))
                })
            })
        },
    )?;

    // 15. int_clamp_range_id : Π(lo hi x : Int). int_le lo x -> int_le x hi -> Id Int (int_clamp_range lo hi x) x
    let int_clamp_range_id = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("lo", i, |b| {
                b.pi("hi", i, |b| {
                    b.pi("x", i, |b| {
                        let lo = b.var("lo");
                        let hi = b.var("hi");
                        let x = b.var("x");
                        let clamped = b.apps(b.c0(int_clamp_range), &[lo, hi, x]);
                        b.arrow(
                            b.app2(c.int_le, lo, x),
                            b.arrow(b.app2(c.int_le, x, hi), b.id(i, clamped, x)),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("hi", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let x = b.var("x");
                        let h_lo_ty = b.app2(c.int_le, lo, x);
                        b.lam("h_lo", h_lo_ty, |b| {
                            let hi = b.var("hi");
                            let x = b.var("x");
                            let h_hi_ty = b.app2(c.int_le, x, hi);
                            b.lam("h_hi", h_hi_ty, |b| {
                                let lo = b.var("lo");
                                let hi = b.var("hi");
                                let x = b.var("x");
                                let h_lo = b.var("h_lo");
                                let h_hi = b.var("h_hi");
                                let zero = b.c0(c.int_zero);

                                // 0 <= x - lo => int_clamp_nonneg (x - lo) = x - lo
                                let lo_refl = b.app1(o.int_le_refl, lo);
                                let lo_sub_lo = b.app2(c.int_sub, lo, lo);
                                let x_sub_lo = b.app2(c.int_sub, x, lo);
                                let lo_sub_lo_le = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[lo, x, lo, lo, h_lo, lo_refl],
                                );
                                let lo_sub_lo_eq = b.app1(o.int_sub_self_zero, lo);
                                let z_le_x_lo = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[lo_sub_lo, zero, x_sub_lo, lo_sub_lo_eq, lo_sub_lo_le],
                                );
                                let c1 = b
                                    .apps(b.c0(int_clamp_nonneg_of_nonneg), &[x_sub_lo, z_le_x_lo]);

                                // lo + int_clamp_nonneg (x - lo) = lo + (x - lo) = (x - lo) + lo = x
                                let cx_lo = b.app1(int_clamp_nonneg, x_sub_lo);
                                let lo_plus_cx = b.app2(c.int_add, lo, cx_lo);
                                let lo_plus_xlo = b.app2(c.int_add, lo, x_sub_lo);
                                let xlo_plus_lo = b.app2(c.int_add, x_sub_lo, lo);
                                let add_lo = b.app1(c.int_add, lo);
                                let e_lo_1 = b.cong(i, i, add_lo, cx_lo, x_sub_lo, c1);
                                let e_lo_2 = b.apps(b.c0(o.int_add_comm), &[lo, x_sub_lo]);
                                let e_lo_3 = b.apps(b.c0(o.int_add_cancel_sub), &[x, lo]);
                                let e_lo = b.trans_chain(
                                    i,
                                    lo_plus_cx,
                                    &[(lo_plus_xlo, e_lo_1), (xlo_plus_lo, e_lo_2), (x, e_lo_3)],
                                );

                                // hi - int_clamp_nonneg (hi - lo_plus_cx) = hi - int_clamp_nonneg (hi - x)
                                let full_lhs = b.apps(b.c0(int_clamp_range), &[lo, hi, x]);
                                let def_eq = b.apps(b.c0(int_clamp_range_def_eq), &[lo, hi, x]);
                                let expanded_lhs = b.app2(
                                    c.int_sub,
                                    hi,
                                    b.app1(int_clamp_nonneg, b.app2(c.int_sub, hi, lo_plus_cx)),
                                );
                                let hi_sub_x = b.app2(c.int_sub, hi, x);
                                let c_hi_x = b.app1(int_clamp_nonneg, hi_sub_x);
                                let mid1 = b.app2(c.int_sub, hi, c_hi_x);
                                let outer_fn = b.lam("_y", i, |b| {
                                    let hi = b.var("hi");
                                    let y = b.var("_y");
                                    let inner = b.app1(int_clamp_nonneg, b.app2(c.int_sub, hi, y));
                                    b.app2(c.int_sub, hi, inner)
                                });
                                let e_outer_1 = b.cong(i, i, outer_fn, lo_plus_cx, x, e_lo);

                                // 0 <= hi - x => int_clamp_nonneg (hi - x) = hi - x
                                let x_refl = b.app1(o.int_le_refl, x);
                                let x_sub_x = b.app2(c.int_sub, x, x);
                                let x_sub_x_le = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[x, hi, x, x, h_hi, x_refl],
                                );
                                let x_sub_x_eq = b.app1(o.int_sub_self_zero, x);
                                let z_le_hi_x = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[x_sub_x, zero, hi_sub_x, x_sub_x_eq, x_sub_x_le],
                                );
                                let c2 = b
                                    .apps(b.c0(int_clamp_nonneg_of_nonneg), &[hi_sub_x, z_le_hi_x]);
                                let mid2 = b.app2(c.int_sub, hi, hi_sub_x);
                                let sub_hi = b.app1(c.int_sub, hi);
                                let e_outer_2 = b.cong(i, i, sub_hi, c_hi_x, hi_sub_x, c2);

                                // hi - (hi - x) = hi + -(hi + -x) = hi + (-hi + x) = (hi + -hi) + x = 0 + x = x
                                let neg_x = b.app1(c.int_neg, x);
                                let neg_hi = b.app1(c.int_neg, hi);
                                let neg_neg_x = b.app1(c.int_neg, neg_x);
                                let hi_plus_neg_x = b.app2(c.int_add, hi, neg_x);
                                let neg_hi_sub_x = b.app1(c.int_neg, hi_plus_neg_x);
                                let neg_hi_plus_nnx = b.app2(c.int_add, neg_hi, neg_neg_x);
                                let neg_hi_plus_x = b.app2(c.int_add, neg_hi, x);
                                let n1 = b.apps(b.c0(o.int_neg_add), &[hi, neg_x]);
                                let add_neg_hi = b.app1(c.int_add, neg_hi);
                                let n2 = b.cong(
                                    i,
                                    i,
                                    add_neg_hi,
                                    neg_neg_x,
                                    x,
                                    b.app1(o.int_neg_neg, x),
                                );
                                let n12 = b.trans(
                                    i,
                                    neg_hi_sub_x,
                                    neg_hi_plus_nnx,
                                    neg_hi_plus_x,
                                    n1,
                                    n2,
                                );
                                let s2 = b.app2(c.int_add, hi, neg_hi_plus_x);
                                let s3 = b.app2(c.int_add, b.app2(c.int_add, hi, neg_hi), x);
                                let s4 = b.app2(c.int_add, zero, x);
                                let add_hi = b.app1(c.int_add, hi);
                                let p1 = b.cong(i, i, add_hi, neg_hi_sub_x, neg_hi_plus_x, n12);
                                let assoc = b.apps(b.c0(o.int_add_assoc), &[hi, neg_hi, x]);
                                let p2 = b.sym(i, s3, s2, assoc);
                                let add_x_right = b.lam("_y", i, |b| {
                                    let x = b.var("x");
                                    let y = b.var("_y");
                                    b.app2(c.int_add, y, x)
                                });
                                let p3 = b.cong(
                                    i,
                                    i,
                                    add_x_right,
                                    b.app2(c.int_add, hi, neg_hi),
                                    zero,
                                    b.app1(o.int_add_neg_right, hi),
                                );
                                let p4 = b.app1(o.int_add_zero_left, x);
                                let e_outer_3 = b.trans_chain(
                                    i,
                                    mid2,
                                    &[(s2, p1), (s3, p2), (s4, p3), (x, p4)],
                                );

                                b.trans_chain(
                                    i,
                                    full_lhs,
                                    &[
                                        (expanded_lhs, def_eq),
                                        (mid1, e_outer_1),
                                        (mid2, e_outer_2),
                                        (x, e_outer_3),
                                    ],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerClampLaws {
        int_clamp_nonneg,
        int_clamp_nonneg_nonneg,
        int_clamp_nonneg_of_nonneg,
        int_clamp_nonneg_of_le_zero,
        int_le_clamp_nonneg,
        int_clamp_nonneg_le_of_le,
        int_clamp_nonneg_mono,
        int_clamp_nonneg_lt_of_lt,
        int_clamp_range,
        int_clamp_range_def_eq,
        int_clamp_range_id,
        int_clamp_range_mono,
        int_sub_def_eq,
        int_sub_lt_monotone_antitone_left,
        int_sub_lt_monotone_antitone_right,
        int_lt_to_sub_pos,
    })
}

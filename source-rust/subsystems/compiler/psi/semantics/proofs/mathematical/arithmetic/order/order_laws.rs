// Emits checked `int_le`/`int_lt` order laws, binary numeral order steps, and divisor case splits over `GroupLaws`.

use super::group_laws::GroupLaws;
use super::*;

pub(super) fn emit_order_core_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    g: GroupLaws,
) -> Option<IntegerOrderLaws> {
    let GroupLaws {
        int_succ_pred,
        int_pred_succ,
        int_step_ind,
        int_add_zero_right,
        int_add_succ_right,
        int_add_pred_right,
        int_add_zero_left,
        int_add_succ_left,
        int_add_pred_left,
        int_add_comm,
        int_add_assoc,
        int_neg_succ,
        int_neg_pred,
        int_neg_neg,
        int_add_neg_right,
        int_add_neg_left,
        int_neg_add,
        int_sub_zero,
        int_sub_self_zero,
        int_add_cancel_sub,
        int_add_right_inv,
        int_sub_right_inv,
        int_add_nonneg_add,
        int_nonneg_succ_ne_zero,
        int_add_nonneg_succ_ne_self,
    } = g;
    // 26. int_le_refl : Π(a : Int). int_le a a
    let int_le_refl = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.app2(c.int_le, a, a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.nat_zero);
                let r = b.refl(i, a);
                b.pair(z, r)
            })
        },
    )?;

    // 27. int_eq_to_le : Π(a y : Int). Id Int a y -> int_le a y
    let int_eq_to_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let eq = b.id(i, a, y);
                    let le = b.app2(c.int_le, a, y);
                    b.arrow(eq, le)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let eq_ty = b.id(i, a, y);
                    b.lam("h", eq_ty, |b| {
                        let z = b.c0(c.nat_zero);
                        let h = b.var("h");
                        b.pair(z, h)
                    })
                })
            })
        },
    )?;

    // 28. int_lt_to_le : Π(a y : Int). int_lt a y -> int_le a y
    let int_lt_to_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let lt = b.app2(c.int_lt, a, y);
                    let le = b.app2(c.int_le, a, y);
                    b.arrow(lt, le)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let lt_ty = b.app2(c.int_lt, a, y);
                    b.lam("h", lt_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let k = b.fst(h);
                        let e = b.snd(h);
                        let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                        let sk = b.app1(c.nat_succ, k);
                        let nsk = b.app1(c.int_nonneg, sk);
                        let one = b.c0(c.int_one);
                        let nk = b.app1(c.int_nonneg, k);
                        let one_nk = b.app2(c.int_add, one, nk);
                        let a_nsk = b.app2(c.int_add, a, nsk);
                        let a_one_nk = b.app2(c.int_add, a, one_nk);
                        let a_one = b.app2(c.int_add, a, one);
                        let a1_nk = b.app2(c.int_add, a_one, nk);
                        let add_a = b.lam("_w", i, |b| {
                            let a = b.var("a");
                            let w = b.var("_w");
                            b.app2(c.int_add, a, w)
                        });
                        let e1 = b.cong(
                            i,
                            i,
                            add_a,
                            nsk,
                            one_nk,
                            b.sym(i, one_nk, nsk, b.app2(int_add_nonneg_add, one_n, k)),
                        );
                        let e2 = b.sym(
                            i,
                            a1_nk,
                            a_one_nk,
                            b.apps(b.c0(int_add_assoc), &[a, one, nk]),
                        );
                        let eq = b.trans_chain(i, a_nsk, &[(a_one_nk, e1), (a1_nk, e2), (y, e)]);
                        b.pair(sk, eq)
                    })
                })
            })
        },
    )?;

    // 29. int_le_trans : Π(a y z : Int). int_le a y -> int_le y z -> int_le a z
    let int_le_trans = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let h1 = b.app2(c.int_le, a, y);
                        let h2 = b.app2(c.int_le, y, z);
                        let concl = b.app2(c.int_le, a, z);
                        let r = b.arrow(h2, concl);
                        b.arrow(h1, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_le, a, y);
                        b.lam("h1", h1_ty, |b| {
                            let y = b.var("y");
                            let z = b.var("z");
                            let h2_ty = b.app2(c.int_le, y, z);
                            b.lam("h2", h2_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let k1 = b.fst(h1);
                                let e1 = b.snd(h1);
                                let k2 = b.fst(h2);
                                let e2 = b.snd(h2);
                                let k12 = b.app2(c.nat_add, k1, k2);
                                let nk1 = b.app1(c.int_nonneg, k1);
                                let nk2 = b.app1(c.int_nonneg, k2);
                                let nk12 = b.app1(c.int_nonneg, k12);
                                let nk1_nk2 = b.app2(c.int_add, nk1, nk2);
                                let lhs = b.app2(c.int_add, a, nk12);
                                let m1 = b.app2(c.int_add, a, nk1_nk2);
                                let a_nk1 = b.app2(c.int_add, a, nk1);
                                let m2 = b.app2(c.int_add, a_nk1, nk2);
                                let m3 = b.app2(c.int_add, y, nk2);
                                let add_a = b.lam("_w", i, |b| {
                                    let a = b.var("a");
                                    let w = b.var("_w");
                                    b.app2(c.int_add, a, w)
                                });
                                let add_nk2 = b.lam("_w", i, |b| {
                                    let w = b.var("_w");
                                    let k2 = b.fst(b.var("h2"));
                                    let nk2 = b.app1(c.int_nonneg, k2);
                                    b.app2(c.int_add, w, nk2)
                                });
                                let s1 = b.cong(
                                    i,
                                    i,
                                    add_a,
                                    nk12,
                                    nk1_nk2,
                                    b.sym(i, nk1_nk2, nk12, b.app2(int_add_nonneg_add, k1, k2)),
                                );
                                let s2 =
                                    b.sym(i, m2, m1, b.apps(b.c0(int_add_assoc), &[a, nk1, nk2]));
                                let s3 = b.cong(i, i, add_nk2, a_nk1, y, e1);
                                let eq =
                                    b.trans_chain(i, lhs, &[(m1, s1), (m2, s2), (m3, s3), (z, e2)]);
                                b.pair(k12, eq)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 30. int_add_monotone : Π(a y z : Int). int_le a y -> int_le (int_add a z) (int_add y z)
    let int_add_monotone = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let h = b.app2(c.int_le, a, y);
                        let az = b.app2(c.int_add, a, z);
                        let yz = b.app2(c.int_add, y, z);
                        let concl = b.app2(c.int_le, az, yz);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h_ty = b.app2(c.int_le, a, y);
                        b.lam("h", h_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let h = b.var("h");
                            let k = b.fst(h);
                            let e = b.snd(h);
                            let nk = b.app1(c.int_nonneg, k);
                            let az = b.app2(c.int_add, a, z);
                            let lhs = b.app2(c.int_add, az, nk);
                            let z_nk = b.app2(c.int_add, z, nk);
                            let m1 = b.app2(c.int_add, a, z_nk);
                            let nk_z = b.app2(c.int_add, nk, z);
                            let m2 = b.app2(c.int_add, a, nk_z);
                            let a_nk = b.app2(c.int_add, a, nk);
                            let m3 = b.app2(c.int_add, a_nk, z);
                            let rhs = b.app2(c.int_add, y, z);
                            let add_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_add, a, w)
                            });
                            let add_z = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let z = b.var("z");
                                b.app2(c.int_add, w, z)
                            });
                            let s1 = b.apps(b.c0(int_add_assoc), &[a, z, nk]);
                            let s2 = b.cong(i, i, add_a, z_nk, nk_z, b.app2(int_add_comm, z, nk));
                            let s3 = b.sym(i, m3, m2, b.apps(b.c0(int_add_assoc), &[a, nk, z]));
                            let s4 = b.cong(i, i, add_z, a_nk, y, e);
                            let eq =
                                b.trans_chain(i, lhs, &[(m1, s1), (m2, s2), (m3, s3), (rhs, s4)]);
                            b.pair(k, eq)
                        })
                    })
                })
            })
        },
    )?;

    // 31. int_lt_le_trans : Π(a y z : Int). int_lt a y -> int_le y z -> int_lt a z
    let int_lt_le_trans = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let h1 = b.app2(c.int_lt, a, y);
                        let h2 = b.app2(c.int_le, y, z);
                        let concl = b.app2(c.int_lt, a, z);
                        let r = b.arrow(h2, concl);
                        b.arrow(h1, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_lt, a, y);
                        b.lam("h1", h1_ty, |b| {
                            let y = b.var("y");
                            let z = b.var("z");
                            let h2_ty = b.app2(c.int_le, y, z);
                            b.lam("h2", h2_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let a1 = b.app2(c.int_add, a, b.c0(c.int_one));
                                b.apps(b.c0(int_le_trans), &[a1, y, z, h1, h2])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 32. int_le_lt_trans : Π(a y z : Int). int_le a y -> int_lt y z -> int_lt a z
    let int_le_lt_trans = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let h1 = b.app2(c.int_le, a, y);
                        let h2 = b.app2(c.int_lt, y, z);
                        let concl = b.app2(c.int_lt, a, z);
                        let r = b.arrow(h2, concl);
                        b.arrow(h1, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_le, a, y);
                        b.lam("h1", h1_ty, |b| {
                            let y = b.var("y");
                            let z = b.var("z");
                            let h2_ty = b.app2(c.int_lt, y, z);
                            b.lam("h2", h2_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let one = b.c0(c.int_one);
                                let a1 = b.app2(c.int_add, a, one);
                                let y1 = b.app2(c.int_add, y, one);
                                let step = b.apps(b.c0(int_add_monotone), &[a, y, one, h1]);
                                b.apps(b.c0(int_le_trans), &[a1, y1, z, step, h2])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 33. int_lt_trans : Π(a y z : Int). int_lt a y -> int_lt y z -> int_lt a z
    let int_lt_trans = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let h1 = b.app2(c.int_lt, a, y);
                        let h2 = b.app2(c.int_lt, y, z);
                        let concl = b.app2(c.int_lt, a, z);
                        let r = b.arrow(h2, concl);
                        b.arrow(h1, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h1_ty = b.app2(c.int_lt, a, y);
                        b.lam("h1", h1_ty, |b| {
                            let y = b.var("y");
                            let z = b.var("z");
                            let h2_ty = b.app2(c.int_lt, y, z);
                            b.lam("h2", h2_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let y_le_z = b.apps(b.c0(int_lt_to_le), &[y, z, h2]);
                                b.apps(b.c0(int_lt_le_trans), &[a, y, z, h1, y_le_z])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 34-37. Substitution laws by IdElim
    let make_subst = |arena: &mut TermArena,
                      declarations: &mut Vec<Declaration>,
                      rel: u32,
                      left_side: bool|
     -> Option<u32> {
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        b.pi("z", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let (eq, prem, concl) = if left_side {
                                (b.id(i, a, y), b.app2(rel, a, z), b.app2(rel, y, z))
                            } else {
                                (b.id(i, y, z), b.app2(rel, a, y), b.app2(rel, a, z))
                            };
                            let r = b.arrow(prem, concl);
                            b.arrow(eq, r)
                        })
                    })
                })
            },
            |b| {
                let i = b.c0(c.int);
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        b.lam("z", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let eq_ty = if left_side {
                                b.id(i, a, y)
                            } else {
                                b.id(i, y, z)
                            };
                            b.lam("eq", eq_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let prem_ty = if left_side {
                                    b.app2(rel, a, z)
                                } else {
                                    b.app2(rel, a, y)
                                };
                                b.lam("h", prem_ty, |b| {
                                    let eq = b.var("eq");
                                    let h = b.var("h");
                                    let (from, to, pred) = if left_side {
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let pred = b.lam("_w", i, |b| {
                                            let w = b.var("_w");
                                            let z = b.var("z");
                                            b.app2(rel, w, z)
                                        });
                                        (a, y, pred)
                                    } else {
                                        let y = b.var("y");
                                        let z = b.var("z");
                                        let pred = b.lam("_w", i, |b| {
                                            let a = b.var("a");
                                            let w = b.var("_w");
                                            b.app2(rel, a, w)
                                        });
                                        (y, z, pred)
                                    };
                                    b.transport(i, pred, from, to, eq, h)
                                })
                            })
                        })
                    })
                })
            },
        )
    };
    let int_le_subst_left = make_subst(arena, declarations, c.int_le, true)?;
    let int_le_subst_right = make_subst(arena, declarations, c.int_le, false)?;
    let int_lt_subst_left = make_subst(arena, declarations, c.int_lt, true)?;
    let int_lt_subst_right = make_subst(arena, declarations, c.int_lt, false)?;

    // 38. int_lt_irrefl : Π(a : Int). int_lt a a -> Empty
    let int_lt_irrefl = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let empty = b.empty();
            b.pi("a", i, |b| {
                let a = b.var("a");
                let h = b.app2(c.int_lt, a, a);
                b.arrow(h, empty)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let h_ty = b.app2(c.int_lt, a, a);
                b.lam("h", h_ty, |b| {
                    let a = b.var("a");
                    let h = b.var("h");
                    // int_lt_to_le produces witness (Succ k) with a + NonNeg (Succ k) = a!
                    let k = b.fst(h);
                    let e = b.snd(h);
                    let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                    let sk = b.app1(c.nat_succ, k);
                    let nsk = b.app1(c.int_nonneg, sk);
                    let one = b.c0(c.int_one);
                    let nk = b.app1(c.int_nonneg, k);
                    let one_nk = b.app2(c.int_add, one, nk);
                    let a_nsk = b.app2(c.int_add, a, nsk);
                    let a_one_nk = b.app2(c.int_add, a, one_nk);
                    let a_one = b.app2(c.int_add, a, one);
                    let a1_nk = b.app2(c.int_add, a_one, nk);
                    let add_a = b.lam("_w", i, |b| {
                        let a = b.var("a");
                        let w = b.var("_w");
                        b.app2(c.int_add, a, w)
                    });
                    let e1 = b.cong(
                        i,
                        i,
                        add_a,
                        nsk,
                        one_nk,
                        b.sym(i, one_nk, nsk, b.app2(int_add_nonneg_add, one_n, k)),
                    );
                    let e2 = b.sym(
                        i,
                        a1_nk,
                        a_one_nk,
                        b.apps(b.c0(int_add_assoc), &[a, one, nk]),
                    );
                    let eq = b.trans_chain(i, a_nsk, &[(a_one_nk, e1), (a1_nk, e2), (a, e)]);
                    b.apps(b.c0(int_add_nonneg_succ_ne_self), &[a, k, eq])
                })
            })
        },
    )?;

    // 39. int_le_antisym : Π(a y : Int). int_le a y -> int_le y a -> Id Int a y
    let int_le_antisym = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let h1 = b.app2(c.int_le, a, y);
                    let h2 = b.app2(c.int_le, y, a);
                    let concl = b.id(i, a, y);
                    let r = b.arrow(h2, concl);
                    b.arrow(h1, r)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let h1_ty = b.app2(c.int_le, a, y);
                    b.lam("h1", h1_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h2_ty = b.app2(c.int_le, y, a);
                        b.lam("h2", h2_ty, |b| {
                            let h1 = b.var("h1");
                            let k1 = b.fst(h1);
                            let e1 = b.snd(h1);
                            // Case-split k1 : Nat
                            let motive = b.lam("j", n, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let j = b.var("j");
                                let nj = b.app1(c.int_nonneg, j);
                                let lhs = b.app2(c.int_add, a, nj);
                                let ej = b.id(i, lhs, y);
                                let concl = b.id(i, a, y);
                                b.arrow(ej, concl)
                            });
                            let z_case =
                                b.lam("ez", b.id(i, b.var("a"), b.var("y")), |b| b.var("ez"));
                            let s_case = b.lam("m", n, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let m = b.var("m");
                                let nm = b.app1(c.int_nonneg, m);
                                let am = b.app2(c.int_add, a, nm);
                                let ih_ty = b.arrow(b.id(i, am, y), b.id(i, a, y));
                                b.lam("_ih", ih_ty, |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let m = b.var("m");
                                    let sm = b.app1(c.nat_succ, m);
                                    let nsm = b.app1(c.int_nonneg, sm);
                                    let asm = b.app2(c.int_add, a, nsm);
                                    let es_ty = b.id(i, asm, y);
                                    b.lam("es", es_ty, |b| {
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let m = b.var("m");
                                        let es = b.var("es");
                                        let h2 = b.var("h2");
                                        let k2 = b.fst(h2);
                                        let e2 = b.snd(h2);
                                        let sm = b.app1(c.nat_succ, m);
                                        let mk2 = b.app2(c.nat_add, m, k2);
                                        let smk2 = b.app1(c.nat_succ, mk2);
                                        let nsm = b.app1(c.int_nonneg, sm);
                                        let nk2 = b.app1(c.int_nonneg, k2);
                                        let nsmk2 = b.app1(c.int_nonneg, smk2);
                                        let nsm_nk2 = b.app2(c.int_add, nsm, nk2);
                                        let lhs = b.app2(c.int_add, a, nsmk2);
                                        let m1 = b.app2(c.int_add, a, nsm_nk2);
                                        let a_nsm = b.app2(c.int_add, a, nsm);
                                        let m2 = b.app2(c.int_add, a_nsm, nk2);
                                        let m3 = b.app2(c.int_add, y, nk2);
                                        let add_a = b.lam("_w", i, |b| {
                                            let a = b.var("a");
                                            let w = b.var("_w");
                                            b.app2(c.int_add, a, w)
                                        });
                                        let add_nk2 = b.lam("_w", i, |b| {
                                            let w = b.var("_w");
                                            let k2 = b.fst(b.var("h2"));
                                            let nk2 = b.app1(c.int_nonneg, k2);
                                            b.app2(c.int_add, w, nk2)
                                        });
                                        let p1 = b.cong(
                                            i,
                                            i,
                                            add_a,
                                            nsmk2,
                                            nsm_nk2,
                                            b.sym(
                                                i,
                                                nsm_nk2,
                                                nsmk2,
                                                b.app2(int_add_nonneg_add, sm, k2),
                                            ),
                                        );
                                        let p2 = b.sym(
                                            i,
                                            m2,
                                            m1,
                                            b.apps(b.c0(int_add_assoc), &[a, nsm, nk2]),
                                        );
                                        let p3 = b.cong(i, i, add_nk2, a_nsm, y, es);
                                        let loop_eq = b.trans_chain(
                                            i,
                                            lhs,
                                            &[(m1, p1), (m2, p2), (m3, p3), (a, e2)],
                                        );
                                        let absurd = b.apps(
                                            b.c0(int_add_nonneg_succ_ne_self),
                                            &[a, mk2, loop_eq],
                                        );
                                        let goal = b.id(i, a, y);
                                        b.empty_elim(goal, absurd)
                                    })
                                })
                            });
                            b.apps(nrec, &[motive, z_case, s_case, k1, e1])
                        })
                    })
                })
            })
        },
    )?;

    // 40-41. Discreteness: int_lt_to_add_one_le and int_add_one_le_to_lt (definitional identity!)
    let int_lt_to_add_one_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let one = b.c0(c.int_one);
                    let a1 = b.app2(c.int_add, a, one);
                    let prem = b.app2(c.int_lt, a, y);
                    let concl = b.app2(c.int_le, a1, y);
                    b.arrow(prem, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let prem = b.app2(c.int_lt, a, y);
                    b.lam("h", prem, |b| b.var("h"))
                })
            })
        },
    )?;

    let int_add_one_le_to_lt = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let one = b.c0(c.int_one);
                    let a1 = b.app2(c.int_add, a, one);
                    let prem = b.app2(c.int_le, a1, y);
                    let concl = b.app2(c.int_lt, a, y);
                    b.arrow(prem, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let one = b.c0(c.int_one);
                    let a1 = b.app2(c.int_add, a, one);
                    let prem = b.app2(c.int_le, a1, y);
                    b.lam("h", prem, |b| b.var("h"))
                })
            })
        },
    )?;

    // 42. int_add_monotone_both : Π(a y z w : Int). int_le a y -> int_le z w -> int_le (a + z) (y + w)
    let int_add_monotone_both = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        b.pi("w", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let w = b.var("w");
                            let h1 = b.app2(c.int_le, a, y);
                            let h2 = b.app2(c.int_le, z, w);
                            let az = b.app2(c.int_add, a, z);
                            let yw = b.app2(c.int_add, y, w);
                            let concl = b.app2(c.int_le, az, yw);
                            let r = b.arrow(h2, concl);
                            b.arrow(h1, r)
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        b.lam("w", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h1_ty = b.app2(c.int_le, a, y);
                            b.lam("h1", h1_ty, |b| {
                                let z = b.var("z");
                                let w = b.var("w");
                                let h2_ty = b.app2(c.int_le, z, w);
                                b.lam("h2", h2_ty, |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let z = b.var("z");
                                    let w = b.var("w");
                                    let h1 = b.var("h1");
                                    let h2 = b.var("h2");
                                    let az = b.app2(c.int_add, a, z);
                                    let yz = b.app2(c.int_add, y, z);
                                    let zy = b.app2(c.int_add, z, y);
                                    let wy = b.app2(c.int_add, w, y);
                                    let yw = b.app2(c.int_add, y, w);
                                    let step1 = b.apps(b.c0(int_add_monotone), &[a, y, z, h1]);
                                    let step2_raw = b.apps(b.c0(int_add_monotone), &[z, w, y, h2]);
                                    let step2_l = b.apps(
                                        b.c0(int_le_subst_left),
                                        &[zy, yz, wy, b.app2(int_add_comm, z, y), step2_raw],
                                    );
                                    let step2 = b.apps(
                                        b.c0(int_le_subst_right),
                                        &[yz, wy, yw, b.app2(int_add_comm, w, y), step2_l],
                                    );
                                    b.apps(b.c0(int_le_trans), &[az, yz, yw, step1, step2])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 43. int_sub_le_antitone : Π(x a y : Int). int_le a y -> int_le (x - y) (x - a)
    let int_sub_le_antitone = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let x = b.var("x");
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.app2(c.int_le, a, y);
                        let xy = b.app2(c.int_sub, x, y);
                        let xa = b.app2(c.int_sub, x, a);
                        let concl = b.app2(c.int_le, xy, xa);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h_ty = b.app2(c.int_le, a, y);
                        b.lam("h", h_ty, |b| {
                            // From a + nk = y:
                            // (x - y) + nk = (x + (-y)) + nk
                            //   = (x + (-(a + nk))) + nk
                            //   = (x + (-a + -nk)) + nk
                            //   = ((x + -a) + -nk) + nk
                            //   = (x + -a) + (-nk + nk)
                            //   = (x + -a) + 0 = x - a
                            let x = b.var("x");
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let k = b.fst(h);
                            let e = b.snd(h);
                            let nk = b.app1(c.int_nonneg, k);
                            let a_nk = b.app2(c.int_add, a, nk);
                            let ny = b.app1(c.int_neg, y);
                            let n_ank = b.app1(c.int_neg, a_nk);
                            let na = b.app1(c.int_neg, a);
                            let nnk = b.app1(c.int_neg, nk);
                            let na_nnk = b.app2(c.int_add, na, nnk);
                            let x_ny = b.app2(c.int_add, x, ny);
                            let lhs = b.app2(c.int_add, x_ny, nk);
                            let m1 = b.app2(c.int_add, b.app2(c.int_add, x, n_ank), nk);
                            let m2 = b.app2(c.int_add, b.app2(c.int_add, x, na_nnk), nk);
                            let x_na = b.app2(c.int_add, x, na);
                            let xna_nnk = b.app2(c.int_add, x_na, nnk);
                            let m3 = b.app2(c.int_add, xna_nnk, nk);
                            let nnk_nk = b.app2(c.int_add, nnk, nk);
                            let m4 = b.app2(c.int_add, x_na, nnk_nk);
                            let zero = b.c0(c.int_zero);
                            let m5 = b.app2(c.int_add, x_na, zero);
                            let wrap = b.lam("_w", i, |b| {
                                let x = b.var("x");
                                let w = b.var("_w");
                                let k = b.fst(b.var("h"));
                                let nk = b.app1(c.int_nonneg, k);
                                let xw = b.app2(c.int_add, x, w);
                                b.app2(c.int_add, xw, nk)
                            });
                            let add_nk = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let k = b.fst(b.var("h"));
                                let nk = b.app1(c.int_nonneg, k);
                                b.app2(c.int_add, w, nk)
                            });
                            let add_xna = b.lam("_w", i, |b| {
                                let x = b.var("x");
                                let na = b.app1(c.int_neg, b.var("a"));
                                let xna = b.app2(c.int_add, x, na);
                                let w = b.var("_w");
                                b.app2(c.int_add, xna, w)
                            });
                            let neg_fn = b.c0(c.int_neg);
                            let s1 = b.cong(
                                i,
                                i,
                                wrap,
                                ny,
                                n_ank,
                                b.cong(i, i, neg_fn, y, a_nk, b.sym(i, a_nk, y, e)),
                            );
                            let s2 = b.cong(i, i, wrap, n_ank, na_nnk, b.app2(int_neg_add, a, nk));
                            let s3 = b.cong(
                                i,
                                i,
                                add_nk,
                                b.app2(c.int_add, x, na_nnk),
                                xna_nnk,
                                b.sym(
                                    i,
                                    xna_nnk,
                                    b.app2(c.int_add, x, na_nnk),
                                    b.apps(b.c0(int_add_assoc), &[x, na, nnk]),
                                ),
                            );
                            let s4 = b.apps(b.c0(int_add_assoc), &[x_na, nnk, nk]);
                            let s5 =
                                b.cong(i, i, add_xna, nnk_nk, zero, b.app1(int_add_neg_left, nk));
                            let s6 = b.app1(int_add_zero_right, x_na);
                            let eq = b.trans_chain(
                                i,
                                lhs,
                                &[(m1, s1), (m2, s2), (m3, s3), (m4, s4), (m5, s5), (x_na, s6)],
                            );
                            b.pair(k, eq)
                        })
                    })
                })
            })
        },
    )?;

    // 44. int_sub_antitone : Π(x a y : Int). int_lt a y -> int_lt (x - y) (x - a)
    let int_sub_antitone = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let x = b.var("x");
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.app2(c.int_lt, a, y);
                        let xy = b.app2(c.int_sub, x, y);
                        let xa = b.app2(c.int_sub, x, a);
                        let concl = b.app2(c.int_lt, xy, xa);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h_ty = b.app2(c.int_lt, a, y);
                        b.lam("h", h_ty, |b| {
                            // From a + 1 <= y: x - y <= x - (a + 1), so (x - y) + 1 <= (x - (a + 1)) + 1 = x - a!
                            let x = b.var("x");
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let one = b.c0(c.int_one);
                            let a1 = b.app2(c.int_add, a, one);
                            let xy = b.app2(c.int_sub, x, y);
                            let xa1 = b.app2(c.int_sub, x, a1);
                            let step1 = b.apps(b.c0(int_sub_le_antitone), &[x, a1, y, h]);
                            let step2 = b.apps(b.c0(int_add_monotone), &[xy, xa1, one, step1]);
                            // Now show xa1 + 1 = x - a!
                            let na = b.app1(c.int_neg, a);
                            let n1 = b.app1(c.int_neg, one);
                            let na1 = b.app1(c.int_neg, a1);
                            let na_n1 = b.app2(c.int_add, na, n1);
                            let x_na = b.app2(c.int_add, x, na);
                            let xa1_1 = b.app2(c.int_add, xa1, one);
                            let m1 = b.app2(c.int_add, b.app2(c.int_add, x, na_n1), one);
                            let xna_n1 = b.app2(c.int_add, x_na, n1);
                            let m2 = b.app2(c.int_add, xna_n1, one);
                            let n1_1 = b.app2(c.int_add, n1, one);
                            let m3 = b.app2(c.int_add, x_na, n1_1);
                            let zero = b.c0(c.int_zero);
                            let m4 = b.app2(c.int_add, x_na, zero);
                            let wrap = b.lam("_w", i, |b| {
                                let x = b.var("x");
                                let w = b.var("_w");
                                let one = b.c0(c.int_one);
                                b.app2(c.int_add, b.app2(c.int_add, x, w), one)
                            });
                            let add_1 = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let one = b.c0(c.int_one);
                                b.app2(c.int_add, w, one)
                            });
                            let add_xna = b.lam("_w", i, |b| {
                                let x = b.var("x");
                                let na = b.app1(c.int_neg, b.var("a"));
                                let xna = b.app2(c.int_add, x, na);
                                let w = b.var("_w");
                                b.app2(c.int_add, xna, w)
                            });
                            let e1 = b.cong(i, i, wrap, na1, na_n1, b.app2(int_neg_add, a, one));
                            let e2 = b.cong(
                                i,
                                i,
                                add_1,
                                b.app2(c.int_add, x, na_n1),
                                xna_n1,
                                b.sym(
                                    i,
                                    xna_n1,
                                    b.app2(c.int_add, x, na_n1),
                                    b.apps(b.c0(int_add_assoc), &[x, na, n1]),
                                ),
                            );
                            let e3 = b.apps(b.c0(int_add_assoc), &[x_na, n1, one]);
                            let e4 =
                                b.cong(i, i, add_xna, n1_1, zero, b.app1(int_add_neg_left, one));
                            let e5 = b.app1(int_add_zero_right, x_na);
                            let eq = b.trans_chain(
                                i,
                                xa1_1,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (x_na, e5)],
                            );
                            let xy1 = b.app2(c.int_add, xy, one);
                            b.apps(b.c0(int_le_subst_right), &[xy1, xa1_1, x_na, eq, step2])
                        })
                    })
                })
            })
        },
    )?;

    // 45. int_sub_monotone_antitone : Π(a y z w : Int). a <= y -> w <= z -> (a - z) <= (y - w)
    let int_sub_monotone_antitone = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        b.pi("w", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let w = b.var("w");
                            let h1 = b.app2(c.int_le, a, y);
                            let h2 = b.app2(c.int_le, w, z);
                            let az = b.app2(c.int_sub, a, z);
                            let yw = b.app2(c.int_sub, y, w);
                            let concl = b.app2(c.int_le, az, yw);
                            let r = b.arrow(h2, concl);
                            b.arrow(h1, r)
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        b.lam("w", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h1_ty = b.app2(c.int_le, a, y);
                            b.lam("h1", h1_ty, |b| {
                                let z = b.var("z");
                                let w = b.var("w");
                                let h2_ty = b.app2(c.int_le, w, z);
                                b.lam("h2", h2_ty, |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let z = b.var("z");
                                    let w = b.var("w");
                                    let h1 = b.var("h1");
                                    let h2 = b.var("h2");
                                    let nz = b.app1(c.int_neg, z);
                                    let az = b.app2(c.int_sub, a, z);
                                    let yz = b.app2(c.int_sub, y, z);
                                    let yw = b.app2(c.int_sub, y, w);
                                    let step1 = b.apps(b.c0(int_add_monotone), &[a, y, nz, h1]);
                                    let step2 = b.apps(b.c0(int_sub_le_antitone), &[y, w, z, h2]);
                                    b.apps(b.c0(int_le_trans), &[az, yz, yw, step1, step2])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 46. int_sub_cancel_add_left : Π(a y z : Int). (a + z) <= y -> a <= (y - z)
    let int_sub_cancel_add_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let az = b.app2(c.int_add, a, z);
                        let h = b.app2(c.int_le, az, y);
                        let yz = b.app2(c.int_sub, y, z);
                        let concl = b.app2(c.int_le, a, yz);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let az = b.app2(c.int_add, a, z);
                        let h_ty = b.app2(c.int_le, az, y);
                        b.lam("h", h_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let h = b.var("h");
                            let az = b.app2(c.int_add, a, z);
                            let nz = b.app1(c.int_neg, z);
                            let yz = b.app2(c.int_sub, y, z);
                            let az_nz = b.app2(c.int_add, az, nz);
                            let step = b.apps(b.c0(int_add_monotone), &[az, y, nz, h]);
                            let a_eq = b.apps(b.c0(int_add_right_inv), &[a, z, az, b.refl(i, az)]);
                            let eq = b.sym(i, a, az_nz, a_eq);
                            b.apps(b.c0(int_le_subst_left), &[az_nz, a, yz, eq, step])
                        })
                    })
                })
            })
        },
    )?;

    // 47. int_sub_cancel_add_right : Π(a y z : Int). y <= (a + z) -> (y - z) <= a
    let int_sub_cancel_add_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let az = b.app2(c.int_add, a, z);
                        let h = b.app2(c.int_le, y, az);
                        let yz = b.app2(c.int_sub, y, z);
                        let concl = b.app2(c.int_le, yz, a);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let az = b.app2(c.int_add, a, z);
                        let h_ty = b.app2(c.int_le, y, az);
                        b.lam("h", h_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let h = b.var("h");
                            let az = b.app2(c.int_add, a, z);
                            let nz = b.app1(c.int_neg, z);
                            let yz = b.app2(c.int_sub, y, z);
                            let az_nz = b.app2(c.int_add, az, nz);
                            let step = b.apps(b.c0(int_add_monotone), &[y, az, nz, h]);
                            let a_eq = b.apps(b.c0(int_add_right_inv), &[a, z, az, b.refl(i, az)]);
                            let eq = b.sym(i, a, az_nz, a_eq);
                            b.apps(b.c0(int_le_subst_right), &[yz, az_nz, a, eq, step])
                        })
                    })
                })
            })
        },
    )?;

    // 48-52. Binary numeral laws
    let int_double_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let dz = b.app1(c.int_double, z);
            b.id(i, dz, z)
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.refl(i, z)
        },
    )?;

    let int_negate_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let nz = b.app1(c.int_neg, z);
            b.id(i, nz, z)
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.refl(i, z)
        },
    )?;

    // Helper: nat_add_succ_right : Π(a y : Nat). Id Nat (nat_add a (Succ y)) (Succ (nat_add a y))
    let nat_add_succ_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sy = b.app1(c.nat_succ, y);
                    let lhs = b.app2(c.nat_add, a, sy);
                    let ay = b.app2(c.nat_add, a, y);
                    let rhs = b.app1(c.nat_succ, ay);
                    b.id(n, lhs, rhs)
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sy = b.app1(c.nat_succ, y);
                    let lhs = b.app2(c.nat_add, a, sy);
                    let ay = b.app2(c.nat_add, a, y);
                    let rhs = b.app1(c.nat_succ, ay);
                    b.id(n, lhs, rhs)
                })
            });
            let z = b.lam("y", n, |b| {
                let sy = b.app1(c.nat_succ, b.var("y"));
                b.refl(n, sy)
            });
            let s = b.lam("m", n, |b| {
                let ih_ty = b.pi("y", n, |b| {
                    let m = b.var("m");
                    let y = b.var("y");
                    let sy = b.app1(c.nat_succ, y);
                    let lhs = b.app2(c.nat_add, m, sy);
                    let my = b.app2(c.nat_add, m, y);
                    let rhs = b.app1(c.nat_succ, my);
                    b.id(n, lhs, rhs)
                });
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let m = b.var("m");
                        let ih = b.var("ih");
                        let y = b.var("y");
                        let sy = b.app1(c.nat_succ, y);
                        let m_sy = b.app2(c.nat_add, m, sy);
                        let s_my = b.app1(c.nat_succ, b.app2(c.nat_add, m, y));
                        let succ_fn = b.c0(c.nat_succ);
                        b.cong(n, n, succ_fn, m_sy, s_my, b.apps(ih, &[y]))
                    })
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // Helper: nat_double_eq_add : Π(k : Nat). Id Nat (nat_double k) (nat_add k k)
    let nat_double_eq_add = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(c.nat_double, k);
                let kk = b.app2(c.nat_add, k, k);
                b.id(n, dk, kk)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(c.nat_double, k);
                let kk = b.app2(c.nat_add, k, k);
                b.id(n, dk, kk)
            });
            let z = b.refl(n, b.c0(c.nat_zero));
            let s = b.lam("m", n, |b| {
                let m = b.var("m");
                let dm = b.app1(c.nat_double, m);
                let mm = b.app2(c.nat_add, m, m);
                let ih_ty = b.id(n, dm, mm);
                b.lam("ih", ih_ty, |b| {
                    let m = b.var("m");
                    let ih = b.var("ih");
                    let dm = b.app1(c.nat_double, m);
                    let mm = b.app2(c.nat_add, m, m);
                    let sm = b.app1(c.nat_succ, m);
                    let sdm = b.app1(c.nat_succ, dm);
                    let smm = b.app1(c.nat_succ, mm);
                    let m_sm = b.app2(c.nat_add, m, sm);
                    let succ_fn = b.c0(c.nat_succ);
                    let e1 = b.cong(n, n, succ_fn, dm, mm, ih);
                    let e2 = b.sym(n, m_sm, smm, b.app2(nat_add_succ_right, m, m));
                    let inner = b.trans(n, sdm, smm, m_sm, e1, e2);
                    b.cong(n, n, succ_fn, sdm, m_sm, inner)
                })
            });
            b.lam("k", n, |b| {
                let k = b.var("k");
                b.apps(nrec, &[motive, z, s, k])
            })
        },
    )?;

    // int_double_eq_add : Π(x : Int). Id Int (int_double x) (int_add x x)
    let int_double_eq_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let dx = b.app1(c.int_double, x);
                let xx = b.app2(c.int_add, x, x);
                b.id(i, dx, xx)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("x", i, |b| {
                let x = b.var("x");
                let dx = b.app1(c.int_double, x);
                let xx = b.app2(c.int_add, x, x);
                b.id(i, dx, xx)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(c.nat_double, k);
                let kk = b.app2(c.nat_add, k, k);
                let lhs = b.app1(c.int_nonneg, dk);
                let mid = b.app1(c.int_nonneg, kk);
                let nk = b.app1(c.int_nonneg, k);
                let rhs = b.app2(c.int_add, nk, nk);
                let nonneg_fn = b.c0(c.int_nonneg);
                let e1 = b.cong(n, i, nonneg_fn, dk, kk, b.app1(nat_double_eq_add, k));
                let e2 = b.sym(i, rhs, mid, b.app2(int_add_nonneg_add, k, k));
                b.trans(i, lhs, mid, rhs, e1, e2)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_negsucc, j);
                    let dj = b.app1(c.int_double, nj);
                    let jj = b.app2(c.int_add, nj, nj);
                    b.id(i, dj, jj)
                });
                let z = b.refl(i, b.c0(c.int_neg_two));
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_negsucc, m);
                    let dm = b.app1(c.int_double, nm);
                    let mm = b.app2(c.int_add, nm, nm);
                    let ih_ty = b.id(i, dm, mm);
                    b.lam("ih", ih_ty, |b| {
                        let m = b.var("m");
                        let ih = b.var("ih");
                        let sm = b.app1(c.nat_succ, m);
                        let nm = b.app1(c.int_negsucc, m);
                        let nsm = b.app1(c.int_negsucc, sm);
                        let dm = b.app1(c.int_double, nm);
                        let mm = b.app2(c.int_add, nm, nm);
                        let nm_nsm = b.app2(c.int_add, nm, nsm);
                        let lhs = b.app1(c.int_pred, b.app1(c.int_pred, dm));
                        let m1 = b.app1(c.int_pred, b.app1(c.int_pred, mm));
                        let m2 = b.app1(c.int_pred, nm_nsm);
                        let rhs = b.app2(c.int_add, nsm, nsm);
                        let pred2 = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            b.app1(c.int_pred, b.app1(c.int_pred, w))
                        });
                        let pred_fn = b.c0(c.int_pred);
                        let e1 = b.cong(i, i, pred2, dm, mm, ih);
                        let e2 = b.cong(
                            i,
                            i,
                            pred_fn,
                            b.app1(c.int_pred, mm),
                            nm_nsm,
                            b.sym(
                                i,
                                nm_nsm,
                                b.app1(c.int_pred, mm),
                                b.app2(int_add_pred_right, nm, nm),
                            ),
                        );
                        let e3 = b.sym(i, rhs, m2, b.app2(int_add_pred_left, nm, nsm));
                        b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (rhs, e3)])
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg, negsucc, x])
            })
        },
    )?;

    // int_odd_eq_add : Π(x : Int). Id Int (int_odd x) (int_add (int_double x) int_one)
    let int_odd_eq_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let ox = b.app1(c.int_odd, x);
                let dx = b.app1(c.int_double, x);
                let rhs = b.app2(c.int_add, dx, b.c0(c.int_one));
                b.id(i, ox, rhs)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let imotive = b.lam("x", i, |b| {
                let x = b.var("x");
                let ox = b.app1(c.int_odd, x);
                let dx = b.app1(c.int_double, x);
                let rhs = b.app2(c.int_add, dx, b.c0(c.int_one));
                b.id(i, ox, rhs)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(c.nat_double, k);
                let sdk = b.app1(c.nat_succ, dk);
                let v = b.app1(c.int_nonneg, sdk);
                b.refl(i, v)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(c.nat_double, k);
                let v = b.app1(c.int_negsucc, dk);
                b.refl(i, v)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg, negsucc, x])
            })
        },
    )?;

    // int_even_before_odd : Π(x : Int). int_lt (int_double x) (int_odd x)
    let int_even_before_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let dx = b.app1(c.int_double, x);
                let ox = b.app1(c.int_odd, x);
                b.app2(c.int_lt, dx, ox)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                let x = b.var("x");
                let dx = b.app1(c.int_double, x);
                let ox = b.app1(c.int_odd, x);
                let dx1 = b.app2(c.int_add, dx, b.c0(c.int_one));
                let eq = b.sym(i, ox, dx1, b.app1(int_odd_eq_add, x));
                b.apps(b.c0(int_eq_to_le), &[dx1, ox, eq])
            })
        },
    )?;

    // int_odd_before_next_even : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_double y)
    let int_odd_before_next_even = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h = b.app2(c.int_lt, x, y);
                    let ox = b.app1(c.int_odd, x);
                    let dy = b.app1(c.int_double, y);
                    let concl = b.app2(c.int_lt, ox, dy);
                    b.arrow(h, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_lt, x, y);
                    b.lam("h", h_ty, |b| {
                        // h : x + 1 <= y
                        // By int_add_monotone_both: (x + 1) + (x + 1) <= y + y.
                        // Show ((x + x) + 1) + 1 = (x + 1) + (x + 1), then rewrite
                        // (x + x) + 1 = int_odd x and y + y = int_double y.
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let one = b.c0(c.int_one);
                        let x1 = b.app2(c.int_add, x, one);
                        let sum_x1 = b.app2(c.int_add, x1, x1);
                        let yy = b.app2(c.int_add, y, y);
                        let bound = b.apps(b.c0(int_add_monotone_both), &[x1, y, x1, y, h, h]);
                        let xx = b.app2(c.int_add, x, x);
                        let xx1 = b.app2(c.int_add, xx, one);
                        let lhs_goal = b.app2(c.int_add, xx1, one);
                        let x1_x = b.app2(c.int_add, x1, x);
                        let m1 = b.app2(c.int_add, x1_x, one);
                        let one_x = b.app2(c.int_add, one, x);
                        let x_one_x = b.app2(c.int_add, x, one_x);
                        let x_x1 = b.app2(c.int_add, x, x1);
                        let add_x = b.lam("_w", i, |b| {
                            let x = b.var("x");
                            let w = b.var("_w");
                            b.app2(c.int_add, x, w)
                        });
                        let add_1 = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let one = b.c0(c.int_one);
                            b.app2(c.int_add, w, one)
                        });
                        let e_inner = b.trans_chain(
                            i,
                            x1_x,
                            &[
                                (x_one_x, b.apps(b.c0(int_add_assoc), &[x, one, x])),
                                (
                                    x_x1,
                                    b.cong(i, i, add_x, one_x, x1, b.app2(int_add_comm, one, x)),
                                ),
                                (
                                    xx1,
                                    b.sym(i, xx1, x_x1, b.apps(b.c0(int_add_assoc), &[x, x, one])),
                                ),
                            ],
                        );
                        let eq = b.trans(
                            i,
                            sum_x1,
                            m1,
                            lhs_goal,
                            b.sym(i, m1, sum_x1, b.apps(b.c0(int_add_assoc), &[x1, x, one])),
                            b.cong(i, i, add_1, x1_x, xx1, e_inner),
                        );
                        let lt_add =
                            b.apps(b.c0(int_le_subst_left), &[sum_x1, lhs_goal, yy, eq, bound]);
                        let dx = b.app1(c.int_double, x);
                        let dx1 = b.app2(c.int_add, dx, one);
                        let ox = b.app1(c.int_odd, x);
                        let dy = b.app1(c.int_double, y);
                        let ox_eq_xx1 = b.trans(
                            i,
                            ox,
                            dx1,
                            xx1,
                            b.app1(int_odd_eq_add, x),
                            b.cong(i, i, add_1, dx, xx, b.app1(int_double_eq_add, x)),
                        );
                        let xx1_eq_ox = b.sym(i, ox, xx1, ox_eq_xx1);
                        let yy_eq_dy = b.sym(i, dy, yy, b.app1(int_double_eq_add, y));
                        let step_l =
                            b.apps(b.c0(int_lt_subst_left), &[xx1, ox, yy, xx1_eq_ox, lt_add]);
                        b.apps(b.c0(int_lt_subst_right), &[ox, yy, dy, yy_eq_dy, step_l])
                    })
                })
            })
        },
    )?;

    // int_negate_order : Π(x y : Int). int_lt x y -> int_lt (int_neg y) (int_neg x)
    let int_negate_order = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h = b.app2(c.int_lt, x, y);
                    let ny = b.app1(c.int_neg, y);
                    let nx = b.app1(c.int_neg, x);
                    let concl = b.app2(c.int_lt, ny, nx);
                    b.arrow(h, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_lt, x, y);
                    b.lam("h", h_ty, |b| {
                        // int_sub_antitone 0 x y h : 0 - y < 0 - x, and 0 + (-a) = -a!
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let z = b.c0(c.int_zero);
                        let sub_y = b.app2(c.int_sub, z, y);
                        let sub_x = b.app2(c.int_sub, z, x);
                        let ny = b.app1(c.int_neg, y);
                        let nx = b.app1(c.int_neg, x);
                        let raw = b.apps(b.c0(int_sub_antitone), &[z, x, y, h]);
                        let s1 = b.apps(
                            b.c0(int_lt_subst_left),
                            &[sub_y, ny, sub_x, b.app1(int_add_zero_left, ny), raw],
                        );
                        b.apps(
                            b.c0(int_lt_subst_right),
                            &[ny, sub_x, nx, b.app1(int_add_zero_left, nx), s1],
                        )
                    })
                })
            })
        },
    )?;

    // 53. int_divisor_case_split : Π(d : Int). (d <= -2) + (d = -1) + (d = 0) + (1 <= d)
    // Helper lemma: Π(k : Nat). Id Int (int_add (NegSucc (Succ k)) (NonNeg k)) (NegSucc (Succ Zero))
    let negsucc_succ_add_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let nsk = b.app1(c.int_negsucc, sk);
                let nk = b.app1(c.int_nonneg, k);
                let lhs = b.app2(c.int_add, nsk, nk);
                let m2 = b.c0(c.int_neg_two);
                b.id(i, lhs, m2)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let nsk = b.app1(c.int_negsucc, sk);
                let nk = b.app1(c.int_nonneg, k);
                let lhs = b.app2(c.int_add, nsk, nk);
                let m2 = b.c0(c.int_neg_two);
                b.id(i, lhs, m2)
            });
            let z = {
                let m2 = b.c0(c.int_neg_two);
                b.refl(i, m2)
            };
            let s = b.lam("m", n, |b| {
                let m = b.var("m");
                let sm = b.app1(c.nat_succ, m);
                let nsm = b.app1(c.int_negsucc, sm);
                let nm = b.app1(c.int_nonneg, m);
                let lhs = b.app2(c.int_add, nsm, nm);
                let m2 = b.c0(c.int_neg_two);
                let ih_ty = b.id(i, lhs, m2);
                b.lam("ih", ih_ty, |b| {
                    // NegSucc (Succ (Succ m)) + NonNeg (Succ m)
                    // = int_pred (NegSucc (Succ m)) + int_succ (NonNeg m)
                    // = int_pred (NegSucc (Succ m) + int_succ (NonNeg m))   [add_pred_left]
                    // = int_pred (int_succ (NegSucc (Succ m) + NonNeg m))   [cong pred (add_succ_right)]
                    // = NegSucc (Succ m) + NonNeg m                         [pred_succ]
                    // = -2                                                  [ih]
                    let m = b.var("m");
                    let ih = b.var("ih");
                    let sm = b.app1(c.nat_succ, m);
                    let ssm = b.app1(c.nat_succ, sm);
                    let nsm = b.app1(c.int_negsucc, sm);
                    let nssm = b.app1(c.int_negsucc, ssm);
                    let nm = b.app1(c.int_nonneg, m);
                    let p_sm = b.app1(c.int_nonneg, sm);
                    let lhs = b.app2(c.int_add, nssm, p_sm);
                    let nsm_psm = b.app2(c.int_add, nsm, p_sm);
                    let mid1 = b.app1(c.int_pred, nsm_psm);
                    let nsm_nm = b.app2(c.int_add, nsm, nm);
                    let s_nsm_nm = b.app1(c.int_succ, nsm_nm);
                    let mid2 = b.app1(c.int_pred, s_nsm_nm);
                    let m2 = b.c0(c.int_neg_two);
                    let pred_fn = b.c0(c.int_pred);
                    let e1 = b.app2(int_add_pred_left, nsm, p_sm);
                    let e2 = b.cong(
                        i,
                        i,
                        pred_fn,
                        nsm_psm,
                        s_nsm_nm,
                        b.app2(int_add_succ_right, nsm, nm),
                    );
                    let e3 = b.app1(int_pred_succ, nsm_nm);
                    b.trans_chain(i, lhs, &[(mid1, e1), (mid2, e2), (nsm_nm, e3), (m2, ih)])
                })
            });
            b.lam("k", n, |b| {
                let k = b.var("k");
                b.apps(nrec, &[motive, z, s, k])
            })
        },
    )?;

    let int_divisor_case_split = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("d", i, |b| {
                let d = b.var("d");
                let z = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                let m1 = b.c0(c.int_neg_one);
                let m2 = b.c0(c.int_neg_two);
                let cm2 = b.app2(c.int_le, d, m2);
                let cm1 = b.id(i, d, m1);
                let c0 = b.id(i, d, z);
                let c1 = b.app2(c.int_le, one, d);
                let inner = b.tagged_sum(c0, c1);
                let mid = b.tagged_sum(cm1, inner);
                b.tagged_sum(cm2, mid)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let case_ty = |b: &Builder<'_>, d: TermHandle| {
                let z = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                let m1 = b.c0(c.int_neg_one);
                let m2 = b.c0(c.int_neg_two);
                let cm2 = b.app2(c.int_le, d, m2);
                let cm1 = b.id(i, d, m1);
                let c0 = b.id(i, d, z);
                let c1 = b.app2(c.int_le, one, d);
                let inner = b.tagged_sum(c0, c1);
                let mid = b.tagged_sum(cm1, inner);
                b.tagged_sum(cm2, mid)
            };
            let imotive = b.lam("d", i, |b| {
                let d = b.var("d");
                case_ty(b, d)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_nonneg, j);
                    case_ty(b, nj)
                });
                let z_case = {
                    let iz = b.c0(c.int_zero);
                    let r = b.refl(i, iz);
                    let t0 = b.two_zero();
                    let t1 = b.two_one();
                    let p1 = b.pair(t0, r);
                    let p2 = b.pair(t1, p1);
                    let target = case_ty(b, iz);
                    b.ascribe(target, b.pair(t1, p2))
                };
                let s_case = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    let ih_ty = case_ty(b, nm);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_nonneg, sm);
                        let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                        let eq = b.app2(int_add_nonneg_add, one_n, m);
                        let le = b.pair(m, eq);
                        let t1 = b.two_one();
                        let p1 = b.pair(t1, le);
                        let p2 = b.pair(t1, p1);
                        let target = case_ty(b, nsm);
                        b.ascribe(target, b.pair(t1, p2))
                    })
                });
                b.apps(nrec, &[nmotive, z_case, s_case, k])
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_negsucc, j);
                    case_ty(b, nj)
                });
                let z_case = {
                    let m1 = b.c0(c.int_neg_one);
                    let r = b.refl(i, m1);
                    let t0 = b.two_zero();
                    let t1 = b.two_one();
                    let p1 = b.pair(t0, r);
                    let target = case_ty(b, m1);
                    b.ascribe(target, b.pair(t1, p1))
                };
                let s_case = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_negsucc, m);
                    let ih_ty = case_ty(b, nm);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_negsucc, sm);
                        let eq = b.app1(negsucc_succ_add_nat, m);
                        let le = b.pair(m, eq);
                        let t0 = b.two_zero();
                        let target = case_ty(b, nsm);
                        b.ascribe(target, b.pair(t0, le))
                    })
                });
                b.apps(nrec, &[nmotive, z_case, s_case, k])
            });
            b.lam("d", i, |b| {
                let d = b.var("d");
                b.apps(irec, &[imotive, nonneg, negsucc, d])
            })
        },
    )?;

    // Compact single-step binary numeral order lemmas checked once in the
    // frozen prefix so binary literal order proofs need one application per bit
    // instead of chained transitivity steps.
    // int_zero_lt_one : int_lt int_zero (int_odd int_zero)
    let int_zero_lt_one = push_def(
        arena,
        declarations,
        |b| {
            let zero = b.c0(c.int_zero);
            let one_app = b.app1(c.int_odd, zero);
            b.app2(c.int_lt, zero, one_app)
        },
        |b| {
            let zero = b.c0(c.int_zero);
            let dbl_zero = b.app1(c.int_double, zero);
            let one_app = b.app1(c.int_odd, zero);
            let ev0 = b.app1(int_even_before_odd, zero);
            let dz = b.c0(int_double_zero);
            b.apps(b.c0(int_lt_subst_left), &[dbl_zero, zero, one_app, dz, ev0])
        },
    )?;

    // int_pos_double : Π(x : Int). int_lt 0 x -> int_lt 0 (int_double x)
    let int_pos_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let zero = b.c0(c.int_zero);
                let h = b.app2(c.int_lt, zero, x);
                let dx = b.app1(c.int_double, x);
                let concl = b.app2(c.int_lt, zero, dx);
                b.arrow(h, concl)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                let x = b.var("x");
                let zero = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_lt, zero, x);
                b.lam("h", h_ty, |b| {
                    let x = b.var("x");
                    let h = b.var("h");
                    let zero = b.c0(c.int_zero);
                    let one_app = b.app1(c.int_odd, zero);
                    let dx = b.app1(c.int_double, x);
                    let p1 = b.c0(int_zero_lt_one);
                    let p2 = b.apps(b.c0(int_odd_before_next_even), &[zero, x, h]);
                    b.apps(b.c0(int_lt_trans), &[zero, one_app, dx, p1, p2])
                })
            })
        },
    )?;

    // int_pos_odd : Π(x : Int). int_lt 0 x -> int_lt 0 (int_odd x)
    let int_pos_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let zero = b.c0(c.int_zero);
                let h = b.app2(c.int_lt, zero, x);
                let ox = b.app1(c.int_odd, x);
                let concl = b.app2(c.int_lt, zero, ox);
                b.arrow(h, concl)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                let x = b.var("x");
                let zero = b.c0(c.int_zero);
                let h_ty = b.app2(c.int_lt, zero, x);
                b.lam("h", h_ty, |b| {
                    let x = b.var("x");
                    let h = b.var("h");
                    let zero = b.c0(c.int_zero);
                    let dx = b.app1(c.int_double, x);
                    let ox = b.app1(c.int_odd, x);
                    let p1 = b.app2(int_pos_double, x, h);
                    let p2 = b.app1(int_even_before_odd, x);
                    b.apps(b.c0(int_lt_trans), &[zero, dx, ox, p1, p2])
                })
            })
        },
    )?;

    // int_double_before_double : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_double y)
    let int_double_before_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h = b.app2(c.int_lt, x, y);
                    let dx = b.app1(c.int_double, x);
                    let dy = b.app1(c.int_double, y);
                    let concl = b.app2(c.int_lt, dx, dy);
                    b.arrow(h, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_lt, x, y);
                    b.lam("h", h_ty, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let dx = b.app1(c.int_double, x);
                        let ox = b.app1(c.int_odd, x);
                        let dy = b.app1(c.int_double, y);
                        let p1 = b.app1(int_even_before_odd, x);
                        let p2 = b.apps(b.c0(int_odd_before_next_even), &[x, y, h]);
                        b.apps(b.c0(int_lt_trans), &[dx, ox, dy, p1, p2])
                    })
                })
            })
        },
    )?;

    // int_double_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_odd y)
    let int_double_before_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h = b.app2(c.int_lt, x, y);
                    let dx = b.app1(c.int_double, x);
                    let oy = b.app1(c.int_odd, y);
                    let concl = b.app2(c.int_lt, dx, oy);
                    b.arrow(h, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_lt, x, y);
                    b.lam("h", h_ty, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let dx = b.app1(c.int_double, x);
                        let dy = b.app1(c.int_double, y);
                        let oy = b.app1(c.int_odd, y);
                        let p1 = b.apps(b.c0(int_double_before_double), &[x, y, h]);
                        let p2 = b.app1(int_even_before_odd, y);
                        b.apps(b.c0(int_lt_trans), &[dx, dy, oy, p1, p2])
                    })
                })
            })
        },
    )?;

    // int_odd_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_odd y)
    let int_odd_before_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h = b.app2(c.int_lt, x, y);
                    let ox = b.app1(c.int_odd, x);
                    let oy = b.app1(c.int_odd, y);
                    let concl = b.app2(c.int_lt, ox, oy);
                    b.arrow(h, concl)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let h_ty = b.app2(c.int_lt, x, y);
                    b.lam("h", h_ty, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let h = b.var("h");
                        let ox = b.app1(c.int_odd, x);
                        let dy = b.app1(c.int_double, y);
                        let oy = b.app1(c.int_odd, y);
                        let p1 = b.apps(b.c0(int_odd_before_next_even), &[x, y, h]);
                        let p2 = b.app1(int_even_before_odd, y);
                        b.apps(b.c0(int_lt_trans), &[ox, dy, oy, p1, p2])
                    })
                })
            })
        },
    )?;

    Some(IntegerOrderLaws {
        int_succ_pred,
        int_pred_succ,
        int_step_ind,
        int_add_zero_right,
        int_add_succ_right,
        int_add_pred_right,
        int_add_zero_left,
        int_add_succ_left,
        int_add_pred_left,
        int_add_comm,
        int_add_assoc,
        int_neg_succ,
        int_neg_pred,
        int_neg_neg,
        int_add_neg_right,
        int_add_neg_left,
        int_neg_add,
        int_sub_zero,
        int_sub_self_zero,
        int_add_cancel_sub,
        int_add_right_inv,
        int_sub_right_inv,
        int_add_nonneg_add,
        int_nonneg_succ_ne_zero,
        int_add_nonneg_succ_ne_self,
        int_le_refl,
        int_eq_to_le,
        int_lt_to_le,
        int_le_trans,
        int_lt_trans,
        int_lt_le_trans,
        int_le_lt_trans,
        int_le_subst_left,
        int_le_subst_right,
        int_lt_subst_left,
        int_lt_subst_right,
        int_lt_irrefl,
        int_le_antisym,
        int_lt_to_add_one_le,
        int_add_one_le_to_lt,
        int_add_monotone,
        int_add_monotone_both,
        int_sub_le_antitone,
        int_sub_antitone,
        int_sub_monotone_antitone,
        int_sub_cancel_add_left,
        int_sub_cancel_add_right,
        int_double_zero,
        int_negate_zero,
        int_double_eq_add,
        int_odd_eq_add,
        int_even_before_odd,
        int_odd_before_next_even,
        int_zero_lt_one,
        int_pos_double,
        int_pos_odd,
        int_double_before_double,
        int_double_before_odd,
        int_odd_before_odd,
        int_negate_order,
        int_divisor_case_split,
    })
}

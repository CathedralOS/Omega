// Emits `Two`-valued integer comparison operators (`IntegerCompareOps`) and their
// soundness/completeness theorems against `int_le` and `int_lt` (`IntegerCompareLaws`).

use super::*;

// @Copypasta: `two_disc` is duplicated across `compare.rs`, `ieee.rs`, and `binary.rs`.
fn two_disc(b: &Builder<'_>, left_is_one: bool, goal: TermHandle, eq: TermHandle) -> TermHandle {
    let two = b.two();
    let z = b.two_zero();
    let o = b.two_one();
    let left = if left_is_one { o } else { z };
    let right = if left_is_one { z } else { o };
    let motive = b.lam("_td_w", two, |b| {
        let w = b.var("_td_w");
        let p_ty = b.id(two, left, w);
        b.lam("_td_p", p_ty, |b| {
            let w = b.var("_td_w");
            let goal2 = b.shift(goal, 0, 2);
            let self_id = b.id(two, left, left);
            let dm = b.lam("_td_b", two, |b| b.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            b.case_two(dm, zb, ob, w)
        })
    });
    let base = b.refl(two, left);
    b.id_elim(motive, base, right, eq)
}

/// Emit `Two`-valued integer comparison operators and structural `int_eq_bool`
/// soundness/completeness directly over [`IntegerCore`] without pulling in
/// [`IntegerOrderLaws`].
pub(super) fn emit_compare_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<IntegerCompareOps> {
    // 1. nat_eq_bool : Nat -> Nat -> Two
    let nat_eq_bool = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nt = b.arrow(n, b.two());
            b.arrow(n, nt)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nt = b.arrow(n, two);
            let nrec = b.c_level(c.nat_rec, 0);
            let outer_motive = b.lam("_", n, |_| nt);
            let zero_branch = b.lam("k", n, |b| {
                let km = b.lam("_", n, |_| two);
                let kz = b.two_one();
                let ks = b.lam("_", n, |b| b.lam("_ih", two, |b| b.two_zero()));
                b.apps(nrec, &[km, kz, ks, b.var("k")])
            });
            let succ_branch = b.lam("_m", n, |b| {
                b.lam("ih", nt, |b| {
                    b.lam("k", n, |b| {
                        let km = b.lam("_", n, |_| two);
                        let kz = b.two_zero();
                        let ks = b.lam("p", n, |b| {
                            b.lam("_kih", two, |b| b.apps(b.var("ih"), &[b.var("p")]))
                        });
                        b.apps(nrec, &[km, kz, ks, b.var("k")])
                    })
                })
            });
            b.lam("m", n, |b| {
                b.apps(nrec, &[outer_motive, zero_branch, succ_branch, b.var("m")])
            })
        },
    )?;

    // 2. nat_eq_bool_refl : Π(m : Nat). Id Two (nat_eq_bool m m) TwoOne
    let nat_eq_bool_refl = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("m", n, |b| {
                let m = b.var("m");
                b.id(two, b.app2(nat_eq_bool, m, m), b.two_one())
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("m", n, |b| {
                let m = b.var("m");
                b.id(two, b.app2(nat_eq_bool, m, m), b.two_one())
            });
            let z = b.refl(two, b.two_one());
            let s = b.lam("m", n, |b| {
                let m = b.var("m");
                let ih_ty = b.id(two, b.app2(nat_eq_bool, m, m), b.two_one());
                b.lam("ih", ih_ty, |b| b.var("ih"))
            });
            b.lam("m", n, |b| b.apps(nrec, &[motive, z, s, b.var("m")]))
        },
    )?;

    // 3. nat_eq_bool_true_to_eq : Π(m k : Nat). Id Two (nat_eq_bool m k) TwoOne -> Id Nat m k
    let nat_eq_bool_true_to_eq = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("m", n, |b| {
                b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    b.arrow(
                        b.id(two, b.app2(nat_eq_bool, m, k), b.two_one()),
                        b.id(n, m, k),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let outer_motive = b.lam("m", n, |b| {
                b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    b.arrow(
                        b.id(two, b.app2(nat_eq_bool, m, k), b.two_one()),
                        b.id(n, m, k),
                    )
                })
            });
            let z_branch = b.lam("k", n, |b| {
                let km = b.lam("k", n, |b| {
                    let k = b.var("k");
                    b.arrow(
                        b.id(two, b.app2(nat_eq_bool, b.c0(c.nat_zero), k), b.two_one()),
                        b.id(n, b.c0(c.nat_zero), k),
                    )
                });
                let kz = b.lam("_p", b.id(two, b.two_one(), b.two_one()), |b| {
                    b.refl(n, b.c0(c.nat_zero))
                });
                let ks = b.lam("p", n, |b| {
                    let p = b.var("p");
                    let ih_ty = b.arrow(
                        b.id(two, b.app2(nat_eq_bool, b.c0(c.nat_zero), p), b.two_one()),
                        b.id(n, b.c0(c.nat_zero), p),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                            let sp = b.app1(c.nat_succ, b.var("p"));
                            two_disc(b, false, b.id(n, b.c0(c.nat_zero), sp), b.var("h"))
                        })
                    })
                });
                b.apps(nrec, &[km, kz, ks, b.var("k")])
            });
            let s_branch = b.lam("m", n, |b| {
                let ih_ty = b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    b.arrow(
                        b.id(two, b.app2(nat_eq_bool, m, k), b.two_one()),
                        b.id(n, m, k),
                    )
                });
                b.lam("ih", ih_ty, |b| {
                    b.lam("k", n, |b| {
                        let km = b.lam("k", n, |b| {
                            let sm = b.app1(c.nat_succ, b.var("m"));
                            let k = b.var("k");
                            b.arrow(
                                b.id(two, b.app2(nat_eq_bool, sm, k), b.two_one()),
                                b.id(n, sm, k),
                            )
                        });
                        let kz = b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                            let sm = b.app1(c.nat_succ, b.var("m"));
                            two_disc(b, false, b.id(n, sm, b.c0(c.nat_zero)), b.var("h"))
                        });
                        let ks = b.lam("p", n, |b| {
                            let sm = b.app1(c.nat_succ, b.var("m"));
                            let p = b.var("p");
                            let kih_ty = b.arrow(
                                b.id(two, b.app2(nat_eq_bool, sm, p), b.two_one()),
                                b.id(n, sm, p),
                            );
                            b.lam("_kih", kih_ty, |b| {
                                let m = b.var("m");
                                let p = b.var("p");
                                b.lam(
                                    "h",
                                    b.id(two, b.app2(nat_eq_bool, m, p), b.two_one()),
                                    |b| {
                                        let m = b.var("m");
                                        let p = b.var("p");
                                        let eq_mp = b.apps(b.var("ih"), &[p, b.var("h")]);
                                        let succ_fn =
                                            b.lam("_w", n, |b| b.app1(c.nat_succ, b.var("_w")));
                                        b.cong(n, n, succ_fn, m, p, eq_mp)
                                    },
                                )
                            })
                        });
                        b.apps(nrec, &[km, kz, ks, b.var("k")])
                    })
                })
            });
            b.lam("m", n, |b| {
                b.apps(nrec, &[outer_motive, z_branch, s_branch, b.var("m")])
            })
        },
    )?;

    // 4. int_is_nonneg : Int -> Two
    let int_is_nonneg = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.int), b.two()),
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("_", i, |_| two);
            let nonneg = b.lam("_k", n, |b| b.two_one());
            let negsucc = b.lam("_k", n, |b| b.two_zero());
            b.lam("x", i, |b| {
                b.apps(irec, &[motive, nonneg, negsucc, b.var("x")])
            })
        },
    )?;

    // 5. int_is_pos : Int -> Two
    let int_is_pos = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.int), b.two()),
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("_", i, |_| two);
            let nonneg = b.lam("k", n, |b| {
                let nmotive = b.lam("_", n, |_| two);
                let z = b.two_zero();
                let s = b.lam("_m", n, |b| b.lam("_ih", two, |b| b.two_one()));
                b.apps(nrec, &[nmotive, z, s, b.var("k")])
            });
            let negsucc = b.lam("_k", n, |b| b.two_zero());
            b.lam("x", i, |b| {
                b.apps(irec, &[imotive, nonneg, negsucc, b.var("x")])
            })
        },
    )?;

    // 6-7. int_le_bool, int_lt_bool : Int -> Int -> Two
    let mut def_sub_cmp = |pred: u32| -> Option<u32> {
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                let it = b.arrow(i, b.two());
                b.arrow(i, it)
            },
            |b| {
                let i = b.c0(c.int);
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let sub = b.app2(c.int_sub, b.var("y"), b.var("a"));
                        b.app1(pred, sub)
                    })
                })
            },
        )
    };
    let int_le_bool = def_sub_cmp(int_is_nonneg)?;
    let int_lt_bool = def_sub_cmp(int_is_pos)?;

    // 8. int_eq_bool : Int -> Int -> Two (structural on NonNeg/NegSucc via nat_eq_bool)
    let int_eq_bool = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let it = b.arrow(i, b.two());
            b.arrow(i, it)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let it = b.arrow(i, two);
            let irec = b.c_level(c.int_rec, 0);
            let outer_motive = b.lam("_", i, |_| it);
            let nonneg_a = b.lam("m", n, |b| {
                b.lam("y", i, |b| {
                    let ym = b.lam("_", i, |_| two);
                    let yn = b.lam("k", n, |b| b.app2(nat_eq_bool, b.var("m"), b.var("k")));
                    let ys = b.lam("_k", n, |b| b.two_zero());
                    b.apps(irec, &[ym, yn, ys, b.var("y")])
                })
            });
            let negsucc_a = b.lam("m", n, |b| {
                b.lam("y", i, |b| {
                    let ym = b.lam("_", i, |_| two);
                    let yn = b.lam("_k", n, |b| b.two_zero());
                    let ys = b.lam("k", n, |b| b.app2(nat_eq_bool, b.var("m"), b.var("k")));
                    b.apps(irec, &[ym, yn, ys, b.var("y")])
                })
            });
            b.lam("a", i, |b| {
                b.apps(irec, &[outer_motive, nonneg_a, negsucc_a, b.var("a")])
            })
        },
    )?;

    // 9. int_eq_bool_refl : Π(a : Int). Id Two (int_eq_bool a a) TwoOne
    let int_eq_bool_refl = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(two, b.app2(int_eq_bool, a, a), b.two_one())
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("a", i, |b| {
                let a = b.var("a");
                b.id(two, b.app2(int_eq_bool, a, a), b.two_one())
            });
            let nonneg = b.lam("k", n, |b| b.app1(nat_eq_bool_refl, b.var("k")));
            let negsucc = b.lam("k", n, |b| b.app1(nat_eq_bool_refl, b.var("k")));
            b.lam("a", i, |b| {
                b.apps(irec, &[motive, nonneg, negsucc, b.var("a")])
            })
        },
    )?;

    // 10. int_eq_bool_true_to_eq : Π(a y : Int). Id Two (int_eq_bool a y) TwoOne -> Id Int a y
    let int_eq_bool_true_to_eq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(int_eq_bool, a, y), b.two_one()),
                        b.id(i, a, y),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            let outer_motive = b.lam("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(int_eq_bool, a, y), b.two_one()),
                        b.id(i, a, y),
                    )
                })
            });
            let nonneg_a = b.lam("m", n, |b| {
                b.lam("y", i, |b| {
                    let ym = b.lam("y", i, |b| {
                        let nm = b.app1(c.int_nonneg, b.var("m"));
                        let y = b.var("y");
                        b.arrow(
                            b.id(two, b.app2(int_eq_bool, nm, y), b.two_one()),
                            b.id(i, nm, y),
                        )
                    });
                    let yn = b.lam("k", n, |b| {
                        let m = b.var("m");
                        let k = b.var("k");
                        b.lam(
                            "h",
                            b.id(two, b.app2(nat_eq_bool, m, k), b.two_one()),
                            |b| {
                                let m = b.var("m");
                                let k = b.var("k");
                                let eq_mk =
                                    b.apps(b.c0(nat_eq_bool_true_to_eq), &[m, k, b.var("h")]);
                                let ctor = b.lam("_w", n, |b| b.app1(c.int_nonneg, b.var("_w")));
                                b.cong(n, i, ctor, m, k, eq_mk)
                            },
                        )
                    });
                    let ys = b.lam("k", n, |b| {
                        b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                            let nm = b.app1(c.int_nonneg, b.var("m"));
                            let nk = b.app1(c.int_negsucc, b.var("k"));
                            two_disc(b, false, b.id(i, nm, nk), b.var("h"))
                        })
                    });
                    b.apps(irec, &[ym, yn, ys, b.var("y")])
                })
            });
            let negsucc_a = b.lam("m", n, |b| {
                b.lam("y", i, |b| {
                    let ym = b.lam("y", i, |b| {
                        let nm = b.app1(c.int_negsucc, b.var("m"));
                        let y = b.var("y");
                        b.arrow(
                            b.id(two, b.app2(int_eq_bool, nm, y), b.two_one()),
                            b.id(i, nm, y),
                        )
                    });
                    let yn = b.lam("k", n, |b| {
                        b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                            let nm = b.app1(c.int_negsucc, b.var("m"));
                            let nk = b.app1(c.int_nonneg, b.var("k"));
                            two_disc(b, false, b.id(i, nm, nk), b.var("h"))
                        })
                    });
                    let ys = b.lam("k", n, |b| {
                        let m = b.var("m");
                        let k = b.var("k");
                        b.lam(
                            "h",
                            b.id(two, b.app2(nat_eq_bool, m, k), b.two_one()),
                            |b| {
                                let m = b.var("m");
                                let k = b.var("k");
                                let eq_mk =
                                    b.apps(b.c0(nat_eq_bool_true_to_eq), &[m, k, b.var("h")]);
                                let ctor = b.lam("_w", n, |b| b.app1(c.int_negsucc, b.var("_w")));
                                b.cong(n, i, ctor, m, k, eq_mk)
                            },
                        )
                    });
                    b.apps(irec, &[ym, yn, ys, b.var("y")])
                })
            });
            b.lam("a", i, |b| {
                b.apps(irec, &[outer_motive, nonneg_a, negsucc_a, b.var("a")])
            })
        },
    )?;

    // 11. int_eq_to_eq_bool_true : Π(a y : Int). Id Int a y -> Id Two (int_eq_bool a y) TwoOne
    let int_eq_to_eq_bool_true = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.id(i, a, y),
                        b.id(two, b.app2(int_eq_bool, a, y), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam("h", b.id(i, a, y), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let pred = b.lam("_w", i, |b| {
                            let a1 = b.shift(a, 0, 1);
                            b.id(two, b.app2(int_eq_bool, a1, b.var("_w")), b.two_one())
                        });
                        let base = b.app1(int_eq_bool_refl, a);
                        b.transport(i, pred, a, y, b.var("h"), base)
                    })
                })
            })
        },
    )?;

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
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    k: TermHandle,
    h: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let nk = b.app1(c.int_nonneg, k);
    let sub = b.app2(c.int_sub, y, a);
    let a_plus_nk = b.app2(c.int_add, a, nk);
    let nk_plus_a = b.app2(c.int_add, nk, a);
    let sub_plus_a = b.app2(c.int_add, sub, a);
    let s1 = b.app2(o.int_add_comm, a, nk);
    let h_sym = b.sym(i, sub, nk, h);
    let add_a_fn = b.lam("_w", i, |b| {
        let a1 = b.shift(a, 0, 1);
        b.app2(c.int_add, b.var("_w"), a1)
    });
    let s2 = b.cong(i, i, add_a_fn, nk, sub, h_sym);
    let s3 = b.app2(o.int_add_cancel_sub, y, a);
    b.trans_chain(i, a_plus_nk, &[(nk_plus_a, s1), (sub_plus_a, s2), (y, s3)])
}

/// Convert `eq : Id Int (int_add a (NonNeg (Succ k))) y` into `int_lt a y`.
fn lt_from_add_succ(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    k: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let one = b.c0(c.int_one);
    let nk = b.app1(c.int_nonneg, k);
    let nsk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
    let lhs = b.app2(c.int_add, b.app2(c.int_add, a, one), nk);
    let mid1 = b.app2(c.int_add, a, b.app2(c.int_add, one, nk));
    let mid2 = b.app2(c.int_add, a, nsk);
    let s1 = b.apps(b.c0(o.int_add_assoc), &[a, one, nk]);
    let one_nat = b.app1(c.nat_succ, b.c0(c.nat_zero));
    let one_plus_nk = b.app2(o.int_add_nonneg_add, one_nat, k);
    let add_a_fn = b.lam("_w", i, |b| {
        let a1 = b.shift(a, 0, 1);
        b.app2(c.int_add, a1, b.var("_w"))
    });
    let s2 = b.cong(i, i, add_a_fn, b.app2(c.int_add, one, nk), nsk, one_plus_nk);
    let full = b.trans_chain(i, lhs, &[(mid1, s1), (mid2, s2), (y, eq)]);
    b.ascribe(b.app2(c.int_lt, a, y), b.pair(k, full))
}

/// Convert `h : int_lt a y` into `Id Int (int_add a (NonNeg (Succ (fst h)))) y`.
fn add_succ_from_lt(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    h: TermHandle,
) -> (TermHandle, TermHandle) {
    let i = b.c0(c.int);
    let one = b.c0(c.int_one);
    let k = b.fst(h);
    let nk = b.app1(c.int_nonneg, k);
    let nsk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
    let start = b.app2(c.int_add, a, nsk);
    let mid1 = b.app2(c.int_add, a, b.app2(c.int_add, one, nk));
    let mid2 = b.app2(c.int_add, b.app2(c.int_add, a, one), nk);
    let one_nat = b.app1(c.nat_succ, b.c0(c.nat_zero));
    let one_plus_nk = b.app2(o.int_add_nonneg_add, one_nat, k);
    let nsk_eq = b.sym(i, b.app2(c.int_add, one, nk), nsk, one_plus_nk);
    let add_a_fn = b.lam("_w", i, |b| {
        let a1 = b.shift(a, 0, 1);
        b.app2(c.int_add, a1, b.var("_w"))
    });
    let s1 = b.cong(i, i, add_a_fn, nsk, b.app2(c.int_add, one, nk), nsk_eq);
    let assoc = b.apps(b.c0(o.int_add_assoc), &[a, one, nk]);
    let s2 = b.sym(i, mid2, mid1, assoc);
    let eq = b.trans_chain(i, start, &[(mid1, s1), (mid2, s2), (y, b.snd(h))]);
    (k, eq)
}

/// From `h : Id Int (int_sub b a) (NegSucc k)`, prove `int_lt b a`.
fn lt_rev_from_sub_negsucc(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    k: TermHandle,
    h: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let neg_k = b.app1(c.int_negsucc, k);
    let pos_sk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
    let y_eq = b.apps(b.c0(o.int_sub_right_inv), &[y, a, neg_k, h]);
    let neg_k_plus_a = b.app2(c.int_add, neg_k, a);
    let a_plus_neg_k = b.app2(c.int_add, a, neg_k);
    let lhs = b.app2(c.int_add, y, pos_sk);
    let t1 = b.app2(c.int_add, neg_k_plus_a, pos_sk);
    let t2 = b.app2(c.int_add, a_plus_neg_k, pos_sk);
    let t3 = b.app2(c.int_add, a, b.app2(c.int_add, neg_k, pos_sk));
    let t4 = b.app2(c.int_add, a, b.c0(c.int_zero));
    let add_pos_fn = b.lam("_w", i, |b| {
        let pos1 = b.shift(pos_sk, 0, 1);
        b.app2(c.int_add, b.var("_w"), pos1)
    });
    let s1 = b.cong(i, i, add_pos_fn, y, neg_k_plus_a, y_eq);
    let s2 = b.cong(
        i,
        i,
        add_pos_fn,
        neg_k_plus_a,
        a_plus_neg_k,
        b.app2(o.int_add_comm, neg_k, a),
    );
    let s3 = b.apps(b.c0(o.int_add_assoc), &[a, neg_k, pos_sk]);
    let add_a_fn = b.lam("_w", i, |b| {
        let a1 = b.shift(a, 0, 1);
        b.app2(c.int_add, a1, b.var("_w"))
    });
    let s4 = b.cong(
        i,
        i,
        add_a_fn,
        b.app2(c.int_add, neg_k, pos_sk),
        b.c0(c.int_zero),
        b.app1(o.int_add_neg_right, neg_k),
    );
    let s5 = b.app1(o.int_add_zero_right, a);
    let eq = b.trans_chain(i, lhs, &[(t1, s1), (t2, s2), (t3, s3), (t4, s4), (a, s5)]);
    lt_from_add_succ(b, c, o, y, a, k, eq)
}

/// From `eq : Id Int (int_add a (NonNeg k)) b`, prove `Id Int (int_sub b a) (NonNeg k)`.
fn sub_eq_nonneg_from_add(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    nk: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let nk_plus_a = b.app2(c.int_add, nk, a);
    let a_plus_nk = b.app2(c.int_add, a, nk);
    let comm = b.app2(o.int_add_comm, nk, a);
    let nk_plus_a_eq_y = b.trans(i, nk_plus_a, a_plus_nk, y, comm, eq);
    let nk_eq_sub = b.apps(b.c0(o.int_add_right_inv), &[nk, a, y, nk_plus_a_eq_y]);
    b.sym(i, nk, b.app2(c.int_sub, y, a), nk_eq_sub)
}

/// From `eq : Id Int (int_add b (NonNeg (Succ k))) a`, prove `Id Int (int_sub b a) (NegSucc k)`.
fn sub_eq_negsucc_from_lt_rev(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    a: TermHandle,
    y: TermHandle,
    k: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let neg_k = b.app1(c.int_negsucc, k);
    let pos_sk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
    let neg_k_plus_a = b.app2(c.int_add, neg_k, a);
    let a_plus_neg_k = b.app2(c.int_add, a, neg_k);
    let y_plus_pos = b.app2(c.int_add, y, pos_sk);
    let t2 = b.app2(c.int_add, y_plus_pos, neg_k);
    let t3 = b.app2(c.int_add, y, b.app2(c.int_add, pos_sk, neg_k));
    let t4 = b.app2(c.int_add, y, b.c0(c.int_zero));
    let s1 = b.app2(o.int_add_comm, neg_k, a);
    let eq_sym = b.sym(i, y_plus_pos, a, eq);
    let add_neg_fn = b.lam("_w", i, |b| {
        let neg1 = b.shift(neg_k, 0, 1);
        b.app2(c.int_add, b.var("_w"), neg1)
    });
    let s2 = b.cong(i, i, add_neg_fn, a, y_plus_pos, eq_sym);
    let s3 = b.apps(b.c0(o.int_add_assoc), &[y, pos_sk, neg_k]);
    let add_y_fn = b.lam("_w", i, |b| {
        let y1 = b.shift(y, 0, 1);
        b.app2(c.int_add, y1, b.var("_w"))
    });
    let s4 = b.cong(
        i,
        i,
        add_y_fn,
        b.app2(c.int_add, pos_sk, neg_k),
        b.c0(c.int_zero),
        b.app1(o.int_add_neg_left, neg_k),
    );
    let s5 = b.app1(o.int_add_zero_right, y);
    let neg_k_plus_a_eq_y = b.trans_chain(
        i,
        neg_k_plus_a,
        &[(a_plus_neg_k, s1), (t2, s2), (t3, s3), (t4, s4), (y, s5)],
    );
    let neg_k_eq_sub = b.apps(b.c0(o.int_add_right_inv), &[neg_k, a, y, neg_k_plus_a_eq_y]);
    b.sym(i, neg_k, b.app2(c.int_sub, y, a), neg_k_eq_sub)
}

fn split_sub_pred(
    b: &Builder<'_>,
    c: IntegerCore,
    pred_decl: u32,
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
    let i = b.c0(c.int);
    let n = b.c0(c.nat);
    let two = b.two();
    let irec = b.c_level(c.int_rec, 0);
    b.lam("a", i, |b| {
        b.lam("y", i, |b| {
            let a = b.var("a");
            let y = b.var("y");
            let sub = b.app2(c.int_sub, y, a);
            let motive = b.lam("d", i, |b| {
                let a = b.var("a");
                let y = b.var("y");
                let d = b.var("d");
                let sub = b.app2(c.int_sub, y, a);
                let h_ty = b.id(i, sub, d);
                let p_ty = b.id(two, b.app1(pred_decl, d), expected);
                let g = build_goal(b, a, y);
                b.arrow(h_ty, b.arrow(p_ty, g))
            });
            let nonneg = b.lam("k", n, |b| {
                let a = b.var("a");
                let y = b.var("y");
                let k = b.var("k");
                let d = b.app1(c.int_nonneg, k);
                let sub = b.app2(c.int_sub, y, a);
                let h_ty = b.id(i, sub, d);
                b.lam("h", h_ty, |b| {
                    let k = b.var("k");
                    let d = b.app1(c.int_nonneg, k);
                    let p_ty = b.id(two, b.app1(pred_decl, d), expected);
                    b.lam("p", p_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let k = b.var("k");
                        let h = b.var("h");
                        build_nonneg(b, a, y, k, h)
                    })
                })
            });
            let negsucc = b.lam("k", n, |b| {
                let a = b.var("a");
                let y = b.var("y");
                let k = b.var("k");
                let d = b.app1(c.int_negsucc, k);
                let sub = b.app2(c.int_sub, y, a);
                let h_ty = b.id(i, sub, d);
                b.lam("h", h_ty, |b| {
                    let k = b.var("k");
                    let d = b.app1(c.int_negsucc, k);
                    let p_ty = b.id(two, b.app1(pred_decl, d), expected);
                    b.lam("p", p_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let k = b.var("k");
                        let h = b.var("h");
                        build_negsucc(b, a, y, k, h)
                    })
                })
            });
            let elim = b.apps(irec, &[motive, nonneg, negsucc, sub]);
            b.apps(elim, &[b.refl(i, sub)])
        })
    })
}

pub(super) fn emit_compare_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    ops: IntegerCompareOps,
) -> Option<IntegerCompareLaws> {
    // 1. int_le_bool_true_to_le
    let int_le_bool_true_to_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p = b.id(two, b.app2(ops.int_le_bool, a, y), b.two_one());
                    b.arrow(p, b.app2(c.int_le, a, y))
                })
            })
        },
        |b| {
            split_sub_pred(
                b,
                c,
                ops.int_is_nonneg,
                b.two_one(),
                |b, a, y| b.app2(c.int_le, a, y),
                |b, a, y, k, h| {
                    let eq = add_nonneg_from_sub(b, c, o, a, y, k, h);
                    b.ascribe(b.app2(c.int_le, a, y), b.pair(k, eq))
                },
                |b, a, y, _k, _h| two_disc(b, false, b.app2(c.int_le, a, y), b.var("p")),
            )
        },
    )?;

    // 2. int_le_to_le_bool_true
    let int_le_to_le_bool_true = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, a, y),
                        b.id(two, b.app2(ops.int_le_bool, a, y), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam("h", b.app2(c.int_le, a, y), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let nk = b.app1(c.int_nonneg, b.fst(h));
                        let sub_eq = sub_eq_nonneg_from_add(b, c, o, a, y, nk, b.snd(h));
                        let pred = b.lam("_w", i, |b| b.app1(ops.int_is_nonneg, b.var("_w")));
                        b.cong(i, two, pred, b.app2(c.int_sub, y, a), nk, sub_eq)
                    })
                })
            })
        },
    )?;

    // 3. int_le_bool_false_to_lt
    let int_le_bool_false_to_lt = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p = b.id(two, b.app2(ops.int_le_bool, a, y), b.two_zero());
                    b.arrow(p, b.app2(c.int_lt, y, a))
                })
            })
        },
        |b| {
            split_sub_pred(
                b,
                c,
                ops.int_is_nonneg,
                b.two_zero(),
                |b, a, y| b.app2(c.int_lt, y, a),
                |b, a, y, _k, _h| two_disc(b, true, b.app2(c.int_lt, y, a), b.var("p")),
                |b, a, y, k, h| lt_rev_from_sub_negsucc(b, c, o, a, y, k, h),
            )
        },
    )?;

    // 4. int_lt_to_le_bool_false
    let int_lt_to_le_bool_false = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_lt, y, a),
                        b.id(two, b.app2(ops.int_le_bool, a, y), b.two_zero()),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam("h", b.app2(c.int_lt, y, a), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let (k, eq) = add_succ_from_lt(b, c, o, y, a, h);
                        let sub_eq = sub_eq_negsucc_from_lt_rev(b, c, o, a, y, k, eq);
                        let pred = b.lam("_w", i, |b| b.app1(ops.int_is_nonneg, b.var("_w")));
                        b.cong(
                            i,
                            two,
                            pred,
                            b.app2(c.int_sub, y, a),
                            b.app1(c.int_negsucc, k),
                            sub_eq,
                        )
                    })
                })
            })
        },
    )?;

    // 5. int_lt_bool_true_to_lt
    let int_lt_bool_true_to_lt = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p = b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_one());
                    b.arrow(p, b.app2(c.int_lt, a, y))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            split_sub_pred(
                b,
                c,
                ops.int_is_pos,
                b.two_one(),
                |b, a, y| b.app2(c.int_lt, a, y),
                |b, _a, _y, k, _h| {
                    let motive = b.lam("m", n, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let m = b.var("m");
                        let d = b.app1(c.int_nonneg, m);
                        let h_ty = b.id(i, b.app2(c.int_sub, y, a), d);
                        let p_ty = b.id(two, b.app1(ops.int_is_pos, d), b.two_one());
                        b.arrow(h_ty, b.arrow(p_ty, b.app2(c.int_lt, a, y)))
                    });
                    let z_case = b.lam(
                        "_hz",
                        b.id(
                            i,
                            b.app2(c.int_sub, b.var("y"), b.var("a")),
                            b.c0(c.int_zero),
                        ),
                        |b| {
                            b.lam("pz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                two_disc(
                                    b,
                                    false,
                                    b.app2(c.int_lt, b.var("a"), b.var("y")),
                                    b.var("pz"),
                                )
                            })
                        },
                    );
                    let s_case = b.lam("m", n, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let m = b.var("m");
                        let dm = b.app1(c.int_nonneg, m);
                        let ih_ty = b.arrow(
                            b.id(i, b.app2(c.int_sub, y, a), dm),
                            b.arrow(
                                b.id(two, b.app1(ops.int_is_pos, dm), b.two_one()),
                                b.app2(c.int_lt, a, y),
                            ),
                        );
                        b.lam("_ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let sm = b.app1(c.nat_succ, b.var("m"));
                            let dsm = b.app1(c.int_nonneg, sm);
                            b.lam("hs", b.id(i, b.app2(c.int_sub, y, a), dsm), |b| {
                                b.lam("_ps", b.id(two, b.two_one(), b.two_one()), |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let m = b.var("m");
                                    let sm = b.app1(c.nat_succ, m);
                                    let eq = add_nonneg_from_sub(b, c, o, a, y, sm, b.var("hs"));
                                    lt_from_add_succ(b, c, o, a, y, m, eq)
                                })
                            })
                        })
                    });
                    let elim = b.apps(nrec, &[motive, z_case, s_case, k]);
                    b.apps(elim, &[b.var("h"), b.var("p")])
                },
                |b, a, y, _k, _h| two_disc(b, false, b.app2(c.int_lt, a, y), b.var("p")),
            )
        },
    )?;

    // 6. int_lt_to_lt_bool_true
    let int_lt_to_lt_bool_true = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_lt, a, y),
                        b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam("h", b.app2(c.int_lt, a, y), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let (k, eq) = add_succ_from_lt(b, c, o, a, y, h);
                        let nsk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
                        let sub_eq = sub_eq_nonneg_from_add(b, c, o, a, y, nsk, eq);
                        let pred = b.lam("_w", i, |b| b.app1(ops.int_is_pos, b.var("_w")));
                        b.cong(i, two, pred, b.app2(c.int_sub, y, a), nsk, sub_eq)
                    })
                })
            })
        },
    )?;

    // 7. int_lt_bool_false_to_le
    let int_lt_bool_false_to_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p = b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_zero());
                    b.arrow(p, b.app2(c.int_le, y, a))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            split_sub_pred(
                b,
                c,
                ops.int_is_pos,
                b.two_zero(),
                |b, a, y| b.app2(c.int_le, y, a),
                |b, _a, _y, k, _h| {
                    let motive = b.lam("m", n, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let m = b.var("m");
                        let d = b.app1(c.int_nonneg, m);
                        let h_ty = b.id(i, b.app2(c.int_sub, y, a), d);
                        let p_ty = b.id(two, b.app1(ops.int_is_pos, d), b.two_zero());
                        b.arrow(h_ty, b.arrow(p_ty, b.app2(c.int_le, y, a)))
                    });
                    let z_case = b.lam(
                        "hz",
                        b.id(
                            i,
                            b.app2(c.int_sub, b.var("y"), b.var("a")),
                            b.c0(c.int_zero),
                        ),
                        |b| {
                            b.lam("_pz", b.id(two, b.two_zero(), b.two_zero()), |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let a_eq_y = add_nonneg_from_sub(
                                    b,
                                    c,
                                    o,
                                    a,
                                    y,
                                    b.c0(c.nat_zero),
                                    b.var("hz"),
                                );
                                let y_eq_a = b.sym(i, a, y, a_eq_y);
                                b.apps(b.c0(o.int_eq_to_le), &[y, a, y_eq_a])
                            })
                        },
                    );
                    let s_case = b.lam("m", n, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let m = b.var("m");
                        let dm = b.app1(c.int_nonneg, m);
                        let ih_ty = b.arrow(
                            b.id(i, b.app2(c.int_sub, y, a), dm),
                            b.arrow(
                                b.id(two, b.app1(ops.int_is_pos, dm), b.two_zero()),
                                b.app2(c.int_le, y, a),
                            ),
                        );
                        b.lam("_ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let dsm = b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("m")));
                            b.lam("_hs", b.id(i, b.app2(c.int_sub, y, a), dsm), |b| {
                                b.lam("ps", b.id(two, b.two_one(), b.two_zero()), |b| {
                                    two_disc(
                                        b,
                                        true,
                                        b.app2(c.int_le, b.var("y"), b.var("a")),
                                        b.var("ps"),
                                    )
                                })
                            })
                        })
                    });
                    let elim = b.apps(nrec, &[motive, z_case, s_case, k]);
                    b.apps(elim, &[b.var("h"), b.var("p")])
                },
                |b, a, y, k, h| {
                    let lt = lt_rev_from_sub_negsucc(b, c, o, a, y, k, h);
                    b.apps(b.c0(o.int_lt_to_le), &[y, a, lt])
                },
            )
        },
    )?;

    // 8. int_le_to_lt_bool_false
    let int_le_to_lt_bool_false = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, y, a),
                        b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_zero()),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam("h", b.app2(c.int_le, y, a), |b| {
                        let k = b.fst(b.var("h"));
                        let motive = b.lam("m", n, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let m = b.var("m");
                            let nm = b.app1(c.int_nonneg, m);
                            let eq_ty = b.id(i, b.app2(c.int_add, y, nm), a);
                            b.arrow(
                                eq_ty,
                                b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_zero()),
                            )
                        });
                        let z_case = b.lam("eq", b.id(i, b.var("y"), b.var("a")), |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let sub_fn = b.lam("_w", i, |b| {
                                let a1 = b.shift(a, 0, 1);
                                b.app2(c.int_sub, b.var("_w"), a1)
                            });
                            let s1 = b.cong(i, i, sub_fn, y, a, b.var("eq"));
                            let s2 = b.app1(o.int_sub_self_zero, a);
                            let sub_eq = b.trans(
                                i,
                                b.app2(c.int_sub, y, a),
                                b.app2(c.int_sub, a, a),
                                b.c0(c.int_zero),
                                s1,
                                s2,
                            );
                            let pred = b.lam("_w", i, |b| b.app1(ops.int_is_pos, b.var("_w")));
                            b.cong(
                                i,
                                two,
                                pred,
                                b.app2(c.int_sub, y, a),
                                b.c0(c.int_zero),
                                sub_eq,
                            )
                        });
                        let s_case = b.lam("m", n, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let m = b.var("m");
                            let nm = b.app1(c.int_nonneg, m);
                            let ih_ty = b.arrow(
                                b.id(i, b.app2(c.int_add, y, nm), a),
                                b.id(two, b.app2(ops.int_lt_bool, a, y), b.two_zero()),
                            );
                            b.lam("_ih", ih_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let nsm = b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("m")));
                                b.lam("eq", b.id(i, b.app2(c.int_add, y, nsm), a), |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let m = b.var("m");
                                    let sub_eq =
                                        sub_eq_negsucc_from_lt_rev(b, c, o, a, y, m, b.var("eq"));
                                    let pred =
                                        b.lam("_w", i, |b| b.app1(ops.int_is_pos, b.var("_w")));
                                    b.cong(
                                        i,
                                        two,
                                        pred,
                                        b.app2(c.int_sub, y, a),
                                        b.app1(c.int_negsucc, m),
                                        sub_eq,
                                    )
                                })
                            })
                        });
                        let elim = b.apps(nrec, &[motive, z_case, s_case, k]);
                        b.apps(elim, &[b.snd(b.var("h"))])
                    })
                })
            })
        },
    )?;

    // 9. int_eq_bool_false_to_ne : Π(a y : Int). Id Two (int_eq_bool a y) TwoZero -> (int_lt a y) + (int_lt y a)
    let int_eq_bool_false_to_ne = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p = b.id(two, b.app2(ops.int_eq_bool, a, y), b.two_zero());
                    let ne = b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                    b.arrow(p, ne)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let p_ty = b.id(two, b.app2(ops.int_eq_bool, a, y), b.two_zero());
                    b.lam("p", p_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let sub = b.app2(c.int_sub, y, a);
                        let motive = b.lam("d", i, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let d = b.var("d");
                            let h_ty = b.id(i, b.app2(c.int_sub, y, a), d);
                            let ne = b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                            b.arrow(h_ty, ne)
                        });
                        let nonneg = b.lam("k", n, |b| {
                            let nm = b.lam("m", n, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let m = b.var("m");
                                let h_ty =
                                    b.id(i, b.app2(c.int_sub, y, a), b.app1(c.int_nonneg, m));
                                let ne =
                                    b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                                b.arrow(h_ty, ne)
                            });
                            let z_case = b.lam(
                                "hz",
                                b.id(
                                    i,
                                    b.app2(c.int_sub, b.var("y"), b.var("a")),
                                    b.c0(c.int_zero),
                                ),
                                |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let a_eq_y = add_nonneg_from_sub(
                                        b,
                                        c,
                                        o,
                                        a,
                                        y,
                                        b.c0(c.nat_zero),
                                        b.var("hz"),
                                    );
                                    let eq_one =
                                        b.apps(b.c0(ops.int_eq_to_eq_bool_true), &[a, y, a_eq_y]);
                                    let one_eq_zero = b.trans(
                                        two,
                                        b.two_one(),
                                        b.app2(ops.int_eq_bool, a, y),
                                        b.two_zero(),
                                        b.sym(
                                            two,
                                            b.app2(ops.int_eq_bool, a, y),
                                            b.two_one(),
                                            eq_one,
                                        ),
                                        b.var("p"),
                                    );
                                    let ne = b
                                        .tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                                    two_disc(b, true, ne, one_eq_zero)
                                },
                            );
                            let s_case = b.lam("m", n, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let m = b.var("m");
                                let ih_ty = b.arrow(
                                    b.id(i, b.app2(c.int_sub, y, a), b.app1(c.int_nonneg, m)),
                                    b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a)),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let sm = b.app1(c.nat_succ, b.var("m"));
                                    b.lam(
                                        "hs",
                                        b.id(i, b.app2(c.int_sub, y, a), b.app1(c.int_nonneg, sm)),
                                        |b| {
                                            let a = b.var("a");
                                            let y = b.var("y");
                                            let m = b.var("m");
                                            let sm = b.app1(c.nat_succ, m);
                                            let eq =
                                                add_nonneg_from_sub(b, c, o, a, y, sm, b.var("hs"));
                                            let lt = lt_from_add_succ(b, c, o, a, y, m, eq);
                                            let ne = b.tagged_sum(
                                                b.app2(c.int_lt, a, y),
                                                b.app2(c.int_lt, y, a),
                                            );
                                            b.ascribe(ne, b.pair(b.two_zero(), lt))
                                        },
                                    )
                                })
                            });
                            b.apps(nrec, &[nm, z_case, s_case, b.var("k")])
                        });
                        let negsucc = b.lam("k", n, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let k = b.var("k");
                            b.lam(
                                "h",
                                b.id(i, b.app2(c.int_sub, y, a), b.app1(c.int_negsucc, k)),
                                |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let lt = lt_rev_from_sub_negsucc(
                                        b,
                                        c,
                                        o,
                                        a,
                                        y,
                                        b.var("k"),
                                        b.var("h"),
                                    );
                                    let ne = b
                                        .tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                                    b.ascribe(ne, b.pair(b.two_one(), lt))
                                },
                            )
                        });
                        let elim = b.apps(irec, &[motive, nonneg, negsucc, sub]);
                        b.apps(elim, &[b.refl(i, sub)])
                    })
                })
            })
        },
    )?;

    // 10. int_ne_to_eq_bool_false : Π(a y : Int). ((int_lt a y) + (int_lt y a)) -> Id Two (int_eq_bool a y) TwoZero
    let int_ne_to_eq_bool_false = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ne = b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                    b.arrow(ne, b.id(two, b.app2(ops.int_eq_bool, a, y), b.two_zero()))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ne = b.tagged_sum(b.app2(c.int_lt, a, y), b.app2(c.int_lt, y, a));
                    b.lam("h", ne, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let eq_val = b.app2(ops.int_eq_bool, a, y);
                        // Case-split `b = int_eq_bool a y : Two` with `p : Id Two (int_eq_bool a y) b`.
                        let motive = b.lam("b", two, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let bv = b.var("b");
                            let p_ty = b.id(two, b.app2(ops.int_eq_bool, a, y), bv);
                            b.arrow(p_ty, b.id(two, bv, b.two_zero()))
                        });
                        let zb = b.lam(
                            "_pz",
                            b.id(two, b.app2(ops.int_eq_bool, a, y), b.two_zero()),
                            |b| b.refl(two, b.two_zero()),
                        );
                        let ob = b.lam(
                            "po",
                            b.id(two, b.app2(ops.int_eq_bool, a, y), b.two_one()),
                            |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let h = b.var("h");
                                let target = b.id(two, b.two_one(), b.two_zero());
                                let fam_motive = b.lam("_fm", two, |b| b.type_n(0));
                                let cm = b.lam("tag", two, |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let payload = b.case_two(
                                        fam_motive,
                                        b.app2(c.int_lt, a, y),
                                        b.app2(c.int_lt, y, a),
                                        b.var("tag"),
                                    );
                                    b.arrow(payload, target)
                                });
                                let left_absurd = b.lam("lt", b.app2(c.int_lt, a, y), |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let a_eq_y = b.apps(
                                        b.c0(ops.int_eq_bool_true_to_eq),
                                        &[a, y, b.var("po")],
                                    );
                                    let looped = b.apps(
                                        b.c0(o.int_lt_subst_left),
                                        &[a, y, y, a_eq_y, b.var("lt")],
                                    );
                                    let absurd = b.apps(b.c0(o.int_lt_irrefl), &[y, looped]);
                                    b.empty_elim(target, absurd)
                                });
                                let right_absurd = b.lam("gt", b.app2(c.int_lt, y, a), |b| {
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let a_eq_y = b.apps(
                                        b.c0(ops.int_eq_bool_true_to_eq),
                                        &[a, y, b.var("po")],
                                    );
                                    let looped = b.apps(
                                        b.c0(o.int_lt_subst_right),
                                        &[y, a, y, a_eq_y, b.var("gt")],
                                    );
                                    let absurd = b.apps(b.c0(o.int_lt_irrefl), &[y, looped]);
                                    b.empty_elim(target, absurd)
                                });
                                b.apps(
                                    b.case_two(cm, left_absurd, right_absurd, b.fst(h)),
                                    &[b.snd(h)],
                                )
                            },
                        );
                        let elim = b.case_two(motive, zb, ob, eq_val);
                        b.apps(elim, &[b.refl(two, eq_val)])
                    })
                })
            })
        },
    )?;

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

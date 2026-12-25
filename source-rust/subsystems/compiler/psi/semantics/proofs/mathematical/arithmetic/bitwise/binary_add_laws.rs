// Emits parity-based binary addition step lemmas (`int_succ_double`, `int_succ_odd`,
// `int_add_{dd,do,od,oo}`, and `int_sub_add_cancel_right`) for `IntegerBinaryAddLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_binary_add_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerBinaryAddLaws> {
    // Helper: int_double_add : (a b : Int) -> Id Int (int_add (int_double a) (int_double b)) (int_double (int_add a b))
    let int_double_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("b");
                    builder.id(
                        int_type,
                        builder.app2(
                            core.int_add,
                            builder.app1(core.int_double, left_term),
                            builder.app1(core.int_double, right_term),
                        ),
                        builder.app1(
                            core.int_double,
                            builder.app2(core.int_add, left_term, right_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("b");
                    let da = builder.app1(core.int_double, left_term);
                    let dy = builder.app1(core.int_double, right_term);
                    let aa = builder.app2(core.int_add, left_term, left_term);
                    let yy = builder.app2(core.int_add, right_term, right_term);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let s0 = builder.app2(core.int_add, da, dy);
                    let s1 = builder.app2(core.int_add, aa, dy);
                    let s2 = builder.app2(core.int_add, aa, yy);
                    let s3 = builder.app2(
                        core.int_add,
                        left_term,
                        builder.app2(core.int_add, left_term, yy),
                    );
                    let s4 = builder.app2(
                        core.int_add,
                        left_term,
                        builder.app2(core.int_add, ay, right_term),
                    );
                    let s5 = builder.app2(
                        core.int_add,
                        left_term,
                        builder.app2(core.int_add, right_term, ay),
                    );
                    let s6 = builder.app2(core.int_add, ay, ay);
                    let s7 = builder.app1(core.int_double, ay);
                    let e01 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(core.int_add, builder.var("t"), builder.shift(dy, 0, 1))
                        }),
                        da,
                        aa,
                        builder.app1(order_laws.int_double_eq_add, left_term),
                    );
                    let e12 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(core.int_add, builder.shift(aa, 0, 1), builder.var("t"))
                        }),
                        dy,
                        yy,
                        builder.app1(order_laws.int_double_eq_add, right_term),
                    );
                    let e23 = builder.apps(
                        builder.c0(order_laws.int_add_assoc),
                        &[left_term, left_term, yy],
                    );
                    let e34 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(
                                core.int_add,
                                builder.shift(left_term, 0, 1),
                                builder.var("t"),
                            )
                        }),
                        builder.app2(core.int_add, left_term, yy),
                        builder.app2(core.int_add, ay, right_term),
                        builder.sym(
                            int_type,
                            builder.app2(core.int_add, ay, right_term),
                            builder.app2(core.int_add, left_term, yy),
                            builder.apps(
                                builder.c0(order_laws.int_add_assoc),
                                &[left_term, right_term, right_term],
                            ),
                        ),
                    );
                    let e45 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(
                                core.int_add,
                                builder.shift(left_term, 0, 1),
                                builder.var("t"),
                            )
                        }),
                        builder.app2(core.int_add, ay, right_term),
                        builder.app2(core.int_add, right_term, ay),
                        builder.app2(order_laws.int_add_comm, ay, right_term),
                    );
                    let e56 = builder.sym(
                        int_type,
                        s6,
                        s5,
                        builder.apps(
                            builder.c0(order_laws.int_add_assoc),
                            &[left_term, right_term, ay],
                        ),
                    );
                    let e67 = builder.sym(
                        int_type,
                        s7,
                        s6,
                        builder.app1(order_laws.int_double_eq_add, ay),
                    );
                    let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                    let t2 = builder.trans(int_type, s0, s2, s3, t1, e23);
                    let t3 = builder.trans(int_type, s0, s3, s4, t2, e34);
                    let t4 = builder.trans(int_type, s0, s4, s5, t3, e45);
                    let t5 = builder.trans(int_type, s0, s5, s6, t4, e56);
                    builder.trans(int_type, s0, s6, s7, t5, e67)
                })
            })
        },
    )?;

    // int_sub_add_cancel_right : (x y : Int) -> Id Int (int_sub (int_add x y) y) x
    let int_sub_add_cancel_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app2(
                            core.int_sub,
                            builder.app2(core.int_add, value_term, right_term),
                            right_term,
                        ),
                        value_term,
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let neg_y = builder.app1(core.int_neg, right_term);
                    let zero = builder.c0(core.int_zero);
                    let s0 = builder.app2(
                        core.int_sub,
                        builder.app2(core.int_add, value_term, right_term),
                        right_term,
                    );
                    let y_negy = builder.app2(core.int_add, right_term, neg_y);
                    let s1 = builder.app2(core.int_add, value_term, y_negy);
                    let s2 = builder.app2(core.int_add, value_term, zero);
                    let e01 = builder.apps(
                        builder.c0(order_laws.int_add_assoc),
                        &[value_term, right_term, neg_y],
                    );
                    let e12 = builder.cong(
                        int_type,
                        int_type,
                        builder.lam("t", int_type, |builder| {
                            builder.app2(
                                core.int_add,
                                builder.shift(value_term, 0, 1),
                                builder.var("t"),
                            )
                        }),
                        y_negy,
                        zero,
                        builder.app1(order_laws.int_add_neg_right, right_term),
                    );
                    let e23 = builder.app1(order_laws.int_add_zero_right, value_term);
                    let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                    builder.trans(int_type, s0, s2, value_term, t1, e23)
                })
            })
        },
    )?;

    // int_succ_double : (x dx ox : Int) -> Id Int (int_double x) dx -> Id Int (int_odd x) ox -> Id Int (int_add dx int_one) ox
    let int_succ_double = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("dx", int_type, |builder| {
                    builder.pi("ox", int_type, |builder| {
                        let value_term = builder.var("x");
                        let dx = builder.var("dx");
                        let ox = builder.var("ox");
                        let one = builder.c0(core.int_one);
                        let h1 =
                            builder.id(int_type, builder.app1(core.int_double, value_term), dx);
                        let h2 = builder.id(int_type, builder.app1(core.int_odd, value_term), ox);
                        let goal_type =
                            builder.id(int_type, builder.app2(core.int_add, dx, one), ox);
                        builder.arrow(h1, builder.arrow(h2, goal_type))
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("dx", int_type, |builder| {
                    builder.lam("ox", int_type, |builder| {
                        let value_term = builder.var("x");
                        let dx = builder.var("dx");
                        let h1 =
                            builder.id(int_type, builder.app1(core.int_double, value_term), dx);
                        builder.lam("eq_dx", h1, |builder| {
                            let value_term = builder.var("x");
                            let ox = builder.var("ox");
                            let h2 =
                                builder.id(int_type, builder.app1(core.int_odd, value_term), ox);
                            builder.lam("eq_ox", h2, |builder| {
                                let value_term = builder.var("x");
                                let dx = builder.var("dx");
                                let ox = builder.var("ox");
                                let eq_dx = builder.var("eq_dx");
                                let eq_ox = builder.var("eq_ox");
                                let one = builder.c0(core.int_one);
                                let d_x = builder.app1(core.int_double, value_term);
                                let o_x = builder.app1(core.int_odd, value_term);
                                let s0 = builder.app2(core.int_add, dx, one);
                                let s1 = builder.app2(core.int_add, d_x, one);
                                let e01 = builder.cong(
                                    int_type,
                                    int_type,
                                    builder.lam("t", int_type, |builder| {
                                        builder.app2(core.int_add, builder.var("t"), one)
                                    }),
                                    dx,
                                    d_x,
                                    builder.sym(int_type, d_x, dx, eq_dx),
                                );
                                let e12 = builder.sym(
                                    int_type,
                                    o_x,
                                    s1,
                                    builder.app1(order_laws.int_odd_eq_add, value_term),
                                );
                                let t1 = builder.trans(int_type, s0, s1, o_x, e01, e12);
                                builder.trans(int_type, s0, o_x, ox, t1, eq_ox)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_succ_odd : (x s ox ds : Int) -> Id Int (int_odd x) ox -> Id Int (int_add x int_one) s -> Id Int (int_double s) ds -> Id Int (int_add ox int_one) ds
    #[rustfmt::skip]
    let int_succ_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("s", int_type, |builder| {
                    builder.pi("ox", int_type, |builder| {
                        builder.pi("ds", int_type, |builder| {
                            let value_term = builder.var("x");
                            let step_term = builder.var("s");
                            let ox = builder.var("ox");
                            let ds = builder.var("ds");
                            let one = builder.c0(core.int_one);
                            let h1 = builder.id(int_type, builder.app1(core.int_odd, value_term), ox);
                            let h2 = builder.id(int_type, builder.app2(core.int_add, value_term, one), step_term);
                            let h3 = builder.id(int_type, builder.app1(core.int_double, step_term), ds);
                            let goal_type = builder.id(int_type, builder.app2(core.int_add, ox, one), ds);
                            builder.arrow(h1, builder.arrow(h2, builder.arrow(h3, goal_type)))
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("s", int_type, |builder| {
                    builder.lam("ox", int_type, |builder| {
                        builder.lam("ds", int_type, |builder| {
                            let value_term = builder.var("x");
                            let ox = builder.var("ox");
                            let h1 = builder.id(int_type, builder.app1(core.int_odd, value_term), ox);
                            builder.lam("eq_ox", h1, |builder| {
                                let value_term = builder.var("x");
                                let step_term = builder.var("s");
                                let one = builder.c0(core.int_one);
                                let h2 = builder.id(int_type, builder.app2(core.int_add, value_term, one), step_term);
                                builder.lam("eq_s", h2, |builder| {
                                    let step_term = builder.var("s");
                                    let ds = builder.var("ds");
                                    let h3 = builder.id(int_type, builder.app1(core.int_double, step_term), ds);
                                    builder.lam("eq_ds", h3, |builder| {
                                        let value_term = builder.var("x");
                                        let step_term = builder.var("s");
                                        let ox = builder.var("ox");
                                        let ds = builder.var("ds");
                                        let eq_ox = builder.var("eq_ox");
                                        let eq_s = builder.var("eq_s");
                                        let eq_ds = builder.var("eq_ds");
                                        let one = builder.c0(core.int_one);
                                        let d_x = builder.app1(core.int_double, value_term);
                                        let o_x = builder.app1(core.int_odd, value_term);
                                        let d_1 = builder.app1(core.int_double, one);
                                        let two_sum = builder.app2(core.int_add, one, one);
                                        let x1 = builder.app2(core.int_add, value_term, one);
                                        let s0 = builder.app2(core.int_add, ox, one);
                                        let s1 = builder.app2(core.int_add, o_x, one);
                                        let s2 =
                                            builder.app2(core.int_add, builder.app2(core.int_add, d_x, one), one);
                                        let s3 = builder.app2(core.int_add, d_x, two_sum);
                                        let s4 = builder.app2(core.int_add, d_x, d_1);
                                        let s5 = builder.app1(core.int_double, x1);
                                        let s6 = builder.app1(core.int_double, step_term);
                                        let e01 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("t", int_type, |builder| builder.app2(core.int_add, builder.var("t"), one)),
                                            ox,
                                            o_x,
                                            builder.sym(int_type, o_x, ox, eq_ox),
                                        );
                                        let e12 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("t", int_type, |builder| builder.app2(core.int_add, builder.var("t"), one)),
                                            o_x,
                                            builder.app2(core.int_add, d_x, one),
                                            builder.app1(order_laws.int_odd_eq_add, value_term),
                                        );
                                        let e23 = builder.apps(builder.c0(order_laws.int_add_assoc), &[d_x, one, one]);
                                        let e34 = builder.cong(
                                            int_type,
                                            int_type,
                                            builder.lam("t", int_type, |builder| {
                                                builder.app2(core.int_add, builder.shift(d_x, 0, 1), builder.var("t"))
                                            }),
                                            two_sum,
                                            d_1,
                                            builder.sym(
                                                int_type,
                                                d_1,
                                                two_sum,
                                                builder.app1(order_laws.int_double_eq_add, one),
                                            ),
                                        );
                                        let e45 = builder.app2(int_double_add, value_term, one);
                                        let e56 = builder.cong(int_type, int_type, builder.c0(core.int_double), x1, step_term, eq_s);
                                        let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                                        let t2 = builder.trans(int_type, s0, s2, s3, t1, e23);
                                        let t3 = builder.trans(int_type, s0, s3, s4, t2, e34);
                                        let t4 = builder.trans(int_type, s0, s4, s5, t3, e45);
                                        let t5 = builder.trans(int_type, s0, s5, s6, t4, e56);
                                        builder.trans(int_type, s0, s6, ds, t5, eq_ds)
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_add_dd : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_double bh) b -> Id Int (int_double sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    #[rustfmt::skip]
    let int_add_dd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("s", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bh", int_type, |builder| {
                                builder.pi("sh", int_type, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("b");
                                    let step_term = builder.var("s");
                                    let ah = builder.var("ah");
                                    let bh = builder.var("bh");
                                    let sh = builder.var("sh");
                                    let h1 = builder.id(int_type, builder.app1(core.int_double, ah), left_term);
                                    let h2 = builder.id(int_type, builder.app1(core.int_double, bh), right_term);
                                    let h3 = builder.id(int_type, builder.app1(core.int_double, sh), step_term);
                                    let h4 = builder.id(int_type, builder.app2(core.int_add, ah, bh), sh);
                                    let goal_type = builder.id(int_type, builder.app2(core.int_add, left_term, right_term), step_term);
                                    builder.arrow(h1, builder.arrow(h2, builder.arrow(h3, builder.arrow(h4, goal_type))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("s", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bh", int_type, |builder| {
                                builder.lam("sh", int_type, |builder| {
                                    let h1 = builder.id(int_type, builder.app1(core.int_double, builder.var("ah")), builder.var("a"));
                                    builder.lam("ea", h1, |builder| {
                                        let h2 =
                                            builder.id(int_type, builder.app1(core.int_double, builder.var("bh")), builder.var("b"));
                                        builder.lam("eb", h2, |builder| {
                                            let h3 = builder.id(
                                                int_type,
                                                builder.app1(core.int_double, builder.var("sh")),
                                                builder.var("s"),
                                            );
                                            builder.lam("es", h3, |builder| {
                                                let h4 = builder.id(
                                                    int_type,
                                                    builder.app2(core.int_add, builder.var("ah"), builder.var("bh")),
                                                    builder.var("sh"),
                                                );
                                                builder.lam("eh", h4, |builder| {
                                                    let left_term = builder.var("a");
                                                    let right_term = builder.var("b");
                                                    let step_term = builder.var("s");
                                                    let ah = builder.var("ah");
                                                    let bh = builder.var("bh");
                                                    let sh = builder.var("sh");
                                                    let ea = builder.var("ea");
                                                    let eb = builder.var("eb");
                                                    let es = builder.var("es");
                                                    let eh = builder.var("eh");
                                                    let dah = builder.app1(core.int_double, ah);
                                                    let dbh = builder.app1(core.int_double, bh);
                                                    let dsh = builder.app1(core.int_double, sh);
                                                    let abh = builder.app2(core.int_add, ah, bh);
                                                    let s0 = builder.app2(core.int_add, left_term, right_term);
                                                    let s1 = builder.app2(core.int_add, dah, right_term);
                                                    let s2 = builder.app2(core.int_add, dah, dbh);
                                                    let s3 = builder.app1(core.int_double, abh);
                                                    let e01 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("t"),
                                                                builder.shift(right_term, 0, 1),
                                                            )
                                                        }),
                                                        left_term,
                                                        dah,
                                                        builder.sym(int_type, dah, left_term, ea),
                                                    );
                                                    let e12 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.shift(dah, 0, 1),
                                                                builder.var("t"),
                                                            )
                                                        }),
                                                        right_term,
                                                        dbh,
                                                        builder.sym(int_type, dbh, right_term, eb),
                                                    );
                                                    let e23 = builder.app2(int_double_add, ah, bh);
                                                    let e34 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.c0(core.int_double),
                                                        abh,
                                                        sh,
                                                        eh,
                                                    );
                                                    let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                                                    let t2 = builder.trans(int_type, s0, s2, s3, t1, e23);
                                                    let t3 = builder.trans(int_type, s0, s3, dsh, t2, e34);
                                                    builder.trans(int_type, s0, dsh, step_term, t3, es)
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_add_do : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_odd bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    #[rustfmt::skip]
    let int_add_do = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("s", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bh", int_type, |builder| {
                                builder.pi("sh", int_type, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("b");
                                    let step_term = builder.var("s");
                                    let ah = builder.var("ah");
                                    let bh = builder.var("bh");
                                    let sh = builder.var("sh");
                                    let h1 = builder.id(int_type, builder.app1(core.int_double, ah), left_term);
                                    let h2 = builder.id(int_type, builder.app1(core.int_odd, bh), right_term);
                                    let h3 = builder.id(int_type, builder.app1(core.int_odd, sh), step_term);
                                    let h4 = builder.id(int_type, builder.app2(core.int_add, ah, bh), sh);
                                    let goal_type = builder.id(int_type, builder.app2(core.int_add, left_term, right_term), step_term);
                                    builder.arrow(h1, builder.arrow(h2, builder.arrow(h3, builder.arrow(h4, goal_type))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("s", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bh", int_type, |builder| {
                                builder.lam("sh", int_type, |builder| {
                                    let h1 = builder.id(int_type, builder.app1(core.int_double, builder.var("ah")), builder.var("a"));
                                    builder.lam("ea", h1, |builder| {
                                        let h2 =
                                            builder.id(int_type, builder.app1(core.int_odd, builder.var("bh")), builder.var("b"));
                                        builder.lam("eb", h2, |builder| {
                                            let h3 =
                                                builder.id(int_type, builder.app1(core.int_odd, builder.var("sh")), builder.var("s"));
                                            builder.lam("es", h3, |builder| {
                                                let h4 = builder.id(
                                                    int_type,
                                                    builder.app2(core.int_add, builder.var("ah"), builder.var("bh")),
                                                    builder.var("sh"),
                                                );
                                                builder.lam("eh", h4, |builder| {
                                                    let left_term = builder.var("a");
                                                    let right_term = builder.var("b");
                                                    let step_term = builder.var("s");
                                                    let ah = builder.var("ah");
                                                    let bh = builder.var("bh");
                                                    let sh = builder.var("sh");
                                                    let ea = builder.var("ea");
                                                    let eb = builder.var("eb");
                                                    let es = builder.var("es");
                                                    let eh = builder.var("eh");
                                                    let one = builder.c0(core.int_one);
                                                    let dah = builder.app1(core.int_double, ah);
                                                    let dbh = builder.app1(core.int_double, bh);
                                                    let obh = builder.app1(core.int_odd, bh);
                                                    let dsh = builder.app1(core.int_double, sh);
                                                    let osh = builder.app1(core.int_odd, sh);
                                                    let abh = builder.app2(core.int_add, ah, bh);
                                                    let dbh1 = builder.app2(core.int_add, dbh, one);
                                                    let s0 = builder.app2(core.int_add, left_term, right_term);
                                                    let s1 = builder.app2(core.int_add, dah, right_term);
                                                    let s2 = builder.app2(core.int_add, dah, obh);
                                                    let s3 = builder.app2(core.int_add, dah, dbh1);
                                                    let s4 = builder.app2(
                                                        core.int_add,
                                                        builder.app2(core.int_add, dah, dbh),
                                                        one,
                                                    );
                                                    let s5 = builder.app2(
                                                        core.int_add,
                                                        builder.app1(core.int_double, abh),
                                                        one,
                                                    );
                                                    let s6 = builder.app2(core.int_add, dsh, one);
                                                    let e01 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("t"),
                                                                builder.shift(right_term, 0, 1),
                                                            )
                                                        }),
                                                        left_term,
                                                        dah,
                                                        builder.sym(int_type, dah, left_term, ea),
                                                    );
                                                    let e12 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.shift(dah, 0, 1),
                                                                builder.var("t"),
                                                            )
                                                        }),
                                                        right_term,
                                                        obh,
                                                        builder.sym(int_type, obh, right_term, eb),
                                                    );
                                                    let e23 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.shift(dah, 0, 1),
                                                                builder.var("t"),
                                                            )
                                                        }),
                                                        obh,
                                                        dbh1,
                                                        builder.app1(order_laws.int_odd_eq_add, bh),
                                                    );
                                                    let e34 = builder.sym(
                                                        int_type,
                                                        s4,
                                                        s3,
                                                        builder.apps(
                                                            builder.c0(order_laws.int_add_assoc),
                                                            &[dah, dbh, one],
                                                        ),
                                                    );
                                                    let e45 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(core.int_add, builder.var("t"), one)
                                                        }),
                                                        builder.app2(core.int_add, dah, dbh),
                                                        builder.app1(core.int_double, abh),
                                                        builder.app2(int_double_add, ah, bh),
                                                    );
                                                    let e56 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(core.int_add, builder.var("t"), one)
                                                        }),
                                                        builder.app1(core.int_double, abh),
                                                        dsh,
                                                        builder.cong(
                                                            int_type,
                                                            int_type,
                                                            builder.c0(core.int_double),
                                                            abh,
                                                            sh,
                                                            eh,
                                                        ),
                                                    );
                                                    let e67 = builder.sym(
                                                        int_type,
                                                        osh,
                                                        s6,
                                                        builder.app1(order_laws.int_odd_eq_add, sh),
                                                    );
                                                    let t1 = builder.trans(int_type, s0, s1, s2, e01, e12);
                                                    let t2 = builder.trans(int_type, s0, s2, s3, t1, e23);
                                                    let t3 = builder.trans(int_type, s0, s3, s4, t2, e34);
                                                    let t4 = builder.trans(int_type, s0, s4, s5, t3, e45);
                                                    let t5 = builder.trans(int_type, s0, s5, s6, t4, e56);
                                                    let t6 = builder.trans(int_type, s0, s6, osh, t5, e67);
                                                    builder.trans(int_type, s0, osh, step_term, t6, es)
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_add_od : (a b s ah bh sh : Int) -> Id Int (int_odd ah) a -> Id Int (int_double bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    #[rustfmt::skip]
    let int_add_od = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("s", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bh", int_type, |builder| {
                                builder.pi("sh", int_type, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("b");
                                    let step_term = builder.var("s");
                                    let ah = builder.var("ah");
                                    let bh = builder.var("bh");
                                    let sh = builder.var("sh");
                                    let h1 = builder.id(int_type, builder.app1(core.int_odd, ah), left_term);
                                    let h2 = builder.id(int_type, builder.app1(core.int_double, bh), right_term);
                                    let h3 = builder.id(int_type, builder.app1(core.int_odd, sh), step_term);
                                    let h4 = builder.id(int_type, builder.app2(core.int_add, ah, bh), sh);
                                    let goal_type = builder.id(int_type, builder.app2(core.int_add, left_term, right_term), step_term);
                                    builder.arrow(h1, builder.arrow(h2, builder.arrow(h3, builder.arrow(h4, goal_type))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("s", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bh", int_type, |builder| {
                                builder.lam("sh", int_type, |builder| {
                                    let h1 = builder.id(int_type, builder.app1(core.int_odd, builder.var("ah")), builder.var("a"));
                                    builder.lam("ea", h1, |builder| {
                                        let h2 =
                                            builder.id(int_type, builder.app1(core.int_double, builder.var("bh")), builder.var("b"));
                                        builder.lam("eb", h2, |builder| {
                                            let h3 =
                                                builder.id(int_type, builder.app1(core.int_odd, builder.var("sh")), builder.var("s"));
                                            builder.lam("es", h3, |builder| {
                                                let h4 = builder.id(
                                                    int_type,
                                                    builder.app2(core.int_add, builder.var("ah"), builder.var("bh")),
                                                    builder.var("sh"),
                                                );
                                                builder.lam("eh", h4, |builder| {
                                                    let left_term = builder.var("a");
                                                    let right_term = builder.var("b");
                                                    let step_term = builder.var("s");
                                                    let ah = builder.var("ah");
                                                    let bh = builder.var("bh");
                                                    let sh = builder.var("sh");
                                                    let ea = builder.var("ea");
                                                    let eb = builder.var("eb");
                                                    let es = builder.var("es");
                                                    let eh = builder.var("eh");
                                                    let ba_eq = builder.trans(
                                                        int_type,
                                                        builder.app2(core.int_add, bh, ah),
                                                        builder.app2(core.int_add, ah, bh),
                                                        sh,
                                                        builder.app2(order_laws.int_add_comm, bh, ah),
                                                        eh,
                                                    );
                                                    let step = builder.apps(
                                                        builder.c0(int_add_do),
                                                        &[right_term, left_term, step_term, bh, ah, sh, eb, ea, es, ba_eq],
                                                    );
                                                    builder.trans(
                                                        int_type,
                                                        builder.app2(core.int_add, left_term, right_term),
                                                        builder.app2(core.int_add, right_term, left_term),
                                                        step_term,
                                                        builder.app2(order_laws.int_add_comm, left_term, right_term),
                                                        step,
                                                    )
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_add_oo : (a b s ah bh sh sh1 : Int) -> Id Int (int_odd ah) a -> Id Int (int_odd bh) b -> Id Int (int_double sh1) s -> Id Int (int_add ah bh) sh -> Id Int (int_add sh int_one) sh1 -> Id Int (int_add a b) s
    #[rustfmt::skip]
    let int_add_oo = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("s", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bh", int_type, |builder| {
                                builder.pi("sh", int_type, |builder| {
                                    builder.pi("sh1", int_type, |builder| {
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("b");
                                        let step_term = builder.var("s");
                                        let ah = builder.var("ah");
                                        let bh = builder.var("bh");
                                        let sh = builder.var("sh");
                                        let sh1 = builder.var("sh1");
                                        let one = builder.c0(core.int_one);
                                        let h1 = builder.id(int_type, builder.app1(core.int_odd, ah), left_term);
                                        let h2 = builder.id(int_type, builder.app1(core.int_odd, bh), right_term);
                                        let h3 = builder.id(int_type, builder.app1(core.int_double, sh1), step_term);
                                        let h4 = builder.id(int_type, builder.app2(core.int_add, ah, bh), sh);
                                        let h5 = builder.id(int_type, builder.app2(core.int_add, sh, one), sh1);
                                        let goal_type = builder.id(int_type, builder.app2(core.int_add, left_term, right_term), step_term);
                                        builder.arrow(
                                            h1,
                                            builder.arrow(h2, builder.arrow(h3, builder.arrow(h4, builder.arrow(h5, goal_type)))),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("s", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bh", int_type, |builder| {
                                builder.lam("sh", int_type, |builder| {
                                    builder.lam("sh1", int_type, |builder| {
                                        let h1 =
                                            builder.id(int_type, builder.app1(core.int_odd, builder.var("ah")), builder.var("a"));
                                        builder.lam("ea", h1, |builder| {
                                            let h2 =
                                                builder.id(int_type, builder.app1(core.int_odd, builder.var("bh")), builder.var("b"));
                                            builder.lam("eb", h2, |builder| {
                                                let h3 = builder.id(
                                                    int_type,
                                                    builder.app1(core.int_double, builder.var("sh1")),
                                                    builder.var("s"),
                                                );
                                                builder.lam("es", h3, |builder| {
                                                    let h4 = builder.id(
                                                        int_type,
                                                        builder.app2(core.int_add, builder.var("ah"), builder.var("bh")),
                                                        builder.var("sh"),
                                                    );
                                                    builder.lam("eh", h4, |builder| {
                                                        let h5 = builder.id(
                                                            int_type,
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("sh"),
                                                                builder.c0(core.int_one),
                                                            ),
                                                            builder.var("sh1"),
                                                        );
                                                        builder.lam("eh1", h5, |builder| {
                                                            let left_term = builder.var("a");
                                                            let right_term = builder.var("b");
                                                            let step_term = builder.var("s");
                                                            let ah = builder.var("ah");
                                                            let bh = builder.var("bh");
                                                            let sh = builder.var("sh");
                                                            let sh1 = builder.var("sh1");
                                                            let ea = builder.var("ea");
                                                            let eb = builder.var("eb");
                                                            let es = builder.var("es");
                                                            let eh = builder.var("eh");
                                                            let eh1 = builder.var("eh1");
                                                            let one = builder.c0(core.int_one);
                                                            let dah = builder.app1(core.int_double, ah);
                                                            let oah = builder.app1(core.int_odd, ah);
                                                            let dbh = builder.app1(core.int_double, bh);
                                                            let obh = builder.app1(core.int_odd, bh);
                                                            let d1 = builder.app1(core.int_double, one);
                                                            let two_sum =
                                                                builder.app2(core.int_add, one, one);
                                                            let dah1 = builder.app2(core.int_add, dah, one);
                                                            let dbh1 = builder.app2(core.int_add, dbh, one);
                                                            let abh = builder.app2(core.int_add, ah, bh);
                                                            let s0 = builder.app2(core.int_add, left_term, right_term);
                                                            let s1 = builder.app2(core.int_add, oah, right_term);
                                                            let s2 = builder.app2(core.int_add, oah, obh);
                                                            let s3 = builder.app2(core.int_add, dah1, obh);
                                                            let s4 = builder.app2(core.int_add, dah1, dbh1);
                                                            let s5 = builder.app2(
                                                                core.int_add,
                                                                dah,
                                                                builder.app2(core.int_add, one, dbh1),
                                                            );
                                                            let s6 = builder.app2(
                                                                core.int_add,
                                                                dah,
                                                                builder.app2(core.int_add, dbh1, one),
                                                            );
                                                            let s7 = builder.app2(
                                                                core.int_add,
                                                                dah,
                                                                builder.app2(core.int_add, dbh, two_sum),
                                                            );
                                                            let s8 = builder.app2(
                                                                core.int_add,
                                                                builder.app2(core.int_add, dah, dbh),
                                                                two_sum,
                                                            );
                                                            let s9 = builder.app2(
                                                                core.int_add,
                                                                builder.app1(core.int_double, abh),
                                                                two_sum,
                                                            );
                                                            let s10 = builder.app2(
                                                                core.int_add,
                                                                builder.app1(core.int_double, abh),
                                                                d1,
                                                            );
                                                            let s11 = builder.app1(
                                                                core.int_double,
                                                                builder.app2(core.int_add, abh, one),
                                                            );
                                                            let s12 = builder.app1(
                                                                core.int_double,
                                                                builder.app2(core.int_add, sh, one),
                                                            );
                                                            let s13 = builder.app1(core.int_double, sh1);
                                                            let e01 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.var("t"),
                                                                        builder.shift(right_term, 0, 1),
                                                                    )
                                                                }),
                                                                left_term,
                                                                oah,
                                                                builder.sym(int_type, oah, left_term, ea),
                                                            );
                                                            let e12 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.shift(oah, 0, 1),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                right_term,
                                                                obh,
                                                                builder.sym(int_type, obh, right_term, eb),
                                                            );
                                                            let e23 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.var("t"),
                                                                        builder.shift(obh, 0, 1),
                                                                    )
                                                                }),
                                                                oah,
                                                                dah1,
                                                                builder.app1(order_laws.int_odd_eq_add, ah),
                                                            );
                                                            let e34 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.shift(dah1, 0, 1),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                obh,
                                                                dbh1,
                                                                builder.app1(order_laws.int_odd_eq_add, bh),
                                                            );
                                                            let e45 = builder.apps(
                                                                builder.c0(order_laws.int_add_assoc),
                                                                &[dah, one, dbh1],
                                                            );
                                                            let e56 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.shift(dah, 0, 1),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                builder.app2(core.int_add, one, dbh1),
                                                                builder.app2(core.int_add, dbh1, one),
                                                                builder.app2(order_laws.int_add_comm, one, dbh1),
                                                            );
                                                            let e67 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.shift(dah, 0, 1),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                builder.app2(core.int_add, dbh1, one),
                                                                builder.app2(core.int_add, dbh, two_sum),
                                                                builder.apps(
                                                                    builder.c0(order_laws.int_add_assoc),
                                                                    &[dbh, one, one],
                                                                ),
                                                            );
                                                            let e78 = builder.sym(
                                                                int_type,
                                                                s8,
                                                                s7,
                                                                builder.apps(
                                                                    builder.c0(order_laws.int_add_assoc),
                                                                    &[dah, dbh, two_sum],
                                                                ),
                                                            );
                                                            let e89 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.var("t"),
                                                                        two_sum,
                                                                    )
                                                                }),
                                                                builder.app2(core.int_add, dah, dbh),
                                                                builder.app1(core.int_double, abh),
                                                                builder.app2(int_double_add, ah, bh),
                                                            );
                                                            let e910 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.lam("t", int_type, |builder| {
                                                                    builder.app2(
                                                                        core.int_add,
                                                                        builder.shift(
                                                                            builder.app1(
                                                                                core.int_double,
                                                                                abh,
                                                                            ),
                                                                            0,
                                                                            1,
                                                                        ),
                                                                        builder.var("t"),
                                                                    )
                                                                }),
                                                                two_sum,
                                                                d1,
                                                                builder.sym(
                                                                    int_type,
                                                                    d1,
                                                                    two_sum,
                                                                    builder.app1(
                                                                        order_laws.int_double_eq_add,
                                                                        one,
                                                                    ),
                                                                ),
                                                            );
                                                            let e1011 =
                                                                builder.app2(int_double_add, abh, one);
                                                            let e1112 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.c0(core.int_double),
                                                                builder.app2(core.int_add, abh, one),
                                                                builder.app2(core.int_add, sh, one),
                                                                builder.cong(
                                                                    int_type,
                                                                    int_type,
                                                                    builder.lam("t", int_type, |builder| {
                                                                        builder.app2(
                                                                            core.int_add,
                                                                            builder.var("t"),
                                                                            one,
                                                                        )
                                                                    }),
                                                                    abh,
                                                                    sh,
                                                                    eh,
                                                                ),
                                                            );
                                                            let e1213 = builder.cong(
                                                                int_type,
                                                                int_type,
                                                                builder.c0(core.int_double),
                                                                builder.app2(core.int_add, sh, one),
                                                                sh1,
                                                                eh1,
                                                            );
                                                            let trans_proof =
                                                                builder.trans(int_type, s0, s1, s2, e01, e12);
                                                            let trans_proof = builder.trans(int_type, s0, s2, s3, trans_proof, e23);
                                                            let trans_proof = builder.trans(int_type, s0, s3, s4, trans_proof, e34);
                                                            let trans_proof = builder.trans(int_type, s0, s4, s5, trans_proof, e45);
                                                            let trans_proof = builder.trans(int_type, s0, s5, s6, trans_proof, e56);
                                                            let trans_proof = builder.trans(int_type, s0, s6, s7, trans_proof, e67);
                                                            let trans_proof = builder.trans(int_type, s0, s7, s8, trans_proof, e78);
                                                            let trans_proof = builder.trans(int_type, s0, s8, s9, trans_proof, e89);
                                                            let trans_proof =
                                                                builder.trans(int_type, s0, s9, s10, trans_proof, e910);
                                                            let trans_proof =
                                                                builder.trans(int_type, s0, s10, s11, trans_proof, e1011);
                                                            let trans_proof =
                                                                builder.trans(int_type, s0, s11, s12, trans_proof, e1112);
                                                            let trans_proof =
                                                                builder.trans(int_type, s0, s12, s13, trans_proof, e1213);
                                                            builder.trans(int_type, s0, s13, step_term, trans_proof, es)
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;
    Some(IntegerBinaryAddLaws {
        int_sub_add_cancel_right,
        int_succ_double,
        int_succ_odd,
        int_add_dd,
        int_add_do,
        int_add_od,
        int_add_oo,
    })
}

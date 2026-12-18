// Emits parity-based binary addition step lemmas (`int_succ_double`, `int_succ_odd`,
// `int_add_{dd,do,od,oo}`, and `int_sub_add_cancel_right`) for `IntegerBinaryAddLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_binary_add_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
) -> Option<IntegerBinaryAddLaws> {
    // Helper: int_double_add : (a b : Int) -> Id Int (int_add (int_double a) (int_double b)) (int_double (int_add a b))
    let int_double_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let y = b.var("b");
                    b.id(
                        i,
                        b.app2(c.int_add, b.app1(c.int_double, a), b.app1(c.int_double, y)),
                        b.app1(c.int_double, b.app2(c.int_add, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let y = b.var("b");
                    let da = b.app1(c.int_double, a);
                    let dy = b.app1(c.int_double, y);
                    let aa = b.app2(c.int_add, a, a);
                    let yy = b.app2(c.int_add, y, y);
                    let ay = b.app2(c.int_add, a, y);
                    let s0 = b.app2(c.int_add, da, dy);
                    let s1 = b.app2(c.int_add, aa, dy);
                    let s2 = b.app2(c.int_add, aa, yy);
                    let s3 = b.app2(c.int_add, a, b.app2(c.int_add, a, yy));
                    let s4 = b.app2(c.int_add, a, b.app2(c.int_add, ay, y));
                    let s5 = b.app2(c.int_add, a, b.app2(c.int_add, y, ay));
                    let s6 = b.app2(c.int_add, ay, ay);
                    let s7 = b.app1(c.int_double, ay);
                    let e01 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), b.shift(dy, 0, 1))),
                        da,
                        aa,
                        b.app1(o.int_double_eq_add, a),
                    );
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(aa, 0, 1), b.var("t"))),
                        dy,
                        yy,
                        b.app1(o.int_double_eq_add, y),
                    );
                    let e23 = b.apps(b.c0(o.int_add_assoc), &[a, a, yy]);
                    let e34 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(a, 0, 1), b.var("t"))),
                        b.app2(c.int_add, a, yy),
                        b.app2(c.int_add, ay, y),
                        b.sym(
                            i,
                            b.app2(c.int_add, ay, y),
                            b.app2(c.int_add, a, yy),
                            b.apps(b.c0(o.int_add_assoc), &[a, y, y]),
                        ),
                    );
                    let e45 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(a, 0, 1), b.var("t"))),
                        b.app2(c.int_add, ay, y),
                        b.app2(c.int_add, y, ay),
                        b.app2(o.int_add_comm, ay, y),
                    );
                    let e56 = b.sym(i, s6, s5, b.apps(b.c0(o.int_add_assoc), &[a, y, ay]));
                    let e67 = b.sym(i, s7, s6, b.app1(o.int_double_eq_add, ay));
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                    let t3 = b.trans(i, s0, s3, s4, t2, e34);
                    let t4 = b.trans(i, s0, s4, s5, t3, e45);
                    let t5 = b.trans(i, s0, s5, s6, t4, e56);
                    b.trans(i, s0, s6, s7, t5, e67)
                })
            })
        },
    )?;

    // int_sub_add_cancel_right : (x y : Int) -> Id Int (int_sub (int_add x y) y) x
    let int_sub_add_cancel_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(i, b.app2(c.int_sub, b.app2(c.int_add, x, y), y), x)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let neg_y = b.app1(c.int_neg, y);
                    let zero = b.c0(c.int_zero);
                    let s0 = b.app2(c.int_sub, b.app2(c.int_add, x, y), y);
                    let y_negy = b.app2(c.int_add, y, neg_y);
                    let s1 = b.app2(c.int_add, x, y_negy);
                    let s2 = b.app2(c.int_add, x, zero);
                    let e01 = b.apps(b.c0(o.int_add_assoc), &[x, y, neg_y]);
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
                        y_negy,
                        zero,
                        b.app1(o.int_add_neg_right, y),
                    );
                    let e23 = b.app1(o.int_add_zero_right, x);
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    b.trans(i, s0, s2, x, t1, e23)
                })
            })
        },
    )?;

    // int_succ_double : (x dx ox : Int) -> Id Int (int_double x) dx -> Id Int (int_odd x) ox -> Id Int (int_add dx int_one) ox
    let int_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("dx", i, |b| {
                    b.pi("ox", i, |b| {
                        let x = b.var("x");
                        let dx = b.var("dx");
                        let ox = b.var("ox");
                        let one = b.c0(c.int_one);
                        let h1 = b.id(i, b.app1(c.int_double, x), dx);
                        let h2 = b.id(i, b.app1(c.int_odd, x), ox);
                        let g = b.id(i, b.app2(c.int_add, dx, one), ox);
                        b.arrow(h1, b.arrow(h2, g))
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("dx", i, |b| {
                    b.lam("ox", i, |b| {
                        let x = b.var("x");
                        let dx = b.var("dx");
                        let h1 = b.id(i, b.app1(c.int_double, x), dx);
                        b.lam("eq_dx", h1, |b| {
                            let x = b.var("x");
                            let ox = b.var("ox");
                            let h2 = b.id(i, b.app1(c.int_odd, x), ox);
                            b.lam("eq_ox", h2, |b| {
                                let x = b.var("x");
                                let dx = b.var("dx");
                                let ox = b.var("ox");
                                let eq_dx = b.var("eq_dx");
                                let eq_ox = b.var("eq_ox");
                                let one = b.c0(c.int_one);
                                let d_x = b.app1(c.int_double, x);
                                let o_x = b.app1(c.int_odd, x);
                                let s0 = b.app2(c.int_add, dx, one);
                                let s1 = b.app2(c.int_add, d_x, one);
                                let e01 = b.cong(
                                    i,
                                    i,
                                    b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                    dx,
                                    d_x,
                                    b.sym(i, d_x, dx, eq_dx),
                                );
                                let e12 = b.sym(i, o_x, s1, b.app1(o.int_odd_eq_add, x));
                                let t1 = b.trans(i, s0, s1, o_x, e01, e12);
                                b.trans(i, s0, o_x, ox, t1, eq_ox)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_succ_odd : (x s ox ds : Int) -> Id Int (int_odd x) ox -> Id Int (int_add x int_one) s -> Id Int (int_double s) ds -> Id Int (int_add ox int_one) ds
    let int_succ_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("s", i, |b| {
                    b.pi("ox", i, |b| {
                        b.pi("ds", i, |b| {
                            let x = b.var("x");
                            let s = b.var("s");
                            let ox = b.var("ox");
                            let ds = b.var("ds");
                            let one = b.c0(c.int_one);
                            let h1 = b.id(i, b.app1(c.int_odd, x), ox);
                            let h2 = b.id(i, b.app2(c.int_add, x, one), s);
                            let h3 = b.id(i, b.app1(c.int_double, s), ds);
                            let g = b.id(i, b.app2(c.int_add, ox, one), ds);
                            b.arrow(h1, b.arrow(h2, b.arrow(h3, g)))
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("s", i, |b| {
                    b.lam("ox", i, |b| {
                        b.lam("ds", i, |b| {
                            let x = b.var("x");
                            let ox = b.var("ox");
                            let h1 = b.id(i, b.app1(c.int_odd, x), ox);
                            b.lam("eq_ox", h1, |b| {
                                let x = b.var("x");
                                let s = b.var("s");
                                let one = b.c0(c.int_one);
                                let h2 = b.id(i, b.app2(c.int_add, x, one), s);
                                b.lam("eq_s", h2, |b| {
                                    let s = b.var("s");
                                    let ds = b.var("ds");
                                    let h3 = b.id(i, b.app1(c.int_double, s), ds);
                                    b.lam("eq_ds", h3, |b| {
                                        let x = b.var("x");
                                        let s = b.var("s");
                                        let ox = b.var("ox");
                                        let ds = b.var("ds");
                                        let eq_ox = b.var("eq_ox");
                                        let eq_s = b.var("eq_s");
                                        let eq_ds = b.var("eq_ds");
                                        let one = b.c0(c.int_one);
                                        let d_x = b.app1(c.int_double, x);
                                        let o_x = b.app1(c.int_odd, x);
                                        let d_1 = b.app1(c.int_double, one);
                                        let two_sum = b.app2(c.int_add, one, one);
                                        let x1 = b.app2(c.int_add, x, one);
                                        let s0 = b.app2(c.int_add, ox, one);
                                        let s1 = b.app2(c.int_add, o_x, one);
                                        let s2 =
                                            b.app2(c.int_add, b.app2(c.int_add, d_x, one), one);
                                        let s3 = b.app2(c.int_add, d_x, two_sum);
                                        let s4 = b.app2(c.int_add, d_x, d_1);
                                        let s5 = b.app1(c.int_double, x1);
                                        let s6 = b.app1(c.int_double, s);
                                        let e01 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                            ox,
                                            o_x,
                                            b.sym(i, o_x, ox, eq_ox),
                                        );
                                        let e12 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                            o_x,
                                            b.app2(c.int_add, d_x, one),
                                            b.app1(o.int_odd_eq_add, x),
                                        );
                                        let e23 = b.apps(b.c0(o.int_add_assoc), &[d_x, one, one]);
                                        let e34 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(c.int_add, b.shift(d_x, 0, 1), b.var("t"))
                                            }),
                                            two_sum,
                                            d_1,
                                            b.sym(
                                                i,
                                                d_1,
                                                two_sum,
                                                b.app1(o.int_double_eq_add, one),
                                            ),
                                        );
                                        let e45 = b.app2(int_double_add, x, one);
                                        let e56 = b.cong(i, i, b.c0(c.int_double), x1, s, eq_s);
                                        let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                        let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                        let t3 = b.trans(i, s0, s3, s4, t2, e34);
                                        let t4 = b.trans(i, s0, s4, s5, t3, e45);
                                        let t5 = b.trans(i, s0, s5, s6, t4, e56);
                                        b.trans(i, s0, s6, ds, t5, eq_ds)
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
    let int_add_dd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_double, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_double, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_double, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
                                    b.arrow(h1, b.arrow(h2, b.arrow(h3, b.arrow(h4, g))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_double, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 = b.id(
                                                i,
                                                b.app1(c.int_double, b.var("sh")),
                                                b.var("s"),
                                            );
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dbh = b.app1(c.int_double, bh);
                                                    let dsh = b.app1(c.int_double, sh);
                                                    let abh = b.app2(c.int_add, ah, bh);
                                                    let s0 = b.app2(c.int_add, a, y);
                                                    let s1 = b.app2(c.int_add, dah, y);
                                                    let s2 = b.app2(c.int_add, dah, dbh);
                                                    let s3 = b.app1(c.int_double, abh);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(y, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        dah,
                                                        b.sym(i, dah, a, ea),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        y,
                                                        dbh,
                                                        b.sym(i, dbh, y, eb),
                                                    );
                                                    let e23 = b.app2(int_double_add, ah, bh);
                                                    let e34 = b.cong(
                                                        i,
                                                        i,
                                                        b.c0(c.int_double),
                                                        abh,
                                                        sh,
                                                        eh,
                                                    );
                                                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                                    let t3 = b.trans(i, s0, s3, dsh, t2, e34);
                                                    b.trans(i, s0, dsh, s, t3, es)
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
    let int_add_do = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_double, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_odd, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_odd, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
                                    b.arrow(h1, b.arrow(h2, b.arrow(h3, b.arrow(h4, g))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_odd, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 =
                                                b.id(i, b.app1(c.int_odd, b.var("sh")), b.var("s"));
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let one = b.c0(c.int_one);
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dbh = b.app1(c.int_double, bh);
                                                    let obh = b.app1(c.int_odd, bh);
                                                    let dsh = b.app1(c.int_double, sh);
                                                    let osh = b.app1(c.int_odd, sh);
                                                    let abh = b.app2(c.int_add, ah, bh);
                                                    let dbh1 = b.app2(c.int_add, dbh, one);
                                                    let s0 = b.app2(c.int_add, a, y);
                                                    let s1 = b.app2(c.int_add, dah, y);
                                                    let s2 = b.app2(c.int_add, dah, obh);
                                                    let s3 = b.app2(c.int_add, dah, dbh1);
                                                    let s4 = b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_add, dah, dbh),
                                                        one,
                                                    );
                                                    let s5 = b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, abh),
                                                        one,
                                                    );
                                                    let s6 = b.app2(c.int_add, dsh, one);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(y, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        dah,
                                                        b.sym(i, dah, a, ea),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        y,
                                                        obh,
                                                        b.sym(i, obh, y, eb),
                                                    );
                                                    let e23 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        obh,
                                                        dbh1,
                                                        b.app1(o.int_odd_eq_add, bh),
                                                    );
                                                    let e34 = b.sym(
                                                        i,
                                                        s4,
                                                        s3,
                                                        b.apps(
                                                            b.c0(o.int_add_assoc),
                                                            &[dah, dbh, one],
                                                        ),
                                                    );
                                                    let e45 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(c.int_add, b.var("t"), one)
                                                        }),
                                                        b.app2(c.int_add, dah, dbh),
                                                        b.app1(c.int_double, abh),
                                                        b.app2(int_double_add, ah, bh),
                                                    );
                                                    let e56 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(c.int_add, b.var("t"), one)
                                                        }),
                                                        b.app1(c.int_double, abh),
                                                        dsh,
                                                        b.cong(
                                                            i,
                                                            i,
                                                            b.c0(c.int_double),
                                                            abh,
                                                            sh,
                                                            eh,
                                                        ),
                                                    );
                                                    let e67 = b.sym(
                                                        i,
                                                        osh,
                                                        s6,
                                                        b.app1(o.int_odd_eq_add, sh),
                                                    );
                                                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                                    let t3 = b.trans(i, s0, s3, s4, t2, e34);
                                                    let t4 = b.trans(i, s0, s4, s5, t3, e45);
                                                    let t5 = b.trans(i, s0, s5, s6, t4, e56);
                                                    let t6 = b.trans(i, s0, s6, osh, t5, e67);
                                                    b.trans(i, s0, osh, s, t6, es)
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
    let int_add_od = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_odd, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_double, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_odd, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
                                    b.arrow(h1, b.arrow(h2, b.arrow(h3, b.arrow(h4, g))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_double, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 =
                                                b.id(i, b.app1(c.int_odd, b.var("sh")), b.var("s"));
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let ba_eq = b.trans(
                                                        i,
                                                        b.app2(c.int_add, bh, ah),
                                                        b.app2(c.int_add, ah, bh),
                                                        sh,
                                                        b.app2(o.int_add_comm, bh, ah),
                                                        eh,
                                                    );
                                                    let step = b.apps(
                                                        b.c0(int_add_do),
                                                        &[y, a, s, bh, ah, sh, eb, ea, es, ba_eq],
                                                    );
                                                    b.trans(
                                                        i,
                                                        b.app2(c.int_add, a, y),
                                                        b.app2(c.int_add, y, a),
                                                        s,
                                                        b.app2(o.int_add_comm, a, y),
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
    let int_add_oo = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    b.pi("sh1", i, |b| {
                                        let a = b.var("a");
                                        let y = b.var("b");
                                        let s = b.var("s");
                                        let ah = b.var("ah");
                                        let bh = b.var("bh");
                                        let sh = b.var("sh");
                                        let sh1 = b.var("sh1");
                                        let one = b.c0(c.int_one);
                                        let h1 = b.id(i, b.app1(c.int_odd, ah), a);
                                        let h2 = b.id(i, b.app1(c.int_odd, bh), y);
                                        let h3 = b.id(i, b.app1(c.int_double, sh1), s);
                                        let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                        let h5 = b.id(i, b.app2(c.int_add, sh, one), sh1);
                                        let g = b.id(i, b.app2(c.int_add, a, y), s);
                                        b.arrow(
                                            h1,
                                            b.arrow(h2, b.arrow(h3, b.arrow(h4, b.arrow(h5, g)))),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    b.lam("sh1", i, |b| {
                                        let h1 =
                                            b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                        b.lam("ea", h1, |b| {
                                            let h2 =
                                                b.id(i, b.app1(c.int_odd, b.var("bh")), b.var("b"));
                                            b.lam("eb", h2, |b| {
                                                let h3 = b.id(
                                                    i,
                                                    b.app1(c.int_double, b.var("sh1")),
                                                    b.var("s"),
                                                );
                                                b.lam("es", h3, |b| {
                                                    let h4 = b.id(
                                                        i,
                                                        b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                        b.var("sh"),
                                                    );
                                                    b.lam("eh", h4, |b| {
                                                        let h5 = b.id(
                                                            i,
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("sh"),
                                                                b.c0(c.int_one),
                                                            ),
                                                            b.var("sh1"),
                                                        );
                                                        b.lam("eh1", h5, |b| {
                                                            let a = b.var("a");
                                                            let y = b.var("b");
                                                            let s = b.var("s");
                                                            let ah = b.var("ah");
                                                            let bh = b.var("bh");
                                                            let sh = b.var("sh");
                                                            let sh1 = b.var("sh1");
                                                            let ea = b.var("ea");
                                                            let eb = b.var("eb");
                                                            let es = b.var("es");
                                                            let eh = b.var("eh");
                                                            let eh1 = b.var("eh1");
                                                            let one = b.c0(c.int_one);
                                                            let dah = b.app1(c.int_double, ah);
                                                            let oah = b.app1(c.int_odd, ah);
                                                            let dbh = b.app1(c.int_double, bh);
                                                            let obh = b.app1(c.int_odd, bh);
                                                            let d1 = b.app1(c.int_double, one);
                                                            let two_sum =
                                                                b.app2(c.int_add, one, one);
                                                            let dah1 = b.app2(c.int_add, dah, one);
                                                            let dbh1 = b.app2(c.int_add, dbh, one);
                                                            let abh = b.app2(c.int_add, ah, bh);
                                                            let s0 = b.app2(c.int_add, a, y);
                                                            let s1 = b.app2(c.int_add, oah, y);
                                                            let s2 = b.app2(c.int_add, oah, obh);
                                                            let s3 = b.app2(c.int_add, dah1, obh);
                                                            let s4 = b.app2(c.int_add, dah1, dbh1);
                                                            let s5 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, one, dbh1),
                                                            );
                                                            let s6 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, dbh1, one),
                                                            );
                                                            let s7 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, dbh, two_sum),
                                                            );
                                                            let s8 = b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_add, dah, dbh),
                                                                two_sum,
                                                            );
                                                            let s9 = b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_double, abh),
                                                                two_sum,
                                                            );
                                                            let s10 = b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_double, abh),
                                                                d1,
                                                            );
                                                            let s11 = b.app1(
                                                                c.int_double,
                                                                b.app2(c.int_add, abh, one),
                                                            );
                                                            let s12 = b.app1(
                                                                c.int_double,
                                                                b.app2(c.int_add, sh, one),
                                                            );
                                                            let s13 = b.app1(c.int_double, sh1);
                                                            let e01 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        b.shift(y, 0, 1),
                                                                    )
                                                                }),
                                                                a,
                                                                oah,
                                                                b.sym(i, oah, a, ea),
                                                            );
                                                            let e12 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(oah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                y,
                                                                obh,
                                                                b.sym(i, obh, y, eb),
                                                            );
                                                            let e23 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        b.shift(obh, 0, 1),
                                                                    )
                                                                }),
                                                                oah,
                                                                dah1,
                                                                b.app1(o.int_odd_eq_add, ah),
                                                            );
                                                            let e34 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah1, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                obh,
                                                                dbh1,
                                                                b.app1(o.int_odd_eq_add, bh),
                                                            );
                                                            let e45 = b.apps(
                                                                b.c0(o.int_add_assoc),
                                                                &[dah, one, dbh1],
                                                            );
                                                            let e56 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, one, dbh1),
                                                                b.app2(c.int_add, dbh1, one),
                                                                b.app2(o.int_add_comm, one, dbh1),
                                                            );
                                                            let e67 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, dbh1, one),
                                                                b.app2(c.int_add, dbh, two_sum),
                                                                b.apps(
                                                                    b.c0(o.int_add_assoc),
                                                                    &[dbh, one, one],
                                                                ),
                                                            );
                                                            let e78 = b.sym(
                                                                i,
                                                                s8,
                                                                s7,
                                                                b.apps(
                                                                    b.c0(o.int_add_assoc),
                                                                    &[dah, dbh, two_sum],
                                                                ),
                                                            );
                                                            let e89 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        two_sum,
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, dah, dbh),
                                                                b.app1(c.int_double, abh),
                                                                b.app2(int_double_add, ah, bh),
                                                            );
                                                            let e910 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(
                                                                            b.app1(
                                                                                c.int_double,
                                                                                abh,
                                                                            ),
                                                                            0,
                                                                            1,
                                                                        ),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                two_sum,
                                                                d1,
                                                                b.sym(
                                                                    i,
                                                                    d1,
                                                                    two_sum,
                                                                    b.app1(
                                                                        o.int_double_eq_add,
                                                                        one,
                                                                    ),
                                                                ),
                                                            );
                                                            let e1011 =
                                                                b.app2(int_double_add, abh, one);
                                                            let e1112 = b.cong(
                                                                i,
                                                                i,
                                                                b.c0(c.int_double),
                                                                b.app2(c.int_add, abh, one),
                                                                b.app2(c.int_add, sh, one),
                                                                b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.var("t"),
                                                                            one,
                                                                        )
                                                                    }),
                                                                    abh,
                                                                    sh,
                                                                    eh,
                                                                ),
                                                            );
                                                            let e1213 = b.cong(
                                                                i,
                                                                i,
                                                                b.c0(c.int_double),
                                                                b.app2(c.int_add, sh, one),
                                                                sh1,
                                                                eh1,
                                                            );
                                                            let t =
                                                                b.trans(i, s0, s1, s2, e01, e12);
                                                            let t = b.trans(i, s0, s2, s3, t, e23);
                                                            let t = b.trans(i, s0, s3, s4, t, e34);
                                                            let t = b.trans(i, s0, s4, s5, t, e45);
                                                            let t = b.trans(i, s0, s5, s6, t, e56);
                                                            let t = b.trans(i, s0, s6, s7, t, e67);
                                                            let t = b.trans(i, s0, s7, s8, t, e78);
                                                            let t = b.trans(i, s0, s8, s9, t, e89);
                                                            let t =
                                                                b.trans(i, s0, s9, s10, t, e910);
                                                            let t =
                                                                b.trans(i, s0, s10, s11, t, e1011);
                                                            let t =
                                                                b.trans(i, s0, s11, s12, t, e1112);
                                                            let t =
                                                                b.trans(i, s0, s12, s13, t, e1213);
                                                            b.trans(i, s0, s13, s, t, es)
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

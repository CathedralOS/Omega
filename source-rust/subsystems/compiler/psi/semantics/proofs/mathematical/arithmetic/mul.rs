// Emits checked integer multiplication ring laws, sign-aware order monotonicity, interval bounds, and binary step lemmas.

use super::*;

pub(super) fn emit_mul_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
) -> Option<IntegerMulLaws> {
    // 1. int_mul_zero_right : Π(a : Int). Id Int (int_mul a int_zero) int_zero
    let int_mul_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                let az = b.app2(c.int_mul, a, z);
                b.id(i, az, z)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let z = b.c0(c.int_zero);
                b.refl(i, z)
            })
        },
    )?;

    // 2. int_mul_succ_right : Π(a y : Int). Id Int (int_mul a (int_succ y)) (int_add (int_mul a y) a)
    let int_mul_succ_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sy = b.app1(c.int_succ, y);
                    let lhs = b.app2(c.int_mul, a, sy);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app2(c.int_add, ay, a);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let y = b.var("y");
                    let imotive = b.lam("z", i, |b| {
                        let a = b.var("a");
                        let z = b.var("z");
                        let sz = b.app1(c.int_succ, z);
                        let lhs = b.app2(c.int_mul, a, sz);
                        let az = b.app2(c.int_mul, a, z);
                        let rhs = b.app2(c.int_add, az, a);
                        b.id(i, lhs, rhs)
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let m = b.app2(c.int_mul_nat, a, k);
                        let ma = b.app2(c.int_add, m, a);
                        b.refl(i, ma)
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let nmotive = b.lam("j", n, |b| {
                            let a = b.var("a");
                            let j = b.var("j");
                            let nj = b.app1(c.int_negsucc, j);
                            let snj = b.app1(c.int_succ, nj);
                            let lhs = b.app2(c.int_mul, a, snj);
                            let anj = b.app2(c.int_mul, a, nj);
                            let rhs = b.app2(c.int_add, anj, a);
                            b.id(i, lhs, rhs)
                        });
                        let z_case = {
                            // Need: 0 = (-(0 + a)) + a
                            let a = b.var("a");
                            let z = b.c0(c.int_zero);
                            let za = b.app2(c.int_add, z, a);
                            let nza = b.app1(c.int_neg, za);
                            let na = b.app1(c.int_neg, a);
                            let rhs = b.app2(c.int_add, nza, a);
                            let na_a = b.app2(c.int_add, na, a);
                            let wrap = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let a = b.var("a");
                                let nw = b.app1(c.int_neg, w);
                                b.app2(c.int_add, nw, a)
                            });
                            let e1 = b.cong(i, i, wrap, za, a, b.app1(o.int_add_zero_left, a));
                            let e2 = b.app1(o.int_add_neg_left, a);
                            let fwd = b.trans(i, rhs, na_a, z, e1, e2);
                            b.sym(i, rhs, z, fwd)
                        };
                        let s_case = b.lam("m", n, |b| {
                            let a = b.var("a");
                            let m = b.var("m");
                            let nm = b.app1(c.int_negsucc, m);
                            let snm = b.app1(c.int_succ, nm);
                            let lhs = b.app2(c.int_mul, a, snm);
                            let anm = b.app2(c.int_mul, a, nm);
                            let rhs = b.app2(c.int_add, anm, a);
                            let ih_ty = b.id(i, lhs, rhs);
                            b.lam("_ih", ih_ty, |b| {
                                // Need: -(M + a) = (-((M + a) + a)) + a where M = int_mul_nat a m
                                let a = b.var("a");
                                let m = b.var("m");
                                let prod = b.app2(c.int_mul_nat, a, m);
                                let pa = b.app2(c.int_add, prod, a);
                                let paa = b.app2(c.int_add, pa, a);
                                let npa = b.app1(c.int_neg, pa);
                                let na = b.app1(c.int_neg, a);
                                let npaa = b.app1(c.int_neg, paa);
                                let rhs = b.app2(c.int_add, npaa, a);
                                let npa_na = b.app2(c.int_add, npa, na);
                                let mid = b.app2(c.int_add, npa_na, a);
                                let add_a = b.lam("_w", i, |b| {
                                    let w = b.var("_w");
                                    let a = b.var("a");
                                    b.app2(c.int_add, w, a)
                                });
                                let e1 =
                                    b.cong(i, i, add_a, npaa, npa_na, b.app2(o.int_neg_add, pa, a));
                                let e2 = b.app2(o.int_add_cancel_sub, npa, a);
                                let fwd = b.trans(i, rhs, mid, npa, e1, e2);
                                b.sym(i, rhs, npa, fwd)
                            })
                        });
                        b.apps(nrec, &[nmotive, z_case, s_case, k])
                    });
                    b.apps(irec, &[imotive, nonneg, negsucc, y])
                })
            })
        },
    )?;

    // 3. int_mul_pred_right : Π(a y : Int). Id Int (int_mul a (int_pred y)) (int_sub (int_mul a y) a)
    let int_mul_pred_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let py = b.app1(c.int_pred, y);
                    let lhs = b.app2(c.int_mul, a, py);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app2(c.int_sub, ay, a);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let py = b.app1(c.int_pred, y);
                    let spy = b.app1(c.int_succ, py);
                    let a_py = b.app2(c.int_mul, a, py);
                    let a_py_a = b.app2(c.int_add, a_py, a);
                    let a_spy = b.app2(c.int_mul, a, spy);
                    let ay = b.app2(c.int_mul, a, y);
                    let mul_a = b.lam("_w", i, |b| {
                        let a = b.var("a");
                        let w = b.var("_w");
                        b.app2(c.int_mul, a, w)
                    });
                    let e1 = b.sym(i, a_spy, a_py_a, b.app2(int_mul_succ_right, a, py));
                    let e2 = b.cong(i, i, mul_a, spy, y, b.app1(o.int_succ_pred, y));
                    let sum_eq = b.trans(i, a_py_a, a_spy, ay, e1, e2);
                    b.apps(b.c0(o.int_add_right_inv), &[a_py, a, ay, sum_eq])
                })
            })
        },
    )?;

    // 4. int_mul_zero_left : Π(y : Int). Id Int (int_mul int_zero y) int_zero
    let int_mul_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                let z = b.c0(c.int_zero);
                let zy = b.app2(c.int_mul, z, y);
                b.id(i, zy, z)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                let z = b.c0(c.int_zero);
                let zy = b.app2(c.int_mul, z, y);
                b.id(i, zy, z)
            });
            let h0 = {
                let z = b.c0(c.int_zero);
                b.refl(i, z)
            };
            let hs = b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let zx = b.app2(c.int_mul, z, x);
                let ih_ty = b.id(i, zx, z);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let z = b.c0(c.int_zero);
                    let sx = b.app1(c.int_succ, x);
                    let lhs = b.app2(c.int_mul, z, sx);
                    let zx = b.app2(c.int_mul, z, x);
                    let mid = b.app2(c.int_add, zx, z);
                    let e1 = b.app2(int_mul_succ_right, z, x);
                    let e2 = b.app1(o.int_add_zero_right, zx);
                    b.trans_chain(i, lhs, &[(mid, e1), (zx, e2), (z, ih)])
                })
            });
            let hp = b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let zx = b.app2(c.int_mul, z, x);
                let ih_ty = b.id(i, zx, z);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let z = b.c0(c.int_zero);
                    let px = b.app1(c.int_pred, x);
                    let lhs = b.app2(c.int_mul, z, px);
                    let zx = b.app2(c.int_mul, z, x);
                    let mid = b.app2(c.int_sub, zx, z);
                    let e1 = b.app2(int_mul_pred_right, z, x);
                    let e2 = b.app1(o.int_sub_zero, zx);
                    b.trans_chain(i, lhs, &[(mid, e1), (zx, e2), (z, ih)])
                })
            });
            b.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 5. int_mul_one_right : Π(a : Int). Id Int (int_mul a int_one) a
    let int_mul_one_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let one = b.c0(c.int_one);
                let a1 = b.app2(c.int_mul, a, one);
                b.id(i, a1, a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                b.app1(o.int_add_zero_left, a)
            })
        },
    )?;

    // 6. int_mul_one_left : Π(y : Int). Id Int (int_mul int_one y) y
    let int_mul_one_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                let one = b.c0(c.int_one);
                let oy = b.app2(c.int_mul, one, y);
                b.id(i, oy, y)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                let one = b.c0(c.int_one);
                let oy = b.app2(c.int_mul, one, y);
                b.id(i, oy, y)
            });
            let h0 = {
                let z = b.c0(c.int_zero);
                b.refl(i, z)
            };
            let hs = b.lam("x", i, |b| {
                let x = b.var("x");
                let one = b.c0(c.int_one);
                let ox = b.app2(c.int_mul, one, x);
                let ih_ty = b.id(i, ox, x);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let one = b.c0(c.int_one);
                    let sx = b.app1(c.int_succ, x);
                    let lhs = b.app2(c.int_mul, one, sx);
                    let ox = b.app2(c.int_mul, one, x);
                    let ox1 = b.app2(c.int_add, ox, one);
                    let add_1 = b.lam("_w", i, |b| {
                        let w = b.var("_w");
                        let one = b.c0(c.int_one);
                        b.app2(c.int_add, w, one)
                    });
                    let e1 = b.app2(int_mul_succ_right, one, x);
                    let e2 = b.cong(i, i, add_1, ox, x, ih);
                    // x + 1 reduces definitionally to int_succ x!
                    b.trans(i, lhs, ox1, sx, e1, e2)
                })
            });
            let hp = b.lam("x", i, |b| {
                let x = b.var("x");
                let one = b.c0(c.int_one);
                let ox = b.app2(c.int_mul, one, x);
                let ih_ty = b.id(i, ox, x);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let one = b.c0(c.int_one);
                    let px = b.app1(c.int_pred, x);
                    let lhs = b.app2(c.int_mul, one, px);
                    let ox = b.app2(c.int_mul, one, x);
                    let oxm1 = b.app2(c.int_sub, ox, one);
                    let sub_1 = b.lam("_w", i, |b| {
                        let w = b.var("_w");
                        let one = b.c0(c.int_one);
                        b.app2(c.int_sub, w, one)
                    });
                    let e1 = b.app2(int_mul_pred_right, one, x);
                    let e2 = b.cong(i, i, sub_1, ox, x, ih);
                    // x - 1 = x + NegSucc 0 reduces definitionally to int_pred x!
                    b.trans(i, lhs, oxm1, px, e1, e2)
                })
            });
            b.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 7. int_mul_distrib_add : Π(a y z : Int). Id Int (a * (y + z)) ((a * y) + (a * z))
    let int_mul_distrib_add = push_def(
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
                        let yz = b.app2(c.int_add, y, z);
                        let lhs = b.app2(c.int_mul, a, yz);
                        let ay = b.app2(c.int_mul, a, y);
                        let az = b.app2(c.int_mul, a, z);
                        let rhs = b.app2(c.int_add, ay, az);
                        b.id(i, lhs, rhs)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let motive = b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let yz = b.app2(c.int_add, y, z);
                        let lhs = b.app2(c.int_mul, a, yz);
                        let ay = b.app2(c.int_mul, a, y);
                        let az = b.app2(c.int_mul, a, z);
                        let rhs = b.app2(c.int_add, ay, az);
                        b.id(i, lhs, rhs)
                    });
                    let h0 = {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ay = b.app2(c.int_mul, a, y);
                        b.refl(i, ay)
                    };
                    let hs = b.lam("x", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let x = b.var("x");
                        let yx = b.app2(c.int_add, y, x);
                        let lhs = b.app2(c.int_mul, a, yx);
                        let ay = b.app2(c.int_mul, a, y);
                        let ax = b.app2(c.int_mul, a, x);
                        let rhs = b.app2(c.int_add, ay, ax);
                        let ih_ty = b.id(i, lhs, rhs);
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let sx = b.app1(c.int_succ, x);
                            let ysx = b.app2(c.int_add, y, sx);
                            let lhs = b.app2(c.int_mul, a, ysx);
                            let yx = b.app2(c.int_add, y, x);
                            let syx = b.app1(c.int_succ, yx);
                            let m1 = b.app2(c.int_mul, a, syx);
                            let a_yx = b.app2(c.int_mul, a, yx);
                            let m2 = b.app2(c.int_add, a_yx, a);
                            let ay = b.app2(c.int_mul, a, y);
                            let ax = b.app2(c.int_mul, a, x);
                            let ay_ax = b.app2(c.int_add, ay, ax);
                            let m3 = b.app2(c.int_add, ay_ax, a);
                            let ax_a = b.app2(c.int_add, ax, a);
                            let m4 = b.app2(c.int_add, ay, ax_a);
                            let asx = b.app2(c.int_mul, a, sx);
                            let rhs = b.app2(c.int_add, ay, asx);
                            let mul_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_mul, a, w)
                            });
                            let add_a = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let a = b.var("a");
                                b.app2(c.int_add, w, a)
                            });
                            let add_ay = b.lam("_w", i, |b| {
                                let ay = b.app2(c.int_mul, b.var("a"), b.var("y"));
                                let w = b.var("_w");
                                b.app2(c.int_add, ay, w)
                            });
                            let e1 =
                                b.cong(i, i, mul_a, ysx, syx, b.app2(o.int_add_succ_right, y, x));
                            let e2 = b.app2(int_mul_succ_right, a, yx);
                            let e3 = b.cong(i, i, add_a, a_yx, ay_ax, ih);
                            let e4 = b.apps(b.c0(o.int_add_assoc), &[ay, ax, a]);
                            let e5 = b.cong(
                                i,
                                i,
                                add_ay,
                                ax_a,
                                asx,
                                b.sym(i, asx, ax_a, b.app2(int_mul_succ_right, a, x)),
                            );
                            b.trans_chain(
                                i,
                                lhs,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)],
                            )
                        })
                    });
                    let hp = b.lam("x", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let x = b.var("x");
                        let yx = b.app2(c.int_add, y, x);
                        let lhs = b.app2(c.int_mul, a, yx);
                        let ay = b.app2(c.int_mul, a, y);
                        let ax = b.app2(c.int_mul, a, x);
                        let rhs = b.app2(c.int_add, ay, ax);
                        let ih_ty = b.id(i, lhs, rhs);
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let px = b.app1(c.int_pred, x);
                            let ypx = b.app2(c.int_add, y, px);
                            let lhs = b.app2(c.int_mul, a, ypx);
                            let yx = b.app2(c.int_add, y, x);
                            let pyx = b.app1(c.int_pred, yx);
                            let m1 = b.app2(c.int_mul, a, pyx);
                            let a_yx = b.app2(c.int_mul, a, yx);
                            let na = b.app1(c.int_neg, a);
                            let m2 = b.app2(c.int_add, a_yx, na);
                            let ay = b.app2(c.int_mul, a, y);
                            let ax = b.app2(c.int_mul, a, x);
                            let ay_ax = b.app2(c.int_add, ay, ax);
                            let m3 = b.app2(c.int_add, ay_ax, na);
                            let ax_na = b.app2(c.int_add, ax, na);
                            let m4 = b.app2(c.int_add, ay, ax_na);
                            let apx = b.app2(c.int_mul, a, px);
                            let rhs = b.app2(c.int_add, ay, apx);
                            let mul_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_mul, a, w)
                            });
                            let add_na = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let na = b.app1(c.int_neg, b.var("a"));
                                b.app2(c.int_add, w, na)
                            });
                            let add_ay = b.lam("_w", i, |b| {
                                let ay = b.app2(c.int_mul, b.var("a"), b.var("y"));
                                let w = b.var("_w");
                                b.app2(c.int_add, ay, w)
                            });
                            let e1 =
                                b.cong(i, i, mul_a, ypx, pyx, b.app2(o.int_add_pred_right, y, x));
                            let e2 = b.app2(int_mul_pred_right, a, yx);
                            let e3 = b.cong(i, i, add_na, a_yx, ay_ax, ih);
                            let e4 = b.apps(b.c0(o.int_add_assoc), &[ay, ax, na]);
                            let e5 = b.cong(
                                i,
                                i,
                                add_ay,
                                ax_na,
                                apx,
                                b.sym(i, apx, ax_na, b.app2(int_mul_pred_right, a, x)),
                            );
                            b.trans_chain(
                                i,
                                lhs,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)],
                            )
                        })
                    });
                    b.apps(ind, &[motive, h0, hs, hp])
                })
            })
        },
    )?;

    // 8. int_mul_neg_right : Π(a y : Int). Id Int (int_mul a (int_neg y)) (int_neg (int_mul a y))
    let int_mul_neg_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ny = b.app1(c.int_neg, y);
                    let lhs = b.app2(c.int_mul, a, ny);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app1(c.int_neg, ay);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    // a * (-y) + a * y = a * ((-y) + y) = a * 0 = 0 => a * (-y) = 0 - a*y = -(a*y)
                    let a = b.var("a");
                    let y = b.var("y");
                    let ny = b.app1(c.int_neg, y);
                    let any = b.app2(c.int_mul, a, ny);
                    let ay = b.app2(c.int_mul, a, y);
                    let sum = b.app2(c.int_add, any, ay);
                    let nyy = b.app2(c.int_add, ny, y);
                    let a_nyy = b.app2(c.int_mul, a, nyy);
                    let z = b.c0(c.int_zero);
                    let az = b.app2(c.int_mul, a, z);
                    let z_sub_ay = b.app2(c.int_sub, z, ay);
                    let nay = b.app1(c.int_neg, ay);
                    let mul_a = b.lam("_w", i, |b| {
                        let a = b.var("a");
                        let w = b.var("_w");
                        b.app2(c.int_mul, a, w)
                    });
                    let e1 = b.sym(
                        i,
                        a_nyy,
                        sum,
                        b.apps(b.c0(int_mul_distrib_add), &[a, ny, y]),
                    );
                    let e2 = b.cong(i, i, mul_a, nyy, z, b.app1(o.int_add_neg_left, y));
                    let e3 = b.app1(int_mul_zero_right, a);
                    let sum_z = b.trans_chain(i, sum, &[(a_nyy, e1), (az, e2), (z, e3)]);
                    let inv = b.apps(b.c0(o.int_add_right_inv), &[any, ay, z, sum_z]);
                    let e4 = b.app1(o.int_add_zero_left, nay);
                    b.trans(i, any, z_sub_ay, nay, inv, e4)
                })
            })
        },
    )?;

    // 9. int_mul_succ_left : Π(a y : Int). Id Int (int_mul (int_succ a) y) (int_add (int_mul a y) y)
    let int_mul_succ_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sa = b.app1(c.int_succ, a);
                    let lhs = b.app2(c.int_mul, sa, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app2(c.int_add, ay, y);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            b.lam("a", i, |b| {
                let motive = b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sa = b.app1(c.int_succ, a);
                    let lhs = b.app2(c.int_mul, sa, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app2(c.int_add, ay, y);
                    b.id(i, lhs, rhs)
                });
                let h0 = {
                    let z = b.c0(c.int_zero);
                    b.refl(i, z)
                };
                let hs = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let sa = b.app1(c.int_succ, a);
                    let sax = b.app2(c.int_mul, sa, x);
                    let ax = b.app2(c.int_mul, a, x);
                    let ax_x = b.app2(c.int_add, ax, x);
                    let ih_ty = b.id(i, sax, ax_x);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sa = b.app1(c.int_succ, a);
                        let sx = b.app1(c.int_succ, x);
                        let lhs = b.app2(c.int_mul, sa, sx);
                        let sax = b.app2(c.int_mul, sa, x);
                        let m1 = b.app2(c.int_add, sax, sa);
                        let ax = b.app2(c.int_mul, a, x);
                        let ax_x = b.app2(c.int_add, ax, x);
                        let m2 = b.app2(c.int_add, ax_x, sa);
                        let ax_x_a = b.app2(c.int_add, ax_x, a);
                        let m3 = b.app1(c.int_succ, ax_x_a);
                        let x_a = b.app2(c.int_add, x, a);
                        let ax_xa = b.app2(c.int_add, ax, x_a);
                        let a_x = b.app2(c.int_add, a, x);
                        let ax_ax = b.app2(c.int_add, ax, a_x);
                        let ax_a = b.app2(c.int_add, ax, a);
                        let axa_x = b.app2(c.int_add, ax_a, x);
                        let m4 = b.app1(c.int_succ, axa_x);
                        let m5 = b.app2(c.int_add, ax_a, sx);
                        let asx = b.app2(c.int_mul, a, sx);
                        let rhs = b.app2(c.int_add, asx, sx);
                        let add_sa = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let sa = b.app1(c.int_succ, b.var("a"));
                            b.app2(c.int_add, w, sa)
                        });
                        let add_ax = b.lam("_w", i, |b| {
                            let ax = b.app2(c.int_mul, b.var("a"), b.var("x"));
                            let w = b.var("_w");
                            b.app2(c.int_add, ax, w)
                        });
                        let add_sx = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let sx = b.app1(c.int_succ, b.var("x"));
                            b.app2(c.int_add, w, sx)
                        });
                        let succ_fn = b.c0(c.int_succ);
                        let e1 = b.app2(int_mul_succ_right, sa, x);
                        let e2 = b.cong(i, i, add_sa, sax, ax_x, ih);
                        let e3 = b.app2(o.int_add_succ_right, ax_x, a);
                        let inner_swap = b.trans_chain(
                            i,
                            ax_x_a,
                            &[
                                (ax_xa, b.apps(b.c0(o.int_add_assoc), &[ax, x, a])),
                                (
                                    ax_ax,
                                    b.cong(i, i, add_ax, x_a, a_x, b.app2(o.int_add_comm, x, a)),
                                ),
                                (
                                    axa_x,
                                    b.sym(
                                        i,
                                        axa_x,
                                        ax_ax,
                                        b.apps(b.c0(o.int_add_assoc), &[ax, a, x]),
                                    ),
                                ),
                            ],
                        );
                        let e4 = b.cong(i, i, succ_fn, ax_x_a, axa_x, inner_swap);
                        let e5 = b.sym(i, m5, m4, b.app2(o.int_add_succ_right, ax_a, x));
                        let e6 = b.cong(
                            i,
                            i,
                            add_sx,
                            ax_a,
                            asx,
                            b.sym(i, asx, ax_a, b.app2(int_mul_succ_right, a, x)),
                        );
                        b.trans_chain(
                            i,
                            lhs,
                            &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (m5, e5), (rhs, e6)],
                        )
                    })
                });
                let hp = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let sa = b.app1(c.int_succ, a);
                    let sax = b.app2(c.int_mul, sa, x);
                    let ax = b.app2(c.int_mul, a, x);
                    let ax_x = b.app2(c.int_add, ax, x);
                    let ih_ty = b.id(i, sax, ax_x);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sa = b.app1(c.int_succ, a);
                        let px = b.app1(c.int_pred, x);
                        let nsa = b.app1(c.int_neg, sa);
                        let na = b.app1(c.int_neg, a);
                        let pna = b.app1(c.int_pred, na);
                        let lhs = b.app2(c.int_mul, sa, px);
                        let sax = b.app2(c.int_mul, sa, x);
                        let m1 = b.app2(c.int_add, sax, nsa);
                        let ax = b.app2(c.int_mul, a, x);
                        let ax_x = b.app2(c.int_add, ax, x);
                        let m2 = b.app2(c.int_add, ax_x, nsa);
                        let m3 = b.app2(c.int_add, ax_x, pna);
                        let ax_x_na = b.app2(c.int_add, ax_x, na);
                        let m4 = b.app1(c.int_pred, ax_x_na);
                        let x_na = b.app2(c.int_add, x, na);
                        let ax_xna = b.app2(c.int_add, ax, x_na);
                        let na_x = b.app2(c.int_add, na, x);
                        let ax_nax = b.app2(c.int_add, ax, na_x);
                        let ax_na = b.app2(c.int_add, ax, na);
                        let axna_x = b.app2(c.int_add, ax_na, x);
                        let m5 = b.app1(c.int_pred, axna_x);
                        let m6 = b.app2(c.int_add, ax_na, px);
                        let apx = b.app2(c.int_mul, a, px);
                        let rhs = b.app2(c.int_add, apx, px);
                        let add_nsa = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let nsa = b.app1(c.int_neg, b.app1(c.int_succ, b.var("a")));
                            b.app2(c.int_add, w, nsa)
                        });
                        let add_axx = b.lam("_w", i, |b| {
                            let ax = b.app2(c.int_mul, b.var("a"), b.var("x"));
                            let ax_x = b.app2(c.int_add, ax, b.var("x"));
                            let w = b.var("_w");
                            b.app2(c.int_add, ax_x, w)
                        });
                        let add_ax = b.lam("_w", i, |b| {
                            let ax = b.app2(c.int_mul, b.var("a"), b.var("x"));
                            let w = b.var("_w");
                            b.app2(c.int_add, ax, w)
                        });
                        let add_px = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let px = b.app1(c.int_pred, b.var("x"));
                            b.app2(c.int_add, w, px)
                        });
                        let pred_fn = b.c0(c.int_pred);
                        let e1 = b.app2(int_mul_pred_right, sa, x);
                        let e2 = b.cong(i, i, add_nsa, sax, ax_x, ih);
                        let e3 = b.cong(i, i, add_axx, nsa, pna, b.app1(o.int_neg_succ, a));
                        let e4 = b.app2(o.int_add_pred_right, ax_x, na);
                        let inner_swap = b.trans_chain(
                            i,
                            ax_x_na,
                            &[
                                (ax_xna, b.apps(b.c0(o.int_add_assoc), &[ax, x, na])),
                                (
                                    ax_nax,
                                    b.cong(i, i, add_ax, x_na, na_x, b.app2(o.int_add_comm, x, na)),
                                ),
                                (
                                    axna_x,
                                    b.sym(
                                        i,
                                        axna_x,
                                        ax_nax,
                                        b.apps(b.c0(o.int_add_assoc), &[ax, na, x]),
                                    ),
                                ),
                            ],
                        );
                        let e5 = b.cong(i, i, pred_fn, ax_x_na, axna_x, inner_swap);
                        let e6 = b.sym(i, m6, m5, b.app2(o.int_add_pred_right, ax_na, x));
                        let e7 = b.cong(
                            i,
                            i,
                            add_px,
                            ax_na,
                            apx,
                            b.sym(i, apx, ax_na, b.app2(int_mul_pred_right, a, x)),
                        );
                        b.trans_chain(
                            i,
                            lhs,
                            &[
                                (m1, e1),
                                (m2, e2),
                                (m3, e3),
                                (m4, e4),
                                (m5, e5),
                                (m6, e6),
                                (rhs, e7),
                            ],
                        )
                    })
                });
                b.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 10. int_mul_pred_left : Π(a y : Int). Id Int (int_mul (int_pred a) y) (int_sub (int_mul a y) y)
    let int_mul_pred_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let pa = b.app1(c.int_pred, a);
                    let lhs = b.app2(c.int_mul, pa, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app2(c.int_sub, ay, y);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let pa = b.app1(c.int_pred, a);
                    let spa = b.app1(c.int_succ, pa);
                    let pay = b.app2(c.int_mul, pa, y);
                    let pay_y = b.app2(c.int_add, pay, y);
                    let spay = b.app2(c.int_mul, spa, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let mul_y = b.lam("_w", i, |b| {
                        let w = b.var("_w");
                        let y = b.var("y");
                        b.app2(c.int_mul, w, y)
                    });
                    let e1 = b.sym(i, spay, pay_y, b.app2(int_mul_succ_left, pa, y));
                    let e2 = b.cong(i, i, mul_y, spa, a, b.app1(o.int_succ_pred, a));
                    let sum_eq = b.trans(i, pay_y, spay, ay, e1, e2);
                    b.apps(b.c0(o.int_add_right_inv), &[pay, y, ay, sum_eq])
                })
            })
        },
    )?;

    // 11. int_mul_comm : Π(a y : Int). Id Int (int_mul a y) (int_mul y a)
    let int_mul_comm = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_mul, a, y);
                    let ya = b.app2(c.int_mul, y, a);
                    b.id(i, ay, ya)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            b.lam("a", i, |b| {
                let motive = b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_mul, a, y);
                    let ya = b.app2(c.int_mul, y, a);
                    b.id(i, ay, ya)
                });
                let h0 = {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    let za = b.app2(c.int_mul, z, a);
                    b.sym(i, za, z, b.app1(int_mul_zero_left, a))
                };
                let hs = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_mul, a, x);
                    let xa = b.app2(c.int_mul, x, a);
                    let ih_ty = b.id(i, ax, xa);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sx = b.app1(c.int_succ, x);
                        let lhs = b.app2(c.int_mul, a, sx);
                        let ax = b.app2(c.int_mul, a, x);
                        let ax_a = b.app2(c.int_add, ax, a);
                        let xa = b.app2(c.int_mul, x, a);
                        let xa_a = b.app2(c.int_add, xa, a);
                        let rhs = b.app2(c.int_mul, sx, a);
                        let add_a = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let a = b.var("a");
                            b.app2(c.int_add, w, a)
                        });
                        let e1 = b.app2(int_mul_succ_right, a, x);
                        let e2 = b.cong(i, i, add_a, ax, xa, ih);
                        let e3 = b.sym(i, rhs, xa_a, b.app2(int_mul_succ_left, x, a));
                        b.trans_chain(i, lhs, &[(ax_a, e1), (xa_a, e2), (rhs, e3)])
                    })
                });
                let hp = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_mul, a, x);
                    let xa = b.app2(c.int_mul, x, a);
                    let ih_ty = b.id(i, ax, xa);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let px = b.app1(c.int_pred, x);
                        let lhs = b.app2(c.int_mul, a, px);
                        let ax = b.app2(c.int_mul, a, x);
                        let ax_a = b.app2(c.int_sub, ax, a);
                        let xa = b.app2(c.int_mul, x, a);
                        let xa_a = b.app2(c.int_sub, xa, a);
                        let rhs = b.app2(c.int_mul, px, a);
                        let sub_a = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let a = b.var("a");
                            b.app2(c.int_sub, w, a)
                        });
                        let e1 = b.app2(int_mul_pred_right, a, x);
                        let e2 = b.cong(i, i, sub_a, ax, xa, ih);
                        let e3 = b.sym(i, rhs, xa_a, b.app2(int_mul_pred_left, x, a));
                        b.trans_chain(i, lhs, &[(ax_a, e1), (xa_a, e2), (rhs, e3)])
                    })
                });
                b.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 12. int_mul_distrib_add_right : Π(a y z : Int). Id Int ((a + y) * z) ((a * z) + (y * z))
    let int_mul_distrib_add_right = push_def(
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
                        let ay = b.app2(c.int_add, a, y);
                        let lhs = b.app2(c.int_mul, ay, z);
                        let az = b.app2(c.int_mul, a, z);
                        let yz = b.app2(c.int_mul, y, z);
                        let rhs = b.app2(c.int_add, az, yz);
                        b.id(i, lhs, rhs)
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
                        let ay = b.app2(c.int_add, a, y);
                        let lhs = b.app2(c.int_mul, ay, z);
                        let m1 = b.app2(c.int_mul, z, ay);
                        let za = b.app2(c.int_mul, z, a);
                        let zy = b.app2(c.int_mul, z, y);
                        let az = b.app2(c.int_mul, a, z);
                        let yz = b.app2(c.int_mul, y, z);
                        let m2 = b.app2(c.int_add, za, zy);
                        let m3 = b.app2(c.int_add, az, zy);
                        let rhs = b.app2(c.int_add, az, yz);
                        let add_zy = b.lam("_w", i, |b| {
                            let w = b.var("_w");
                            let zy = b.app2(c.int_mul, b.var("z"), b.var("y"));
                            b.app2(c.int_add, w, zy)
                        });
                        let add_az = b.lam("_w", i, |b| {
                            let az = b.app2(c.int_mul, b.var("a"), b.var("z"));
                            let w = b.var("_w");
                            b.app2(c.int_add, az, w)
                        });
                        let e1 = b.app2(int_mul_comm, ay, z);
                        let e2 = b.apps(b.c0(int_mul_distrib_add), &[z, a, y]);
                        let e3 = b.cong(i, i, add_zy, za, az, b.app2(int_mul_comm, z, a));
                        let e4 = b.cong(i, i, add_az, zy, yz, b.app2(int_mul_comm, z, y));
                        b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                    })
                })
            })
        },
    )?;

    // 13. int_double_mul : Π(a y : Int). Id Int (int_mul (int_double a) y) (int_double (int_mul a y))
    let int_double_mul = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let da = b.app1(c.int_double, a);
                    let lhs = b.app2(c.int_mul, da, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let rhs = b.app1(c.int_double, ay);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let da = b.app1(c.int_double, a);
                    let aa = b.app2(c.int_add, a, a);
                    let lhs = b.app2(c.int_mul, da, y);
                    let m1 = b.app2(c.int_mul, aa, y);
                    let ay = b.app2(c.int_mul, a, y);
                    let m2 = b.app2(c.int_add, ay, ay);
                    let rhs = b.app1(c.int_double, ay);
                    let mul_y = b.lam("_w", i, |b| {
                        let w = b.var("_w");
                        let y = b.var("y");
                        b.app2(c.int_mul, w, y)
                    });
                    let e1 = b.cong(i, i, mul_y, da, aa, b.app1(o.int_double_eq_add, a));
                    let e2 = b.apps(b.c0(int_mul_distrib_add_right), &[a, a, y]);
                    let e3 = b.sym(i, rhs, m2, b.app1(o.int_double_eq_add, ay));
                    b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (rhs, e3)])
                })
            })
        },
    )?;

    // 14. int_mul_nonneg_nat : Π(k m : Nat). Id Int (int_mul (NonNeg k) (NonNeg m)) (NonNeg (nat_mul k m))
    let int_mul_nonneg_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                b.pi("m", n, |b| {
                    let k = b.var("k");
                    let m = b.var("m");
                    let nk = b.app1(c.int_nonneg, k);
                    let nm = b.app1(c.int_nonneg, m);
                    let lhs = b.app2(c.int_mul, nk, nm);
                    let km = b.app2(c.nat_mul, k, m);
                    let rhs = b.app1(c.int_nonneg, km);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("k", n, |b| {
                let k = b.var("k");
                let motive = b.lam("j", n, |b| {
                    b.pi("m", n, |b| {
                        let j = b.var("j");
                        let m = b.var("m");
                        let nj = b.app1(c.int_nonneg, j);
                        let nm = b.app1(c.int_nonneg, m);
                        let lhs = b.app2(c.int_mul, nj, nm);
                        let jm = b.app2(c.nat_mul, j, m);
                        let rhs = b.app1(c.int_nonneg, jm);
                        b.id(i, lhs, rhs)
                    })
                });
                let z_case = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    b.app1(int_mul_zero_left, nm)
                });
                let s_case = b.lam("j", n, |b| {
                    let ih_ty = b.pi("m", n, |b| {
                        let j = b.var("j");
                        let m = b.var("m");
                        let nj = b.app1(c.int_nonneg, j);
                        let nm = b.app1(c.int_nonneg, m);
                        let lhs = b.app2(c.int_mul, nj, nm);
                        let jm = b.app2(c.nat_mul, j, m);
                        let rhs = b.app1(c.int_nonneg, jm);
                        b.id(i, lhs, rhs)
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("m", n, |b| {
                            let j = b.var("j");
                            let ih = b.var("ih");
                            let m = b.var("m");
                            let sj = b.app1(c.nat_succ, j);
                            let nj = b.app1(c.int_nonneg, j);
                            let nsj = b.app1(c.int_nonneg, sj);
                            let nm = b.app1(c.int_nonneg, m);
                            let lhs = b.app2(c.int_mul, nsj, nm);
                            let nj_nm = b.app2(c.int_mul, nj, nm);
                            let m1 = b.app2(c.int_add, nj_nm, nm);
                            let jm = b.app2(c.nat_mul, j, m);
                            let njm = b.app1(c.int_nonneg, jm);
                            let m2 = b.app2(c.int_add, njm, nm);
                            let m3 = b.app2(c.int_add, nm, njm);
                            let m_jm = b.app2(c.nat_add, m, jm);
                            let rhs = b.app1(c.int_nonneg, m_jm);
                            let add_nm = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let nm = b.app1(c.int_nonneg, b.var("m"));
                                b.app2(c.int_add, w, nm)
                            });
                            let e1 = b.app2(int_mul_succ_left, nj, nm);
                            let e2 = b.cong(i, i, add_nm, nj_nm, njm, b.apps(ih, &[m]));
                            let e3 = b.app2(o.int_add_comm, njm, nm);
                            let e4 = b.app2(o.int_add_nonneg_add, m, jm);
                            b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                        })
                    })
                });
                b.apps(nrec, &[motive, z_case, s_case, k])
            })
        },
    )?;

    // 15. int_mul_le_mono_right : Π(a y z : Int). int_le int_zero z -> int_le a y -> int_le (a * z) (y * z)
    let int_mul_le_mono_right = push_def(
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
                        let zero = b.c0(c.int_zero);
                        let hz = b.app2(c.int_le, zero, z);
                        let hay = b.app2(c.int_le, a, y);
                        let az = b.app2(c.int_mul, a, z);
                        let yz = b.app2(c.int_mul, y, z);
                        let concl = b.app2(c.int_le, az, yz);
                        let r = b.arrow(hay, concl);
                        b.arrow(hz, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let z = b.var("z");
                        let zero = b.c0(c.int_zero);
                        let hz_ty = b.app2(c.int_le, zero, z);
                        b.lam("hz", hz_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let hay_ty = b.app2(c.int_le, a, y);
                            b.lam("hay", hay_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let hz = b.var("hz");
                                let hay = b.var("hay");
                                let m = b.fst(hz);
                                let em = b.snd(hz); // 0 + NonNeg m = z
                                let k = b.fst(hay);
                                let ek = b.snd(hay); // a + NonNeg k = y
                                let nm = b.app1(c.int_nonneg, m);
                                let nk = b.app1(c.int_nonneg, k);
                                let zero = b.c0(c.int_zero);
                                let z_nm = b.app2(c.int_add, zero, nm);
                                let nm_eq_z = b.trans(
                                    i,
                                    nm,
                                    z_nm,
                                    z,
                                    b.sym(i, z_nm, nm, b.app1(o.int_add_zero_left, nm)),
                                    em,
                                );
                                let km = b.app2(c.nat_mul, k, m);
                                let nkm = b.app1(c.int_nonneg, km);
                                let az = b.app2(c.int_mul, a, z);
                                let yz = b.app2(c.int_mul, y, z);
                                let lhs = b.app2(c.int_add, az, nkm);
                                let nk_nm = b.app2(c.int_mul, nk, nm);
                                let m1 = b.app2(c.int_add, az, nk_nm);
                                let nk_z = b.app2(c.int_mul, nk, z);
                                let m2 = b.app2(c.int_add, az, nk_z);
                                let a_nk = b.app2(c.int_add, a, nk);
                                let m3 = b.app2(c.int_mul, a_nk, z);
                                let add_az = b.lam("_w", i, |b| {
                                    let az = b.app2(c.int_mul, b.var("a"), b.var("z"));
                                    let w = b.var("_w");
                                    b.app2(c.int_add, az, w)
                                });
                                let mul_nk = b.lam("_w", i, |b| {
                                    let nk = b.app1(c.int_nonneg, b.fst(b.var("hay")));
                                    let w = b.var("_w");
                                    b.app2(c.int_mul, nk, w)
                                });
                                let mul_z = b.lam("_w", i, |b| {
                                    let w = b.var("_w");
                                    let z = b.var("z");
                                    b.app2(c.int_mul, w, z)
                                });
                                let e1 = b.cong(
                                    i,
                                    i,
                                    add_az,
                                    nkm,
                                    nk_nm,
                                    b.sym(i, nk_nm, nkm, b.app2(int_mul_nonneg_nat, k, m)),
                                );
                                let e2 = b.cong(
                                    i,
                                    i,
                                    add_az,
                                    nk_nm,
                                    nk_z,
                                    b.cong(i, i, mul_nk, nm, z, nm_eq_z),
                                );
                                let e3 = b.sym(
                                    i,
                                    m3,
                                    m2,
                                    b.apps(b.c0(int_mul_distrib_add_right), &[a, nk, z]),
                                );
                                let e4 = b.cong(i, i, mul_z, a_nk, y, ek);
                                let eq = b.trans_chain(
                                    i,
                                    lhs,
                                    &[(m1, e1), (m2, e2), (m3, e3), (yz, e4)],
                                );
                                b.pair(km, eq)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 16. int_mul_le_mono_left : Π(z a y : Int). int_le int_zero z -> int_le a y -> int_le (z * a) (z * y)
    let int_mul_le_mono_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("z", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let z = b.var("z");
                        let a = b.var("a");
                        let y = b.var("y");
                        let zero = b.c0(c.int_zero);
                        let hz = b.app2(c.int_le, zero, z);
                        let hay = b.app2(c.int_le, a, y);
                        let za = b.app2(c.int_mul, z, a);
                        let zy = b.app2(c.int_mul, z, y);
                        let concl = b.app2(c.int_le, za, zy);
                        let r = b.arrow(hay, concl);
                        b.arrow(hz, r)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("z", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let z = b.var("z");
                        let zero = b.c0(c.int_zero);
                        let hz_ty = b.app2(c.int_le, zero, z);
                        b.lam("hz", hz_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let hay_ty = b.app2(c.int_le, a, y);
                            b.lam("hay", hay_ty, |b| {
                                let z = b.var("z");
                                let a = b.var("a");
                                let y = b.var("y");
                                let hz = b.var("hz");
                                let hay = b.var("hay");
                                let az = b.app2(c.int_mul, a, z);
                                let yz = b.app2(c.int_mul, y, z);
                                let za = b.app2(c.int_mul, z, a);
                                let zy = b.app2(c.int_mul, z, y);
                                let raw = b.apps(b.c0(int_mul_le_mono_right), &[a, y, z, hz, hay]);
                                let s1 = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[az, za, yz, b.app2(int_mul_comm, a, z), raw],
                                );
                                b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[za, yz, zy, b.app2(int_mul_comm, y, z), s1],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 17. int_mul_monotone_pos : Π(a y z : Int). a <= y -> 1 <= z -> (a * z) <= (y * z)
    let int_mul_monotone_pos = push_def(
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
                        let one = b.c0(c.int_one);
                        let h1 = b.app2(c.int_le, a, y);
                        let h2 = b.app2(c.int_le, one, z);
                        let az = b.app2(c.int_mul, a, z);
                        let yz = b.app2(c.int_mul, y, z);
                        let concl = b.app2(c.int_le, az, yz);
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
                            let z = b.var("z");
                            let one = b.c0(c.int_one);
                            let h2_ty = b.app2(c.int_le, one, z);
                            b.lam("h2", h2_ty, |b| {
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let zero = b.c0(c.int_zero);
                                let one = b.c0(c.int_one);
                                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let z_le_one = b.ascribe(
                                    b.app2(c.int_le, zero, one),
                                    b.pair(one_n, b.refl(i, one)),
                                );
                                let z_le_z =
                                    b.apps(b.c0(o.int_le_trans), &[zero, one, z, z_le_one, h2]);
                                b.apps(b.c0(int_mul_le_mono_right), &[a, y, z, z_le_z, h1])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 18. int_mul_antitone_neg : Π(a y z : Int). a <= y -> z <= -1 -> (y * z) <= (a * z)
    let int_mul_antitone_neg = push_def(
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
                        let m1 = b.c0(c.int_neg_one);
                        let h1 = b.app2(c.int_le, a, y);
                        let h2 = b.app2(c.int_le, z, m1);
                        let yz = b.app2(c.int_mul, y, z);
                        let az = b.app2(c.int_mul, a, z);
                        let concl = b.app2(c.int_le, yz, az);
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
                            let z = b.var("z");
                            let m1 = b.c0(c.int_neg_one);
                            let h2_ty = b.app2(c.int_le, z, m1);
                            b.lam("h2", h2_ty, |b| {
                                // z <= -1 <= 0 => 0 <= -z => a*(-z) <= y*(-z) => -(a*z) <= -(y*z) => y*z <= a*z
                                let a = b.var("a");
                                let y = b.var("y");
                                let z = b.var("z");
                                let h1 = b.var("h1");
                                let h2 = b.var("h2");
                                let zero = b.c0(c.int_zero);
                                let m1 = b.c0(c.int_neg_one);
                                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let m1_le_0 = b.ascribe(
                                    b.app2(c.int_le, m1, zero),
                                    b.pair(one_n, b.refl(i, zero)),
                                );
                                let z_le_0 =
                                    b.apps(b.c0(o.int_le_trans), &[z, m1, zero, h2, m1_le_0]);
                                let nz = b.app1(c.int_neg, z);
                                let sub00 = b.app2(c.int_sub, zero, zero);
                                let sub0z = b.app2(c.int_sub, zero, z);
                                let sub_step =
                                    b.apps(b.c0(o.int_sub_le_antitone), &[zero, z, zero, z_le_0]);
                                let zero_le_nz = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[zero, sub0z, nz, b.app1(o.int_add_zero_left, nz), sub_step],
                                );
                                // Note: sub00 reduces definitionally to zero!
                                let _ = sub00;
                                let mul_nz = b
                                    .apps(b.c0(int_mul_le_mono_right), &[a, y, nz, zero_le_nz, h1]);
                                let az = b.app2(c.int_mul, a, z);
                                let yz = b.app2(c.int_mul, y, z);
                                let a_nz = b.app2(c.int_mul, a, nz);
                                let y_nz = b.app2(c.int_mul, y, nz);
                                let naz = b.app1(c.int_neg, az);
                                let nyz = b.app1(c.int_neg, yz);
                                let s1 = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[a_nz, naz, y_nz, b.app2(int_mul_neg_right, a, z), mul_nz],
                                );
                                let s2 = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[naz, y_nz, nyz, b.app2(int_mul_neg_right, y, z), s1],
                                );
                                // 0 - (-yz) <= 0 - (-az)
                                let flip =
                                    b.apps(b.c0(o.int_sub_le_antitone), &[zero, naz, nyz, s2]);
                                let sub_nyz = b.app2(c.int_sub, zero, nyz);
                                let sub_naz = b.app2(c.int_sub, zero, naz);
                                let nnyz = b.app1(c.int_neg, nyz);
                                let nnaz = b.app1(c.int_neg, naz);
                                let eq_l = b.trans(
                                    i,
                                    sub_nyz,
                                    nnyz,
                                    yz,
                                    b.app1(o.int_add_zero_left, nnyz),
                                    b.app1(o.int_neg_neg, yz),
                                );
                                let eq_r = b.trans(
                                    i,
                                    sub_naz,
                                    nnaz,
                                    az,
                                    b.app1(o.int_add_zero_left, nnaz),
                                    b.app1(o.int_neg_neg, az),
                                );
                                let s3 = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[sub_nyz, yz, sub_naz, eq_l, flip],
                                );
                                b.apps(b.c0(o.int_le_subst_right), &[yz, sub_naz, az, eq_r, s3])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 19. int_mul_neg_left : Π(a y : Int). Id Int (int_mul (int_neg a) y) (int_neg (int_mul a y))
    let int_mul_neg_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(
                        i,
                        b.app2(c.int_mul, b.app1(c.int_neg, a), y),
                        b.app1(c.int_neg, b.app2(c.int_mul, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_neg, a);
                    let lhs = b.app2(c.int_mul, na, y);
                    let s1 = b.app2(c.int_mul, y, na);
                    let s2 = b.app1(c.int_neg, b.app2(c.int_mul, y, a));
                    let rhs = b.app1(c.int_neg, b.app2(c.int_mul, a, y));
                    let e1 = b.app2(int_mul_comm, na, y);
                    let e2 = b.app2(int_mul_neg_right, y, a);
                    let e3 = b.cong(
                        i,
                        i,
                        b.c0(c.int_neg),
                        b.app2(c.int_mul, y, a),
                        b.app2(c.int_mul, a, y),
                        b.app2(int_mul_comm, y, a),
                    );
                    b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                })
            })
        },
    )?;

    // 20. int_mul_assoc : Π(a y z : Int). Id Int (int_mul (int_mul a y) z) (int_mul a (int_mul y z))
    let int_mul_assoc = push_def(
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
                        b.id(
                            i,
                            b.app2(c.int_mul, b.app2(c.int_mul, a, y), z),
                            b.app2(c.int_mul, a, b.app2(c.int_mul, y, z)),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(o.int_step_ind);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let motive = b.lam("w", i, |b| {
                            let w = b.var("w");
                            let a1 = b.shift(a, 0, 1);
                            let y1 = b.shift(y, 0, 1);
                            b.id(
                                i,
                                b.app2(c.int_mul, b.app2(c.int_mul, a1, y1), w),
                                b.app2(c.int_mul, a1, b.app2(c.int_mul, y1, w)),
                            )
                        });
                        let zero = b.c0(c.int_zero);
                        let ay = b.app2(c.int_mul, a, y);
                        let h0 = {
                            let lhs = b.app2(c.int_mul, ay, zero);
                            let s1 = zero;
                            let s2 = b.app2(c.int_mul, a, zero);
                            let rhs = b.app2(c.int_mul, a, b.app2(c.int_mul, y, zero));
                            let e1 = b.app1(int_mul_zero_right, ay);
                            let e2 = b.sym(i, s2, s1, b.app1(int_mul_zero_right, a));
                            let mul_a = b.lam("_v", i, |b| {
                                b.app2(c.int_mul, b.shift(a, 0, 1), b.var("_v"))
                            });
                            let e3 = b.cong(
                                i,
                                i,
                                mul_a,
                                zero,
                                b.app2(c.int_mul, y, zero),
                                b.sym(
                                    i,
                                    b.app2(c.int_mul, y, zero),
                                    zero,
                                    b.app1(int_mul_zero_right, y),
                                ),
                            );
                            b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        };
                        let hs = b.lam("w", i, |b| {
                            let w = b.var("w");
                            let a1 = b.shift(a, 0, 1);
                            let y1 = b.shift(y, 0, 1);
                            let ih_ty = b.id(
                                i,
                                b.app2(c.int_mul, b.app2(c.int_mul, a1, y1), w),
                                b.app2(c.int_mul, a1, b.app2(c.int_mul, y1, w)),
                            );
                            b.lam("ih", ih_ty, |b| {
                                let w = b.var("w");
                                let ih = b.var("ih");
                                let a2 = b.shift(a, 0, 2);
                                let y2 = b.shift(y, 0, 2);
                                let ay2 = b.app2(c.int_mul, a2, y2);
                                let yw = b.app2(c.int_mul, y2, w);
                                let sw = b.app1(c.int_succ, w);
                                let lhs = b.app2(c.int_mul, ay2, sw);
                                let s1 = b.app2(c.int_add, b.app2(c.int_mul, ay2, w), ay2);
                                let s2 = b.app2(c.int_add, b.app2(c.int_mul, a2, yw), ay2);
                                let s3 = b.app2(c.int_mul, a2, b.app2(c.int_add, yw, y2));
                                let rhs = b.app2(c.int_mul, a2, b.app2(c.int_mul, y2, sw));
                                let add_ay = b.lam("_v", i, |b| {
                                    b.app2(c.int_add, b.var("_v"), b.shift(ay2, 0, 1))
                                });
                                let mul_a = b.lam("_v", i, |b| {
                                    b.app2(c.int_mul, b.shift(a2, 0, 1), b.var("_v"))
                                });
                                let e1 = b.app2(int_mul_succ_right, ay2, w);
                                let e2 = b.cong(
                                    i,
                                    i,
                                    add_ay,
                                    b.app2(c.int_mul, ay2, w),
                                    b.app2(c.int_mul, a2, yw),
                                    ih,
                                );
                                let e3 = b.sym(
                                    i,
                                    s3,
                                    s2,
                                    b.apps(b.c0(int_mul_distrib_add), &[a2, yw, y2]),
                                );
                                let e4 = b.cong(
                                    i,
                                    i,
                                    mul_a,
                                    b.app2(c.int_add, yw, y2),
                                    b.app2(c.int_mul, y2, sw),
                                    b.sym(
                                        i,
                                        b.app2(c.int_mul, y2, sw),
                                        b.app2(c.int_add, yw, y2),
                                        b.app2(int_mul_succ_right, y2, w),
                                    ),
                                );
                                b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (s3, e3), (rhs, e4)])
                            })
                        });
                        let hp = b.lam("w", i, |b| {
                            let w = b.var("w");
                            let a1 = b.shift(a, 0, 1);
                            let y1 = b.shift(y, 0, 1);
                            let ih_ty = b.id(
                                i,
                                b.app2(c.int_mul, b.app2(c.int_mul, a1, y1), w),
                                b.app2(c.int_mul, a1, b.app2(c.int_mul, y1, w)),
                            );
                            b.lam("ih", ih_ty, |b| {
                                let w = b.var("w");
                                let ih = b.var("ih");
                                let a2 = b.shift(a, 0, 2);
                                let y2 = b.shift(y, 0, 2);
                                let ay2 = b.app2(c.int_mul, a2, y2);
                                let yw = b.app2(c.int_mul, y2, w);
                                let pw = b.app1(c.int_pred, w);
                                let ny2 = b.app1(c.int_neg, y2);
                                let neg_ay2 = b.app1(c.int_neg, ay2);
                                let a_ny2 = b.app2(c.int_mul, a2, ny2);
                                let lhs = b.app2(c.int_mul, ay2, pw);
                                let s1 = b.app2(c.int_add, b.app2(c.int_mul, ay2, w), neg_ay2);
                                let s2 = b.app2(c.int_add, b.app2(c.int_mul, a2, yw), neg_ay2);
                                let s3 = b.app2(c.int_add, b.app2(c.int_mul, a2, yw), a_ny2);
                                let s4 = b.app2(c.int_mul, a2, b.app2(c.int_add, yw, ny2));
                                let rhs = b.app2(c.int_mul, a2, b.app2(c.int_mul, y2, pw));
                                let add_nay = b.lam("_v", i, |b| {
                                    b.app2(c.int_add, b.var("_v"), b.shift(neg_ay2, 0, 1))
                                });
                                let add_ayw = b.lam("_v", i, |b| {
                                    b.app2(
                                        c.int_add,
                                        b.shift(b.app2(c.int_mul, a2, yw), 0, 1),
                                        b.var("_v"),
                                    )
                                });
                                let mul_a = b.lam("_v", i, |b| {
                                    b.app2(c.int_mul, b.shift(a2, 0, 1), b.var("_v"))
                                });
                                let e1 = b.app2(int_mul_pred_right, ay2, w);
                                let e2 = b.cong(
                                    i,
                                    i,
                                    add_nay,
                                    b.app2(c.int_mul, ay2, w),
                                    b.app2(c.int_mul, a2, yw),
                                    ih,
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    add_ayw,
                                    neg_ay2,
                                    a_ny2,
                                    b.sym(i, a_ny2, neg_ay2, b.app2(int_mul_neg_right, a2, y2)),
                                );
                                let e4 = b.sym(
                                    i,
                                    s4,
                                    s3,
                                    b.apps(b.c0(int_mul_distrib_add), &[a2, yw, ny2]),
                                );
                                let e5 = b.cong(
                                    i,
                                    i,
                                    mul_a,
                                    b.app2(c.int_add, yw, ny2),
                                    b.app2(c.int_mul, y2, pw),
                                    b.sym(
                                        i,
                                        b.app2(c.int_mul, y2, pw),
                                        b.app2(c.int_add, yw, ny2),
                                        b.app2(int_mul_pred_right, y2, w),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    lhs,
                                    &[(s1, e1), (s2, e2), (s3, e3), (s4, e4), (rhs, e5)],
                                )
                            })
                        });
                        b.apps(ind, &[motive, h0, hs, hp, z])
                    })
                })
            })
        },
    )?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one = |b: &Builder<'_>, x: TermHandle, y: TermHandle, h_lt: TermHandle| {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let neg_one = b.app1(c.int_neg, one);
        let x1 = b.app2(c.int_add, x, one);
        let x1_le_y = b.apps(b.c0(o.int_lt_to_add_one_le), &[x, y, h_lt]);
        let added = b.apps(b.c0(o.int_add_monotone), &[x1, y, neg_one, x1_le_y]);
        let lhs0 = b.app2(c.int_add, x1, neg_one);
        let s1 = b.app2(c.int_add, x, b.app2(c.int_add, one, neg_one));
        let s2 = b.app2(c.int_add, x, b.c0(c.int_zero));
        let e1 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_one]);
        let e2 = b.cong(
            i,
            i,
            b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
            b.app2(c.int_add, one, neg_one),
            b.c0(c.int_zero),
            b.app1(o.int_add_neg_right, one),
        );
        let e3 = b.app1(o.int_add_zero_right, x);
        let lhs_eq = b.trans_chain(i, lhs0, &[(s1, e1), (s2, e2), (x, e3)]);
        b.apps(
            b.c0(o.int_le_subst_left),
            &[lhs0, x, b.app2(c.int_sub, y, one), lhs_eq, added],
        )
    };

    // Helper: from `z < 0` derive `z <= -1`.
    let lt_zero_to_le_neg_one = |b: &Builder<'_>, z: TermHandle, h_lt: TermHandle| {
        let zero = b.c0(c.int_zero);
        let one = b.c0(c.int_one);
        let m1 = b.c0(c.int_neg_one);
        let z_le_sub = lt_to_le_sub_one(b, z, zero, h_lt);
        let sub_0_1 = b.app2(c.int_sub, zero, one);
        let eq_m1 = b.app1(o.int_add_zero_left, b.app1(c.int_neg, one));
        b.apps(
            b.c0(o.int_le_subst_right),
            &[z, sub_0_1, m1, eq_m1, z_le_sub],
        )
    };

    // Helper: from `x <= y` and `z <= -1` derive `z * y <= z * x`.
    let mul_antitone_left = |b: &Builder<'_>,
                             z: TermHandle,
                             x: TermHandle,
                             y: TermHandle,
                             h_xy: TermHandle,
                             h_z: TermHandle| {
        let yz_le_xz = b.apps(b.c0(int_mul_antitone_neg), &[x, y, z, h_xy, h_z]);
        let s1 = b.apps(
            b.c0(o.int_le_subst_left),
            &[
                b.app2(c.int_mul, y, z),
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(int_mul_comm, y, z),
                yz_le_xz,
            ],
        );
        b.apps(
            b.c0(o.int_le_subst_right),
            &[
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(c.int_mul, z, x),
                b.app2(int_mul_comm, x, z),
                s1,
            ],
        )
    };

    // 21. int_mul_interval_lower :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       c <= al*bl -> c <= al*bh -> c <= ah*bl -> c <= ah*bh -> c <= a*b
    let int_mul_interval_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, cc, b.app2(c.int_mul, a, bb));
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                cc,
                                                                b.app2(c.int_mul, al, bl),
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    cc,
                                                                    b.app2(c.int_mul, al, bh),
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        cc,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            cc,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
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
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bl")));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bh")));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bl")));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bh")));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), bb));
                                                                        super::div::int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_bl_le_al_b = b.apps(b.c0(int_mul_le_mono_left), &[al, bl, bb, h_0_le_al, b.var("hbl")]);
                                                                                        let al_b_le_a_b = b.apps(b.c0(int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bl), b.app2(c.int_mul, al, bb), b.var("hll"), al_bl_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let al_bh_le_al_b = mul_antitone_left(b, al, bb, bh, b.var("hbh"), al_le_m1);
                                                                                        let al_b_le_a_b = b.apps(b.c0(int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bh), b.app2(c.int_mul, al, bb), b.var("hlh"), al_bh_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_bl_le_ah_b = b.apps(b.c0(int_mul_le_mono_left), &[ah, bl, bb, h_0_le_ah, b.var("hbl")]);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bl), b.app2(c.int_mul, ah, bb), b.var("hhl"), ah_bl_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let ah_bh_le_ah_b = mul_antitone_left(b, ah, bb, bh, b.var("hbh"), ah_le_m1);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bh), b.app2(c.int_mul, ah, bb), b.var("hhh"), ah_bh_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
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
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 22. int_mul_interval_upper :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       al*bl <= c -> al*bh <= c -> ah*bl <= c -> ah*bh <= c -> a*b <= c
    let int_mul_interval_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, b.app2(c.int_mul, a, bb), cc);
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                b.app2(c.int_mul, al, bl),
                                                                cc,
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    b.app2(c.int_mul, al, bh),
                                                                    cc,
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                        cc,
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                            cc,
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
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
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bl")), b.var("c"));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bh")), b.var("c"));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bl")), b.var("c"));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bh")), b.var("c"));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), bb), b.var("c"));
                                                                        super::div::int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bh = b.apps(b.c0(int_mul_le_mono_left), &[ah, bb, bh, h_0_le_ah, b.var("hbh")]);
                                                                                        let ab_le_ahbh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bh), a_b_le_ah_b, ah_b_le_ah_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bh), cc, ab_le_ahbh, b.var("hhh")])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bl = mul_antitone_left(b, ah, bl, bb, b.var("hbl"), ah_le_m1);
                                                                                        let ab_le_ahbl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bl), a_b_le_ah_b, ah_b_le_ah_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bl), cc, ab_le_ahbl, b.var("hhl")])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let a_b_le_al_b = b.apps(b.c0(int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bh = b.apps(b.c0(int_mul_le_mono_left), &[al, bb, bh, h_0_le_al, b.var("hbh")]);
                                                                                        let ab_le_albh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bh), a_b_le_al_b, al_b_le_al_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bh), cc, ab_le_albh, b.var("hlh")])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let a_b_le_al_b = b.apps(b.c0(int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bl = mul_antitone_left(b, al, bl, bb, b.var("hbl"), al_le_m1);
                                                                                        let ab_le_albl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bl), a_b_le_al_b, al_b_le_al_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bl), cc, ab_le_albl, b.var("hll")])
                                                                                    },
                                                                                )
                                                                            },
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
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 23. int_mul_step_double :
    //     Π(a b r ah rh : Int). Id Int (int_double ah) a -> Id Int (int_double rh) r ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_mul a b) r
    let int_mul_step_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                let h3 = b.id(
                                    i,
                                    b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                    b.var("rh"),
                                );
                                let g =
                                    b.id(i, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("r"));
                                b.arrow(h1, b.arrow(h2, b.arrow(h3, g)))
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
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                b.lam("ea", h1, |b| {
                                    let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                    b.lam("er", h2, |b| {
                                        let h3 = b.id(
                                            i,
                                            b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                            b.var("rh"),
                                        );
                                        b.lam("eh", h3, |b| {
                                            let a = b.var("a");
                                            let bb = b.var("b");
                                            let r = b.var("r");
                                            let ah = b.var("ah");
                                            let rh = b.var("rh");
                                            let dah = b.app1(c.int_double, ah);
                                            let ahb = b.app2(c.int_mul, ah, bb);
                                            let s0 = b.app2(c.int_mul, a, bb);
                                            let s1 = b.app2(c.int_mul, dah, bb);
                                            let s2 = b.app1(c.int_double, ahb);
                                            let s3 = b.app1(c.int_double, rh);
                                            let e01 = b.cong(
                                                i,
                                                i,
                                                b.lam("t", i, |b| {
                                                    b.app2(c.int_mul, b.var("t"), b.shift(bb, 0, 1))
                                                }),
                                                a,
                                                dah,
                                                b.sym(i, dah, a, b.var("ea")),
                                            );
                                            let e12 = b.app2(int_double_mul, ah, bb);
                                            let e23 = b.cong(
                                                i,
                                                i,
                                                b.c0(c.int_double),
                                                ahb,
                                                rh,
                                                b.var("eh"),
                                            );
                                            b.trans_chain(
                                                i,
                                                s0,
                                                &[
                                                    (s1, e01),
                                                    (s2, e12),
                                                    (s3, e23),
                                                    (r, b.var("er")),
                                                ],
                                            )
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

    // 24. int_mul_step_odd :
    //     Π(a b r ah rh drh : Int). Id Int (int_odd ah) a -> Id Int (int_double rh) drh ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_add drh b) r -> Id Int (int_mul a b) r
    let int_mul_step_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                b.pi("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    let h2 =
                                        b.id(i, b.app1(c.int_double, b.var("rh")), b.var("drh"));
                                    let h3 = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                        b.var("rh"),
                                    );
                                    let h4 = b.id(
                                        i,
                                        b.app2(c.int_add, b.var("drh"), b.var("b")),
                                        b.var("r"),
                                    );
                                    let g = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("a"), b.var("b")),
                                        b.var("r"),
                                    );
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
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                b.lam("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 = b.id(
                                            i,
                                            b.app1(c.int_double, b.var("rh")),
                                            b.var("drh"),
                                        );
                                        b.lam("ed", h2, |b| {
                                            let h3 = b.id(
                                                i,
                                                b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                                b.var("rh"),
                                            );
                                            b.lam("eh", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("drh"), b.var("b")),
                                                    b.var("r"),
                                                );
                                                b.lam("er", h4, |b| {
                                                    let a = b.var("a");
                                                    let bb = b.var("b");
                                                    let r = b.var("r");
                                                    let ah = b.var("ah");
                                                    let rh = b.var("rh");
                                                    let drh = b.var("drh");
                                                    let one = b.c0(c.int_one);
                                                    let oah = b.app1(c.int_odd, ah);
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dah1 = b.app2(c.int_add, dah, one);
                                                    let ahb = b.app2(c.int_mul, ah, bb);
                                                    let dah_b = b.app2(c.int_mul, dah, bb);
                                                    let one_b = b.app2(c.int_mul, one, bb);
                                                    let d_ahb = b.app1(c.int_double, ahb);
                                                    let d_rh = b.app1(c.int_double, rh);
                                                    let s0 = b.app2(c.int_mul, a, bb);
                                                    let s1 = b.app2(c.int_mul, oah, bb);
                                                    let s2 = b.app2(c.int_mul, dah1, bb);
                                                    let s3 = b.app2(c.int_add, dah_b, one_b);
                                                    let s4 = b.app2(c.int_add, d_ahb, one_b);
                                                    let s5 = b.app2(c.int_add, d_ahb, bb);
                                                    let s6 = b.app2(c.int_add, d_rh, bb);
                                                    let s7 = b.app2(c.int_add, drh, bb);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        oah,
                                                        b.sym(i, oah, a, b.var("ea")),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        oah,
                                                        dah1,
                                                        b.app1(o.int_odd_eq_add, ah),
                                                    );
                                                    let e23 = b.apps(
                                                        b.c0(int_mul_distrib_add_right),
                                                        &[dah, one, bb],
                                                    );
                                                    let e34 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(one_b, 0, 1),
                                                            )
                                                        }),
                                                        dah_b,
                                                        d_ahb,
                                                        b.app2(int_double_mul, ah, bb),
                                                    );
                                                    let e45 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(d_ahb, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        one_b,
                                                        bb,
                                                        b.app1(int_mul_one_left, bb),
                                                    );
                                                    let e56 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_ahb,
                                                        d_rh,
                                                        b.cong(
                                                            i,
                                                            i,
                                                            b.c0(c.int_double),
                                                            ahb,
                                                            rh,
                                                            b.var("eh"),
                                                        ),
                                                    );
                                                    let e67 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_rh,
                                                        drh,
                                                        b.var("ed"),
                                                    );
                                                    b.trans_chain(
                                                        i,
                                                        s0,
                                                        &[
                                                            (s1, e01),
                                                            (s2, e12),
                                                            (s3, e23),
                                                            (s4, e34),
                                                            (s5, e45),
                                                            (s6, e56),
                                                            (s7, e67),
                                                            (r, b.var("er")),
                                                        ],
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

    // int_double_mul_step : Π(a b r : Int). Id Int (int_mul a b) r -> Id Int (int_mul (int_double a) b) (int_double r)
    let int_double_mul_step = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    b.pi("r", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let r = b.var("r");
                        let ay = b.app2(c.int_mul, a, y);
                        let h = b.id(i, ay, r);
                        let da = b.app1(c.int_double, a);
                        let day = b.app2(c.int_mul, da, y);
                        let dr = b.app1(c.int_double, r);
                        let concl = b.id(i, day, dr);
                        b.arrow(h, concl)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.lam("r", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let r = b.var("r");
                        let ay = b.app2(c.int_mul, a, y);
                        let h_ty = b.id(i, ay, r);
                        b.lam("h", h_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let r = b.var("r");
                            let h = b.var("h");
                            let da = b.app1(c.int_double, a);
                            let ay = b.app2(c.int_mul, a, y);
                            let day = b.app2(c.int_mul, da, y);
                            let dbl_fn = b.c0(c.int_double);
                            let d_ay = b.app1(c.int_double, ay);
                            let dr = b.app1(c.int_double, r);
                            let e1 = b.app2(int_double_mul, a, y);
                            let e2 = b.cong(i, i, dbl_fn, ay, r, h);
                            b.trans(i, day, d_ay, dr, e1, e2)
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerMulLaws {
        int_mul_zero_right,
        int_mul_succ_right,
        int_mul_pred_right,
        int_mul_zero_left,
        int_mul_one_right,
        int_mul_one_left,
        int_mul_distrib_add,
        int_mul_neg_right,
        int_mul_succ_left,
        int_mul_pred_left,
        int_mul_comm,
        int_mul_distrib_add_right,
        int_double_mul,
        int_mul_nonneg_nat,
        int_mul_le_mono_right,
        int_mul_le_mono_left,
        int_mul_monotone_pos,
        int_mul_antitone_neg,
        int_mul_neg_left,
        int_mul_assoc,
        int_mul_interval_lower,
        int_mul_interval_upper,
        int_mul_step_double,
        int_mul_step_odd,
        int_double_mul_step,
    })
}

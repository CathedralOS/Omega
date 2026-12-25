// Emits checked integer multiplication ring laws, sign-aware order monotonicity, interval bounds, and binary step lemmas.

use super::*;

#[rustfmt::skip]
pub(super) fn emit_mul_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerMulLaws> {
    // 1. int_mul_zero_right : Π(a : Int). Id Int (int_mul a int_zero) int_zero
    let int_mul_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let int_zero_term = builder.c0(core.int_zero);
                let az = builder.app2(core.int_mul, left_term, int_zero_term);
                builder.id(int_type, az, int_zero_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let int_zero_term = builder.c0(core.int_zero);
                builder.refl(int_type, int_zero_term)
            })
        },
    )?;

    // 2. int_mul_succ_right : Π(a y : Int). Id Int (int_mul a (int_succ y)) (int_add (int_mul a y) a)
    let int_mul_succ_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sy = builder.app1(core.int_succ, right_term);
                    let lhs = builder.app2(core.int_mul, left_term, sy);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app2(core.int_add, ay, left_term);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let right_term = builder.var("y");
                    let imotive = builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let third_term = builder.var("z");
                        let succ_third = builder.app1(core.int_succ, third_term);
                        let lhs = builder.app2(core.int_mul, left_term, succ_third);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let rhs = builder.app2(core.int_add, az, left_term);
                        builder.id(int_type, lhs, rhs)
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let mul_term = builder.app2(core.int_mul_nat, left_term, step_nat);
                        let ma = builder.app2(core.int_add, mul_term, left_term);
                        builder.refl(int_type, ma)
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let nmotive = builder.lam("j", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let inner_nat = builder.var("j");
                            let nj = builder.app1(core.int_negsucc, inner_nat);
                            let snj = builder.app1(core.int_succ, nj);
                            let lhs = builder.app2(core.int_mul, left_term, snj);
                            let anj = builder.app2(core.int_mul, left_term, nj);
                            let rhs = builder.app2(core.int_add, anj, left_term);
                            builder.id(int_type, lhs, rhs)
                        });
                        let z_case = {
                            // Need: 0 = (-(0 + a)) + a
                            let left_term = builder.var("a");
                            let int_zero_term = builder.c0(core.int_zero);
                            let za = builder.app2(core.int_add, int_zero_term, left_term);
                            let nza = builder.app1(core.int_neg, za);
                            let na = builder.app1(core.int_neg, left_term);
                            let rhs = builder.app2(core.int_add, nza, left_term);
                            let na_a = builder.app2(core.int_add, na, left_term);
                            let wrap = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let left_term = builder.var("a");
                                let nw = builder.app1(core.int_neg, witness);
                                builder.app2(core.int_add, nw, left_term)
                            });
                            let e1 = builder.cong(int_type, int_type, wrap, za, left_term, builder.app1(order_laws.int_add_zero_left, left_term));
                            let e2 = builder.app1(order_laws.int_add_neg_left, left_term);
                            let fwd = builder.trans(int_type, rhs, na_a, int_zero_term, e1, e2);
                            builder.sym(int_type, rhs, int_zero_term, fwd)
                        };
                        let s_case = builder.lam("m", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let magnitude = builder.var("m");
                            let nm = builder.app1(core.int_negsucc, magnitude);
                            let snm = builder.app1(core.int_succ, nm);
                            let lhs = builder.app2(core.int_mul, left_term, snm);
                            let anm = builder.app2(core.int_mul, left_term, nm);
                            let rhs = builder.app2(core.int_add, anm, left_term);
                            let ih_ty = builder.id(int_type, lhs, rhs);
                            builder.lam("_ih", ih_ty, |builder| {
                                // Need: -(M + a) = (-((M + a) + a)) + a where M = int_mul_nat a m
                                let left_term = builder.var("a");
                                let magnitude = builder.var("m");
                                let prod = builder.app2(core.int_mul_nat, left_term, magnitude);
                                let pa = builder.app2(core.int_add, prod, left_term);
                                let paa = builder.app2(core.int_add, pa, left_term);
                                let npa = builder.app1(core.int_neg, pa);
                                let na = builder.app1(core.int_neg, left_term);
                                let npaa = builder.app1(core.int_neg, paa);
                                let rhs = builder.app2(core.int_add, npaa, left_term);
                                let npa_na = builder.app2(core.int_add, npa, na);
                                let mid = builder.app2(core.int_add, npa_na, left_term);
                                let add_a = builder.lam("_w", int_type, |builder| {
                                    let witness = builder.var("_w");
                                    let left_term = builder.var("a");
                                    builder.app2(core.int_add, witness, left_term)
                                });
                                let e1 =
                                    builder.cong(int_type, int_type, add_a, npaa, npa_na, builder.app2(order_laws.int_neg_add, pa, left_term));
                                let e2 = builder.app2(order_laws.int_add_cancel_sub, npa, left_term);
                                let fwd = builder.trans(int_type, rhs, mid, npa, e1, e2);
                                builder.sym(int_type, rhs, npa, fwd)
                            })
                        });
                        builder.apps(nrec, &[nmotive, z_case, s_case, step_nat])
                    });
                    builder.apps(irec, &[imotive, nonneg, negsucc, right_term])
                })
            })
        },
    )?;

    // 3. int_mul_pred_right : Π(a y : Int). Id Int (int_mul a (int_pred y)) (int_sub (int_mul a y) a)
    let int_mul_pred_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let py = builder.app1(core.int_pred, right_term);
                    let lhs = builder.app2(core.int_mul, left_term, py);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app2(core.int_sub, ay, left_term);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let py = builder.app1(core.int_pred, right_term);
                    let spy = builder.app1(core.int_succ, py);
                    let a_py = builder.app2(core.int_mul, left_term, py);
                    let a_py_a = builder.app2(core.int_add, a_py, left_term);
                    let a_spy = builder.app2(core.int_mul, left_term, spy);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let mul_a = builder.lam("_w", int_type, |builder| {
                        let left_term = builder.var("a");
                        let witness = builder.var("_w");
                        builder.app2(core.int_mul, left_term, witness)
                    });
                    let e1 = builder.sym(int_type, a_spy, a_py_a, builder.app2(int_mul_succ_right, left_term, py));
                    let e2 = builder.cong(int_type, int_type, mul_a, spy, right_term, builder.app1(order_laws.int_succ_pred, right_term));
                    let sum_eq = builder.trans(int_type, a_py_a, a_spy, ay, e1, e2);
                    builder.apps(builder.c0(order_laws.int_add_right_inv), &[a_py, left_term, ay, sum_eq])
                })
            })
        },
    )?;

    // 4. int_mul_zero_left : Π(y : Int). Id Int (int_mul int_zero y) int_zero
    let int_mul_zero_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("y", int_type, |builder| {
                let right_term = builder.var("y");
                let int_zero_term = builder.c0(core.int_zero);
                let zy = builder.app2(core.int_mul, int_zero_term, right_term);
                builder.id(int_type, zy, int_zero_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            let motive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let int_zero_term = builder.c0(core.int_zero);
                let zy = builder.app2(core.int_mul, int_zero_term, right_term);
                builder.id(int_type, zy, int_zero_term)
            });
            let h0 = {
                let int_zero_term = builder.c0(core.int_zero);
                builder.refl(int_type, int_zero_term)
            };
            let hs = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let zx = builder.app2(core.int_mul, int_zero_term, value_term);
                let ih_ty = builder.id(int_type, zx, int_zero_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let int_zero_term = builder.c0(core.int_zero);
                    let sx = builder.app1(core.int_succ, value_term);
                    let lhs = builder.app2(core.int_mul, int_zero_term, sx);
                    let zx = builder.app2(core.int_mul, int_zero_term, value_term);
                    let mid = builder.app2(core.int_add, zx, int_zero_term);
                    let e1 = builder.app2(int_mul_succ_right, int_zero_term, value_term);
                    let e2 = builder.app1(order_laws.int_add_zero_right, zx);
                    builder.trans_chain(int_type, lhs, &[(mid, e1), (zx, e2), (int_zero_term, ih)])
                })
            });
            let hp = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let zx = builder.app2(core.int_mul, int_zero_term, value_term);
                let ih_ty = builder.id(int_type, zx, int_zero_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let int_zero_term = builder.c0(core.int_zero);
                    let px = builder.app1(core.int_pred, value_term);
                    let lhs = builder.app2(core.int_mul, int_zero_term, px);
                    let zx = builder.app2(core.int_mul, int_zero_term, value_term);
                    let mid = builder.app2(core.int_sub, zx, int_zero_term);
                    let e1 = builder.app2(int_mul_pred_right, int_zero_term, value_term);
                    let e2 = builder.app1(order_laws.int_sub_zero, zx);
                    builder.trans_chain(int_type, lhs, &[(mid, e1), (zx, e2), (int_zero_term, ih)])
                })
            });
            builder.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 5. int_mul_one_right : Π(a : Int). Id Int (int_mul a int_one) a
    let int_mul_one_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let one = builder.c0(core.int_one);
                let a1 = builder.app2(core.int_mul, left_term, one);
                builder.id(int_type, a1, left_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.app1(order_laws.int_add_zero_left, left_term)
            })
        },
    )?;

    // 6. int_mul_one_left : Π(y : Int). Id Int (int_mul int_one y) y
    let int_mul_one_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("y", int_type, |builder| {
                let right_term = builder.var("y");
                let one = builder.c0(core.int_one);
                let oy = builder.app2(core.int_mul, one, right_term);
                builder.id(int_type, oy, right_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            let motive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let one = builder.c0(core.int_one);
                let oy = builder.app2(core.int_mul, one, right_term);
                builder.id(int_type, oy, right_term)
            });
            let h0 = {
                let int_zero_term = builder.c0(core.int_zero);
                builder.refl(int_type, int_zero_term)
            };
            let hs = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let one = builder.c0(core.int_one);
                let ox = builder.app2(core.int_mul, one, value_term);
                let ih_ty = builder.id(int_type, ox, value_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let one = builder.c0(core.int_one);
                    let sx = builder.app1(core.int_succ, value_term);
                    let lhs = builder.app2(core.int_mul, one, sx);
                    let ox = builder.app2(core.int_mul, one, value_term);
                    let ox1 = builder.app2(core.int_add, ox, one);
                    let add_1 = builder.lam("_w", int_type, |builder| {
                        let witness = builder.var("_w");
                        let one = builder.c0(core.int_one);
                        builder.app2(core.int_add, witness, one)
                    });
                    let e1 = builder.app2(int_mul_succ_right, one, value_term);
                    let e2 = builder.cong(int_type, int_type, add_1, ox, value_term, ih);
                    // x + 1 reduces definitionally to int_succ x!
                    builder.trans(int_type, lhs, ox1, sx, e1, e2)
                })
            });
            let hp = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let one = builder.c0(core.int_one);
                let ox = builder.app2(core.int_mul, one, value_term);
                let ih_ty = builder.id(int_type, ox, value_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let one = builder.c0(core.int_one);
                    let px = builder.app1(core.int_pred, value_term);
                    let lhs = builder.app2(core.int_mul, one, px);
                    let ox = builder.app2(core.int_mul, one, value_term);
                    let oxm1 = builder.app2(core.int_sub, ox, one);
                    let sub_1 = builder.lam("_w", int_type, |builder| {
                        let witness = builder.var("_w");
                        let one = builder.c0(core.int_one);
                        builder.app2(core.int_sub, witness, one)
                    });
                    let e1 = builder.app2(int_mul_pred_right, one, value_term);
                    let e2 = builder.cong(int_type, int_type, sub_1, ox, value_term, ih);
                    // x - 1 = x + NegSucc 0 reduces definitionally to int_pred x!
                    builder.trans(int_type, lhs, oxm1, px, e1, e2)
                })
            });
            builder.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 7. int_mul_distrib_add : Π(a y z : Int). Id Int (a * (y + z)) ((a * y) + (a * z))
    let int_mul_distrib_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let yz = builder.app2(core.int_add, right_term, third_term);
                        let lhs = builder.app2(core.int_mul, left_term, yz);
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let rhs = builder.app2(core.int_add, ay, az);
                        builder.id(int_type, lhs, rhs)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let motive = builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let yz = builder.app2(core.int_add, right_term, third_term);
                        let lhs = builder.app2(core.int_mul, left_term, yz);
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let rhs = builder.app2(core.int_add, ay, az);
                        builder.id(int_type, lhs, rhs)
                    });
                    let h0 = {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        builder.refl(int_type, ay)
                    };
                    let hs = builder.lam("x", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let value_term = builder.var("x");
                        let yx = builder.app2(core.int_add, right_term, value_term);
                        let lhs = builder.app2(core.int_mul, left_term, yx);
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let rhs = builder.app2(core.int_add, ay, ax);
                        let ih_ty = builder.id(int_type, lhs, rhs);
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let value_term = builder.var("x");
                            let ih = builder.var("ih");
                            let sx = builder.app1(core.int_succ, value_term);
                            let ysx = builder.app2(core.int_add, right_term, sx);
                            let lhs = builder.app2(core.int_mul, left_term, ysx);
                            let yx = builder.app2(core.int_add, right_term, value_term);
                            let syx = builder.app1(core.int_succ, yx);
                            let m1 = builder.app2(core.int_mul, left_term, syx);
                            let a_yx = builder.app2(core.int_mul, left_term, yx);
                            let m2 = builder.app2(core.int_add, a_yx, left_term);
                            let ay = builder.app2(core.int_mul, left_term, right_term);
                            let ax = builder.app2(core.int_mul, left_term, value_term);
                            let ay_ax = builder.app2(core.int_add, ay, ax);
                            let m3 = builder.app2(core.int_add, ay_ax, left_term);
                            let ax_a = builder.app2(core.int_add, ax, left_term);
                            let m4 = builder.app2(core.int_add, ay, ax_a);
                            let asx = builder.app2(core.int_mul, left_term, sx);
                            let rhs = builder.app2(core.int_add, ay, asx);
                            let mul_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_mul, left_term, witness)
                            });
                            let add_a = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let left_term = builder.var("a");
                                builder.app2(core.int_add, witness, left_term)
                            });
                            let add_ay = builder.lam("_w", int_type, |builder| {
                                let ay = builder.app2(core.int_mul, builder.var("a"), builder.var("y"));
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, ay, witness)
                            });
                            let e1 =
                                builder.cong(int_type, int_type, mul_a, ysx, syx, builder.app2(order_laws.int_add_succ_right, right_term, value_term));
                            let e2 = builder.app2(int_mul_succ_right, left_term, yx);
                            let e3 = builder.cong(int_type, int_type, add_a, a_yx, ay_ax, ih);
                            let e4 = builder.apps(builder.c0(order_laws.int_add_assoc), &[ay, ax, left_term]);
                            let e5 = builder.cong(
                                int_type,
                                int_type,
                                add_ay,
                                ax_a,
                                asx,
                                builder.sym(int_type, asx, ax_a, builder.app2(int_mul_succ_right, left_term, value_term)),
                            );
                            builder.trans_chain(
                                int_type,
                                lhs,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)],
                            )
                        })
                    });
                    let hp = builder.lam("x", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let value_term = builder.var("x");
                        let yx = builder.app2(core.int_add, right_term, value_term);
                        let lhs = builder.app2(core.int_mul, left_term, yx);
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let rhs = builder.app2(core.int_add, ay, ax);
                        let ih_ty = builder.id(int_type, lhs, rhs);
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let value_term = builder.var("x");
                            let ih = builder.var("ih");
                            let px = builder.app1(core.int_pred, value_term);
                            let ypx = builder.app2(core.int_add, right_term, px);
                            let lhs = builder.app2(core.int_mul, left_term, ypx);
                            let yx = builder.app2(core.int_add, right_term, value_term);
                            let pyx = builder.app1(core.int_pred, yx);
                            let m1 = builder.app2(core.int_mul, left_term, pyx);
                            let a_yx = builder.app2(core.int_mul, left_term, yx);
                            let na = builder.app1(core.int_neg, left_term);
                            let m2 = builder.app2(core.int_add, a_yx, na);
                            let ay = builder.app2(core.int_mul, left_term, right_term);
                            let ax = builder.app2(core.int_mul, left_term, value_term);
                            let ay_ax = builder.app2(core.int_add, ay, ax);
                            let m3 = builder.app2(core.int_add, ay_ax, na);
                            let ax_na = builder.app2(core.int_add, ax, na);
                            let m4 = builder.app2(core.int_add, ay, ax_na);
                            let apx = builder.app2(core.int_mul, left_term, px);
                            let rhs = builder.app2(core.int_add, ay, apx);
                            let mul_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_mul, left_term, witness)
                            });
                            let add_na = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let na = builder.app1(core.int_neg, builder.var("a"));
                                builder.app2(core.int_add, witness, na)
                            });
                            let add_ay = builder.lam("_w", int_type, |builder| {
                                let ay = builder.app2(core.int_mul, builder.var("a"), builder.var("y"));
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, ay, witness)
                            });
                            let e1 =
                                builder.cong(int_type, int_type, mul_a, ypx, pyx, builder.app2(order_laws.int_add_pred_right, right_term, value_term));
                            let e2 = builder.app2(int_mul_pred_right, left_term, yx);
                            let e3 = builder.cong(int_type, int_type, add_na, a_yx, ay_ax, ih);
                            let e4 = builder.apps(builder.c0(order_laws.int_add_assoc), &[ay, ax, na]);
                            let e5 = builder.cong(
                                int_type,
                                int_type,
                                add_ay,
                                ax_na,
                                apx,
                                builder.sym(int_type, apx, ax_na, builder.app2(int_mul_pred_right, left_term, value_term)),
                            );
                            builder.trans_chain(
                                int_type,
                                lhs,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)],
                            )
                        })
                    });
                    builder.apps(ind, &[motive, h0, hs, hp])
                })
            })
        },
    )?;

    // 8. int_mul_neg_right : Π(a y : Int). Id Int (int_mul a (int_neg y)) (int_neg (int_mul a y))
    let int_mul_neg_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ny = builder.app1(core.int_neg, right_term);
                    let lhs = builder.app2(core.int_mul, left_term, ny);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app1(core.int_neg, ay);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    // a * (-y) + a * y = a * ((-y) + y) = a * 0 = 0 => a * (-y) = 0 - a*y = -(a*y)
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ny = builder.app1(core.int_neg, right_term);
                    let any = builder.app2(core.int_mul, left_term, ny);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let sum = builder.app2(core.int_add, any, ay);
                    let nyy = builder.app2(core.int_add, ny, right_term);
                    let a_nyy = builder.app2(core.int_mul, left_term, nyy);
                    let int_zero_term = builder.c0(core.int_zero);
                    let az = builder.app2(core.int_mul, left_term, int_zero_term);
                    let z_sub_ay = builder.app2(core.int_sub, int_zero_term, ay);
                    let nay = builder.app1(core.int_neg, ay);
                    let mul_a = builder.lam("_w", int_type, |builder| {
                        let left_term = builder.var("a");
                        let witness = builder.var("_w");
                        builder.app2(core.int_mul, left_term, witness)
                    });
                    let e1 = builder.sym(
                        int_type,
                        a_nyy,
                        sum,
                        builder.apps(builder.c0(int_mul_distrib_add), &[left_term, ny, right_term]),
                    );
                    let e2 = builder.cong(int_type, int_type, mul_a, nyy, int_zero_term, builder.app1(order_laws.int_add_neg_left, right_term));
                    let e3 = builder.app1(int_mul_zero_right, left_term);
                    let sum_z = builder.trans_chain(int_type, sum, &[(a_nyy, e1), (az, e2), (int_zero_term, e3)]);
                    let inv = builder.apps(builder.c0(order_laws.int_add_right_inv), &[any, ay, int_zero_term, sum_z]);
                    let e4 = builder.app1(order_laws.int_add_zero_left, nay);
                    builder.trans(int_type, any, z_sub_ay, nay, inv, e4)
                })
            })
        },
    )?;

    // 9. int_mul_succ_left : Π(a y : Int). Id Int (int_mul (int_succ a) y) (int_add (int_mul a y) y)
    let int_mul_succ_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sa = builder.app1(core.int_succ, left_term);
                    let lhs = builder.app2(core.int_mul, sa, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app2(core.int_add, ay, right_term);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            builder.lam("a", int_type, |builder| {
                let motive = builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sa = builder.app1(core.int_succ, left_term);
                    let lhs = builder.app2(core.int_mul, sa, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app2(core.int_add, ay, right_term);
                    builder.id(int_type, lhs, rhs)
                });
                let h0 = {
                    let int_zero_term = builder.c0(core.int_zero);
                    builder.refl(int_type, int_zero_term)
                };
                let hs = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let sa = builder.app1(core.int_succ, left_term);
                    let sax = builder.app2(core.int_mul, sa, value_term);
                    let ax = builder.app2(core.int_mul, left_term, value_term);
                    let ax_x = builder.app2(core.int_add, ax, value_term);
                    let ih_ty = builder.id(int_type, sax, ax_x);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sa = builder.app1(core.int_succ, left_term);
                        let sx = builder.app1(core.int_succ, value_term);
                        let lhs = builder.app2(core.int_mul, sa, sx);
                        let sax = builder.app2(core.int_mul, sa, value_term);
                        let m1 = builder.app2(core.int_add, sax, sa);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let ax_x = builder.app2(core.int_add, ax, value_term);
                        let m2 = builder.app2(core.int_add, ax_x, sa);
                        let ax_x_a = builder.app2(core.int_add, ax_x, left_term);
                        let m3 = builder.app1(core.int_succ, ax_x_a);
                        let x_a = builder.app2(core.int_add, value_term, left_term);
                        let ax_xa = builder.app2(core.int_add, ax, x_a);
                        let a_x = builder.app2(core.int_add, left_term, value_term);
                        let ax_ax = builder.app2(core.int_add, ax, a_x);
                        let ax_a = builder.app2(core.int_add, ax, left_term);
                        let axa_x = builder.app2(core.int_add, ax_a, value_term);
                        let m4 = builder.app1(core.int_succ, axa_x);
                        let m5 = builder.app2(core.int_add, ax_a, sx);
                        let asx = builder.app2(core.int_mul, left_term, sx);
                        let rhs = builder.app2(core.int_add, asx, sx);
                        let add_sa = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let sa = builder.app1(core.int_succ, builder.var("a"));
                            builder.app2(core.int_add, witness, sa)
                        });
                        let add_ax = builder.lam("_w", int_type, |builder| {
                            let ax = builder.app2(core.int_mul, builder.var("a"), builder.var("x"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, ax, witness)
                        });
                        let add_sx = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let sx = builder.app1(core.int_succ, builder.var("x"));
                            builder.app2(core.int_add, witness, sx)
                        });
                        let succ_fn = builder.c0(core.int_succ);
                        let e1 = builder.app2(int_mul_succ_right, sa, value_term);
                        let e2 = builder.cong(int_type, int_type, add_sa, sax, ax_x, ih);
                        let e3 = builder.app2(order_laws.int_add_succ_right, ax_x, left_term);
                        let inner_swap = builder.trans_chain(
                            int_type,
                            ax_x_a,
                            &[
                                (ax_xa, builder.apps(builder.c0(order_laws.int_add_assoc), &[ax, value_term, left_term])),
                                (
                                    ax_ax,
                                    builder.cong(int_type, int_type, add_ax, x_a, a_x, builder.app2(order_laws.int_add_comm, value_term, left_term)),
                                ),
                                (
                                    axa_x,
                                    builder.sym(
                                        int_type,
                                        axa_x,
                                        ax_ax,
                                        builder.apps(builder.c0(order_laws.int_add_assoc), &[ax, left_term, value_term]),
                                    ),
                                ),
                            ],
                        );
                        let e4 = builder.cong(int_type, int_type, succ_fn, ax_x_a, axa_x, inner_swap);
                        let e5 = builder.sym(int_type, m5, m4, builder.app2(order_laws.int_add_succ_right, ax_a, value_term));
                        let e6 = builder.cong(
                            int_type,
                            int_type,
                            add_sx,
                            ax_a,
                            asx,
                            builder.sym(int_type, asx, ax_a, builder.app2(int_mul_succ_right, left_term, value_term)),
                        );
                        builder.trans_chain(
                            int_type,
                            lhs,
                            &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (m5, e5), (rhs, e6)],
                        )
                    })
                });
                let hp = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let sa = builder.app1(core.int_succ, left_term);
                    let sax = builder.app2(core.int_mul, sa, value_term);
                    let ax = builder.app2(core.int_mul, left_term, value_term);
                    let ax_x = builder.app2(core.int_add, ax, value_term);
                    let ih_ty = builder.id(int_type, sax, ax_x);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sa = builder.app1(core.int_succ, left_term);
                        let px = builder.app1(core.int_pred, value_term);
                        let nsa = builder.app1(core.int_neg, sa);
                        let na = builder.app1(core.int_neg, left_term);
                        let pna = builder.app1(core.int_pred, na);
                        let lhs = builder.app2(core.int_mul, sa, px);
                        let sax = builder.app2(core.int_mul, sa, value_term);
                        let m1 = builder.app2(core.int_add, sax, nsa);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let ax_x = builder.app2(core.int_add, ax, value_term);
                        let m2 = builder.app2(core.int_add, ax_x, nsa);
                        let m3 = builder.app2(core.int_add, ax_x, pna);
                        let ax_x_na = builder.app2(core.int_add, ax_x, na);
                        let m4 = builder.app1(core.int_pred, ax_x_na);
                        let x_na = builder.app2(core.int_add, value_term, na);
                        let ax_xna = builder.app2(core.int_add, ax, x_na);
                        let na_x = builder.app2(core.int_add, na, value_term);
                        let ax_nax = builder.app2(core.int_add, ax, na_x);
                        let ax_na = builder.app2(core.int_add, ax, na);
                        let axna_x = builder.app2(core.int_add, ax_na, value_term);
                        let m5 = builder.app1(core.int_pred, axna_x);
                        let m6 = builder.app2(core.int_add, ax_na, px);
                        let apx = builder.app2(core.int_mul, left_term, px);
                        let rhs = builder.app2(core.int_add, apx, px);
                        let add_nsa = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let nsa = builder.app1(core.int_neg, builder.app1(core.int_succ, builder.var("a")));
                            builder.app2(core.int_add, witness, nsa)
                        });
                        let add_axx = builder.lam("_w", int_type, |builder| {
                            let ax = builder.app2(core.int_mul, builder.var("a"), builder.var("x"));
                            let ax_x = builder.app2(core.int_add, ax, builder.var("x"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, ax_x, witness)
                        });
                        let add_ax = builder.lam("_w", int_type, |builder| {
                            let ax = builder.app2(core.int_mul, builder.var("a"), builder.var("x"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, ax, witness)
                        });
                        let add_px = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let px = builder.app1(core.int_pred, builder.var("x"));
                            builder.app2(core.int_add, witness, px)
                        });
                        let pred_fn = builder.c0(core.int_pred);
                        let e1 = builder.app2(int_mul_pred_right, sa, value_term);
                        let e2 = builder.cong(int_type, int_type, add_nsa, sax, ax_x, ih);
                        let e3 = builder.cong(int_type, int_type, add_axx, nsa, pna, builder.app1(order_laws.int_neg_succ, left_term));
                        let e4 = builder.app2(order_laws.int_add_pred_right, ax_x, na);
                        let inner_swap = builder.trans_chain(
                            int_type,
                            ax_x_na,
                            &[
                                (ax_xna, builder.apps(builder.c0(order_laws.int_add_assoc), &[ax, value_term, na])),
                                (
                                    ax_nax,
                                    builder.cong(int_type, int_type, add_ax, x_na, na_x, builder.app2(order_laws.int_add_comm, value_term, na)),
                                ),
                                (
                                    axna_x,
                                    builder.sym(
                                        int_type,
                                        axna_x,
                                        ax_nax,
                                        builder.apps(builder.c0(order_laws.int_add_assoc), &[ax, na, value_term]),
                                    ),
                                ),
                            ],
                        );
                        let e5 = builder.cong(int_type, int_type, pred_fn, ax_x_na, axna_x, inner_swap);
                        let e6 = builder.sym(int_type, m6, m5, builder.app2(order_laws.int_add_pred_right, ax_na, value_term));
                        let e7 = builder.cong(
                            int_type,
                            int_type,
                            add_px,
                            ax_na,
                            apx,
                            builder.sym(int_type, apx, ax_na, builder.app2(int_mul_pred_right, left_term, value_term)),
                        );
                        builder.trans_chain(
                            int_type,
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
                builder.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 10. int_mul_pred_left : Π(a y : Int). Id Int (int_mul (int_pred a) y) (int_sub (int_mul a y) y)
    let int_mul_pred_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let pa = builder.app1(core.int_pred, left_term);
                    let lhs = builder.app2(core.int_mul, pa, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app2(core.int_sub, ay, right_term);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let pa = builder.app1(core.int_pred, left_term);
                    let spa = builder.app1(core.int_succ, pa);
                    let pay = builder.app2(core.int_mul, pa, right_term);
                    let pay_y = builder.app2(core.int_add, pay, right_term);
                    let spay = builder.app2(core.int_mul, spa, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let mul_y = builder.lam("_w", int_type, |builder| {
                        let witness = builder.var("_w");
                        let right_term = builder.var("y");
                        builder.app2(core.int_mul, witness, right_term)
                    });
                    let e1 = builder.sym(int_type, spay, pay_y, builder.app2(int_mul_succ_left, pa, right_term));
                    let e2 = builder.cong(int_type, int_type, mul_y, spa, left_term, builder.app1(order_laws.int_succ_pred, left_term));
                    let sum_eq = builder.trans(int_type, pay_y, spay, ay, e1, e2);
                    builder.apps(builder.c0(order_laws.int_add_right_inv), &[pay, right_term, ay, sum_eq])
                })
            })
        },
    )?;

    // 11. int_mul_comm : Π(a y : Int). Id Int (int_mul a y) (int_mul y a)
    let int_mul_comm = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let ya = builder.app2(core.int_mul, right_term, left_term);
                    builder.id(int_type, ay, ya)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            builder.lam("a", int_type, |builder| {
                let motive = builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let ya = builder.app2(core.int_mul, right_term, left_term);
                    builder.id(int_type, ay, ya)
                });
                let h0 = {
                    let left_term = builder.var("a");
                    let int_zero_term = builder.c0(core.int_zero);
                    let za = builder.app2(core.int_mul, int_zero_term, left_term);
                    builder.sym(int_type, za, int_zero_term, builder.app1(int_mul_zero_left, left_term))
                };
                let hs = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_mul, left_term, value_term);
                    let xa = builder.app2(core.int_mul, value_term, left_term);
                    let ih_ty = builder.id(int_type, ax, xa);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sx = builder.app1(core.int_succ, value_term);
                        let lhs = builder.app2(core.int_mul, left_term, sx);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let ax_a = builder.app2(core.int_add, ax, left_term);
                        let xa = builder.app2(core.int_mul, value_term, left_term);
                        let xa_a = builder.app2(core.int_add, xa, left_term);
                        let rhs = builder.app2(core.int_mul, sx, left_term);
                        let add_a = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let left_term = builder.var("a");
                            builder.app2(core.int_add, witness, left_term)
                        });
                        let e1 = builder.app2(int_mul_succ_right, left_term, value_term);
                        let e2 = builder.cong(int_type, int_type, add_a, ax, xa, ih);
                        let e3 = builder.sym(int_type, rhs, xa_a, builder.app2(int_mul_succ_left, value_term, left_term));
                        builder.trans_chain(int_type, lhs, &[(ax_a, e1), (xa_a, e2), (rhs, e3)])
                    })
                });
                let hp = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_mul, left_term, value_term);
                    let xa = builder.app2(core.int_mul, value_term, left_term);
                    let ih_ty = builder.id(int_type, ax, xa);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let px = builder.app1(core.int_pred, value_term);
                        let lhs = builder.app2(core.int_mul, left_term, px);
                        let ax = builder.app2(core.int_mul, left_term, value_term);
                        let ax_a = builder.app2(core.int_sub, ax, left_term);
                        let xa = builder.app2(core.int_mul, value_term, left_term);
                        let xa_a = builder.app2(core.int_sub, xa, left_term);
                        let rhs = builder.app2(core.int_mul, px, left_term);
                        let sub_a = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let left_term = builder.var("a");
                            builder.app2(core.int_sub, witness, left_term)
                        });
                        let e1 = builder.app2(int_mul_pred_right, left_term, value_term);
                        let e2 = builder.cong(int_type, int_type, sub_a, ax, xa, ih);
                        let e3 = builder.sym(int_type, rhs, xa_a, builder.app2(int_mul_pred_left, value_term, left_term));
                        builder.trans_chain(int_type, lhs, &[(ax_a, e1), (xa_a, e2), (rhs, e3)])
                    })
                });
                builder.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 12. int_mul_distrib_add_right : Π(a y z : Int). Id Int ((a + y) * z) ((a * z) + (y * z))
    let int_mul_distrib_add_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        let lhs = builder.app2(core.int_mul, ay, third_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let yz = builder.app2(core.int_mul, right_term, third_term);
                        let rhs = builder.app2(core.int_add, az, yz);
                        builder.id(int_type, lhs, rhs)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        let lhs = builder.app2(core.int_mul, ay, third_term);
                        let m1 = builder.app2(core.int_mul, third_term, ay);
                        let za = builder.app2(core.int_mul, third_term, left_term);
                        let zy = builder.app2(core.int_mul, third_term, right_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let yz = builder.app2(core.int_mul, right_term, third_term);
                        let m2 = builder.app2(core.int_add, za, zy);
                        let m3 = builder.app2(core.int_add, az, zy);
                        let rhs = builder.app2(core.int_add, az, yz);
                        let add_zy = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let zy = builder.app2(core.int_mul, builder.var("z"), builder.var("y"));
                            builder.app2(core.int_add, witness, zy)
                        });
                        let add_az = builder.lam("_w", int_type, |builder| {
                            let az = builder.app2(core.int_mul, builder.var("a"), builder.var("z"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, az, witness)
                        });
                        let e1 = builder.app2(int_mul_comm, ay, third_term);
                        let e2 = builder.apps(builder.c0(int_mul_distrib_add), &[third_term, left_term, right_term]);
                        let e3 = builder.cong(int_type, int_type, add_zy, za, az, builder.app2(int_mul_comm, third_term, left_term));
                        let e4 = builder.cong(int_type, int_type, add_az, zy, yz, builder.app2(int_mul_comm, third_term, right_term));
                        builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                    })
                })
            })
        },
    )?;

    // 13. int_double_mul : Π(a y : Int). Id Int (int_mul (int_double a) y) (int_double (int_mul a y))
    let int_double_mul = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let da = builder.app1(core.int_double, left_term);
                    let lhs = builder.app2(core.int_mul, da, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let rhs = builder.app1(core.int_double, ay);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let da = builder.app1(core.int_double, left_term);
                    let aa = builder.app2(core.int_add, left_term, left_term);
                    let lhs = builder.app2(core.int_mul, da, right_term);
                    let m1 = builder.app2(core.int_mul, aa, right_term);
                    let ay = builder.app2(core.int_mul, left_term, right_term);
                    let m2 = builder.app2(core.int_add, ay, ay);
                    let rhs = builder.app1(core.int_double, ay);
                    let mul_y = builder.lam("_w", int_type, |builder| {
                        let witness = builder.var("_w");
                        let right_term = builder.var("y");
                        builder.app2(core.int_mul, witness, right_term)
                    });
                    let e1 = builder.cong(int_type, int_type, mul_y, da, aa, builder.app1(order_laws.int_double_eq_add, left_term));
                    let e2 = builder.apps(builder.c0(int_mul_distrib_add_right), &[left_term, left_term, right_term]);
                    let e3 = builder.sym(int_type, rhs, m2, builder.app1(order_laws.int_double_eq_add, ay));
                    builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (rhs, e3)])
                })
            })
        },
    )?;

    // 14. int_mul_nonneg_nat : Π(k m : Nat). Id Int (int_mul (NonNeg k) (NonNeg m)) (NonNeg (nat_mul k m))
    let int_mul_nonneg_nat = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                builder.pi("m", nat_type, |builder| {
                    let step_nat = builder.var("k");
                    let magnitude = builder.var("m");
                    let nk = builder.app1(core.int_nonneg, step_nat);
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let lhs = builder.app2(core.int_mul, nk, nm);
                    let km = builder.app2(core.nat_mul, step_nat, magnitude);
                    let rhs = builder.app1(core.int_nonneg, km);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let motive = builder.lam("j", nat_type, |builder| {
                    builder.pi("m", nat_type, |builder| {
                        let inner_nat = builder.var("j");
                        let magnitude = builder.var("m");
                        let nj = builder.app1(core.int_nonneg, inner_nat);
                        let nm = builder.app1(core.int_nonneg, magnitude);
                        let lhs = builder.app2(core.int_mul, nj, nm);
                        let jm = builder.app2(core.nat_mul, inner_nat, magnitude);
                        let rhs = builder.app1(core.int_nonneg, jm);
                        builder.id(int_type, lhs, rhs)
                    })
                });
                let z_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    builder.app1(int_mul_zero_left, nm)
                });
                let s_case = builder.lam("j", nat_type, |builder| {
                    let ih_ty = builder.pi("m", nat_type, |builder| {
                        let inner_nat = builder.var("j");
                        let magnitude = builder.var("m");
                        let nj = builder.app1(core.int_nonneg, inner_nat);
                        let nm = builder.app1(core.int_nonneg, magnitude);
                        let lhs = builder.app2(core.int_mul, nj, nm);
                        let jm = builder.app2(core.nat_mul, inner_nat, magnitude);
                        let rhs = builder.app1(core.int_nonneg, jm);
                        builder.id(int_type, lhs, rhs)
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("m", nat_type, |builder| {
                            let inner_nat = builder.var("j");
                            let ih = builder.var("ih");
                            let magnitude = builder.var("m");
                            let sj = builder.app1(core.nat_succ, inner_nat);
                            let nj = builder.app1(core.int_nonneg, inner_nat);
                            let nsj = builder.app1(core.int_nonneg, sj);
                            let nm = builder.app1(core.int_nonneg, magnitude);
                            let lhs = builder.app2(core.int_mul, nsj, nm);
                            let nj_nm = builder.app2(core.int_mul, nj, nm);
                            let m1 = builder.app2(core.int_add, nj_nm, nm);
                            let jm = builder.app2(core.nat_mul, inner_nat, magnitude);
                            let njm = builder.app1(core.int_nonneg, jm);
                            let m2 = builder.app2(core.int_add, njm, nm);
                            let m3 = builder.app2(core.int_add, nm, njm);
                            let m_jm = builder.app2(core.nat_add, magnitude, jm);
                            let rhs = builder.app1(core.int_nonneg, m_jm);
                            let add_nm = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let nm = builder.app1(core.int_nonneg, builder.var("m"));
                                builder.app2(core.int_add, witness, nm)
                            });
                            let e1 = builder.app2(int_mul_succ_left, nj, nm);
                            let e2 = builder.cong(int_type, int_type, add_nm, nj_nm, njm, builder.apps(ih, &[magnitude]));
                            let e3 = builder.app2(order_laws.int_add_comm, njm, nm);
                            let e4 = builder.app2(order_laws.int_add_nonneg_add, magnitude, jm);
                            builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                        })
                    })
                });
                builder.apps(nrec, &[motive, z_case, s_case, step_nat])
            })
        },
    )?;

    // 15. int_mul_le_mono_right : Π(a y z : Int). int_le int_zero z -> int_le a y -> int_le (a * z) (y * z)
    let int_mul_le_mono_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let zero = builder.c0(core.int_zero);
                        let hz = builder.app2(core.int_le, zero, third_term);
                        let hay = builder.app2(core.int_le, left_term, right_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let yz = builder.app2(core.int_mul, right_term, third_term);
                        let concl = builder.app2(core.int_le, az, yz);
                        let result_type = builder.arrow(hay, concl);
                        builder.arrow(hz, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let third_term = builder.var("z");
                        let zero = builder.c0(core.int_zero);
                        let hz_ty = builder.app2(core.int_le, zero, third_term);
                        builder.lam("hz", hz_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hay_ty = builder.app2(core.int_le, left_term, right_term);
                            builder.lam("hay", hay_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let hz = builder.var("hz");
                                let hay = builder.var("hay");
                                let witness_magnitude = builder.fst(hz);
                                let em = builder.snd(hz); // 0 + NonNeg m = z
                                let witness_nat = builder.fst(hay);
                                let ek = builder.snd(hay); // a + NonNeg k = y
                                let nm = builder.app1(core.int_nonneg, witness_magnitude);
                                let nk = builder.app1(core.int_nonneg, witness_nat);
                                let zero = builder.c0(core.int_zero);
                                let z_nm = builder.app2(core.int_add, zero, nm);
                                let nm_eq_z = builder.trans(
                                    int_type,
                                    nm,
                                    z_nm,
                                    third_term,
                                    builder.sym(int_type, z_nm, nm, builder.app1(order_laws.int_add_zero_left, nm)),
                                    em,
                                );
                                let km = builder.app2(core.nat_mul, witness_nat, witness_magnitude);
                                let nkm = builder.app1(core.int_nonneg, km);
                                let az = builder.app2(core.int_mul, left_term, third_term);
                                let yz = builder.app2(core.int_mul, right_term, third_term);
                                let lhs = builder.app2(core.int_add, az, nkm);
                                let nk_nm = builder.app2(core.int_mul, nk, nm);
                                let m1 = builder.app2(core.int_add, az, nk_nm);
                                let nk_z = builder.app2(core.int_mul, nk, third_term);
                                let m2 = builder.app2(core.int_add, az, nk_z);
                                let a_nk = builder.app2(core.int_add, left_term, nk);
                                let m3 = builder.app2(core.int_mul, a_nk, third_term);
                                let add_az = builder.lam("_w", int_type, |builder| {
                                    let az = builder.app2(core.int_mul, builder.var("a"), builder.var("z"));
                                    let witness = builder.var("_w");
                                    builder.app2(core.int_add, az, witness)
                                });
                                let mul_nk = builder.lam("_w", int_type, |builder| {
                                    let nk = builder.app1(core.int_nonneg, builder.fst(builder.var("hay")));
                                    let witness = builder.var("_w");
                                    builder.app2(core.int_mul, nk, witness)
                                });
                                let mul_z = builder.lam("_w", int_type, |builder| {
                                    let witness = builder.var("_w");
                                    let third_term = builder.var("z");
                                    builder.app2(core.int_mul, witness, third_term)
                                });
                                let e1 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_az,
                                    nkm,
                                    nk_nm,
                                    builder.sym(int_type, nk_nm, nkm, builder.app2(int_mul_nonneg_nat, witness_nat, witness_magnitude)),
                                );
                                let e2 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_az,
                                    nk_nm,
                                    nk_z,
                                    builder.cong(int_type, int_type, mul_nk, nm, third_term, nm_eq_z),
                                );
                                let e3 = builder.sym(
                                    int_type,
                                    m3,
                                    m2,
                                    builder.apps(builder.c0(int_mul_distrib_add_right), &[left_term, nk, third_term]),
                                );
                                let e4 = builder.cong(int_type, int_type, mul_z, a_nk, right_term, ek);
                                let eq = builder.trans_chain(
                                    int_type,
                                    lhs,
                                    &[(m1, e1), (m2, e2), (m3, e3), (yz, e4)],
                                );
                                builder.pair(km, eq)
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("z", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("y", int_type, |builder| {
                        let third_term = builder.var("z");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let zero = builder.c0(core.int_zero);
                        let hz = builder.app2(core.int_le, zero, third_term);
                        let hay = builder.app2(core.int_le, left_term, right_term);
                        let za = builder.app2(core.int_mul, third_term, left_term);
                        let zy = builder.app2(core.int_mul, third_term, right_term);
                        let concl = builder.app2(core.int_le, za, zy);
                        let result_type = builder.arrow(hay, concl);
                        builder.arrow(hz, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("z", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let third_term = builder.var("z");
                        let zero = builder.c0(core.int_zero);
                        let hz_ty = builder.app2(core.int_le, zero, third_term);
                        builder.lam("hz", hz_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hay_ty = builder.app2(core.int_le, left_term, right_term);
                            builder.lam("hay", hay_ty, |builder| {
                                let third_term = builder.var("z");
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let hz = builder.var("hz");
                                let hay = builder.var("hay");
                                let az = builder.app2(core.int_mul, left_term, third_term);
                                let yz = builder.app2(core.int_mul, right_term, third_term);
                                let za = builder.app2(core.int_mul, third_term, left_term);
                                let zy = builder.app2(core.int_mul, third_term, right_term);
                                let raw = builder.apps(builder.c0(int_mul_le_mono_right), &[left_term, right_term, third_term, hz, hay]);
                                let s1 = builder.apps(
                                    builder.c0(order_laws.int_le_subst_left),
                                    &[az, za, yz, builder.app2(int_mul_comm, left_term, third_term), raw],
                                );
                                builder.apps(
                                    builder.c0(order_laws.int_le_subst_right),
                                    &[za, yz, zy, builder.app2(int_mul_comm, right_term, third_term), s1],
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let one = builder.c0(core.int_one);
                        let h1 = builder.app2(core.int_le, left_term, right_term);
                        let h2 = builder.app2(core.int_le, one, third_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let yz = builder.app2(core.int_mul, right_term, third_term);
                        let concl = builder.app2(core.int_le, az, yz);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let third_term = builder.var("z");
                            let one = builder.c0(core.int_one);
                            let h2_ty = builder.app2(core.int_le, one, third_term);
                            builder.lam("h2", h2_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let zero = builder.c0(core.int_zero);
                                let one = builder.c0(core.int_one);
                                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                                let z_le_one = builder.ascribe(
                                    builder.app2(core.int_le, zero, one),
                                    builder.pair(one_n, builder.refl(int_type, one)),
                                );
                                let z_le_z =
                                    builder.apps(builder.c0(order_laws.int_le_trans), &[zero, one, third_term, z_le_one, h2]);
                                builder.apps(builder.c0(int_mul_le_mono_right), &[left_term, right_term, third_term, z_le_z, h1])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let m1 = builder.c0(core.int_neg_one);
                        let h1 = builder.app2(core.int_le, left_term, right_term);
                        let h2 = builder.app2(core.int_le, third_term, m1);
                        let yz = builder.app2(core.int_mul, right_term, third_term);
                        let az = builder.app2(core.int_mul, left_term, third_term);
                        let concl = builder.app2(core.int_le, yz, az);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let third_term = builder.var("z");
                            let m1 = builder.c0(core.int_neg_one);
                            let h2_ty = builder.app2(core.int_le, third_term, m1);
                            builder.lam("h2", h2_ty, |builder| {
                                // z <= -1 <= 0 => 0 <= -z => a*(-z) <= y*(-z) => -(a*z) <= -(y*z) => y*z <= a*z
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let zero = builder.c0(core.int_zero);
                                let m1 = builder.c0(core.int_neg_one);
                                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                                let m1_le_0 = builder.ascribe(
                                    builder.app2(core.int_le, m1, zero),
                                    builder.pair(one_n, builder.refl(int_type, zero)),
                                );
                                let z_le_0 =
                                    builder.apps(builder.c0(order_laws.int_le_trans), &[third_term, m1, zero, h2, m1_le_0]);
                                let nz = builder.app1(core.int_neg, third_term);
                                let sub00 = builder.app2(core.int_sub, zero, zero);
                                let sub0z = builder.app2(core.int_sub, zero, third_term);
                                let sub_step =
                                    builder.apps(builder.c0(order_laws.int_sub_le_antitone), &[zero, third_term, zero, z_le_0]);
                                let zero_le_nz = builder.apps(
                                    builder.c0(order_laws.int_le_subst_right),
                                    &[zero, sub0z, nz, builder.app1(order_laws.int_add_zero_left, nz), sub_step],
                                );
                                // Note: sub00 reduces definitionally to zero!
                                let _ = sub00;
                                let mul_nz = builder
                                    .apps(builder.c0(int_mul_le_mono_right), &[left_term, right_term, nz, zero_le_nz, h1]);
                                let az = builder.app2(core.int_mul, left_term, third_term);
                                let yz = builder.app2(core.int_mul, right_term, third_term);
                                let a_nz = builder.app2(core.int_mul, left_term, nz);
                                let y_nz = builder.app2(core.int_mul, right_term, nz);
                                let naz = builder.app1(core.int_neg, az);
                                let nyz = builder.app1(core.int_neg, yz);
                                let s1 = builder.apps(
                                    builder.c0(order_laws.int_le_subst_left),
                                    &[a_nz, naz, y_nz, builder.app2(int_mul_neg_right, left_term, third_term), mul_nz],
                                );
                                let s2 = builder.apps(
                                    builder.c0(order_laws.int_le_subst_right),
                                    &[naz, y_nz, nyz, builder.app2(int_mul_neg_right, right_term, third_term), s1],
                                );
                                // 0 - (-yz) <= 0 - (-az)
                                let flip =
                                    builder.apps(builder.c0(order_laws.int_sub_le_antitone), &[zero, naz, nyz, s2]);
                                let sub_nyz = builder.app2(core.int_sub, zero, nyz);
                                let sub_naz = builder.app2(core.int_sub, zero, naz);
                                let nnyz = builder.app1(core.int_neg, nyz);
                                let nnaz = builder.app1(core.int_neg, naz);
                                let eq_l = builder.trans(
                                    int_type,
                                    sub_nyz,
                                    nnyz,
                                    yz,
                                    builder.app1(order_laws.int_add_zero_left, nnyz),
                                    builder.app1(order_laws.int_neg_neg, yz),
                                );
                                let eq_r = builder.trans(
                                    int_type,
                                    sub_naz,
                                    nnaz,
                                    az,
                                    builder.app1(order_laws.int_add_zero_left, nnaz),
                                    builder.app1(order_laws.int_neg_neg, az),
                                );
                                let s3 = builder.apps(
                                    builder.c0(order_laws.int_le_subst_left),
                                    &[sub_nyz, yz, sub_naz, eq_l, flip],
                                );
                                builder.apps(builder.c0(order_laws.int_le_subst_right), &[yz, sub_naz, az, eq_r, s3])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.id(
                        int_type,
                        builder.app2(core.int_mul, builder.app1(core.int_neg, left_term), right_term),
                        builder.app1(core.int_neg, builder.app2(core.int_mul, left_term, right_term)),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let na = builder.app1(core.int_neg, left_term);
                    let lhs = builder.app2(core.int_mul, na, right_term);
                    let s1 = builder.app2(core.int_mul, right_term, na);
                    let s2 = builder.app1(core.int_neg, builder.app2(core.int_mul, right_term, left_term));
                    let rhs = builder.app1(core.int_neg, builder.app2(core.int_mul, left_term, right_term));
                    let e1 = builder.app2(int_mul_comm, na, right_term);
                    let e2 = builder.app2(int_mul_neg_right, right_term, left_term);
                    let e3 = builder.cong(
                        int_type,
                        int_type,
                        builder.c0(core.int_neg),
                        builder.app2(core.int_mul, right_term, left_term),
                        builder.app2(core.int_mul, left_term, right_term),
                        builder.app2(int_mul_comm, right_term, left_term),
                    );
                    builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                })
            })
        },
    )?;

    // 20. int_mul_assoc : Π(a y z : Int). Id Int (int_mul (int_mul a y) z) (int_mul a (int_mul y z))
    let int_mul_assoc = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        builder.id(
                            int_type,
                            builder.app2(core.int_mul, builder.app2(core.int_mul, left_term, right_term), third_term),
                            builder.app2(core.int_mul, left_term, builder.app2(core.int_mul, right_term, third_term)),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(order_laws.int_step_ind);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let motive = builder.lam("w", int_type, |builder| {
                            let witness = builder.var("w");
                            let a1 = builder.shift(left_term, 0, 1);
                            let y1 = builder.shift(right_term, 0, 1);
                            builder.id(
                                int_type,
                                builder.app2(core.int_mul, builder.app2(core.int_mul, a1, y1), witness),
                                builder.app2(core.int_mul, a1, builder.app2(core.int_mul, y1, witness)),
                            )
                        });
                        let zero = builder.c0(core.int_zero);
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let h0 = {
                            let lhs = builder.app2(core.int_mul, ay, zero);
                            let s1 = zero;
                            let s2 = builder.app2(core.int_mul, left_term, zero);
                            let rhs = builder.app2(core.int_mul, left_term, builder.app2(core.int_mul, right_term, zero));
                            let e1 = builder.app1(int_mul_zero_right, ay);
                            let e2 = builder.sym(int_type, s2, s1, builder.app1(int_mul_zero_right, left_term));
                            let mul_a = builder.lam("_v", int_type, |builder| {
                                builder.app2(core.int_mul, builder.shift(left_term, 0, 1), builder.var("_v"))
                            });
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                mul_a,
                                zero,
                                builder.app2(core.int_mul, right_term, zero),
                                builder.sym(
                                    int_type,
                                    builder.app2(core.int_mul, right_term, zero),
                                    zero,
                                    builder.app1(int_mul_zero_right, right_term),
                                ),
                            );
                            builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        };
                        let hs = builder.lam("w", int_type, |builder| {
                            let witness = builder.var("w");
                            let a1 = builder.shift(left_term, 0, 1);
                            let y1 = builder.shift(right_term, 0, 1);
                            let ih_ty = builder.id(
                                int_type,
                                builder.app2(core.int_mul, builder.app2(core.int_mul, a1, y1), witness),
                                builder.app2(core.int_mul, a1, builder.app2(core.int_mul, y1, witness)),
                            );
                            builder.lam("ih", ih_ty, |builder| {
                                let witness = builder.var("w");
                                let ih = builder.var("ih");
                                let a2 = builder.shift(left_term, 0, 2);
                                let y2 = builder.shift(right_term, 0, 2);
                                let ay2 = builder.app2(core.int_mul, a2, y2);
                                let yw = builder.app2(core.int_mul, y2, witness);
                                let sw = builder.app1(core.int_succ, witness);
                                let lhs = builder.app2(core.int_mul, ay2, sw);
                                let s1 = builder.app2(core.int_add, builder.app2(core.int_mul, ay2, witness), ay2);
                                let s2 = builder.app2(core.int_add, builder.app2(core.int_mul, a2, yw), ay2);
                                let s3 = builder.app2(core.int_mul, a2, builder.app2(core.int_add, yw, y2));
                                let rhs = builder.app2(core.int_mul, a2, builder.app2(core.int_mul, y2, sw));
                                let add_ay = builder.lam("_v", int_type, |builder| {
                                    builder.app2(core.int_add, builder.var("_v"), builder.shift(ay2, 0, 1))
                                });
                                let mul_a = builder.lam("_v", int_type, |builder| {
                                    builder.app2(core.int_mul, builder.shift(a2, 0, 1), builder.var("_v"))
                                });
                                let e1 = builder.app2(int_mul_succ_right, ay2, witness);
                                let e2 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_ay,
                                    builder.app2(core.int_mul, ay2, witness),
                                    builder.app2(core.int_mul, a2, yw),
                                    ih,
                                );
                                let e3 = builder.sym(
                                    int_type,
                                    s3,
                                    s2,
                                    builder.apps(builder.c0(int_mul_distrib_add), &[a2, yw, y2]),
                                );
                                let e4 = builder.cong(
                                    int_type,
                                    int_type,
                                    mul_a,
                                    builder.app2(core.int_add, yw, y2),
                                    builder.app2(core.int_mul, y2, sw),
                                    builder.sym(
                                        int_type,
                                        builder.app2(core.int_mul, y2, sw),
                                        builder.app2(core.int_add, yw, y2),
                                        builder.app2(int_mul_succ_right, y2, witness),
                                    ),
                                );
                                builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (s3, e3), (rhs, e4)])
                            })
                        });
                        let hp = builder.lam("w", int_type, |builder| {
                            let witness = builder.var("w");
                            let a1 = builder.shift(left_term, 0, 1);
                            let y1 = builder.shift(right_term, 0, 1);
                            let ih_ty = builder.id(
                                int_type,
                                builder.app2(core.int_mul, builder.app2(core.int_mul, a1, y1), witness),
                                builder.app2(core.int_mul, a1, builder.app2(core.int_mul, y1, witness)),
                            );
                            builder.lam("ih", ih_ty, |builder| {
                                let witness = builder.var("w");
                                let ih = builder.var("ih");
                                let a2 = builder.shift(left_term, 0, 2);
                                let y2 = builder.shift(right_term, 0, 2);
                                let ay2 = builder.app2(core.int_mul, a2, y2);
                                let yw = builder.app2(core.int_mul, y2, witness);
                                let pw = builder.app1(core.int_pred, witness);
                                let ny2 = builder.app1(core.int_neg, y2);
                                let neg_ay2 = builder.app1(core.int_neg, ay2);
                                let a_ny2 = builder.app2(core.int_mul, a2, ny2);
                                let lhs = builder.app2(core.int_mul, ay2, pw);
                                let s1 = builder.app2(core.int_add, builder.app2(core.int_mul, ay2, witness), neg_ay2);
                                let s2 = builder.app2(core.int_add, builder.app2(core.int_mul, a2, yw), neg_ay2);
                                let s3 = builder.app2(core.int_add, builder.app2(core.int_mul, a2, yw), a_ny2);
                                let s4 = builder.app2(core.int_mul, a2, builder.app2(core.int_add, yw, ny2));
                                let rhs = builder.app2(core.int_mul, a2, builder.app2(core.int_mul, y2, pw));
                                let add_nay = builder.lam("_v", int_type, |builder| {
                                    builder.app2(core.int_add, builder.var("_v"), builder.shift(neg_ay2, 0, 1))
                                });
                                let add_ayw = builder.lam("_v", int_type, |builder| {
                                    builder.app2(
                                        core.int_add,
                                        builder.shift(builder.app2(core.int_mul, a2, yw), 0, 1),
                                        builder.var("_v"),
                                    )
                                });
                                let mul_a = builder.lam("_v", int_type, |builder| {
                                    builder.app2(core.int_mul, builder.shift(a2, 0, 1), builder.var("_v"))
                                });
                                let e1 = builder.app2(int_mul_pred_right, ay2, witness);
                                let e2 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_nay,
                                    builder.app2(core.int_mul, ay2, witness),
                                    builder.app2(core.int_mul, a2, yw),
                                    ih,
                                );
                                let e3 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_ayw,
                                    neg_ay2,
                                    a_ny2,
                                    builder.sym(int_type, a_ny2, neg_ay2, builder.app2(int_mul_neg_right, a2, y2)),
                                );
                                let e4 = builder.sym(
                                    int_type,
                                    s4,
                                    s3,
                                    builder.apps(builder.c0(int_mul_distrib_add), &[a2, yw, ny2]),
                                );
                                let e5 = builder.cong(
                                    int_type,
                                    int_type,
                                    mul_a,
                                    builder.app2(core.int_add, yw, ny2),
                                    builder.app2(core.int_mul, y2, pw),
                                    builder.sym(
                                        int_type,
                                        builder.app2(core.int_mul, y2, pw),
                                        builder.app2(core.int_add, yw, ny2),
                                        builder.app2(int_mul_pred_right, y2, witness),
                                    ),
                                );
                                builder.trans_chain(
                                    int_type,
                                    lhs,
                                    &[(s1, e1), (s2, e2), (s3, e3), (s4, e4), (rhs, e5)],
                                )
                            })
                        });
                        builder.apps(ind, &[motive, h0, hs, hp, third_term])
                    })
                })
            })
        },
    )?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one = |builder: &Builder<'_>, left_term: TermHandle, right_term: TermHandle, h_lt: TermHandle| {
        let int_type = builder.c0(core.int);
        let one = builder.c0(core.int_one);
        let neg_one = builder.app1(core.int_neg, one);
        let x1 = builder.app2(core.int_add, left_term, one);
        let x1_le_y = builder.apps(builder.c0(order_laws.int_lt_to_add_one_le), &[left_term, right_term, h_lt]);
        let added = builder.apps(builder.c0(order_laws.int_add_monotone), &[x1, right_term, neg_one, x1_le_y]);
        let lhs0 = builder.app2(core.int_add, x1, neg_one);
        let s1 = builder.app2(core.int_add, left_term, builder.app2(core.int_add, one, neg_one));
        let s2 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
        let e1 = builder.apps(builder.c0(order_laws.int_add_assoc), &[left_term, one, neg_one]);
        let e2 = builder.cong(
            int_type,
            int_type,
            builder.lam("t", int_type, |builder| builder.app2(core.int_add, builder.shift(left_term, 0, 1), builder.var("t"))),
            builder.app2(core.int_add, one, neg_one),
            builder.c0(core.int_zero),
            builder.app1(order_laws.int_add_neg_right, one),
        );
        let e3 = builder.app1(order_laws.int_add_zero_right, left_term);
        let lhs_eq = builder.trans_chain(int_type, lhs0, &[(s1, e1), (s2, e2), (left_term, e3)]);
        builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[lhs0, left_term, builder.app2(core.int_sub, right_term, one), lhs_eq, added],
        )
    };

    // Helper: from `z < 0` derive `z <= -1`.
    let lt_zero_to_le_neg_one = |builder: &Builder<'_>, factor_term: TermHandle, h_lt: TermHandle| {
        let zero = builder.c0(core.int_zero);
        let one = builder.c0(core.int_one);
        let m1 = builder.c0(core.int_neg_one);
        let z_le_sub = lt_to_le_sub_one(builder, factor_term, zero, h_lt);
        let sub_0_1 = builder.app2(core.int_sub, zero, one);
        let eq_m1 = builder.app1(order_laws.int_add_zero_left, builder.app1(core.int_neg, one));
        builder.apps(
            builder.c0(order_laws.int_le_subst_right),
            &[factor_term, sub_0_1, m1, eq_m1, z_le_sub],
        )
    };

    // Helper: from `x <= y` and `z <= -1` derive `z * y <= z * x`.
    let mul_antitone_left = |builder: &Builder<'_>,
                             factor_term: TermHandle,
                             left_term: TermHandle,
                             right_term: TermHandle,
                             h_xy: TermHandle,
                             h_z: TermHandle| {
        let yz_le_xz = builder.apps(builder.c0(int_mul_antitone_neg), &[left_term, right_term, factor_term, h_xy, h_z]);
        let s1 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[
                builder.app2(core.int_mul, right_term, factor_term),
                builder.app2(core.int_mul, factor_term, right_term),
                builder.app2(core.int_mul, left_term, factor_term),
                builder.app2(int_mul_comm, right_term, factor_term),
                yz_le_xz,
            ],
        );
        builder.apps(
            builder.c0(order_laws.int_le_subst_right),
            &[
                builder.app2(core.int_mul, factor_term, right_term),
                builder.app2(core.int_mul, left_term, factor_term),
                builder.app2(core.int_mul, factor_term, left_term),
                builder.app2(int_mul_comm, left_term, factor_term),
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("al", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bl", int_type, |builder| {
                                builder.pi("bh", int_type, |builder| {
                                    builder.pi("c", int_type, |builder| {
                                        let left_term = builder.var("a");
                                        let bb = builder.var("b");
                                        let al = builder.var("al");
                                        let ah = builder.var("ah");
                                        let bl = builder.var("bl");
                                        let bh = builder.var("bh");
                                        let cc = builder.var("c");
                                        let goal_type = builder.app2(core.int_le, cc, builder.app2(core.int_mul, left_term, bb));
                                        builder.arrow(
                                            builder.app2(core.int_le, al, left_term),
                                            builder.arrow(
                                                builder.app2(core.int_le, left_term, ah),
                                                builder.arrow(
                                                    builder.app2(core.int_le, bl, bb),
                                                    builder.arrow(
                                                        builder.app2(core.int_le, bb, bh),
                                                        builder.arrow(
                                                            builder.app2(
                                                                core.int_le,
                                                                cc,
                                                                builder.app2(core.int_mul, al, bl),
                                                            ),
                                                            builder.arrow(
                                                                builder.app2(
                                                                    core.int_le,
                                                                    cc,
                                                                    builder.app2(core.int_mul, al, bh),
                                                                ),
                                                                builder.arrow(
                                                                    builder.app2(
                                                                        core.int_le,
                                                                        cc,
                                                                        builder.app2(core.int_mul, ah, bl),
                                                                    ),
                                                                    builder.arrow(
                                                                        builder.app2(
                                                                            core.int_le,
                                                                            cc,
                                                                            builder.app2(
                                                                                core.int_mul, ah, bh,
                                                                            ),
                                                                        ),
                                                                        goal_type,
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("al", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bl", int_type, |builder| {
                                builder.lam("bh", int_type, |builder| {
                                    builder.lam("c", int_type, |builder| {
                                        let h1 = builder.app2(core.int_le, builder.var("al"), builder.var("a"));
                                        builder.lam("hal", h1, |builder| {
                                            let h2 = builder.app2(core.int_le, builder.var("a"), builder.var("ah"));
                                            builder.lam("hah", h2, |builder| {
                                                let h3 = builder.app2(core.int_le, builder.var("bl"), builder.var("b"));
                                                builder.lam("hbl", h3, |builder| {
                                                    let h4 = builder.app2(core.int_le, builder.var("b"), builder.var("bh"));
                                                    builder.lam("hbh", h4, |builder| {
                                                        let h5 = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("al"), builder.var("bl")));
                                                        builder.lam("hll", h5, |builder| {
                                                            let h6 = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("al"), builder.var("bh")));
                                                            builder.lam("hlh", h6, |builder| {
                                                                let h7 = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("ah"), builder.var("bl")));
                                                                builder.lam("hhl", h7, |builder| {
                                                                    let h8 = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("ah"), builder.var("bh")));
                                                                    builder.lam("hhh", h8, |builder| {
                                                                        let bb = builder.var("b");
                                                                        let target = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("a"), bb));
                                                                        super::div::int_le_or_lt_elim(
                                                                            builder,
                                                                            core,
                                                                            order_laws,
                                                                            builder.c0(core.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |builder, h_0_le_b| {
                                                                                let al = builder.var("al");
                                                                                let target = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("a"), builder.var("b")));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    builder.c0(core.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |builder, h_0_le_al| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let al = builder.var("al");
                                                                                        let bl = builder.var("bl");
                                                                                        let cc = builder.var("c");
                                                                                        let h0b = builder.shift(h_0_le_b, 0, 2);
                                                                                        let al_bl_le_al_b = builder.apps(builder.c0(int_mul_le_mono_left), &[al, bl, bb, h_0_le_al, builder.var("hbl")]);
                                                                                        let al_b_le_a_b = builder.apps(builder.c0(int_mul_le_mono_right), &[al, left_term, bb, h0b, builder.var("hal")]);
                                                                                        let c_le_alb = builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, al, bl), builder.app2(core.int_mul, al, bb), builder.var("hll"), al_bl_le_al_b]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, al, bb), builder.app2(core.int_mul, left_term, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                    |builder, h_al_lt_0| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let al = builder.var("al");
                                                                                        let bh = builder.var("bh");
                                                                                        let cc = builder.var("c");
                                                                                        let h0b = builder.shift(h_0_le_b, 0, 2);
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(builder, al, h_al_lt_0);
                                                                                        let al_bh_le_al_b = mul_antitone_left(builder, al, bb, bh, builder.var("hbh"), al_le_m1);
                                                                                        let al_b_le_a_b = builder.apps(builder.c0(int_mul_le_mono_right), &[al, left_term, bb, h0b, builder.var("hal")]);
                                                                                        let c_le_alb = builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, al, bh), builder.app2(core.int_mul, al, bb), builder.var("hlh"), al_bh_le_al_b]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, al, bb), builder.app2(core.int_mul, left_term, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |builder, h_b_lt_0| {
                                                                                let ah = builder.var("ah");
                                                                                let target = builder.app2(core.int_le, builder.var("c"), builder.app2(core.int_mul, builder.var("a"), builder.var("b")));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    builder.c0(core.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |builder, h_0_le_ah| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let ah = builder.var("ah");
                                                                                        let bl = builder.var("bl");
                                                                                        let cc = builder.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, builder.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_bl_le_ah_b = builder.apps(builder.c0(int_mul_le_mono_left), &[ah, bl, bb, h_0_le_ah, builder.var("hbl")]);
                                                                                        let ah_b_le_a_b = builder.apps(builder.c0(int_mul_antitone_neg), &[left_term, ah, bb, builder.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, ah, bl), builder.app2(core.int_mul, ah, bb), builder.var("hhl"), ah_bl_le_ah_b]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, ah, bb), builder.app2(core.int_mul, left_term, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                    |builder, h_ah_lt_0| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let ah = builder.var("ah");
                                                                                        let bh = builder.var("bh");
                                                                                        let cc = builder.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, builder.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(builder, ah, h_ah_lt_0);
                                                                                        let ah_bh_le_ah_b = mul_antitone_left(builder, ah, bb, bh, builder.var("hbh"), ah_le_m1);
                                                                                        let ah_b_le_a_b = builder.apps(builder.c0(int_mul_antitone_neg), &[left_term, ah, bb, builder.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, ah, bh), builder.app2(core.int_mul, ah, bb), builder.var("hhh"), ah_bh_le_ah_b]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[cc, builder.app2(core.int_mul, ah, bb), builder.app2(core.int_mul, left_term, bb), c_le_ahb, ah_b_le_a_b])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("al", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("bl", int_type, |builder| {
                                builder.pi("bh", int_type, |builder| {
                                    builder.pi("c", int_type, |builder| {
                                        let left_term = builder.var("a");
                                        let bb = builder.var("b");
                                        let al = builder.var("al");
                                        let ah = builder.var("ah");
                                        let bl = builder.var("bl");
                                        let bh = builder.var("bh");
                                        let cc = builder.var("c");
                                        let goal_type = builder.app2(core.int_le, builder.app2(core.int_mul, left_term, bb), cc);
                                        builder.arrow(
                                            builder.app2(core.int_le, al, left_term),
                                            builder.arrow(
                                                builder.app2(core.int_le, left_term, ah),
                                                builder.arrow(
                                                    builder.app2(core.int_le, bl, bb),
                                                    builder.arrow(
                                                        builder.app2(core.int_le, bb, bh),
                                                        builder.arrow(
                                                            builder.app2(
                                                                core.int_le,
                                                                builder.app2(core.int_mul, al, bl),
                                                                cc,
                                                            ),
                                                            builder.arrow(
                                                                builder.app2(
                                                                    core.int_le,
                                                                    builder.app2(core.int_mul, al, bh),
                                                                    cc,
                                                                ),
                                                                builder.arrow(
                                                                    builder.app2(
                                                                        core.int_le,
                                                                        builder.app2(core.int_mul, ah, bl),
                                                                        cc,
                                                                    ),
                                                                    builder.arrow(
                                                                        builder.app2(
                                                                            core.int_le,
                                                                            builder.app2(
                                                                                core.int_mul, ah, bh,
                                                                            ),
                                                                            cc,
                                                                        ),
                                                                        goal_type,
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    builder.lam("al", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("bl", int_type, |builder| {
                                builder.lam("bh", int_type, |builder| {
                                    builder.lam("c", int_type, |builder| {
                                        let h1 = builder.app2(core.int_le, builder.var("al"), builder.var("a"));
                                        builder.lam("hal", h1, |builder| {
                                            let h2 = builder.app2(core.int_le, builder.var("a"), builder.var("ah"));
                                            builder.lam("hah", h2, |builder| {
                                                let h3 = builder.app2(core.int_le, builder.var("bl"), builder.var("b"));
                                                builder.lam("hbl", h3, |builder| {
                                                    let h4 = builder.app2(core.int_le, builder.var("b"), builder.var("bh"));
                                                    builder.lam("hbh", h4, |builder| {
                                                        let h5 = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("al"), builder.var("bl")), builder.var("c"));
                                                        builder.lam("hll", h5, |builder| {
                                                            let h6 = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("al"), builder.var("bh")), builder.var("c"));
                                                            builder.lam("hlh", h6, |builder| {
                                                                let h7 = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("ah"), builder.var("bl")), builder.var("c"));
                                                                builder.lam("hhl", h7, |builder| {
                                                                    let h8 = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("ah"), builder.var("bh")), builder.var("c"));
                                                                    builder.lam("hhh", h8, |builder| {
                                                                        let bb = builder.var("b");
                                                                        let target = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("a"), bb), builder.var("c"));
                                                                        super::div::int_le_or_lt_elim(
                                                                            builder,
                                                                            core,
                                                                            order_laws,
                                                                            builder.c0(core.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |builder, h_0_le_b| {
                                                                                let ah = builder.var("ah");
                                                                                let target = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("a"), builder.var("b")), builder.var("c"));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    builder.c0(core.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |builder, h_0_le_ah| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let ah = builder.var("ah");
                                                                                        let bh = builder.var("bh");
                                                                                        let cc = builder.var("c");
                                                                                        let h0b = builder.shift(h_0_le_b, 0, 2);
                                                                                        let a_b_le_ah_b = builder.apps(builder.c0(int_mul_le_mono_right), &[left_term, ah, bb, h0b, builder.var("hah")]);
                                                                                        let ah_b_le_ah_bh = builder.apps(builder.c0(int_mul_le_mono_left), &[ah, bb, bh, h_0_le_ah, builder.var("hbh")]);
                                                                                        let ab_le_ahbh = builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, ah, bb), builder.app2(core.int_mul, ah, bh), a_b_le_ah_b, ah_b_le_ah_bh]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, ah, bh), cc, ab_le_ahbh, builder.var("hhh")])
                                                                                    },
                                                                                    |builder, h_ah_lt_0| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let ah = builder.var("ah");
                                                                                        let bl = builder.var("bl");
                                                                                        let cc = builder.var("c");
                                                                                        let h0b = builder.shift(h_0_le_b, 0, 2);
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(builder, ah, h_ah_lt_0);
                                                                                        let a_b_le_ah_b = builder.apps(builder.c0(int_mul_le_mono_right), &[left_term, ah, bb, h0b, builder.var("hah")]);
                                                                                        let ah_b_le_ah_bl = mul_antitone_left(builder, ah, bl, bb, builder.var("hbl"), ah_le_m1);
                                                                                        let ab_le_ahbl = builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, ah, bb), builder.app2(core.int_mul, ah, bl), a_b_le_ah_b, ah_b_le_ah_bl]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, ah, bl), cc, ab_le_ahbl, builder.var("hhl")])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |builder, h_b_lt_0| {
                                                                                let al = builder.var("al");
                                                                                let target = builder.app2(core.int_le, builder.app2(core.int_mul, builder.var("a"), builder.var("b")), builder.var("c"));
                                                                                super::div::int_le_or_lt_elim(
                                                                                    builder,
                                                                                    core,
                                                                                    order_laws,
                                                                                    builder.c0(core.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |builder, h_0_le_al| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let al = builder.var("al");
                                                                                        let bh = builder.var("bh");
                                                                                        let cc = builder.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, builder.shift(h_b_lt_0, 0, 2));
                                                                                        let a_b_le_al_b = builder.apps(builder.c0(int_mul_antitone_neg), &[al, left_term, bb, builder.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bh = builder.apps(builder.c0(int_mul_le_mono_left), &[al, bb, bh, h_0_le_al, builder.var("hbh")]);
                                                                                        let ab_le_albh = builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, al, bb), builder.app2(core.int_mul, al, bh), a_b_le_al_b, al_b_le_al_bh]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, al, bh), cc, ab_le_albh, builder.var("hlh")])
                                                                                    },
                                                                                    |builder, h_al_lt_0| {
                                                                                        let left_term = builder.var("a");
                                                                                        let bb = builder.var("b");
                                                                                        let al = builder.var("al");
                                                                                        let bl = builder.var("bl");
                                                                                        let cc = builder.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(builder, bb, builder.shift(h_b_lt_0, 0, 2));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(builder, al, h_al_lt_0);
                                                                                        let a_b_le_al_b = builder.apps(builder.c0(int_mul_antitone_neg), &[al, left_term, bb, builder.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bl = mul_antitone_left(builder, al, bl, bb, builder.var("hbl"), al_le_m1);
                                                                                        let ab_le_albl = builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, al, bb), builder.app2(core.int_mul, al, bl), a_b_le_al_b, al_b_le_al_bl]);
                                                                                        builder.apps(builder.c0(order_laws.int_le_trans), &[builder.app2(core.int_mul, left_term, bb), builder.app2(core.int_mul, al, bl), cc, ab_le_albl, builder.var("hll")])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("r", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("rh", int_type, |builder| {
                                let h1 = builder.id(int_type, builder.app1(core.int_double, builder.var("ah")), builder.var("a"));
                                let h2 = builder.id(int_type, builder.app1(core.int_double, builder.var("rh")), builder.var("r"));
                                let h3 = builder.id(
                                    int_type,
                                    builder.app2(core.int_mul, builder.var("ah"), builder.var("b")),
                                    builder.var("rh"),
                                );
                                let goal_type =
                                    builder.id(int_type, builder.app2(core.int_mul, builder.var("a"), builder.var("b")), builder.var("r"));
                                builder.arrow(h1, builder.arrow(h2, builder.arrow(h3, goal_type)))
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
                    builder.lam("r", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("rh", int_type, |builder| {
                                let h1 = builder.id(int_type, builder.app1(core.int_double, builder.var("ah")), builder.var("a"));
                                builder.lam("ea", h1, |builder| {
                                    let h2 = builder.id(int_type, builder.app1(core.int_double, builder.var("rh")), builder.var("r"));
                                    builder.lam("er", h2, |builder| {
                                        let h3 = builder.id(
                                            int_type,
                                            builder.app2(core.int_mul, builder.var("ah"), builder.var("b")),
                                            builder.var("rh"),
                                        );
                                        builder.lam("eh", h3, |builder| {
                                            let left_term = builder.var("a");
                                            let bb = builder.var("b");
                                            let remainder_term = builder.var("r");
                                            let ah = builder.var("ah");
                                            let rh = builder.var("rh");
                                            let dah = builder.app1(core.int_double, ah);
                                            let ahb = builder.app2(core.int_mul, ah, bb);
                                            let s0 = builder.app2(core.int_mul, left_term, bb);
                                            let s1 = builder.app2(core.int_mul, dah, bb);
                                            let s2 = builder.app1(core.int_double, ahb);
                                            let s3 = builder.app1(core.int_double, rh);
                                            let e01 = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.lam("t", int_type, |builder| {
                                                    builder.app2(core.int_mul, builder.var("t"), builder.shift(bb, 0, 1))
                                                }),
                                                left_term,
                                                dah,
                                                builder.sym(int_type, dah, left_term, builder.var("ea")),
                                            );
                                            let e12 = builder.app2(int_double_mul, ah, bb);
                                            let e23 = builder.cong(
                                                int_type,
                                                int_type,
                                                builder.c0(core.int_double),
                                                ahb,
                                                rh,
                                                builder.var("eh"),
                                            );
                                            builder.trans_chain(
                                                int_type,
                                                s0,
                                                &[
                                                    (s1, e01),
                                                    (s2, e12),
                                                    (s3, e23),
                                                    (remainder_term, builder.var("er")),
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    builder.pi("r", int_type, |builder| {
                        builder.pi("ah", int_type, |builder| {
                            builder.pi("rh", int_type, |builder| {
                                builder.pi("drh", int_type, |builder| {
                                    let h1 = builder.id(int_type, builder.app1(core.int_odd, builder.var("ah")), builder.var("a"));
                                    let h2 =
                                        builder.id(int_type, builder.app1(core.int_double, builder.var("rh")), builder.var("drh"));
                                    let h3 = builder.id(
                                        int_type,
                                        builder.app2(core.int_mul, builder.var("ah"), builder.var("b")),
                                        builder.var("rh"),
                                    );
                                    let h4 = builder.id(
                                        int_type,
                                        builder.app2(core.int_add, builder.var("drh"), builder.var("b")),
                                        builder.var("r"),
                                    );
                                    let goal_type = builder.id(
                                        int_type,
                                        builder.app2(core.int_mul, builder.var("a"), builder.var("b")),
                                        builder.var("r"),
                                    );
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
                    builder.lam("r", int_type, |builder| {
                        builder.lam("ah", int_type, |builder| {
                            builder.lam("rh", int_type, |builder| {
                                builder.lam("drh", int_type, |builder| {
                                    let h1 = builder.id(int_type, builder.app1(core.int_odd, builder.var("ah")), builder.var("a"));
                                    builder.lam("ea", h1, |builder| {
                                        let h2 = builder.id(
                                            int_type,
                                            builder.app1(core.int_double, builder.var("rh")),
                                            builder.var("drh"),
                                        );
                                        builder.lam("ed", h2, |builder| {
                                            let h3 = builder.id(
                                                int_type,
                                                builder.app2(core.int_mul, builder.var("ah"), builder.var("b")),
                                                builder.var("rh"),
                                            );
                                            builder.lam("eh", h3, |builder| {
                                                let h4 = builder.id(
                                                    int_type,
                                                    builder.app2(core.int_add, builder.var("drh"), builder.var("b")),
                                                    builder.var("r"),
                                                );
                                                builder.lam("er", h4, |builder| {
                                                    let left_term = builder.var("a");
                                                    let bb = builder.var("b");
                                                    let remainder_term = builder.var("r");
                                                    let ah = builder.var("ah");
                                                    let rh = builder.var("rh");
                                                    let drh = builder.var("drh");
                                                    let one = builder.c0(core.int_one);
                                                    let oah = builder.app1(core.int_odd, ah);
                                                    let dah = builder.app1(core.int_double, ah);
                                                    let dah1 = builder.app2(core.int_add, dah, one);
                                                    let ahb = builder.app2(core.int_mul, ah, bb);
                                                    let dah_b = builder.app2(core.int_mul, dah, bb);
                                                    let one_b = builder.app2(core.int_mul, one, bb);
                                                    let d_ahb = builder.app1(core.int_double, ahb);
                                                    let d_rh = builder.app1(core.int_double, rh);
                                                    let s0 = builder.app2(core.int_mul, left_term, bb);
                                                    let s1 = builder.app2(core.int_mul, oah, bb);
                                                    let s2 = builder.app2(core.int_mul, dah1, bb);
                                                    let s3 = builder.app2(core.int_add, dah_b, one_b);
                                                    let s4 = builder.app2(core.int_add, d_ahb, one_b);
                                                    let s5 = builder.app2(core.int_add, d_ahb, bb);
                                                    let s6 = builder.app2(core.int_add, d_rh, bb);
                                                    let s7 = builder.app2(core.int_add, drh, bb);
                                                    let e01 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_mul,
                                                                builder.var("t"),
                                                                builder.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        left_term,
                                                        oah,
                                                        builder.sym(int_type, oah, left_term, builder.var("ea")),
                                                    );
                                                    let e12 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_mul,
                                                                builder.var("t"),
                                                                builder.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        oah,
                                                        dah1,
                                                        builder.app1(order_laws.int_odd_eq_add, ah),
                                                    );
                                                    let e23 = builder.apps(
                                                        builder.c0(int_mul_distrib_add_right),
                                                        &[dah, one, bb],
                                                    );
                                                    let e34 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("t"),
                                                                builder.shift(one_b, 0, 1),
                                                            )
                                                        }),
                                                        dah_b,
                                                        d_ahb,
                                                        builder.app2(int_double_mul, ah, bb),
                                                    );
                                                    let e45 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.shift(d_ahb, 0, 1),
                                                                builder.var("t"),
                                                            )
                                                        }),
                                                        one_b,
                                                        bb,
                                                        builder.app1(int_mul_one_left, bb),
                                                    );
                                                    let e56 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("t"),
                                                                builder.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_ahb,
                                                        d_rh,
                                                        builder.cong(
                                                            int_type,
                                                            int_type,
                                                            builder.c0(core.int_double),
                                                            ahb,
                                                            rh,
                                                            builder.var("eh"),
                                                        ),
                                                    );
                                                    let e67 = builder.cong(
                                                        int_type,
                                                        int_type,
                                                        builder.lam("t", int_type, |builder| {
                                                            builder.app2(
                                                                core.int_add,
                                                                builder.var("t"),
                                                                builder.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_rh,
                                                        drh,
                                                        builder.var("ed"),
                                                    );
                                                    builder.trans_chain(
                                                        int_type,
                                                        s0,
                                                        &[
                                                            (s1, e01),
                                                            (s2, e12),
                                                            (s3, e23),
                                                            (s4, e34),
                                                            (s5, e45),
                                                            (s6, e56),
                                                            (s7, e67),
                                                            (remainder_term, builder.var("er")),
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("r", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let remainder_term = builder.var("r");
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let order_prop = builder.id(int_type, ay, remainder_term);
                        let da = builder.app1(core.int_double, left_term);
                        let day = builder.app2(core.int_mul, da, right_term);
                        let dr = builder.app1(core.int_double, remainder_term);
                        let concl = builder.id(int_type, day, dr);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("r", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let remainder_term = builder.var("r");
                        let ay = builder.app2(core.int_mul, left_term, right_term);
                        let h_ty = builder.id(int_type, ay, remainder_term);
                        builder.lam("h", h_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let remainder_term = builder.var("r");
                            let hypothesis = builder.var("h");
                            let da = builder.app1(core.int_double, left_term);
                            let ay = builder.app2(core.int_mul, left_term, right_term);
                            let day = builder.app2(core.int_mul, da, right_term);
                            let dbl_fn = builder.c0(core.int_double);
                            let d_ay = builder.app1(core.int_double, ay);
                            let dr = builder.app1(core.int_double, remainder_term);
                            let e1 = builder.app2(int_double_mul, left_term, right_term);
                            let e2 = builder.cong(int_type, int_type, dbl_fn, ay, remainder_term, hypothesis);
                            builder.trans(int_type, day, d_ay, dr, e1, e2)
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

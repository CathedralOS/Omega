use super::*;

pub(super) fn emit_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<IntegerOrderLaws> {
    // Helper closure-style macros aren't needed; each theorem is short and explicit.

    // 1. int_succ_pred : Π(x : Int). Id Int (int_succ (int_pred x)) x
    let int_succ_pred = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let px = b.app1(c.int_pred, x);
                let spx = b.app1(c.int_succ, px);
                b.id(i, spx, x)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("y", i, |b| {
                let y = b.var("y");
                let py = b.app1(c.int_pred, y);
                let spy = b.app1(c.int_succ, py);
                b.id(i, spy, y)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_nonneg, j);
                    let p = b.app1(c.int_pred, nj);
                    let sp = b.app1(c.int_succ, p);
                    b.id(i, sp, nj)
                });
                let z = {
                    let iz = b.c0(c.int_zero);
                    b.refl(i, iz)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    let pm = b.app1(c.int_pred, nm);
                    let spm = b.app1(c.int_succ, pm);
                    let ih_ty = b.id(i, spm, nm);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_nonneg, sm);
                        b.refl(i, nsm)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nk = b.app1(c.int_negsucc, k);
                b.refl(i, nk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg, negsucc, x])
            })
        },
    )?;

    // 2. int_pred_succ : Π(x : Int). Id Int (int_pred (int_succ x)) x
    let int_pred_succ = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let sx = b.app1(c.int_succ, x);
                let psx = b.app1(c.int_pred, sx);
                b.id(i, psx, x)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("y", i, |b| {
                let y = b.var("y");
                let sy = b.app1(c.int_succ, y);
                let psy = b.app1(c.int_pred, sy);
                b.id(i, psy, y)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nk = b.app1(c.int_nonneg, k);
                b.refl(i, nk)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_negsucc, j);
                    let s = b.app1(c.int_succ, nj);
                    let ps = b.app1(c.int_pred, s);
                    b.id(i, ps, nj)
                });
                let z = {
                    let m1 = b.c0(c.int_neg_one);
                    b.refl(i, m1)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_negsucc, m);
                    let sm = b.app1(c.int_succ, nm);
                    let psm = b.app1(c.int_pred, sm);
                    let ih_ty = b.id(i, psm, nm);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_negsucc, sm);
                        b.refl(i, nsm)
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

    // 3. int_step_ind : Π(P : Int -> Type 0). P 0 -> (Π x. P x -> P (succ x)) -> (Π x. P x -> P (pred x)) -> Π x. P x
    let int_step_ind = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let t0 = b.type_n(0);
            let p_ty = b.arrow(i, t0);
            b.pi("P", p_ty, |b| {
                let p = b.var("P");
                let z = b.c0(c.int_zero);
                let p0 = b.apps(p, &[z]);
                let step_s = b.pi("x", i, |b| {
                    let p = b.var("P");
                    let x = b.var("x");
                    let px = b.apps(p, &[x]);
                    let sx = b.app1(c.int_succ, x);
                    let psx = b.apps(p, &[sx]);
                    b.arrow(px, psx)
                });
                let step_p = b.pi("x", i, |b| {
                    let p = b.var("P");
                    let x = b.var("x");
                    let px = b.apps(p, &[x]);
                    let rx = b.app1(c.int_pred, x);
                    let prx = b.apps(p, &[rx]);
                    b.arrow(px, prx)
                });
                let concl = b.pi("x", i, |b| {
                    let p = b.var("P");
                    let x = b.var("x");
                    b.apps(p, &[x])
                });
                let r1 = b.arrow(step_p, concl);
                let r2 = b.arrow(step_s, r1);
                b.arrow(p0, r2)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let t0 = b.type_n(0);
            let p_ty = b.arrow(i, t0);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("P", p_ty, |b| {
                let p = b.var("P");
                let z = b.c0(c.int_zero);
                let p0_ty = b.apps(p, &[z]);
                b.lam("h0", p0_ty, |b| {
                    let step_s_ty = b.pi("x", i, |b| {
                        let p = b.var("P");
                        let x = b.var("x");
                        let px = b.apps(p, &[x]);
                        let sx = b.app1(c.int_succ, x);
                        let psx = b.apps(p, &[sx]);
                        b.arrow(px, psx)
                    });
                    b.lam("hs", step_s_ty, |b| {
                        let step_p_ty = b.pi("x", i, |b| {
                            let p = b.var("P");
                            let x = b.var("x");
                            let px = b.apps(p, &[x]);
                            let rx = b.app1(c.int_pred, x);
                            let prx = b.apps(p, &[rx]);
                            b.arrow(px, prx)
                        });
                        b.lam("hp", step_p_ty, |b| {
                            b.lam("x", i, |b| {
                                let p = b.var("P");
                                let x = b.var("x");
                                let nonneg = b.lam("k", n, |b| {
                                    let k = b.var("k");
                                    let nm = b.lam("j", n, |b| {
                                        let p = b.var("P");
                                        let j = b.var("j");
                                        let nj = b.app1(c.int_nonneg, j);
                                        b.apps(p, &[nj])
                                    });
                                    let h0 = b.var("h0");
                                    let ns = b.lam("m", n, |b| {
                                        let p = b.var("P");
                                        let m = b.var("m");
                                        let nm = b.app1(c.int_nonneg, m);
                                        let ih_ty = b.apps(p, &[nm]);
                                        b.lam("ih", ih_ty, |b| {
                                            let hs = b.var("hs");
                                            let m = b.var("m");
                                            let nm = b.app1(c.int_nonneg, m);
                                            let ih = b.var("ih");
                                            b.apps(hs, &[nm, ih])
                                        })
                                    });
                                    b.apps(nrec, &[nm, h0, ns, k])
                                });
                                let negsucc = b.lam("k", n, |b| {
                                    let k = b.var("k");
                                    let nm = b.lam("j", n, |b| {
                                        let p = b.var("P");
                                        let j = b.var("j");
                                        let nj = b.app1(c.int_negsucc, j);
                                        b.apps(p, &[nj])
                                    });
                                    let hneg0 = {
                                        let hp = b.var("hp");
                                        let iz = b.c0(c.int_zero);
                                        let h0 = b.var("h0");
                                        b.apps(hp, &[iz, h0])
                                    };
                                    let ns = b.lam("m", n, |b| {
                                        let p = b.var("P");
                                        let m = b.var("m");
                                        let nm = b.app1(c.int_negsucc, m);
                                        let ih_ty = b.apps(p, &[nm]);
                                        b.lam("ih", ih_ty, |b| {
                                            let hp = b.var("hp");
                                            let m = b.var("m");
                                            let nm = b.app1(c.int_negsucc, m);
                                            let ih = b.var("ih");
                                            b.apps(hp, &[nm, ih])
                                        })
                                    });
                                    b.apps(nrec, &[nm, hneg0, ns, k])
                                });
                                b.apps(irec, &[p, nonneg, negsucc, x])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 4. int_add_zero_right : Π(a : Int). Id Int (int_add a int_zero) a
    let int_add_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                let s = b.app2(c.int_add, a, z);
                b.id(i, s, a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                b.refl(i, a)
            })
        },
    )?;

    // 5. int_add_succ_right : Π(a y : Int). Id Int (int_add a (int_succ y)) (int_succ (int_add a y))
    let int_add_succ_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sy = b.app1(c.int_succ, y);
                    let lhs = b.app2(c.int_add, a, sy);
                    let ay = b.app2(c.int_add, a, y);
                    let rhs = b.app1(c.int_succ, ay);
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
                        let lhs = b.app2(c.int_add, a, sz);
                        let az = b.app2(c.int_add, a, z);
                        let rhs = b.app1(c.int_succ, az);
                        b.id(i, lhs, rhs)
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let ak = b.app2(c.int_add_nat, a, k);
                        let sak = b.app1(c.int_succ, ak);
                        b.refl(i, sak)
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let nmotive = b.lam("j", n, |b| {
                            let a = b.var("a");
                            let j = b.var("j");
                            let nj = b.app1(c.int_negsucc, j);
                            let snj = b.app1(c.int_succ, nj);
                            let lhs = b.app2(c.int_add, a, snj);
                            let anj = b.app2(c.int_add, a, nj);
                            let rhs = b.app1(c.int_succ, anj);
                            b.id(i, lhs, rhs)
                        });
                        let z = {
                            let a = b.var("a");
                            let pa = b.app1(c.int_pred, a);
                            let spa = b.app1(c.int_succ, pa);
                            let eq = b.app1(int_succ_pred, a);
                            b.sym(i, spa, a, eq)
                        };
                        let s = b.lam("m", n, |b| {
                            let a = b.var("a");
                            let m = b.var("m");
                            let nm = b.app1(c.int_negsucc, m);
                            let snm = b.app1(c.int_succ, nm);
                            let lhs = b.app2(c.int_add, a, snm);
                            let anm = b.app2(c.int_add, a, nm);
                            let rhs = b.app1(c.int_succ, anm);
                            let ih_ty = b.id(i, lhs, rhs);
                            b.lam("_ih", ih_ty, |b| {
                                let a = b.var("a");
                                let m = b.var("m");
                                let sub = b.app2(c.int_sub_nat, a, m);
                                let psub = b.app1(c.int_pred, sub);
                                let ppsub = b.app1(c.int_pred, psub);
                                let sppsub = b.app1(c.int_succ, ppsub);
                                let eq = b.app1(int_succ_pred, psub);
                                b.sym(i, sppsub, psub, eq)
                            })
                        });
                        b.apps(nrec, &[nmotive, z, s, k])
                    });
                    b.apps(irec, &[imotive, nonneg, negsucc, y])
                })
            })
        },
    )?;

    // 6. int_add_pred_right : Π(a y : Int). Id Int (int_add a (int_pred y)) (int_pred (int_add a y))
    let int_add_pred_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let py = b.app1(c.int_pred, y);
                    let lhs = b.app2(c.int_add, a, py);
                    let ay = b.app2(c.int_add, a, y);
                    let rhs = b.app1(c.int_pred, ay);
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
                        let pz = b.app1(c.int_pred, z);
                        let lhs = b.app2(c.int_add, a, pz);
                        let az = b.app2(c.int_add, a, z);
                        let rhs = b.app1(c.int_pred, az);
                        b.id(i, lhs, rhs)
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let nmotive = b.lam("j", n, |b| {
                            let a = b.var("a");
                            let j = b.var("j");
                            let nj = b.app1(c.int_nonneg, j);
                            let pnj = b.app1(c.int_pred, nj);
                            let lhs = b.app2(c.int_add, a, pnj);
                            let anj = b.app2(c.int_add, a, nj);
                            let rhs = b.app1(c.int_pred, anj);
                            b.id(i, lhs, rhs)
                        });
                        let z = {
                            let a = b.var("a");
                            let pa = b.app1(c.int_pred, a);
                            b.refl(i, pa)
                        };
                        let s = b.lam("m", n, |b| {
                            let a = b.var("a");
                            let m = b.var("m");
                            let nm = b.app1(c.int_nonneg, m);
                            let pnm = b.app1(c.int_pred, nm);
                            let lhs = b.app2(c.int_add, a, pnm);
                            let anm = b.app2(c.int_add, a, nm);
                            let rhs = b.app1(c.int_pred, anm);
                            let ih_ty = b.id(i, lhs, rhs);
                            b.lam("_ih", ih_ty, |b| {
                                let a = b.var("a");
                                let m = b.var("m");
                                let am = b.app2(c.int_add_nat, a, m);
                                let sam = b.app1(c.int_succ, am);
                                let psam = b.app1(c.int_pred, sam);
                                let eq = b.app1(int_pred_succ, am);
                                b.sym(i, psam, am, eq)
                            })
                        });
                        b.apps(nrec, &[nmotive, z, s, k])
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let sub = b.app2(c.int_sub_nat, a, k);
                        let psub = b.app1(c.int_pred, sub);
                        let ppsub = b.app1(c.int_pred, psub);
                        b.refl(i, ppsub)
                    });
                    b.apps(irec, &[imotive, nonneg, negsucc, y])
                })
            })
        },
    )?;

    // 7. int_add_zero_left : Π(y : Int). Id Int (int_add int_zero y) y
    let int_add_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                let z = b.c0(c.int_zero);
                let zy = b.app2(c.int_add, z, y);
                b.id(i, zy, y)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                let z = b.c0(c.int_zero);
                let zy = b.app2(c.int_add, z, y);
                b.id(i, zy, y)
            });
            let h0 = {
                let z = b.c0(c.int_zero);
                b.refl(i, z)
            };
            let hs = b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let zx = b.app2(c.int_add, z, x);
                let ih_ty = b.id(i, zx, x);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let z = b.c0(c.int_zero);
                    let sx = b.app1(c.int_succ, x);
                    let zsx = b.app2(c.int_add, z, sx);
                    let zx = b.app2(c.int_add, z, x);
                    let szx = b.app1(c.int_succ, zx);
                    let e1 = b.app2(int_add_succ_right, z, x);
                    let succ_fn = b.c0(c.int_succ);
                    let e2 = b.cong(i, i, succ_fn, zx, x, ih);
                    b.trans(i, zsx, szx, sx, e1, e2)
                })
            });
            let hp = b.lam("x", i, |b| {
                let x = b.var("x");
                let z = b.c0(c.int_zero);
                let zx = b.app2(c.int_add, z, x);
                let ih_ty = b.id(i, zx, x);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let z = b.c0(c.int_zero);
                    let px = b.app1(c.int_pred, x);
                    let zpx = b.app2(c.int_add, z, px);
                    let zx = b.app2(c.int_add, z, x);
                    let pzx = b.app1(c.int_pred, zx);
                    let e1 = b.app2(int_add_pred_right, z, x);
                    let pred_fn = b.c0(c.int_pred);
                    let e2 = b.cong(i, i, pred_fn, zx, x, ih);
                    b.trans(i, zpx, pzx, px, e1, e2)
                })
            });
            b.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 8. int_add_succ_left : Π(a y : Int). Id Int (int_add (int_succ a) y) (int_succ (int_add a y))
    let int_add_succ_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sa = b.app1(c.int_succ, a);
                    let lhs = b.app2(c.int_add, sa, y);
                    let ay = b.app2(c.int_add, a, y);
                    let rhs = b.app1(c.int_succ, ay);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            b.lam("a", i, |b| {
                let motive = b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sa = b.app1(c.int_succ, a);
                    let lhs = b.app2(c.int_add, sa, y);
                    let ay = b.app2(c.int_add, a, y);
                    let rhs = b.app1(c.int_succ, ay);
                    b.id(i, lhs, rhs)
                });
                let h0 = {
                    let a = b.var("a");
                    let sa = b.app1(c.int_succ, a);
                    b.refl(i, sa)
                };
                let hs = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let sa = b.app1(c.int_succ, a);
                    let sax = b.app2(c.int_add, sa, x);
                    let ax = b.app2(c.int_add, a, x);
                    let s_ax = b.app1(c.int_succ, ax);
                    let ih_ty = b.id(i, sax, s_ax);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sa = b.app1(c.int_succ, a);
                        let sx = b.app1(c.int_succ, x);
                        let lhs = b.app2(c.int_add, sa, sx);
                        let sax = b.app2(c.int_add, sa, x);
                        let s_sax = b.app1(c.int_succ, sax);
                        let ax = b.app2(c.int_add, a, x);
                        let s_ax = b.app1(c.int_succ, ax);
                        let ss_ax = b.app1(c.int_succ, s_ax);
                        let asx = b.app2(c.int_add, a, sx);
                        let rhs = b.app1(c.int_succ, asx);
                        let succ_fn = b.c0(c.int_succ);
                        let e1 = b.app2(int_add_succ_right, sa, x);
                        let e2 = b.cong(i, i, succ_fn, sax, s_ax, ih);
                        let e3_fwd = b.app2(int_add_succ_right, a, x);
                        let e3_inv = b.sym(i, asx, s_ax, e3_fwd);
                        let e3 = b.cong(i, i, succ_fn, s_ax, asx, e3_inv);
                        b.trans_chain(i, lhs, &[(s_sax, e1), (ss_ax, e2), (rhs, e3)])
                    })
                });
                let hp = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let sa = b.app1(c.int_succ, a);
                    let sax = b.app2(c.int_add, sa, x);
                    let ax = b.app2(c.int_add, a, x);
                    let s_ax = b.app1(c.int_succ, ax);
                    let ih_ty = b.id(i, sax, s_ax);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sa = b.app1(c.int_succ, a);
                        let px = b.app1(c.int_pred, x);
                        let lhs = b.app2(c.int_add, sa, px);
                        let sax = b.app2(c.int_add, sa, x);
                        let p_sax = b.app1(c.int_pred, sax);
                        let ax = b.app2(c.int_add, a, x);
                        let s_ax = b.app1(c.int_succ, ax);
                        let ps_ax = b.app1(c.int_pred, s_ax);
                        let p_ax = b.app1(c.int_pred, ax);
                        let sp_ax = b.app1(c.int_succ, p_ax);
                        let apx = b.app2(c.int_add, a, px);
                        let rhs = b.app1(c.int_succ, apx);
                        let pred_fn = b.c0(c.int_pred);
                        let succ_fn = b.c0(c.int_succ);
                        let e1 = b.app2(int_add_pred_right, sa, x);
                        let e2 = b.cong(i, i, pred_fn, sax, s_ax, ih);
                        let e3 = b.app1(int_pred_succ, ax);
                        let e4_fwd = b.app1(int_succ_pred, ax);
                        let e4 = b.sym(i, sp_ax, ax, e4_fwd);
                        let e5_fwd = b.app2(int_add_pred_right, a, x);
                        let e5_inv = b.sym(i, apx, p_ax, e5_fwd);
                        let e5 = b.cong(i, i, succ_fn, p_ax, apx, e5_inv);
                        b.trans_chain(
                            i,
                            lhs,
                            &[(p_sax, e1), (ps_ax, e2), (ax, e3), (sp_ax, e4), (rhs, e5)],
                        )
                    })
                });
                b.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 9. int_add_pred_left : Π(a y : Int). Id Int (int_add (int_pred a) y) (int_pred (int_add a y))
    let int_add_pred_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let pa = b.app1(c.int_pred, a);
                    let lhs = b.app2(c.int_add, pa, y);
                    let ay = b.app2(c.int_add, a, y);
                    let rhs = b.app1(c.int_pred, ay);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            // Direct from int_add_succ_left + int_succ_pred + int_pred_succ!
            // pred(a + y) = pred((succ (pred a)) + y) = pred(succ(pred a + y)) = pred a + y!
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let pa = b.app1(c.int_pred, a);
                    let spa = b.app1(c.int_succ, pa);
                    let pay = b.app2(c.int_add, pa, y);
                    let spay = b.app1(c.int_succ, pay);
                    let pspay = b.app1(c.int_pred, spay);
                    let spay2 = b.app2(c.int_add, spa, y);
                    let pspay2 = b.app1(c.int_pred, spay2);
                    let ay = b.app2(c.int_add, a, y);
                    let pay_rhs = b.app1(c.int_pred, ay);
                    let pred_fn = b.c0(c.int_pred);
                    let add_y = b.lam("_z", i, |b| {
                        let z = b.var("_z");
                        let y = b.var("y");
                        let ay = b.app2(c.int_add, z, y);
                        b.app1(c.int_pred, ay)
                    });
                    let e1 = b.sym(i, pspay, pay, b.app1(int_pred_succ, pay));
                    let e2 = b.cong(
                        i,
                        i,
                        pred_fn,
                        spay,
                        spay2,
                        b.sym(i, spay2, spay, b.app2(int_add_succ_left, pa, y)),
                    );
                    let e3 = b.cong(i, i, add_y, spa, a, b.app1(int_succ_pred, a));
                    b.trans_chain(i, pay, &[(pspay, e1), (pspay2, e2), (pay_rhs, e3)])
                })
            })
        },
    )?;

    // 10. int_add_comm : Π(a y : Int). Id Int (int_add a y) (int_add y a)
    let int_add_comm = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_add, a, y);
                    let ya = b.app2(c.int_add, y, a);
                    b.id(i, ay, ya)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            b.lam("a", i, |b| {
                let motive = b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_add, a, y);
                    let ya = b.app2(c.int_add, y, a);
                    b.id(i, ay, ya)
                });
                let h0 = {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    let za = b.app2(c.int_add, z, a);
                    b.sym(i, za, a, b.app1(int_add_zero_left, a))
                };
                let hs = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_add, a, x);
                    let xa = b.app2(c.int_add, x, a);
                    let ih_ty = b.id(i, ax, xa);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sx = b.app1(c.int_succ, x);
                        let asx = b.app2(c.int_add, a, sx);
                        let ax = b.app2(c.int_add, a, x);
                        let sax = b.app1(c.int_succ, ax);
                        let xa = b.app2(c.int_add, x, a);
                        let sxa = b.app1(c.int_succ, xa);
                        let sxa2 = b.app2(c.int_add, sx, a);
                        let succ_fn = b.c0(c.int_succ);
                        let e1 = b.app2(int_add_succ_right, a, x);
                        let e2 = b.cong(i, i, succ_fn, ax, xa, ih);
                        let e3 = b.sym(i, sxa2, sxa, b.app2(int_add_succ_left, x, a));
                        b.trans_chain(i, asx, &[(sax, e1), (sxa, e2), (sxa2, e3)])
                    })
                });
                let hp = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_add, a, x);
                    let xa = b.app2(c.int_add, x, a);
                    let ih_ty = b.id(i, ax, xa);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let px = b.app1(c.int_pred, x);
                        let apx = b.app2(c.int_add, a, px);
                        let ax = b.app2(c.int_add, a, x);
                        let pax = b.app1(c.int_pred, ax);
                        let xa = b.app2(c.int_add, x, a);
                        let pxa = b.app1(c.int_pred, xa);
                        let pxa2 = b.app2(c.int_add, px, a);
                        let pred_fn = b.c0(c.int_pred);
                        let e1 = b.app2(int_add_pred_right, a, x);
                        let e2 = b.cong(i, i, pred_fn, ax, xa, ih);
                        let e3 = b.sym(i, pxa2, pxa, b.app2(int_add_pred_left, x, a));
                        b.trans_chain(i, apx, &[(pax, e1), (pxa, e2), (pxa2, e3)])
                    })
                });
                b.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 11. int_add_assoc : Π(a y z : Int). Id Int (int_add (int_add a y) z) (int_add a (int_add y z))
    let int_add_assoc = push_def(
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
                        let lhs = b.app2(c.int_add, ay, z);
                        let yz = b.app2(c.int_add, y, z);
                        let rhs = b.app2(c.int_add, a, yz);
                        b.id(i, lhs, rhs)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let motive = b.lam("z", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let z = b.var("z");
                        let ay = b.app2(c.int_add, a, y);
                        let lhs = b.app2(c.int_add, ay, z);
                        let yz = b.app2(c.int_add, y, z);
                        let rhs = b.app2(c.int_add, a, yz);
                        b.id(i, lhs, rhs)
                    });
                    let h0 = {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ay = b.app2(c.int_add, a, y);
                        b.refl(i, ay)
                    };
                    let hs = b.lam("x", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let x = b.var("x");
                        let ay = b.app2(c.int_add, a, y);
                        let ay_x = b.app2(c.int_add, ay, x);
                        let yx = b.app2(c.int_add, y, x);
                        let a_yx = b.app2(c.int_add, a, yx);
                        let ih_ty = b.id(i, ay_x, a_yx);
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let sx = b.app1(c.int_succ, x);
                            let ay = b.app2(c.int_add, a, y);
                            let lhs = b.app2(c.int_add, ay, sx);
                            let ay_x = b.app2(c.int_add, ay, x);
                            let s_ay_x = b.app1(c.int_succ, ay_x);
                            let yx = b.app2(c.int_add, y, x);
                            let a_yx = b.app2(c.int_add, a, yx);
                            let s_a_yx = b.app1(c.int_succ, a_yx);
                            let syx = b.app1(c.int_succ, yx);
                            let a_syx = b.app2(c.int_add, a, syx);
                            let ysx = b.app2(c.int_add, y, sx);
                            let rhs = b.app2(c.int_add, a, ysx);
                            let succ_fn = b.c0(c.int_succ);
                            let add_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_add, a, w)
                            });
                            let e1 = b.app2(int_add_succ_right, ay, x);
                            let e2 = b.cong(i, i, succ_fn, ay_x, a_yx, ih);
                            let e3 = b.sym(i, a_syx, s_a_yx, b.app2(int_add_succ_right, a, yx));
                            let e4 = b.cong(
                                i,
                                i,
                                add_a,
                                syx,
                                ysx,
                                b.sym(i, ysx, syx, b.app2(int_add_succ_right, y, x)),
                            );
                            b.trans_chain(
                                i,
                                lhs,
                                &[(s_ay_x, e1), (s_a_yx, e2), (a_syx, e3), (rhs, e4)],
                            )
                        })
                    });
                    let hp = b.lam("x", i, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let x = b.var("x");
                        let ay = b.app2(c.int_add, a, y);
                        let ay_x = b.app2(c.int_add, ay, x);
                        let yx = b.app2(c.int_add, y, x);
                        let a_yx = b.app2(c.int_add, a, yx);
                        let ih_ty = b.id(i, ay_x, a_yx);
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let px = b.app1(c.int_pred, x);
                            let ay = b.app2(c.int_add, a, y);
                            let lhs = b.app2(c.int_add, ay, px);
                            let ay_x = b.app2(c.int_add, ay, x);
                            let p_ay_x = b.app1(c.int_pred, ay_x);
                            let yx = b.app2(c.int_add, y, x);
                            let a_yx = b.app2(c.int_add, a, yx);
                            let p_a_yx = b.app1(c.int_pred, a_yx);
                            let pyx = b.app1(c.int_pred, yx);
                            let a_pyx = b.app2(c.int_add, a, pyx);
                            let ypx = b.app2(c.int_add, y, px);
                            let rhs = b.app2(c.int_add, a, ypx);
                            let pred_fn = b.c0(c.int_pred);
                            let add_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_add, a, w)
                            });
                            let e1 = b.app2(int_add_pred_right, ay, x);
                            let e2 = b.cong(i, i, pred_fn, ay_x, a_yx, ih);
                            let e3 = b.sym(i, a_pyx, p_a_yx, b.app2(int_add_pred_right, a, yx));
                            let e4 = b.cong(
                                i,
                                i,
                                add_a,
                                pyx,
                                ypx,
                                b.sym(i, ypx, pyx, b.app2(int_add_pred_right, y, x)),
                            );
                            b.trans_chain(
                                i,
                                lhs,
                                &[(p_ay_x, e1), (p_a_yx, e2), (a_pyx, e3), (rhs, e4)],
                            )
                        })
                    });
                    b.apps(ind, &[motive, h0, hs, hp])
                })
            })
        },
    )?;

    // 12. int_neg_succ : Π(x : Int). Id Int (int_neg (int_succ x)) (int_pred (int_neg x))
    let int_neg_succ = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let sx = b.app1(c.int_succ, x);
                let lhs = b.app1(c.int_neg, sx);
                let nx = b.app1(c.int_neg, x);
                let rhs = b.app1(c.int_pred, nx);
                b.id(i, lhs, rhs)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("y", i, |b| {
                let y = b.var("y");
                let sy = b.app1(c.int_succ, y);
                let lhs = b.app1(c.int_neg, sy);
                let ny = b.app1(c.int_neg, y);
                let rhs = b.app1(c.int_pred, ny);
                b.id(i, lhs, rhs)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_nonneg, j);
                    let snj = b.app1(c.int_succ, nj);
                    let lhs = b.app1(c.int_neg, snj);
                    let nnj = b.app1(c.int_neg, nj);
                    let rhs = b.app1(c.int_pred, nnj);
                    b.id(i, lhs, rhs)
                });
                let z = {
                    let m1 = b.c0(c.int_neg_one);
                    b.refl(i, m1)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    let snm = b.app1(c.int_succ, nm);
                    let lhs = b.app1(c.int_neg, snm);
                    let nnm = b.app1(c.int_neg, nm);
                    let rhs = b.app1(c.int_pred, nnm);
                    let ih_ty = b.id(i, lhs, rhs);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_negsucc, sm);
                        b.refl(i, nsm)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_negsucc, j);
                    let snj = b.app1(c.int_succ, nj);
                    let lhs = b.app1(c.int_neg, snj);
                    let nnj = b.app1(c.int_neg, nj);
                    let rhs = b.app1(c.int_pred, nnj);
                    b.id(i, lhs, rhs)
                });
                let z = {
                    let iz = b.c0(c.int_zero);
                    b.refl(i, iz)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_negsucc, m);
                    let snm = b.app1(c.int_succ, nm);
                    let lhs = b.app1(c.int_neg, snm);
                    let nnm = b.app1(c.int_neg, nm);
                    let rhs = b.app1(c.int_pred, nnm);
                    let ih_ty = b.id(i, lhs, rhs);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_nonneg, sm);
                        b.refl(i, nsm)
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

    // 13. int_neg_pred : Π(x : Int). Id Int (int_neg (int_pred x)) (int_succ (int_neg x))
    let int_neg_pred = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let px = b.app1(c.int_pred, x);
                let lhs = b.app1(c.int_neg, px);
                let nx = b.app1(c.int_neg, x);
                let rhs = b.app1(c.int_succ, nx);
                b.id(i, lhs, rhs)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("y", i, |b| {
                let y = b.var("y");
                let py = b.app1(c.int_pred, y);
                let lhs = b.app1(c.int_neg, py);
                let ny = b.app1(c.int_neg, y);
                let rhs = b.app1(c.int_succ, ny);
                b.id(i, lhs, rhs)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_nonneg, j);
                    let pnj = b.app1(c.int_pred, nj);
                    let lhs = b.app1(c.int_neg, pnj);
                    let nnj = b.app1(c.int_neg, nj);
                    let rhs = b.app1(c.int_succ, nnj);
                    b.id(i, lhs, rhs)
                });
                let z = {
                    let one = b.c0(c.int_one);
                    b.refl(i, one)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    let pnm = b.app1(c.int_pred, nm);
                    let lhs = b.app1(c.int_neg, pnm);
                    let nnm = b.app1(c.int_neg, nm);
                    let rhs = b.app1(c.int_succ, nnm);
                    let ih_ty = b.id(i, lhs, rhs);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        // Need NonNeg m -> int_neg (NonNeg m) = int_succ (NegSucc m): both match on m!
                        let nmotive2 = b.lam("r", n, |b| {
                            let r = b.var("r");
                            let nr = b.app1(c.int_nonneg, r);
                            let nnr = b.app1(c.int_neg, nr);
                            let nsr = b.app1(c.int_negsucc, r);
                            let snsr = b.app1(c.int_succ, nsr);
                            b.id(i, nnr, snsr)
                        });
                        let z2 = {
                            let iz = b.c0(c.int_zero);
                            b.refl(i, iz)
                        };
                        let s2 = b.lam("q", n, |b| {
                            let q = b.var("q");
                            let nq = b.app1(c.int_nonneg, q);
                            let nnq = b.app1(c.int_neg, nq);
                            let nsq = b.app1(c.int_negsucc, q);
                            let snsq = b.app1(c.int_succ, nsq);
                            let ih2_ty = b.id(i, nnq, snsq);
                            b.lam("_ih2", ih2_ty, |b| {
                                let q = b.var("q");
                                let nsq = b.app1(c.int_negsucc, q);
                                b.refl(i, nsq)
                            })
                        });
                        b.apps(nrec, &[nmotive2, z2, s2, m])
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let ssk = b.app1(c.nat_succ, sk);
                let nssk = b.app1(c.int_nonneg, ssk);
                b.refl(i, nssk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg, negsucc, x])
            })
        },
    )?;

    // 14. int_neg_neg : Π(x : Int). Id Int (int_neg (int_neg x)) x
    let int_neg_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let nnx = b.app1(c.int_neg, nx);
                b.id(i, nnx, x)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            let imotive = b.lam("y", i, |b| {
                let y = b.var("y");
                let ny = b.app1(c.int_neg, y);
                let nny = b.app1(c.int_neg, ny);
                b.id(i, nny, y)
            });
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nj = b.app1(c.int_nonneg, j);
                    let nnj = b.app1(c.int_neg, nj);
                    let nnnj = b.app1(c.int_neg, nnj);
                    b.id(i, nnnj, nj)
                });
                let z = {
                    let iz = b.c0(c.int_zero);
                    b.refl(i, iz)
                };
                let s = b.lam("m", n, |b| {
                    let m = b.var("m");
                    let nm = b.app1(c.int_nonneg, m);
                    let nnm = b.app1(c.int_neg, nm);
                    let nnnm = b.app1(c.int_neg, nnm);
                    let ih_ty = b.id(i, nnnm, nm);
                    b.lam("_ih", ih_ty, |b| {
                        let m = b.var("m");
                        let sm = b.app1(c.nat_succ, m);
                        let nsm = b.app1(c.int_nonneg, sm);
                        b.refl(i, nsm)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let nk = b.app1(c.int_negsucc, k);
                b.refl(i, nk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg, negsucc, x])
            })
        },
    )?;

    // 15. int_add_neg_right : Π(x : Int). Id Int (int_add x (int_neg x)) int_zero
    let int_add_neg_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let s = b.app2(c.int_add, x, nx);
                let z = b.c0(c.int_zero);
                b.id(i, s, z)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            let motive = b.lam("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let s = b.app2(c.int_add, x, nx);
                let z = b.c0(c.int_zero);
                b.id(i, s, z)
            });
            let h0 = {
                let z = b.c0(c.int_zero);
                b.refl(i, z)
            };
            let hs = b.lam("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let s = b.app2(c.int_add, x, nx);
                let z = b.c0(c.int_zero);
                let ih_ty = b.id(i, s, z);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let sx = b.app1(c.int_succ, x);
                    let nsx = b.app1(c.int_neg, sx);
                    let nx = b.app1(c.int_neg, x);
                    let pnx = b.app1(c.int_pred, nx);
                    let lhs = b.app2(c.int_add, sx, nsx);
                    let m1 = b.app2(c.int_add, sx, pnx);
                    let sx_nx = b.app2(c.int_add, sx, nx);
                    let m2 = b.app1(c.int_pred, sx_nx);
                    let x_nx = b.app2(c.int_add, x, nx);
                    let s_x_nx = b.app1(c.int_succ, x_nx);
                    let m3 = b.app1(c.int_pred, s_x_nx);
                    let z = b.c0(c.int_zero);
                    let add_sx = b.lam("_w", i, |b| {
                        let sx = b.app1(c.int_succ, b.var("x"));
                        let w = b.var("_w");
                        b.app2(c.int_add, sx, w)
                    });
                    let pred_fn = b.c0(c.int_pred);
                    let e1 = b.cong(i, i, add_sx, nsx, pnx, b.app1(int_neg_succ, x));
                    let e2 = b.app2(int_add_pred_right, sx, nx);
                    let e3 = b.cong(
                        i,
                        i,
                        pred_fn,
                        sx_nx,
                        s_x_nx,
                        b.app2(int_add_succ_left, x, nx),
                    );
                    let e4 = b.app1(int_pred_succ, x_nx);
                    b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (x_nx, e4), (z, ih)])
                })
            });
            let hp = b.lam("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let s = b.app2(c.int_add, x, nx);
                let z = b.c0(c.int_zero);
                let ih_ty = b.id(i, s, z);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let px = b.app1(c.int_pred, x);
                    let npx = b.app1(c.int_neg, px);
                    let nx = b.app1(c.int_neg, x);
                    let snx = b.app1(c.int_succ, nx);
                    let lhs = b.app2(c.int_add, px, npx);
                    let m1 = b.app2(c.int_add, px, snx);
                    let px_nx = b.app2(c.int_add, px, nx);
                    let m2 = b.app1(c.int_succ, px_nx);
                    let x_nx = b.app2(c.int_add, x, nx);
                    let p_x_nx = b.app1(c.int_pred, x_nx);
                    let m3 = b.app1(c.int_succ, p_x_nx);
                    let z = b.c0(c.int_zero);
                    let add_px = b.lam("_w", i, |b| {
                        let px = b.app1(c.int_pred, b.var("x"));
                        let w = b.var("_w");
                        b.app2(c.int_add, px, w)
                    });
                    let succ_fn = b.c0(c.int_succ);
                    let e1 = b.cong(i, i, add_px, npx, snx, b.app1(int_neg_pred, x));
                    let e2 = b.app2(int_add_succ_right, px, nx);
                    let e3 = b.cong(
                        i,
                        i,
                        succ_fn,
                        px_nx,
                        p_x_nx,
                        b.app2(int_add_pred_left, x, nx),
                    );
                    let e4 = b.app1(int_succ_pred, x_nx);
                    b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (x_nx, e4), (z, ih)])
                })
            });
            b.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 16. int_add_neg_left : Π(x : Int). Id Int (int_add (int_neg x) x) int_zero
    let int_add_neg_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let s = b.app2(c.int_add, nx, x);
                let z = b.c0(c.int_zero);
                b.id(i, s, z)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                let x = b.var("x");
                let nx = b.app1(c.int_neg, x);
                let lhs = b.app2(c.int_add, nx, x);
                let mid = b.app2(c.int_add, x, nx);
                let z = b.c0(c.int_zero);
                let e1 = b.app2(int_add_comm, nx, x);
                let e2 = b.app1(int_add_neg_right, x);
                b.trans(i, lhs, mid, z, e1, e2)
            })
        },
    )?;

    // 17. int_neg_add : Π(a y : Int). Id Int (int_neg (int_add a y)) (int_add (int_neg a) (int_neg y))
    let int_neg_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_add, a, y);
                    let lhs = b.app1(c.int_neg, ay);
                    let na = b.app1(c.int_neg, a);
                    let ny = b.app1(c.int_neg, y);
                    let rhs = b.app2(c.int_add, na, ny);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let ind = b.c0(int_step_ind);
            b.lam("a", i, |b| {
                let motive = b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.int_add, a, y);
                    let lhs = b.app1(c.int_neg, ay);
                    let na = b.app1(c.int_neg, a);
                    let ny = b.app1(c.int_neg, y);
                    let rhs = b.app2(c.int_add, na, ny);
                    b.id(i, lhs, rhs)
                });
                let h0 = {
                    let a = b.var("a");
                    let na = b.app1(c.int_neg, a);
                    b.refl(i, na)
                };
                let hs = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_add, a, x);
                    let lhs = b.app1(c.int_neg, ax);
                    let na = b.app1(c.int_neg, a);
                    let nx = b.app1(c.int_neg, x);
                    let rhs = b.app2(c.int_add, na, nx);
                    let ih_ty = b.id(i, lhs, rhs);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let sx = b.app1(c.int_succ, x);
                        let asx = b.app2(c.int_add, a, sx);
                        let lhs = b.app1(c.int_neg, asx);
                        let ax = b.app2(c.int_add, a, x);
                        let sax = b.app1(c.int_succ, ax);
                        let m1 = b.app1(c.int_neg, sax);
                        let nax = b.app1(c.int_neg, ax);
                        let m2 = b.app1(c.int_pred, nax);
                        let na = b.app1(c.int_neg, a);
                        let nx = b.app1(c.int_neg, x);
                        let nanx = b.app2(c.int_add, na, nx);
                        let m3 = b.app1(c.int_pred, nanx);
                        let pnx = b.app1(c.int_pred, nx);
                        let m4 = b.app2(c.int_add, na, pnx);
                        let nsx = b.app1(c.int_neg, sx);
                        let rhs = b.app2(c.int_add, na, nsx);
                        let neg_fn = b.c0(c.int_neg);
                        let pred_fn = b.c0(c.int_pred);
                        let add_na = b.lam("_w", i, |b| {
                            let na = b.app1(c.int_neg, b.var("a"));
                            let w = b.var("_w");
                            b.app2(c.int_add, na, w)
                        });
                        let e1 = b.cong(i, i, neg_fn, asx, sax, b.app2(int_add_succ_right, a, x));
                        let e2 = b.app1(int_neg_succ, ax);
                        let e3 = b.cong(i, i, pred_fn, nax, nanx, ih);
                        let e4 = b.sym(i, m4, m3, b.app2(int_add_pred_right, na, nx));
                        let e5 = b.cong(
                            i,
                            i,
                            add_na,
                            pnx,
                            nsx,
                            b.sym(i, nsx, pnx, b.app1(int_neg_succ, x)),
                        );
                        b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)])
                    })
                });
                let hp = b.lam("x", i, |b| {
                    let a = b.var("a");
                    let x = b.var("x");
                    let ax = b.app2(c.int_add, a, x);
                    let lhs = b.app1(c.int_neg, ax);
                    let na = b.app1(c.int_neg, a);
                    let nx = b.app1(c.int_neg, x);
                    let rhs = b.app2(c.int_add, na, nx);
                    let ih_ty = b.id(i, lhs, rhs);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let x = b.var("x");
                        let ih = b.var("ih");
                        let px = b.app1(c.int_pred, x);
                        let apx = b.app2(c.int_add, a, px);
                        let lhs = b.app1(c.int_neg, apx);
                        let ax = b.app2(c.int_add, a, x);
                        let pax = b.app1(c.int_pred, ax);
                        let m1 = b.app1(c.int_neg, pax);
                        let nax = b.app1(c.int_neg, ax);
                        let m2 = b.app1(c.int_succ, nax);
                        let na = b.app1(c.int_neg, a);
                        let nx = b.app1(c.int_neg, x);
                        let nanx = b.app2(c.int_add, na, nx);
                        let m3 = b.app1(c.int_succ, nanx);
                        let snx = b.app1(c.int_succ, nx);
                        let m4 = b.app2(c.int_add, na, snx);
                        let npx = b.app1(c.int_neg, px);
                        let rhs = b.app2(c.int_add, na, npx);
                        let neg_fn = b.c0(c.int_neg);
                        let succ_fn = b.c0(c.int_succ);
                        let add_na = b.lam("_w", i, |b| {
                            let na = b.app1(c.int_neg, b.var("a"));
                            let w = b.var("_w");
                            b.app2(c.int_add, na, w)
                        });
                        let e1 = b.cong(i, i, neg_fn, apx, pax, b.app2(int_add_pred_right, a, x));
                        let e2 = b.app1(int_neg_pred, ax);
                        let e3 = b.cong(i, i, succ_fn, nax, nanx, ih);
                        let e4 = b.sym(i, m4, m3, b.app2(int_add_succ_right, na, nx));
                        let e5 = b.cong(
                            i,
                            i,
                            add_na,
                            snx,
                            npx,
                            b.sym(i, npx, snx, b.app1(int_neg_pred, x)),
                        );
                        b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (rhs, e5)])
                    })
                });
                b.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 18. int_sub_zero : Π(a : Int). Id Int (int_sub a int_zero) a
    let int_sub_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                let s = b.app2(c.int_sub, a, z);
                b.id(i, s, a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                b.refl(i, a)
            })
        },
    )?;

    // 19. int_sub_self_zero : Π(a : Int). Id Int (int_sub a a) int_zero
    let int_sub_self_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let s = b.app2(c.int_sub, a, a);
                let z = b.c0(c.int_zero);
                b.id(i, s, z)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                b.app1(int_add_neg_right, a)
            })
        },
    )?;

    // 20. int_add_cancel_sub : Π(a y : Int). Id Int (int_add (int_sub a y) y) a
    let int_add_cancel_sub = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sub = b.app2(c.int_sub, a, y);
                    let lhs = b.app2(c.int_add, sub, y);
                    b.id(i, lhs, a)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ny = b.app1(c.int_neg, y);
                    let sub = b.app2(c.int_add, a, ny);
                    let lhs = b.app2(c.int_add, sub, y);
                    let nyy = b.app2(c.int_add, ny, y);
                    let m1 = b.app2(c.int_add, a, nyy);
                    let z = b.c0(c.int_zero);
                    let m2 = b.app2(c.int_add, a, z);
                    let add_a = b.lam("_w", i, |b| {
                        let a = b.var("a");
                        let w = b.var("_w");
                        b.app2(c.int_add, a, w)
                    });
                    let e1 = b.apps(b.c0(int_add_assoc), &[a, ny, y]);
                    let e2 = b.cong(i, i, add_a, nyy, z, b.app1(int_add_neg_left, y));
                    let e3 = b.app1(int_add_zero_right, a);
                    b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (a, e3)])
                })
            })
        },
    )?;

    // 21. int_add_right_inv : Π(a y z : Int). Id Int (int_add a y) z -> Id Int a (int_sub z y)
    let int_add_right_inv = push_def(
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
                        let eq = b.id(i, ay, z);
                        let sub = b.app2(c.int_sub, z, y);
                        let concl = b.id(i, a, sub);
                        b.arrow(eq, concl)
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
                        let eq_ty = b.id(i, ay, z);
                        b.lam("h", eq_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let h = b.var("h");
                            let ay = b.app2(c.int_add, a, y);
                            let ny = b.app1(c.int_neg, y);
                            let yny = b.app2(c.int_add, y, ny);
                            let zero = b.c0(c.int_zero);
                            let a0 = b.app2(c.int_add, a, zero);
                            let a_yny = b.app2(c.int_add, a, yny);
                            let ay_ny = b.app2(c.int_add, ay, ny);
                            let z_ny = b.app2(c.int_add, z, ny);
                            let add_a = b.lam("_w", i, |b| {
                                let a = b.var("a");
                                let w = b.var("_w");
                                b.app2(c.int_add, a, w)
                            });
                            let add_ny = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let ny = b.app1(c.int_neg, b.var("y"));
                                b.app2(c.int_add, w, ny)
                            });
                            let e1 = b.sym(i, a0, a, b.app1(int_add_zero_right, a));
                            let e2 = b.cong(
                                i,
                                i,
                                add_a,
                                zero,
                                yny,
                                b.sym(i, yny, zero, b.app1(int_add_neg_right, y)),
                            );
                            let e3 =
                                b.sym(i, ay_ny, a_yny, b.apps(b.c0(int_add_assoc), &[a, y, ny]));
                            let e4 = b.cong(i, i, add_ny, ay, z, h);
                            b.trans_chain(i, a, &[(a0, e1), (a_yny, e2), (ay_ny, e3), (z_ny, e4)])
                        })
                    })
                })
            })
        },
    )?;

    // 22. int_sub_right_inv : Π(a y z : Int). Id Int (int_sub a y) z -> Id Int a (int_add z y)
    let int_sub_right_inv = push_def(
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
                        let sub = b.app2(c.int_sub, a, y);
                        let eq = b.id(i, sub, z);
                        let add = b.app2(c.int_add, z, y);
                        let concl = b.id(i, a, add);
                        b.arrow(eq, concl)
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
                        let sub = b.app2(c.int_sub, a, y);
                        let eq_ty = b.id(i, sub, z);
                        b.lam("h", eq_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let z = b.var("z");
                            let h = b.var("h");
                            let sub = b.app2(c.int_sub, a, y);
                            let sub_y = b.app2(c.int_add, sub, y);
                            let z_y = b.app2(c.int_add, z, y);
                            let add_y = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let y = b.var("y");
                                b.app2(c.int_add, w, y)
                            });
                            let e1 = b.sym(i, sub_y, a, b.app2(int_add_cancel_sub, a, y));
                            let e2 = b.cong(i, i, add_y, sub, z, h);
                            b.trans(i, a, sub_y, z_y, e1, e2)
                        })
                    })
                })
            })
        },
    )?;

    // 23. int_add_nonneg_add : Π(m k : Nat). Id Int (int_add (NonNeg m) (NonNeg k)) (NonNeg (nat_add m k))
    let int_add_nonneg_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.pi("m", n, |b| {
                b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    let nm = b.app1(c.int_nonneg, m);
                    let nk = b.app1(c.int_nonneg, k);
                    let lhs = b.app2(c.int_add, nm, nk);
                    let mk = b.app2(c.nat_add, m, k);
                    let rhs = b.app1(c.int_nonneg, mk);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("m", n, |b| {
                let m = b.var("m");
                let motive = b.lam("j", n, |b| {
                    b.pi("k", n, |b| {
                        let j = b.var("j");
                        let k = b.var("k");
                        let nj = b.app1(c.int_nonneg, j);
                        let nk = b.app1(c.int_nonneg, k);
                        let lhs = b.app2(c.int_add, nj, nk);
                        let jk = b.app2(c.nat_add, j, k);
                        let rhs = b.app1(c.int_nonneg, jk);
                        b.id(i, lhs, rhs)
                    })
                });
                let z = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let nk = b.app1(c.int_nonneg, k);
                    b.app1(int_add_zero_left, nk)
                });
                let s = b.lam("j", n, |b| {
                    let ih_ty = b.pi("k", n, |b| {
                        let j = b.var("j");
                        let k = b.var("k");
                        let nj = b.app1(c.int_nonneg, j);
                        let nk = b.app1(c.int_nonneg, k);
                        let lhs = b.app2(c.int_add, nj, nk);
                        let jk = b.app2(c.nat_add, j, k);
                        let rhs = b.app1(c.int_nonneg, jk);
                        b.id(i, lhs, rhs)
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("k", n, |b| {
                            let j = b.var("j");
                            let ih = b.var("ih");
                            let k = b.var("k");
                            let nj = b.app1(c.int_nonneg, j);
                            let nk = b.app1(c.int_nonneg, k);
                            let sj = b.app1(c.nat_succ, j);
                            let nsj = b.app1(c.int_nonneg, sj);
                            let lhs = b.app2(c.int_add, nsj, nk);
                            let nj_nk = b.app2(c.int_add, nj, nk);
                            let mid = b.app1(c.int_succ, nj_nk);
                            let jk = b.app2(c.nat_add, j, k);
                            let njk = b.app1(c.int_nonneg, jk);
                            let rhs = b.app1(c.int_succ, njk);
                            let succ_fn = b.c0(c.int_succ);
                            let e1 = b.app2(int_add_succ_left, nj, nk);
                            let ih_k = b.apps(ih, &[k]);
                            let e2 = b.cong(i, i, succ_fn, nj_nk, njk, ih_k);
                            b.trans(i, lhs, mid, rhs, e1, e2)
                        })
                    })
                });
                b.apps(nrec, &[motive, z, s, m])
            })
        },
    )?;

    // 24. int_nonneg_succ_ne_zero : Π(k : Nat). Id Int (NonNeg (Succ k)) int_zero -> Empty
    let int_nonneg_succ_ne_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let empty = b.empty();
            b.pi("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let nsk = b.app1(c.int_nonneg, sk);
                let z = b.c0(c.int_zero);
                let eq = b.id(i, nsk, z);
                b.arrow(eq, empty)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let empty = b.empty();
            let box_empty = b.boxed(empty);
            let two = b.two();
            let t0 = b.type_n(0);
            let irec1 = b.c_level(c.int_rec, 1);
            let nrec1 = b.c_level(c.nat_rec, 1);
            // disc : Int -> Type 0
            //   NonNeg Zero => Two
            //   NonNeg (Succ _) => Box Empty
            //   NegSucc _ => Box Empty
            let disc = b.lam("x", i, |b| {
                let x = b.var("x");
                let imotive = b.lam("_", i, |_| t0);
                let nonneg = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let nmotive = b.lam("_", n, |_| t0);
                    let ns = b.lam("_m", n, |b| b.lam("_ih", t0, |_| box_empty));
                    b.apps(nrec1, &[nmotive, two, ns, j])
                });
                let negsucc = b.lam("_j", n, |_| box_empty);
                b.apps(irec1, &[imotive, nonneg, negsucc, x])
            });
            b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let nsk = b.app1(c.int_nonneg, sk);
                let z = b.c0(c.int_zero);
                let eq_ty = b.id(i, nsk, z);
                b.lam("h", eq_ty, |b| {
                    let k = b.var("k");
                    let h = b.var("h");
                    let sk = b.app1(c.nat_succ, k);
                    let nsk = b.app1(c.int_nonneg, sk);
                    let z = b.c0(c.int_zero);
                    let inv = b.sym(i, nsk, z, h);
                    let witness = b.two_zero();
                    let boxed_e = b.transport(i, disc, z, nsk, inv, witness);
                    let unbox_motive = b.lam("_b", box_empty, |_| empty);
                    let unbox_body = b.lam("e", empty, |b| b.var("e"));
                    b.box_elim(unbox_motive, unbox_body, boxed_e)
                })
            })
        },
    )?;

    // 25. int_add_nonneg_succ_ne_self : Π(a : Int) (k : Nat). Id Int (int_add a (NonNeg (Succ k))) a -> Empty
    let int_add_nonneg_succ_ne_self = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let empty = b.empty();
            b.pi("a", i, |b| {
                b.pi("k", n, |b| {
                    let a = b.var("a");
                    let k = b.var("k");
                    let sk = b.app1(c.nat_succ, k);
                    let nsk = b.app1(c.int_nonneg, sk);
                    let lhs = b.app2(c.int_add, a, nsk);
                    let eq = b.id(i, lhs, a);
                    b.arrow(eq, empty)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    let a = b.var("a");
                    let k = b.var("k");
                    let sk = b.app1(c.nat_succ, k);
                    let nsk = b.app1(c.int_nonneg, sk);
                    let lhs = b.app2(c.int_add, a, nsk);
                    let eq_ty = b.id(i, lhs, a);
                    b.lam("h", eq_ty, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let h = b.var("h");
                        let sk = b.app1(c.nat_succ, k);
                        let nsk = b.app1(c.int_nonneg, sk);
                        let a_nsk = b.app2(c.int_add, a, nsk);
                        let nsk_a = b.app2(c.int_add, nsk, a);
                        let a_sub_a = b.app2(c.int_sub, a, a);
                        let z = b.c0(c.int_zero);
                        // nsk + a = a + nsk = a => nsk = a - a = 0
                        let comm = b.app2(int_add_comm, nsk, a);
                        let nsk_a_eq_a = b.trans(i, nsk_a, a_nsk, a, comm, h);
                        let nsk_eq_sub = b.apps(b.c0(int_add_right_inv), &[nsk, a, a, nsk_a_eq_a]);
                        let sub_eq_z = b.app1(int_sub_self_zero, a);
                        let nsk_eq_z = b.trans(i, nsk, a_sub_a, z, nsk_eq_sub, sub_eq_z);
                        b.app2(int_nonneg_succ_ne_zero, k, nsk_eq_z)
                    })
                })
            })
        },
    )?;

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
        int_negate_order,
        int_divisor_case_split,
    })
}

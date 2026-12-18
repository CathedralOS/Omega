// Emits checked successor/predecessor, step-induction, and additive group laws over `IntegerCore`.

use super::*;

pub(super) struct GroupLaws {
    // Successor/predecessor roundtrips and bidirectional induction
    pub(super) int_succ_pred: u32, // succ (pred x) = x
    pub(super) int_pred_succ: u32, // pred (succ x) = x
    pub(super) int_step_ind: u32,  // two-sided induction from 0 via succ and pred

    // Additive abelian group and subtraction laws
    pub(super) int_add_zero_right: u32,
    pub(super) int_add_succ_right: u32,
    pub(super) int_add_pred_right: u32,
    pub(super) int_add_zero_left: u32,
    pub(super) int_add_succ_left: u32,
    pub(super) int_add_pred_left: u32,
    pub(super) int_add_comm: u32,
    pub(super) int_add_assoc: u32,
    pub(super) int_neg_succ: u32,
    pub(super) int_neg_pred: u32,
    pub(super) int_neg_neg: u32,
    pub(super) int_add_neg_right: u32,
    pub(super) int_add_neg_left: u32,
    pub(super) int_neg_add: u32,
    pub(super) int_sub_zero: u32,
    pub(super) int_sub_self_zero: u32,
    pub(super) int_add_cancel_sub: u32,
    pub(super) int_add_right_inv: u32,
    pub(super) int_sub_right_inv: u32,

    // Non-negative witness discrimination used by irreflexivity and antisymmetry
    pub(super) int_add_nonneg_add: u32, // NonNeg m + NonNeg k = NonNeg (m + k)
    pub(super) int_nonneg_succ_ne_zero: u32, // NonNeg (Succ k) = 0 -> Empty
    pub(super) int_add_nonneg_succ_ne_self: u32, // a + NonNeg (Succ k) = a -> Empty
}

pub(super) fn emit_group_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<GroupLaws> {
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
    Some(GroupLaws {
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
    })
}

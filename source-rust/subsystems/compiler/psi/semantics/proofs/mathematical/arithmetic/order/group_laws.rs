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
    core: IntegerCore,
) -> Option<GroupLaws> {
    // Helper closure-style macros aren't needed; each theorem is short and explicit.

    // 1. int_succ_pred : Π(x : Int). Id Int (int_succ (int_pred x)) x
    let int_succ_pred = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let px = builder.app1(core.int_pred, value_term);
                let spx = builder.app1(core.int_succ, px);
                builder.id(int_type, spx, value_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let py = builder.app1(core.int_pred, right_term);
                let spy = builder.app1(core.int_succ, py);
                builder.id(int_type, spy, right_term)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_nonneg, inner_nat);
                    let pred_term = builder.app1(core.int_pred, nj);
                    let sp = builder.app1(core.int_succ, pred_term);
                    builder.id(int_type, sp, nj)
                });
                let int_zero_term = {
                    let iz = builder.c0(core.int_zero);
                    builder.refl(int_type, iz)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let pm = builder.app1(core.int_pred, nm);
                    let spm = builder.app1(core.int_succ, pm);
                    let ih_ty = builder.id(int_type, spm, nm);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_nonneg, sm);
                        builder.refl(int_type, nsm)
                    })
                });
                builder.apps(nrec, &[nmotive, int_zero_term, succ_case, step_nat])
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nk = builder.app1(core.int_negsucc, step_nat);
                builder.refl(int_type, nk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 2. int_pred_succ : Π(x : Int). Id Int (int_pred (int_succ x)) x
    let int_pred_succ = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let sx = builder.app1(core.int_succ, value_term);
                let psx = builder.app1(core.int_pred, sx);
                builder.id(int_type, psx, value_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let sy = builder.app1(core.int_succ, right_term);
                let psy = builder.app1(core.int_pred, sy);
                builder.id(int_type, psy, right_term)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nk = builder.app1(core.int_nonneg, step_nat);
                builder.refl(int_type, nk)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_negsucc, inner_nat);
                    let succ_neg_inner = builder.app1(core.int_succ, nj);
                    let ps = builder.app1(core.int_pred, succ_neg_inner);
                    builder.id(int_type, ps, nj)
                });
                let neg_one_term = {
                    let m1 = builder.c0(core.int_neg_one);
                    builder.refl(int_type, m1)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_negsucc, magnitude);
                    let sm = builder.app1(core.int_succ, nm);
                    let psm = builder.app1(core.int_pred, sm);
                    let ih_ty = builder.id(int_type, psm, nm);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_negsucc, sm);
                        builder.refl(int_type, nsm)
                    })
                });
                builder.apps(nrec, &[nmotive, neg_one_term, succ_case, step_nat])
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 3. int_step_ind : Π(P : Int -> Type 0). P 0 -> (Π x. P x -> P (succ x)) -> (Π x. P x -> P (pred x)) -> Π x. P x
    let int_step_ind = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let t0 = builder.type_n(0);
            let p_ty = builder.arrow(int_type, t0);
            builder.pi("P", p_ty, |builder| {
                let predicate = builder.var("P");
                let int_zero_term = builder.c0(core.int_zero);
                let p0 = builder.apps(predicate, &[int_zero_term]);
                let step_s = builder.pi("x", int_type, |builder| {
                    let predicate = builder.var("P");
                    let value_term = builder.var("x");
                    let px = builder.apps(predicate, &[value_term]);
                    let sx = builder.app1(core.int_succ, value_term);
                    let psx = builder.apps(predicate, &[sx]);
                    builder.arrow(px, psx)
                });
                let step_p = builder.pi("x", int_type, |builder| {
                    let predicate = builder.var("P");
                    let value_term = builder.var("x");
                    let px = builder.apps(predicate, &[value_term]);
                    let rx = builder.app1(core.int_pred, value_term);
                    let prx = builder.apps(predicate, &[rx]);
                    builder.arrow(px, prx)
                });
                let concl = builder.pi("x", int_type, |builder| {
                    let predicate = builder.var("P");
                    let value_term = builder.var("x");
                    builder.apps(predicate, &[value_term])
                });
                let r1 = builder.arrow(step_p, concl);
                let r2 = builder.arrow(step_s, r1);
                builder.arrow(p0, r2)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let t0 = builder.type_n(0);
            let p_ty = builder.arrow(int_type, t0);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("P", p_ty, |builder| {
                let predicate = builder.var("P");
                let int_zero_term = builder.c0(core.int_zero);
                let p0_ty = builder.apps(predicate, &[int_zero_term]);
                builder.lam("h0", p0_ty, |builder| {
                    let step_s_ty = builder.pi("x", int_type, |builder| {
                        let predicate = builder.var("P");
                        let value_term = builder.var("x");
                        let px = builder.apps(predicate, &[value_term]);
                        let sx = builder.app1(core.int_succ, value_term);
                        let psx = builder.apps(predicate, &[sx]);
                        builder.arrow(px, psx)
                    });
                    builder.lam("hs", step_s_ty, |builder| {
                        let step_p_ty = builder.pi("x", int_type, |builder| {
                            let predicate = builder.var("P");
                            let value_term = builder.var("x");
                            let px = builder.apps(predicate, &[value_term]);
                            let rx = builder.app1(core.int_pred, value_term);
                            let prx = builder.apps(predicate, &[rx]);
                            builder.arrow(px, prx)
                        });
                        builder.lam("hp", step_p_ty, |builder| {
                            builder.lam("x", int_type, |builder| {
                                let predicate = builder.var("P");
                                let value_term = builder.var("x");
                                let nonneg = builder.lam("k", nat_type, |builder| {
                                    let step_nat = builder.var("k");
                                    let nm = builder.lam("j", nat_type, |builder| {
                                        let predicate = builder.var("P");
                                        let inner_nat = builder.var("j");
                                        let nj = builder.app1(core.int_nonneg, inner_nat);
                                        builder.apps(predicate, &[nj])
                                    });
                                    let h0 = builder.var("h0");
                                    let ns = builder.lam("m", nat_type, |builder| {
                                        let predicate = builder.var("P");
                                        let magnitude = builder.var("m");
                                        let nm = builder.app1(core.int_nonneg, magnitude);
                                        let ih_ty = builder.apps(predicate, &[nm]);
                                        builder.lam("ih", ih_ty, |builder| {
                                            let hs = builder.var("hs");
                                            let magnitude = builder.var("m");
                                            let nm = builder.app1(core.int_nonneg, magnitude);
                                            let ih = builder.var("ih");
                                            builder.apps(hs, &[nm, ih])
                                        })
                                    });
                                    builder.apps(nrec, &[nm, h0, ns, step_nat])
                                });
                                let negsucc = builder.lam("k", nat_type, |builder| {
                                    let step_nat = builder.var("k");
                                    let nm = builder.lam("j", nat_type, |builder| {
                                        let predicate = builder.var("P");
                                        let inner_nat = builder.var("j");
                                        let nj = builder.app1(core.int_negsucc, inner_nat);
                                        builder.apps(predicate, &[nj])
                                    });
                                    let hneg0 = {
                                        let hp = builder.var("hp");
                                        let iz = builder.c0(core.int_zero);
                                        let h0 = builder.var("h0");
                                        builder.apps(hp, &[iz, h0])
                                    };
                                    let ns = builder.lam("m", nat_type, |builder| {
                                        let predicate = builder.var("P");
                                        let magnitude = builder.var("m");
                                        let nm = builder.app1(core.int_negsucc, magnitude);
                                        let ih_ty = builder.apps(predicate, &[nm]);
                                        builder.lam("ih", ih_ty, |builder| {
                                            let hp = builder.var("hp");
                                            let magnitude = builder.var("m");
                                            let nm = builder.app1(core.int_negsucc, magnitude);
                                            let ih = builder.var("ih");
                                            builder.apps(hp, &[nm, ih])
                                        })
                                    });
                                    builder.apps(nrec, &[nm, hneg0, ns, step_nat])
                                });
                                builder.apps(irec, &[predicate, nonneg, negsucc, value_term])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let int_zero_term = builder.c0(core.int_zero);
                let sum_term = builder.app2(core.int_add, left_term, int_zero_term);
                builder.id(int_type, sum_term, left_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.refl(int_type, left_term)
            })
        },
    )?;

    // 5. int_add_succ_right : Π(a y : Int). Id Int (int_add a (int_succ y)) (int_succ (int_add a y))
    let int_add_succ_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sy = builder.app1(core.int_succ, right_term);
                    let lhs = builder.app2(core.int_add, left_term, sy);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let rhs = builder.app1(core.int_succ, ay);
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
                        let lhs = builder.app2(core.int_add, left_term, succ_third);
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let rhs = builder.app1(core.int_succ, az);
                        builder.id(int_type, lhs, rhs)
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let ak = builder.app2(core.int_add_nat, left_term, step_nat);
                        let sak = builder.app1(core.int_succ, ak);
                        builder.refl(int_type, sak)
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let nmotive = builder.lam("j", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let inner_nat = builder.var("j");
                            let nj = builder.app1(core.int_negsucc, inner_nat);
                            let snj = builder.app1(core.int_succ, nj);
                            let lhs = builder.app2(core.int_add, left_term, snj);
                            let anj = builder.app2(core.int_add, left_term, nj);
                            let rhs = builder.app1(core.int_succ, anj);
                            builder.id(int_type, lhs, rhs)
                        });
                        let zero_case = {
                            let left_term = builder.var("a");
                            let pa = builder.app1(core.int_pred, left_term);
                            let spa = builder.app1(core.int_succ, pa);
                            let eq = builder.app1(int_succ_pred, left_term);
                            builder.sym(int_type, spa, left_term, eq)
                        };
                        let succ_case = builder.lam("m", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let magnitude = builder.var("m");
                            let nm = builder.app1(core.int_negsucc, magnitude);
                            let snm = builder.app1(core.int_succ, nm);
                            let lhs = builder.app2(core.int_add, left_term, snm);
                            let anm = builder.app2(core.int_add, left_term, nm);
                            let rhs = builder.app1(core.int_succ, anm);
                            let ih_ty = builder.id(int_type, lhs, rhs);
                            builder.lam("_ih", ih_ty, |builder| {
                                let left_term = builder.var("a");
                                let magnitude = builder.var("m");
                                let sub = builder.app2(core.int_sub_nat, left_term, magnitude);
                                let psub = builder.app1(core.int_pred, sub);
                                let ppsub = builder.app1(core.int_pred, psub);
                                let sppsub = builder.app1(core.int_succ, ppsub);
                                let eq = builder.app1(int_succ_pred, psub);
                                builder.sym(int_type, sppsub, psub, eq)
                            })
                        });
                        builder.apps(nrec, &[nmotive, zero_case, succ_case, step_nat])
                    });
                    builder.apps(irec, &[imotive, nonneg, negsucc, right_term])
                })
            })
        },
    )?;

    // 6. int_add_pred_right : Π(a y : Int). Id Int (int_add a (int_pred y)) (int_pred (int_add a y))
    let int_add_pred_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let py = builder.app1(core.int_pred, right_term);
                    let lhs = builder.app2(core.int_add, left_term, py);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let rhs = builder.app1(core.int_pred, ay);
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
                        let pz = builder.app1(core.int_pred, third_term);
                        let lhs = builder.app2(core.int_add, left_term, pz);
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let rhs = builder.app1(core.int_pred, az);
                        builder.id(int_type, lhs, rhs)
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let step_nat = builder.var("k");
                        let nmotive = builder.lam("j", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let inner_nat = builder.var("j");
                            let nj = builder.app1(core.int_nonneg, inner_nat);
                            let pnj = builder.app1(core.int_pred, nj);
                            let lhs = builder.app2(core.int_add, left_term, pnj);
                            let anj = builder.app2(core.int_add, left_term, nj);
                            let rhs = builder.app1(core.int_pred, anj);
                            builder.id(int_type, lhs, rhs)
                        });
                        let zero_case = {
                            let left_term = builder.var("a");
                            let pa = builder.app1(core.int_pred, left_term);
                            builder.refl(int_type, pa)
                        };
                        let succ_case = builder.lam("m", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let magnitude = builder.var("m");
                            let nm = builder.app1(core.int_nonneg, magnitude);
                            let pnm = builder.app1(core.int_pred, nm);
                            let lhs = builder.app2(core.int_add, left_term, pnm);
                            let anm = builder.app2(core.int_add, left_term, nm);
                            let rhs = builder.app1(core.int_pred, anm);
                            let ih_ty = builder.id(int_type, lhs, rhs);
                            builder.lam("_ih", ih_ty, |builder| {
                                let left_term = builder.var("a");
                                let magnitude = builder.var("m");
                                let am = builder.app2(core.int_add_nat, left_term, magnitude);
                                let sam = builder.app1(core.int_succ, am);
                                let psam = builder.app1(core.int_pred, sam);
                                let eq = builder.app1(int_pred_succ, am);
                                builder.sym(int_type, psam, am, eq)
                            })
                        });
                        builder.apps(nrec, &[nmotive, zero_case, succ_case, step_nat])
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let sub = builder.app2(core.int_sub_nat, left_term, step_nat);
                        let psub = builder.app1(core.int_pred, sub);
                        let ppsub = builder.app1(core.int_pred, psub);
                        builder.refl(int_type, ppsub)
                    });
                    builder.apps(irec, &[imotive, nonneg, negsucc, right_term])
                })
            })
        },
    )?;

    // 7. int_add_zero_left : Π(y : Int). Id Int (int_add int_zero y) y
    let int_add_zero_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("y", int_type, |builder| {
                let right_term = builder.var("y");
                let int_zero_term = builder.c0(core.int_zero);
                let zy = builder.app2(core.int_add, int_zero_term, right_term);
                builder.id(int_type, zy, right_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            let motive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let int_zero_term = builder.c0(core.int_zero);
                let zy = builder.app2(core.int_add, int_zero_term, right_term);
                builder.id(int_type, zy, right_term)
            });
            let h0 = {
                let int_zero_term = builder.c0(core.int_zero);
                builder.refl(int_type, int_zero_term)
            };
            let hs = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let zx = builder.app2(core.int_add, int_zero_term, value_term);
                let ih_ty = builder.id(int_type, zx, value_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let int_zero_term = builder.c0(core.int_zero);
                    let sx = builder.app1(core.int_succ, value_term);
                    let zsx = builder.app2(core.int_add, int_zero_term, sx);
                    let zx = builder.app2(core.int_add, int_zero_term, value_term);
                    let szx = builder.app1(core.int_succ, zx);
                    let e1 = builder.app2(int_add_succ_right, int_zero_term, value_term);
                    let succ_fn = builder.c0(core.int_succ);
                    let e2 = builder.cong(int_type, int_type, succ_fn, zx, value_term, ih);
                    builder.trans(int_type, zsx, szx, sx, e1, e2)
                })
            });
            let hp = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let zx = builder.app2(core.int_add, int_zero_term, value_term);
                let ih_ty = builder.id(int_type, zx, value_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let int_zero_term = builder.c0(core.int_zero);
                    let px = builder.app1(core.int_pred, value_term);
                    let zpx = builder.app2(core.int_add, int_zero_term, px);
                    let zx = builder.app2(core.int_add, int_zero_term, value_term);
                    let pzx = builder.app1(core.int_pred, zx);
                    let e1 = builder.app2(int_add_pred_right, int_zero_term, value_term);
                    let pred_fn = builder.c0(core.int_pred);
                    let e2 = builder.cong(int_type, int_type, pred_fn, zx, value_term, ih);
                    builder.trans(int_type, zpx, pzx, px, e1, e2)
                })
            });
            builder.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 8. int_add_succ_left : Π(a y : Int). Id Int (int_add (int_succ a) y) (int_succ (int_add a y))
    let int_add_succ_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sa = builder.app1(core.int_succ, left_term);
                    let lhs = builder.app2(core.int_add, sa, right_term);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let rhs = builder.app1(core.int_succ, ay);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            builder.lam("a", int_type, |builder| {
                let motive = builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sa = builder.app1(core.int_succ, left_term);
                    let lhs = builder.app2(core.int_add, sa, right_term);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let rhs = builder.app1(core.int_succ, ay);
                    builder.id(int_type, lhs, rhs)
                });
                let h0 = {
                    let left_term = builder.var("a");
                    let sa = builder.app1(core.int_succ, left_term);
                    builder.refl(int_type, sa)
                };
                let hs = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let sa = builder.app1(core.int_succ, left_term);
                    let sax = builder.app2(core.int_add, sa, value_term);
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let s_ax = builder.app1(core.int_succ, ax);
                    let ih_ty = builder.id(int_type, sax, s_ax);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sa = builder.app1(core.int_succ, left_term);
                        let sx = builder.app1(core.int_succ, value_term);
                        let lhs = builder.app2(core.int_add, sa, sx);
                        let sax = builder.app2(core.int_add, sa, value_term);
                        let s_sax = builder.app1(core.int_succ, sax);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let s_ax = builder.app1(core.int_succ, ax);
                        let ss_ax = builder.app1(core.int_succ, s_ax);
                        let asx = builder.app2(core.int_add, left_term, sx);
                        let rhs = builder.app1(core.int_succ, asx);
                        let succ_fn = builder.c0(core.int_succ);
                        let e1 = builder.app2(int_add_succ_right, sa, value_term);
                        let e2 = builder.cong(int_type, int_type, succ_fn, sax, s_ax, ih);
                        let e3_fwd = builder.app2(int_add_succ_right, left_term, value_term);
                        let e3_inv = builder.sym(int_type, asx, s_ax, e3_fwd);
                        let e3 = builder.cong(int_type, int_type, succ_fn, s_ax, asx, e3_inv);
                        builder.trans_chain(int_type, lhs, &[(s_sax, e1), (ss_ax, e2), (rhs, e3)])
                    })
                });
                let hp = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let sa = builder.app1(core.int_succ, left_term);
                    let sax = builder.app2(core.int_add, sa, value_term);
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let s_ax = builder.app1(core.int_succ, ax);
                    let ih_ty = builder.id(int_type, sax, s_ax);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sa = builder.app1(core.int_succ, left_term);
                        let px = builder.app1(core.int_pred, value_term);
                        let lhs = builder.app2(core.int_add, sa, px);
                        let sax = builder.app2(core.int_add, sa, value_term);
                        let p_sax = builder.app1(core.int_pred, sax);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let s_ax = builder.app1(core.int_succ, ax);
                        let ps_ax = builder.app1(core.int_pred, s_ax);
                        let p_ax = builder.app1(core.int_pred, ax);
                        let sp_ax = builder.app1(core.int_succ, p_ax);
                        let apx = builder.app2(core.int_add, left_term, px);
                        let rhs = builder.app1(core.int_succ, apx);
                        let pred_fn = builder.c0(core.int_pred);
                        let succ_fn = builder.c0(core.int_succ);
                        let e1 = builder.app2(int_add_pred_right, sa, value_term);
                        let e2 = builder.cong(int_type, int_type, pred_fn, sax, s_ax, ih);
                        let e3 = builder.app1(int_pred_succ, ax);
                        let e4_fwd = builder.app1(int_succ_pred, ax);
                        let e4 = builder.sym(int_type, sp_ax, ax, e4_fwd);
                        let e5_fwd = builder.app2(int_add_pred_right, left_term, value_term);
                        let e5_inv = builder.sym(int_type, apx, p_ax, e5_fwd);
                        let e5 = builder.cong(int_type, int_type, succ_fn, p_ax, apx, e5_inv);
                        builder.trans_chain(
                            int_type,
                            lhs,
                            &[(p_sax, e1), (ps_ax, e2), (ax, e3), (sp_ax, e4), (rhs, e5)],
                        )
                    })
                });
                builder.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 9. int_add_pred_left : Π(a y : Int). Id Int (int_add (int_pred a) y) (int_pred (int_add a y))
    let int_add_pred_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let pa = builder.app1(core.int_pred, left_term);
                    let lhs = builder.app2(core.int_add, pa, right_term);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let rhs = builder.app1(core.int_pred, ay);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            // Direct from int_add_succ_left + int_succ_pred + int_pred_succ!
            // pred(a + y) = pred((succ (pred a)) + y) = pred(succ(pred a + y)) = pred a + y!
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let pa = builder.app1(core.int_pred, left_term);
                    let spa = builder.app1(core.int_succ, pa);
                    let pay = builder.app2(core.int_add, pa, right_term);
                    let spay = builder.app1(core.int_succ, pay);
                    let pspay = builder.app1(core.int_pred, spay);
                    let spay2 = builder.app2(core.int_add, spa, right_term);
                    let pspay2 = builder.app1(core.int_pred, spay2);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let pay_rhs = builder.app1(core.int_pred, ay);
                    let pred_fn = builder.c0(core.int_pred);
                    let add_y = builder.lam("_z", int_type, |builder| {
                        let third_term = builder.var("_z");
                        let right_term = builder.var("y");
                        let ay = builder.app2(core.int_add, third_term, right_term);
                        builder.app1(core.int_pred, ay)
                    });
                    let e1 = builder.sym(int_type, pspay, pay, builder.app1(int_pred_succ, pay));
                    let e2 = builder.cong(
                        int_type,
                        int_type,
                        pred_fn,
                        spay,
                        spay2,
                        builder.sym(
                            int_type,
                            spay2,
                            spay,
                            builder.app2(int_add_succ_left, pa, right_term),
                        ),
                    );
                    let e3 = builder.cong(
                        int_type,
                        int_type,
                        add_y,
                        spa,
                        left_term,
                        builder.app1(int_succ_pred, left_term),
                    );
                    builder.trans_chain(int_type, pay, &[(pspay, e1), (pspay2, e2), (pay_rhs, e3)])
                })
            })
        },
    )?;

    // 10. int_add_comm : Π(a y : Int). Id Int (int_add a y) (int_add y a)
    let int_add_comm = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let ya = builder.app2(core.int_add, right_term, left_term);
                    builder.id(int_type, ay, ya)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            builder.lam("a", int_type, |builder| {
                let motive = builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let ya = builder.app2(core.int_add, right_term, left_term);
                    builder.id(int_type, ay, ya)
                });
                let h0 = {
                    let left_term = builder.var("a");
                    let int_zero_term = builder.c0(core.int_zero);
                    let za = builder.app2(core.int_add, int_zero_term, left_term);
                    builder.sym(
                        int_type,
                        za,
                        left_term,
                        builder.app1(int_add_zero_left, left_term),
                    )
                };
                let hs = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let xa = builder.app2(core.int_add, value_term, left_term);
                    let ih_ty = builder.id(int_type, ax, xa);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sx = builder.app1(core.int_succ, value_term);
                        let asx = builder.app2(core.int_add, left_term, sx);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let sax = builder.app1(core.int_succ, ax);
                        let xa = builder.app2(core.int_add, value_term, left_term);
                        let sxa = builder.app1(core.int_succ, xa);
                        let sxa2 = builder.app2(core.int_add, sx, left_term);
                        let succ_fn = builder.c0(core.int_succ);
                        let e1 = builder.app2(int_add_succ_right, left_term, value_term);
                        let e2 = builder.cong(int_type, int_type, succ_fn, ax, xa, ih);
                        let e3 = builder.sym(
                            int_type,
                            sxa2,
                            sxa,
                            builder.app2(int_add_succ_left, value_term, left_term),
                        );
                        builder.trans_chain(int_type, asx, &[(sax, e1), (sxa, e2), (sxa2, e3)])
                    })
                });
                let hp = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let xa = builder.app2(core.int_add, value_term, left_term);
                    let ih_ty = builder.id(int_type, ax, xa);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let px = builder.app1(core.int_pred, value_term);
                        let apx = builder.app2(core.int_add, left_term, px);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let pax = builder.app1(core.int_pred, ax);
                        let xa = builder.app2(core.int_add, value_term, left_term);
                        let pxa = builder.app1(core.int_pred, xa);
                        let pxa2 = builder.app2(core.int_add, px, left_term);
                        let pred_fn = builder.c0(core.int_pred);
                        let e1 = builder.app2(int_add_pred_right, left_term, value_term);
                        let e2 = builder.cong(int_type, int_type, pred_fn, ax, xa, ih);
                        let e3 = builder.sym(
                            int_type,
                            pxa2,
                            pxa,
                            builder.app2(int_add_pred_left, value_term, left_term),
                        );
                        builder.trans_chain(int_type, apx, &[(pax, e1), (pxa, e2), (pxa2, e3)])
                    })
                });
                builder.apps(ind, &[motive, h0, hs, hp])
            })
        },
    )?;

    // 11. int_add_assoc : Π(a y z : Int). Id Int (int_add (int_add a y) z) (int_add a (int_add y z))
    let int_add_assoc = push_def(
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
                        let lhs = builder.app2(core.int_add, ay, third_term);
                        let yz = builder.app2(core.int_add, right_term, third_term);
                        let rhs = builder.app2(core.int_add, left_term, yz);
                        builder.id(int_type, lhs, rhs)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let motive = builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        let lhs = builder.app2(core.int_add, ay, third_term);
                        let yz = builder.app2(core.int_add, right_term, third_term);
                        let rhs = builder.app2(core.int_add, left_term, yz);
                        builder.id(int_type, lhs, rhs)
                    });
                    let h0 = {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        builder.refl(int_type, ay)
                    };
                    let hs = builder.lam("x", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let value_term = builder.var("x");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        let ay_x = builder.app2(core.int_add, ay, value_term);
                        let yx = builder.app2(core.int_add, right_term, value_term);
                        let a_yx = builder.app2(core.int_add, left_term, yx);
                        let ih_ty = builder.id(int_type, ay_x, a_yx);
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let value_term = builder.var("x");
                            let ih = builder.var("ih");
                            let sx = builder.app1(core.int_succ, value_term);
                            let ay = builder.app2(core.int_add, left_term, right_term);
                            let lhs = builder.app2(core.int_add, ay, sx);
                            let ay_x = builder.app2(core.int_add, ay, value_term);
                            let s_ay_x = builder.app1(core.int_succ, ay_x);
                            let yx = builder.app2(core.int_add, right_term, value_term);
                            let a_yx = builder.app2(core.int_add, left_term, yx);
                            let s_a_yx = builder.app1(core.int_succ, a_yx);
                            let syx = builder.app1(core.int_succ, yx);
                            let a_syx = builder.app2(core.int_add, left_term, syx);
                            let ysx = builder.app2(core.int_add, right_term, sx);
                            let rhs = builder.app2(core.int_add, left_term, ysx);
                            let succ_fn = builder.c0(core.int_succ);
                            let add_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, left_term, witness)
                            });
                            let e1 = builder.app2(int_add_succ_right, ay, value_term);
                            let e2 = builder.cong(int_type, int_type, succ_fn, ay_x, a_yx, ih);
                            let e3 = builder.sym(
                                int_type,
                                a_syx,
                                s_a_yx,
                                builder.app2(int_add_succ_right, left_term, yx),
                            );
                            let e4 = builder.cong(
                                int_type,
                                int_type,
                                add_a,
                                syx,
                                ysx,
                                builder.sym(
                                    int_type,
                                    ysx,
                                    syx,
                                    builder.app2(int_add_succ_right, right_term, value_term),
                                ),
                            );
                            builder.trans_chain(
                                int_type,
                                lhs,
                                &[(s_ay_x, e1), (s_a_yx, e2), (a_syx, e3), (rhs, e4)],
                            )
                        })
                    });
                    let hp = builder.lam("x", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let value_term = builder.var("x");
                        let ay = builder.app2(core.int_add, left_term, right_term);
                        let ay_x = builder.app2(core.int_add, ay, value_term);
                        let yx = builder.app2(core.int_add, right_term, value_term);
                        let a_yx = builder.app2(core.int_add, left_term, yx);
                        let ih_ty = builder.id(int_type, ay_x, a_yx);
                        builder.lam("ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let value_term = builder.var("x");
                            let ih = builder.var("ih");
                            let px = builder.app1(core.int_pred, value_term);
                            let ay = builder.app2(core.int_add, left_term, right_term);
                            let lhs = builder.app2(core.int_add, ay, px);
                            let ay_x = builder.app2(core.int_add, ay, value_term);
                            let p_ay_x = builder.app1(core.int_pred, ay_x);
                            let yx = builder.app2(core.int_add, right_term, value_term);
                            let a_yx = builder.app2(core.int_add, left_term, yx);
                            let p_a_yx = builder.app1(core.int_pred, a_yx);
                            let pyx = builder.app1(core.int_pred, yx);
                            let a_pyx = builder.app2(core.int_add, left_term, pyx);
                            let ypx = builder.app2(core.int_add, right_term, px);
                            let rhs = builder.app2(core.int_add, left_term, ypx);
                            let pred_fn = builder.c0(core.int_pred);
                            let add_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, left_term, witness)
                            });
                            let e1 = builder.app2(int_add_pred_right, ay, value_term);
                            let e2 = builder.cong(int_type, int_type, pred_fn, ay_x, a_yx, ih);
                            let e3 = builder.sym(
                                int_type,
                                a_pyx,
                                p_a_yx,
                                builder.app2(int_add_pred_right, left_term, yx),
                            );
                            let e4 = builder.cong(
                                int_type,
                                int_type,
                                add_a,
                                pyx,
                                ypx,
                                builder.sym(
                                    int_type,
                                    ypx,
                                    pyx,
                                    builder.app2(int_add_pred_right, right_term, value_term),
                                ),
                            );
                            builder.trans_chain(
                                int_type,
                                lhs,
                                &[(p_ay_x, e1), (p_a_yx, e2), (a_pyx, e3), (rhs, e4)],
                            )
                        })
                    });
                    builder.apps(ind, &[motive, h0, hs, hp])
                })
            })
        },
    )?;

    // 12. int_neg_succ : Π(x : Int). Id Int (int_neg (int_succ x)) (int_pred (int_neg x))
    let int_neg_succ = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let sx = builder.app1(core.int_succ, value_term);
                let lhs = builder.app1(core.int_neg, sx);
                let nx = builder.app1(core.int_neg, value_term);
                let rhs = builder.app1(core.int_pred, nx);
                builder.id(int_type, lhs, rhs)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let sy = builder.app1(core.int_succ, right_term);
                let lhs = builder.app1(core.int_neg, sy);
                let ny = builder.app1(core.int_neg, right_term);
                let rhs = builder.app1(core.int_pred, ny);
                builder.id(int_type, lhs, rhs)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_nonneg, inner_nat);
                    let snj = builder.app1(core.int_succ, nj);
                    let lhs = builder.app1(core.int_neg, snj);
                    let nnj = builder.app1(core.int_neg, nj);
                    let rhs = builder.app1(core.int_pred, nnj);
                    builder.id(int_type, lhs, rhs)
                });
                let neg_one_term = {
                    let m1 = builder.c0(core.int_neg_one);
                    builder.refl(int_type, m1)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let snm = builder.app1(core.int_succ, nm);
                    let lhs = builder.app1(core.int_neg, snm);
                    let nnm = builder.app1(core.int_neg, nm);
                    let rhs = builder.app1(core.int_pred, nnm);
                    let ih_ty = builder.id(int_type, lhs, rhs);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_negsucc, sm);
                        builder.refl(int_type, nsm)
                    })
                });
                builder.apps(nrec, &[nmotive, neg_one_term, succ_case, step_nat])
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_negsucc, inner_nat);
                    let snj = builder.app1(core.int_succ, nj);
                    let lhs = builder.app1(core.int_neg, snj);
                    let nnj = builder.app1(core.int_neg, nj);
                    let rhs = builder.app1(core.int_pred, nnj);
                    builder.id(int_type, lhs, rhs)
                });
                let int_zero_term = {
                    let iz = builder.c0(core.int_zero);
                    builder.refl(int_type, iz)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_negsucc, magnitude);
                    let snm = builder.app1(core.int_succ, nm);
                    let lhs = builder.app1(core.int_neg, snm);
                    let nnm = builder.app1(core.int_neg, nm);
                    let rhs = builder.app1(core.int_pred, nnm);
                    let ih_ty = builder.id(int_type, lhs, rhs);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_nonneg, sm);
                        builder.refl(int_type, nsm)
                    })
                });
                builder.apps(nrec, &[nmotive, int_zero_term, succ_case, step_nat])
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 13. int_neg_pred : Π(x : Int). Id Int (int_neg (int_pred x)) (int_succ (int_neg x))
    let int_neg_pred = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let px = builder.app1(core.int_pred, value_term);
                let lhs = builder.app1(core.int_neg, px);
                let nx = builder.app1(core.int_neg, value_term);
                let rhs = builder.app1(core.int_succ, nx);
                builder.id(int_type, lhs, rhs)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let py = builder.app1(core.int_pred, right_term);
                let lhs = builder.app1(core.int_neg, py);
                let ny = builder.app1(core.int_neg, right_term);
                let rhs = builder.app1(core.int_succ, ny);
                builder.id(int_type, lhs, rhs)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_nonneg, inner_nat);
                    let pnj = builder.app1(core.int_pred, nj);
                    let lhs = builder.app1(core.int_neg, pnj);
                    let nnj = builder.app1(core.int_neg, nj);
                    let rhs = builder.app1(core.int_succ, nnj);
                    builder.id(int_type, lhs, rhs)
                });
                let zero_case = {
                    let one = builder.c0(core.int_one);
                    builder.refl(int_type, one)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let pnm = builder.app1(core.int_pred, nm);
                    let lhs = builder.app1(core.int_neg, pnm);
                    let nnm = builder.app1(core.int_neg, nm);
                    let rhs = builder.app1(core.int_succ, nnm);
                    let ih_ty = builder.id(int_type, lhs, rhs);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        // Need NonNeg m -> int_neg (NonNeg m) = int_succ (NegSucc m): both match on m!
                        let nmotive2 = builder.lam("r", nat_type, |builder| {
                            let remainder_term = builder.var("r");
                            let nr = builder.app1(core.int_nonneg, remainder_term);
                            let nnr = builder.app1(core.int_neg, nr);
                            let nsr = builder.app1(core.int_negsucc, remainder_term);
                            let snsr = builder.app1(core.int_succ, nsr);
                            builder.id(int_type, nnr, snsr)
                        });
                        let z2 = {
                            let iz = builder.c0(core.int_zero);
                            builder.refl(int_type, iz)
                        };
                        let s2 = builder.lam("q", nat_type, |builder| {
                            let quotient = builder.var("q");
                            let nq = builder.app1(core.int_nonneg, quotient);
                            let nnq = builder.app1(core.int_neg, nq);
                            let nsq = builder.app1(core.int_negsucc, quotient);
                            let snsq = builder.app1(core.int_succ, nsq);
                            let ih2_ty = builder.id(int_type, nnq, snsq);
                            builder.lam("_ih2", ih2_ty, |builder| {
                                let quotient = builder.var("q");
                                let nsq = builder.app1(core.int_negsucc, quotient);
                                builder.refl(int_type, nsq)
                            })
                        });
                        builder.apps(nrec, &[nmotive2, z2, s2, magnitude])
                    })
                });
                builder.apps(nrec, &[nmotive, zero_case, succ_case, step_nat])
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let ssk = builder.app1(core.nat_succ, sk);
                let nssk = builder.app1(core.int_nonneg, ssk);
                builder.refl(int_type, nssk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 14. int_neg_neg : Π(x : Int). Id Int (int_neg (int_neg x)) x
    let int_neg_neg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let nnx = builder.app1(core.int_neg, nx);
                builder.id(int_type, nnx, value_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("y", int_type, |builder| {
                let right_term = builder.var("y");
                let ny = builder.app1(core.int_neg, right_term);
                let nny = builder.app1(core.int_neg, ny);
                builder.id(int_type, nny, right_term)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_nonneg, inner_nat);
                    let nnj = builder.app1(core.int_neg, nj);
                    let nnnj = builder.app1(core.int_neg, nnj);
                    builder.id(int_type, nnnj, nj)
                });
                let int_zero_term = {
                    let iz = builder.c0(core.int_zero);
                    builder.refl(int_type, iz)
                };
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let nnm = builder.app1(core.int_neg, nm);
                    let nnnm = builder.app1(core.int_neg, nnm);
                    let ih_ty = builder.id(int_type, nnnm, nm);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_nonneg, sm);
                        builder.refl(int_type, nsm)
                    })
                });
                builder.apps(nrec, &[nmotive, int_zero_term, succ_case, step_nat])
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nk = builder.app1(core.int_negsucc, step_nat);
                builder.refl(int_type, nk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 15. int_add_neg_right : Π(x : Int). Id Int (int_add x (int_neg x)) int_zero
    let int_add_neg_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let sum_term = builder.app2(core.int_add, value_term, nx);
                let int_zero_term = builder.c0(core.int_zero);
                builder.id(int_type, sum_term, int_zero_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            let motive = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let sum_term = builder.app2(core.int_add, value_term, nx);
                let int_zero_term = builder.c0(core.int_zero);
                builder.id(int_type, sum_term, int_zero_term)
            });
            let h0 = {
                let int_zero_term = builder.c0(core.int_zero);
                builder.refl(int_type, int_zero_term)
            };
            let hs = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let sum_term = builder.app2(core.int_add, value_term, nx);
                let int_zero_term = builder.c0(core.int_zero);
                let ih_ty = builder.id(int_type, sum_term, int_zero_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let sx = builder.app1(core.int_succ, value_term);
                    let nsx = builder.app1(core.int_neg, sx);
                    let nx = builder.app1(core.int_neg, value_term);
                    let pnx = builder.app1(core.int_pred, nx);
                    let lhs = builder.app2(core.int_add, sx, nsx);
                    let m1 = builder.app2(core.int_add, sx, pnx);
                    let sx_nx = builder.app2(core.int_add, sx, nx);
                    let m2 = builder.app1(core.int_pred, sx_nx);
                    let x_nx = builder.app2(core.int_add, value_term, nx);
                    let s_x_nx = builder.app1(core.int_succ, x_nx);
                    let m3 = builder.app1(core.int_pred, s_x_nx);
                    let int_zero_term = builder.c0(core.int_zero);
                    let add_sx = builder.lam("_w", int_type, |builder| {
                        let sx = builder.app1(core.int_succ, builder.var("x"));
                        let witness = builder.var("_w");
                        builder.app2(core.int_add, sx, witness)
                    });
                    let pred_fn = builder.c0(core.int_pred);
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        add_sx,
                        nsx,
                        pnx,
                        builder.app1(int_neg_succ, value_term),
                    );
                    let e2 = builder.app2(int_add_pred_right, sx, nx);
                    let e3 = builder.cong(
                        int_type,
                        int_type,
                        pred_fn,
                        sx_nx,
                        s_x_nx,
                        builder.app2(int_add_succ_left, value_term, nx),
                    );
                    let e4 = builder.app1(int_pred_succ, x_nx);
                    builder.trans_chain(
                        int_type,
                        lhs,
                        &[
                            (m1, e1),
                            (m2, e2),
                            (m3, e3),
                            (x_nx, e4),
                            (int_zero_term, ih),
                        ],
                    )
                })
            });
            let hp = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let sum_term = builder.app2(core.int_add, value_term, nx);
                let int_zero_term = builder.c0(core.int_zero);
                let ih_ty = builder.id(int_type, sum_term, int_zero_term);
                builder.lam("ih", ih_ty, |builder| {
                    let value_term = builder.var("x");
                    let ih = builder.var("ih");
                    let px = builder.app1(core.int_pred, value_term);
                    let npx = builder.app1(core.int_neg, px);
                    let nx = builder.app1(core.int_neg, value_term);
                    let snx = builder.app1(core.int_succ, nx);
                    let lhs = builder.app2(core.int_add, px, npx);
                    let m1 = builder.app2(core.int_add, px, snx);
                    let px_nx = builder.app2(core.int_add, px, nx);
                    let m2 = builder.app1(core.int_succ, px_nx);
                    let x_nx = builder.app2(core.int_add, value_term, nx);
                    let p_x_nx = builder.app1(core.int_pred, x_nx);
                    let m3 = builder.app1(core.int_succ, p_x_nx);
                    let int_zero_term = builder.c0(core.int_zero);
                    let add_px = builder.lam("_w", int_type, |builder| {
                        let px = builder.app1(core.int_pred, builder.var("x"));
                        let witness = builder.var("_w");
                        builder.app2(core.int_add, px, witness)
                    });
                    let succ_fn = builder.c0(core.int_succ);
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        add_px,
                        npx,
                        snx,
                        builder.app1(int_neg_pred, value_term),
                    );
                    let e2 = builder.app2(int_add_succ_right, px, nx);
                    let e3 = builder.cong(
                        int_type,
                        int_type,
                        succ_fn,
                        px_nx,
                        p_x_nx,
                        builder.app2(int_add_pred_left, value_term, nx),
                    );
                    let e4 = builder.app1(int_succ_pred, x_nx);
                    builder.trans_chain(
                        int_type,
                        lhs,
                        &[
                            (m1, e1),
                            (m2, e2),
                            (m3, e3),
                            (x_nx, e4),
                            (int_zero_term, ih),
                        ],
                    )
                })
            });
            builder.apps(ind, &[motive, h0, hs, hp])
        },
    )?;

    // 16. int_add_neg_left : Π(x : Int). Id Int (int_add (int_neg x) x) int_zero
    let int_add_neg_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let sum_term = builder.app2(core.int_add, nx, value_term);
                let int_zero_term = builder.c0(core.int_zero);
                builder.id(int_type, sum_term, int_zero_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let nx = builder.app1(core.int_neg, value_term);
                let lhs = builder.app2(core.int_add, nx, value_term);
                let mid = builder.app2(core.int_add, value_term, nx);
                let int_zero_term = builder.c0(core.int_zero);
                let e1 = builder.app2(int_add_comm, nx, value_term);
                let e2 = builder.app1(int_add_neg_right, value_term);
                builder.trans(int_type, lhs, mid, int_zero_term, e1, e2)
            })
        },
    )?;

    // 17. int_neg_add : Π(a y : Int). Id Int (int_neg (int_add a y)) (int_add (int_neg a) (int_neg y))
    let int_neg_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let lhs = builder.app1(core.int_neg, ay);
                    let na = builder.app1(core.int_neg, left_term);
                    let ny = builder.app1(core.int_neg, right_term);
                    let rhs = builder.app2(core.int_add, na, ny);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let ind = builder.c0(int_step_ind);
            builder.lam("a", int_type, |builder| {
                let motive = builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let lhs = builder.app1(core.int_neg, ay);
                    let na = builder.app1(core.int_neg, left_term);
                    let ny = builder.app1(core.int_neg, right_term);
                    let rhs = builder.app2(core.int_add, na, ny);
                    builder.id(int_type, lhs, rhs)
                });
                let h0 = {
                    let left_term = builder.var("a");
                    let na = builder.app1(core.int_neg, left_term);
                    builder.refl(int_type, na)
                };
                let hs = builder.lam("x", int_type, |builder| {
                    let left_term = builder.var("a");
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let lhs = builder.app1(core.int_neg, ax);
                    let na = builder.app1(core.int_neg, left_term);
                    let nx = builder.app1(core.int_neg, value_term);
                    let rhs = builder.app2(core.int_add, na, nx);
                    let ih_ty = builder.id(int_type, lhs, rhs);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let sx = builder.app1(core.int_succ, value_term);
                        let asx = builder.app2(core.int_add, left_term, sx);
                        let lhs = builder.app1(core.int_neg, asx);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let sax = builder.app1(core.int_succ, ax);
                        let m1 = builder.app1(core.int_neg, sax);
                        let nax = builder.app1(core.int_neg, ax);
                        let m2 = builder.app1(core.int_pred, nax);
                        let na = builder.app1(core.int_neg, left_term);
                        let nx = builder.app1(core.int_neg, value_term);
                        let nanx = builder.app2(core.int_add, na, nx);
                        let m3 = builder.app1(core.int_pred, nanx);
                        let pnx = builder.app1(core.int_pred, nx);
                        let m4 = builder.app2(core.int_add, na, pnx);
                        let nsx = builder.app1(core.int_neg, sx);
                        let rhs = builder.app2(core.int_add, na, nsx);
                        let neg_fn = builder.c0(core.int_neg);
                        let pred_fn = builder.c0(core.int_pred);
                        let add_na = builder.lam("_w", int_type, |builder| {
                            let na = builder.app1(core.int_neg, builder.var("a"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, na, witness)
                        });
                        let e1 = builder.cong(
                            int_type,
                            int_type,
                            neg_fn,
                            asx,
                            sax,
                            builder.app2(int_add_succ_right, left_term, value_term),
                        );
                        let e2 = builder.app1(int_neg_succ, ax);
                        let e3 = builder.cong(int_type, int_type, pred_fn, nax, nanx, ih);
                        let e4 =
                            builder.sym(int_type, m4, m3, builder.app2(int_add_pred_right, na, nx));
                        let e5 = builder.cong(
                            int_type,
                            int_type,
                            add_na,
                            pnx,
                            nsx,
                            builder.sym(int_type, nsx, pnx, builder.app1(int_neg_succ, value_term)),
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
                    let value_term = builder.var("x");
                    let ax = builder.app2(core.int_add, left_term, value_term);
                    let lhs = builder.app1(core.int_neg, ax);
                    let na = builder.app1(core.int_neg, left_term);
                    let nx = builder.app1(core.int_neg, value_term);
                    let rhs = builder.app2(core.int_add, na, nx);
                    let ih_ty = builder.id(int_type, lhs, rhs);
                    builder.lam("ih", ih_ty, |builder| {
                        let left_term = builder.var("a");
                        let value_term = builder.var("x");
                        let ih = builder.var("ih");
                        let px = builder.app1(core.int_pred, value_term);
                        let apx = builder.app2(core.int_add, left_term, px);
                        let lhs = builder.app1(core.int_neg, apx);
                        let ax = builder.app2(core.int_add, left_term, value_term);
                        let pax = builder.app1(core.int_pred, ax);
                        let m1 = builder.app1(core.int_neg, pax);
                        let nax = builder.app1(core.int_neg, ax);
                        let m2 = builder.app1(core.int_succ, nax);
                        let na = builder.app1(core.int_neg, left_term);
                        let nx = builder.app1(core.int_neg, value_term);
                        let nanx = builder.app2(core.int_add, na, nx);
                        let m3 = builder.app1(core.int_succ, nanx);
                        let snx = builder.app1(core.int_succ, nx);
                        let m4 = builder.app2(core.int_add, na, snx);
                        let npx = builder.app1(core.int_neg, px);
                        let rhs = builder.app2(core.int_add, na, npx);
                        let neg_fn = builder.c0(core.int_neg);
                        let succ_fn = builder.c0(core.int_succ);
                        let add_na = builder.lam("_w", int_type, |builder| {
                            let na = builder.app1(core.int_neg, builder.var("a"));
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, na, witness)
                        });
                        let e1 = builder.cong(
                            int_type,
                            int_type,
                            neg_fn,
                            apx,
                            pax,
                            builder.app2(int_add_pred_right, left_term, value_term),
                        );
                        let e2 = builder.app1(int_neg_pred, ax);
                        let e3 = builder.cong(int_type, int_type, succ_fn, nax, nanx, ih);
                        let e4 =
                            builder.sym(int_type, m4, m3, builder.app2(int_add_succ_right, na, nx));
                        let e5 = builder.cong(
                            int_type,
                            int_type,
                            add_na,
                            snx,
                            npx,
                            builder.sym(int_type, npx, snx, builder.app1(int_neg_pred, value_term)),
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
        },
    )?;

    // 18. int_sub_zero : Π(a : Int). Id Int (int_sub a int_zero) a
    let int_sub_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let int_zero_term = builder.c0(core.int_zero);
                let diff_term = builder.app2(core.int_sub, left_term, int_zero_term);
                builder.id(int_type, diff_term, left_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.refl(int_type, left_term)
            })
        },
    )?;

    // 19. int_sub_self_zero : Π(a : Int). Id Int (int_sub a a) int_zero
    let int_sub_self_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let diff_term = builder.app2(core.int_sub, left_term, left_term);
                let int_zero_term = builder.c0(core.int_zero);
                builder.id(int_type, diff_term, int_zero_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.app1(int_add_neg_right, left_term)
            })
        },
    )?;

    // 20. int_add_cancel_sub : Π(a y : Int). Id Int (int_add (int_sub a y) y) a
    let int_add_cancel_sub = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sub = builder.app2(core.int_sub, left_term, right_term);
                    let lhs = builder.app2(core.int_add, sub, right_term);
                    builder.id(int_type, lhs, left_term)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ny = builder.app1(core.int_neg, right_term);
                    let sub = builder.app2(core.int_add, left_term, ny);
                    let lhs = builder.app2(core.int_add, sub, right_term);
                    let nyy = builder.app2(core.int_add, ny, right_term);
                    let m1 = builder.app2(core.int_add, left_term, nyy);
                    let int_zero_term = builder.c0(core.int_zero);
                    let m2 = builder.app2(core.int_add, left_term, int_zero_term);
                    let add_a = builder.lam("_w", int_type, |builder| {
                        let left_term = builder.var("a");
                        let witness = builder.var("_w");
                        builder.app2(core.int_add, left_term, witness)
                    });
                    let e1 = builder.apps(builder.c0(int_add_assoc), &[left_term, ny, right_term]);
                    let e2 = builder.cong(
                        int_type,
                        int_type,
                        add_a,
                        nyy,
                        int_zero_term,
                        builder.app1(int_add_neg_left, right_term),
                    );
                    let e3 = builder.app1(int_add_zero_right, left_term);
                    builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (left_term, e3)])
                })
            })
        },
    )?;

    // 21. int_add_right_inv : Π(a y z : Int). Id Int (int_add a y) z -> Id Int a (int_sub z y)
    let int_add_right_inv = push_def(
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
                        let eq = builder.id(int_type, ay, third_term);
                        let sub = builder.app2(core.int_sub, third_term, right_term);
                        let concl = builder.id(int_type, left_term, sub);
                        builder.arrow(eq, concl)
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
                        let eq_ty = builder.id(int_type, ay, third_term);
                        builder.lam("h", eq_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let hypothesis = builder.var("h");
                            let ay = builder.app2(core.int_add, left_term, right_term);
                            let ny = builder.app1(core.int_neg, right_term);
                            let yny = builder.app2(core.int_add, right_term, ny);
                            let zero = builder.c0(core.int_zero);
                            let a0 = builder.app2(core.int_add, left_term, zero);
                            let a_yny = builder.app2(core.int_add, left_term, yny);
                            let ay_ny = builder.app2(core.int_add, ay, ny);
                            let z_ny = builder.app2(core.int_add, third_term, ny);
                            let add_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, left_term, witness)
                            });
                            let add_ny = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let ny = builder.app1(core.int_neg, builder.var("y"));
                                builder.app2(core.int_add, witness, ny)
                            });
                            let e1 = builder.sym(
                                int_type,
                                a0,
                                left_term,
                                builder.app1(int_add_zero_right, left_term),
                            );
                            let e2 = builder.cong(
                                int_type,
                                int_type,
                                add_a,
                                zero,
                                yny,
                                builder.sym(
                                    int_type,
                                    yny,
                                    zero,
                                    builder.app1(int_add_neg_right, right_term),
                                ),
                            );
                            let e3 = builder.sym(
                                int_type,
                                ay_ny,
                                a_yny,
                                builder
                                    .apps(builder.c0(int_add_assoc), &[left_term, right_term, ny]),
                            );
                            let e4 = builder
                                .cong(int_type, int_type, add_ny, ay, third_term, hypothesis);
                            builder.trans_chain(
                                int_type,
                                left_term,
                                &[(a0, e1), (a_yny, e2), (ay_ny, e3), (z_ny, e4)],
                            )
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let sub = builder.app2(core.int_sub, left_term, right_term);
                        let eq = builder.id(int_type, sub, third_term);
                        let add = builder.app2(core.int_add, third_term, right_term);
                        let concl = builder.id(int_type, left_term, add);
                        builder.arrow(eq, concl)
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
                        let sub = builder.app2(core.int_sub, left_term, right_term);
                        let eq_ty = builder.id(int_type, sub, third_term);
                        builder.lam("h", eq_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let hypothesis = builder.var("h");
                            let sub = builder.app2(core.int_sub, left_term, right_term);
                            let sub_y = builder.app2(core.int_add, sub, right_term);
                            let z_y = builder.app2(core.int_add, third_term, right_term);
                            let add_y = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let right_term = builder.var("y");
                                builder.app2(core.int_add, witness, right_term)
                            });
                            let e1 = builder.sym(
                                int_type,
                                sub_y,
                                left_term,
                                builder.app2(int_add_cancel_sub, left_term, right_term),
                            );
                            let e2 = builder
                                .cong(int_type, int_type, add_y, sub, third_term, hypothesis);
                            builder.trans(int_type, left_term, sub_y, z_y, e1, e2)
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
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.pi("m", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let step_nat = builder.var("k");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let nk = builder.app1(core.int_nonneg, step_nat);
                    let lhs = builder.app2(core.int_add, nm, nk);
                    let mk = builder.app2(core.nat_add, magnitude, step_nat);
                    let rhs = builder.app1(core.int_nonneg, mk);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                let motive = builder.lam("j", nat_type, |builder| {
                    builder.pi("k", nat_type, |builder| {
                        let inner_nat = builder.var("j");
                        let step_nat = builder.var("k");
                        let nj = builder.app1(core.int_nonneg, inner_nat);
                        let nk = builder.app1(core.int_nonneg, step_nat);
                        let lhs = builder.app2(core.int_add, nj, nk);
                        let jk = builder.app2(core.nat_add, inner_nat, step_nat);
                        let rhs = builder.app1(core.int_nonneg, jk);
                        builder.id(int_type, lhs, rhs)
                    })
                });
                let zero_case = builder.lam("k", nat_type, |builder| {
                    let step_nat = builder.var("k");
                    let nk = builder.app1(core.int_nonneg, step_nat);
                    builder.app1(int_add_zero_left, nk)
                });
                let succ_case = builder.lam("j", nat_type, |builder| {
                    let ih_ty = builder.pi("k", nat_type, |builder| {
                        let inner_nat = builder.var("j");
                        let step_nat = builder.var("k");
                        let nj = builder.app1(core.int_nonneg, inner_nat);
                        let nk = builder.app1(core.int_nonneg, step_nat);
                        let lhs = builder.app2(core.int_add, nj, nk);
                        let jk = builder.app2(core.nat_add, inner_nat, step_nat);
                        let rhs = builder.app1(core.int_nonneg, jk);
                        builder.id(int_type, lhs, rhs)
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("k", nat_type, |builder| {
                            let inner_nat = builder.var("j");
                            let ih = builder.var("ih");
                            let step_nat = builder.var("k");
                            let nj = builder.app1(core.int_nonneg, inner_nat);
                            let nk = builder.app1(core.int_nonneg, step_nat);
                            let sj = builder.app1(core.nat_succ, inner_nat);
                            let nsj = builder.app1(core.int_nonneg, sj);
                            let lhs = builder.app2(core.int_add, nsj, nk);
                            let nj_nk = builder.app2(core.int_add, nj, nk);
                            let mid = builder.app1(core.int_succ, nj_nk);
                            let jk = builder.app2(core.nat_add, inner_nat, step_nat);
                            let njk = builder.app1(core.int_nonneg, jk);
                            let rhs = builder.app1(core.int_succ, njk);
                            let succ_fn = builder.c0(core.int_succ);
                            let e1 = builder.app2(int_add_succ_left, nj, nk);
                            let ih_k = builder.apps(ih, &[step_nat]);
                            let e2 = builder.cong(int_type, int_type, succ_fn, nj_nk, njk, ih_k);
                            builder.trans(int_type, lhs, mid, rhs, e1, e2)
                        })
                    })
                });
                builder.apps(nrec, &[motive, zero_case, succ_case, magnitude])
            })
        },
    )?;

    // 24. int_nonneg_succ_ne_zero : Π(k : Nat). Id Int (NonNeg (Succ k)) int_zero -> Empty
    let int_nonneg_succ_ne_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let empty = builder.empty();
            builder.pi("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let nsk = builder.app1(core.int_nonneg, sk);
                let int_zero_term = builder.c0(core.int_zero);
                let eq = builder.id(int_type, nsk, int_zero_term);
                builder.arrow(eq, empty)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let empty = builder.empty();
            let box_empty = builder.boxed(empty);
            let two = builder.two();
            let t0 = builder.type_n(0);
            let irec1 = builder.c_level(core.int_rec, 1);
            let nrec1 = builder.c_level(core.nat_rec, 1);
            // disc : Int -> Type 0
            //   NonNeg Zero => Two
            //   NonNeg (Succ _) => Box Empty
            //   NegSucc _ => Box Empty
            let disc = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let imotive = builder.lam("_", int_type, |_| t0);
                let nonneg = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nmotive = builder.lam("_", nat_type, |_| t0);
                    let ns = builder.lam("_m", nat_type, |builder| {
                        builder.lam("_ih", t0, |_| box_empty)
                    });
                    builder.apps(nrec1, &[nmotive, two, ns, inner_nat])
                });
                let negsucc = builder.lam("_j", nat_type, |_| box_empty);
                builder.apps(irec1, &[imotive, nonneg, negsucc, value_term])
            });
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let nsk = builder.app1(core.int_nonneg, sk);
                let int_zero_term = builder.c0(core.int_zero);
                let eq_ty = builder.id(int_type, nsk, int_zero_term);
                builder.lam("h", eq_ty, |builder| {
                    let step_nat = builder.var("k");
                    let hypothesis = builder.var("h");
                    let sk = builder.app1(core.nat_succ, step_nat);
                    let nsk = builder.app1(core.int_nonneg, sk);
                    let int_zero_term = builder.c0(core.int_zero);
                    let inv = builder.sym(int_type, nsk, int_zero_term, hypothesis);
                    let witness = builder.two_zero();
                    let boxed_e =
                        builder.transport(int_type, disc, int_zero_term, nsk, inv, witness);
                    let unbox_motive = builder.lam("_b", box_empty, |_| empty);
                    let unbox_body = builder.lam("e", empty, |builder| builder.var("e"));
                    builder.box_elim(unbox_motive, unbox_body, boxed_e)
                })
            })
        },
    )?;

    // 25. int_add_nonneg_succ_ne_self : Π(a : Int) (k : Nat). Id Int (int_add a (NonNeg (Succ k))) a -> Empty
    let int_add_nonneg_succ_ne_self = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let empty = builder.empty();
            builder.pi("a", int_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let step_nat = builder.var("k");
                    let sk = builder.app1(core.nat_succ, step_nat);
                    let nsk = builder.app1(core.int_nonneg, sk);
                    let lhs = builder.app2(core.int_add, left_term, nsk);
                    let eq = builder.id(int_type, lhs, left_term);
                    builder.arrow(eq, empty)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.lam("a", int_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let step_nat = builder.var("k");
                    let sk = builder.app1(core.nat_succ, step_nat);
                    let nsk = builder.app1(core.int_nonneg, sk);
                    let lhs = builder.app2(core.int_add, left_term, nsk);
                    let eq_ty = builder.id(int_type, lhs, left_term);
                    builder.lam("h", eq_ty, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let hypothesis = builder.var("h");
                        let sk = builder.app1(core.nat_succ, step_nat);
                        let nsk = builder.app1(core.int_nonneg, sk);
                        let a_nsk = builder.app2(core.int_add, left_term, nsk);
                        let nsk_a = builder.app2(core.int_add, nsk, left_term);
                        let a_sub_a = builder.app2(core.int_sub, left_term, left_term);
                        let int_zero_term = builder.c0(core.int_zero);
                        // nsk + a = a + nsk = a => nsk = a - a = 0
                        let comm = builder.app2(int_add_comm, nsk, left_term);
                        let nsk_a_eq_a =
                            builder.trans(int_type, nsk_a, a_nsk, left_term, comm, hypothesis);
                        let nsk_eq_sub = builder.apps(
                            builder.c0(int_add_right_inv),
                            &[nsk, left_term, left_term, nsk_a_eq_a],
                        );
                        let sub_eq_z = builder.app1(int_sub_self_zero, left_term);
                        let nsk_eq_z = builder.trans(
                            int_type,
                            nsk,
                            a_sub_a,
                            int_zero_term,
                            nsk_eq_sub,
                            sub_eq_z,
                        );
                        builder.app2(int_nonneg_succ_ne_zero, step_nat, nsk_eq_z)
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
